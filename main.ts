// Polar Night SOL Hourly Sprint — volatility-adjusted cross-sectional momentum
// with breadth-scaled exposure, for agent-fun/bars-replay/v1 (hourly, long-only).
//
// Design (tuned coarsely on the kit dev window + rolling 72h sub-windows,
// deliberately not fine-fitted; final window is 3 unseen UTC days):
//  - Bar 0: buy a diversified starter basket, 8% of equity in each of the 7
//    symbols (56% invested). Full investment from bar 0 (buy-and-hold) took
//    the whole dev drawdown; a smaller starter keeps upside participation
//    while the first signal forms, and its 7 fills seed the min-trades bar.
//  - Rebalance every 12 bars starting at bar 18 (18, 30, 42, 54, 66, ...):
//    score = 18-bar log return / 18-bar hourly-return volatility, hold the
//    top 5 equal-weighted. Slower (12h) rebalancing and an 18h lookback beat
//    4-6h churn and 6-12h lookbacks on dev after 15bps + impact costs.
//  - Exposure scales with market breadth (share of symbols with positive
//    18h return): 0% at breadth <= 0.40, ramping to 100% at 0.85; a positive
//    median 18h return forces full exposure. In a broad downtrend the bot
//    sits in cash instead of bleeding with buy-and-hold.
//  - 5%-of-equity hysteresis per symbol avoids paying fees/impact on noise.
//  - Hourly trailing stop: a position whose close is >8% below its trailing
//    24-bar maximum close is sold in full (drawdown guardrail protection).
//  - Drawdown guard: if equity is >12% below its peak, target exposure is
//    halved at the next rebalance.
//  - Sells and buys never share a reply (sell proceeds cannot fund same-reply
//    buys): sells go first, buys follow on the next bar toward the stored
//    target weights, capped by cash and the 25% max-weight room.
//  - If filled trades are still < 12 by bar 60, hysteresis is dropped so the
//    min-trades guardrail (>= 8) is comfortably cleared.

import { runBars, type BarsState, type OrderInput } from './vendor/makefun-bars.ts';

const INIT_W = 0.08; // per symbol, bar 0
const LOOKBACK = 18;
const FIRST_REBALANCE = 18;
const REBALANCE_EVERY = 12;
const TOP_N = 5;
const BREADTH_LO = 0.4;
const BREADTH_HI = 0.85;
const HYSTERESIS = 0.06; // fraction of equity (dev fees were $49 on 31 trades; wider band, less churn)
const TRAIL_STOP = 0.08;
const TRAIL_WINDOW = 24;
const DD_GUARD = 0.12;
const MAX_SLIPPAGE_BPS = 500; // still >> modelled 5bps + ~10bps impact; refuses freak gaps only

const history = new Map<string, number[]>(); // closes as floats (ratios only)
let started = false;
let pendingTargets: Map<string, number> | null = null;
let filledTrades = 0;
let peakEquity = 0;

const quoteScale = (state: BarsState) => 10 ** state.hello.capital.quote_scale;
const equityUsd = (state: BarsState) => Number(state.equity) / quoteScale(state);
const cashUsd = (state: BarsState) => Number(state.cash) / quoteScale(state);

function positionUsd(state: BarsState, symbol: string): number {
  const p = state.positions.get(symbol);
  if (!p) return 0;
  return Number(state.value(symbol, p.qty)) / quoteScale(state);
}

function currentWeights(state: BarsState): Map<string, number> {
  const eq = equityUsd(state);
  const w = new Map<string, number>();
  for (const { symbol } of state.hello.symbols) {
    w.set(symbol, eq > 0 ? positionUsd(state, symbol) / eq : 0);
  }
  return w;
}

/** Orders moving toward target weights. Sells first; buys deferred a bar if any sell fired. */
function ordersToward(state: BarsState, targets: Map<string, number>): OrderInput[] {
  const eq = equityUsd(state);
  const minNotional = Number(state.hello.fees.min_notional_quote_units) / quoteScale(state);
  const sells: OrderInput[] = [];
  for (const { symbol } of state.hello.symbols) {
    const p = state.positions.get(symbol);
    if (!p) continue;
    const cur = positionUsd(state, symbol);
    const tgt = (targets.get(symbol) ?? 0) * eq;
    if (cur - tgt > Math.max(minNotional, 0.005 * eq)) {
      const frac = tgt <= 0 ? 1 : (cur - tgt) / cur;
      const qty = frac >= 1 ? p.qty : BigInt(Math.floor(Number(p.qty) * frac));
      if (qty > 0n) sells.push({ side: 'sell', symbol, qty, max_slippage_bps: MAX_SLIPPAGE_BPS });
    }
  }
  if (sells.length > 0) {
    pendingTargets = targets;
    return sells;
  }
  return buyOrders(state, targets);
}

function buyOrders(state: BarsState, targets: Map<string, number>): OrderInput[] {
  const eq = equityUsd(state);
  const minNotional = Number(state.hello.fees.min_notional_quote_units) / quoteScale(state);
  const wants: { symbol: string; usd: number }[] = [];
  for (const { symbol } of state.hello.symbols) {
    if (state.close(symbol) === null) continue;
    const room = Number(state.weightRoom(symbol)) / quoteScale(state);
    const want = Math.min((targets.get(symbol) ?? 0) * eq - positionUsd(state, symbol), room);
    if (want > Math.max(minNotional, 0.005 * eq)) wants.push({ symbol, usd: want });
  }
  const totalWant = wants.reduce((a, b) => a + b.usd, 0);
  const cash = cashUsd(state) * 0.999; // leave a hair for fees/rounding
  if (totalWant <= 0 || cash <= minNotional) return [];
  const scale = Math.min(1, cash / totalWant);
  const orders: OrderInput[] = [];
  for (const { symbol, usd } of wants) {
    const spend = usd * scale;
    if (spend <= minNotional) continue;
    orders.push({
      side: 'buy',
      symbol,
      notional_quote_units: BigInt(Math.floor(spend * quoteScale(state))),
      max_slippage_bps: MAX_SLIPPAGE_BPS,
    });
  }
  return orders;
}

function rebalanceTargets(state: BarsState): Map<string, number> | null {
  const scores = new Map<string, number>();
  const rets18 = new Map<string, number>();
  for (const { symbol } of state.hello.symbols) {
    const h = history.get(symbol) ?? [];
    if (h.length <= LOOKBACK) continue;
    const r = Math.log(h[h.length - 1] / h[h.length - 1 - LOOKBACK]);
    const hourly: number[] = [];
    for (let i = h.length - LOOKBACK; i < h.length; i++) hourly.push(Math.log(h[i] / h[i - 1]));
    const mean = hourly.reduce((a, b) => a + b, 0) / hourly.length;
    const vol = Math.sqrt(hourly.reduce((a, b) => a + (b - mean) ** 2, 0) / hourly.length);
    scores.set(symbol, r / Math.max(vol, 0.0015));
    rets18.set(symbol, r);
  }
  if (scores.size === 0) return null;
  const ranked = [...scores.keys()].sort((a, b) => (scores.get(b) ?? 0) - (scores.get(a) ?? 0));
  const breadth = [...rets18.values()].filter((r) => r > 0).length / rets18.size;
  const sortedRets = [...rets18.values()].sort((a, b) => a - b);
  const median = sortedRets[Math.floor(sortedRets.length / 2)];
  let exposure = Math.min(1, Math.max(0, (breadth - BREADTH_LO) / (BREADTH_HI - BREADTH_LO)));
  if (median > 0) exposure = 1;
  const eq = equityUsd(state);
  if (peakEquity > 0 && eq < (1 - DD_GUARD) * peakEquity) exposure *= 0.5;

  const targets = new Map<string, number>();
  for (const { symbol } of state.hello.symbols) targets.set(symbol, 0);
  const top = ranked.slice(0, TOP_N);
  const positive = top.filter((s) => (scores.get(s) ?? 0) > 0);
  if (positive.length > 0 && exposure > 0) {
    // Equal weight among positive-score leaders, capped under the 25% limit.
    const w = Math.min(exposure / positive.length, 0.24);
    for (const s of positive) targets.set(s, w);
  }
  // Hysteresis: keep current weight when the change is small (unless we
  // still need trades for the guardrail late in the window).
  const rel = state.seq - state.warmupBars;
  const hyst = rel >= 60 && filledTrades < 12 ? 0 : HYSTERESIS;
  const cur = currentWeights(state);
  for (const { symbol } of state.hello.symbols) {
    if (Math.abs((targets.get(symbol) ?? 0) - (cur.get(symbol) ?? 0)) < hyst) {
      targets.set(symbol, cur.get(symbol) ?? 0);
    }
  }
  return targets;
}

await runBars({
  onBatch(state, batch) {
    for (const fill of batch.fills) if (fill.status === 'filled') filledTrades++;
    for (const { symbol } of state.hello.symbols) {
      const h = history.get(symbol) ?? [];
      const c = state.close(symbol);
      h.push(c === null ? (h[h.length - 1] ?? 0) : Number(c));
      history.set(symbol, h);
    }
    if (state.warmingUp) return [];
    const eq = equityUsd(state);
    if (eq > peakEquity) peakEquity = eq;
    const rel = state.seq - state.warmupBars;

    if (pendingTargets !== null) {
      const targets = pendingTargets;
      pendingTargets = null;
      return buyOrders(state, targets);
    }

    if (!started) {
      started = true;
      const targets = new Map<string, number>();
      for (const { symbol } of state.hello.symbols) targets.set(symbol, INIT_W);
      return buyOrders(state, targets);
    }

    if (rel >= FIRST_REBALANCE && (rel - FIRST_REBALANCE) % REBALANCE_EVERY === 0) {
      const targets = rebalanceTargets(state);
      if (targets !== null) return ordersToward(state, targets);
      return [];
    }

    // Hourly trailing stop between rebalances.
    const stops: OrderInput[] = [];
    for (const { symbol } of state.hello.symbols) {
      const p = state.positions.get(symbol);
      if (!p) continue;
      const h = history.get(symbol) ?? [];
      if (h.length < 6) continue;
      const peak = Math.max(...h.slice(-TRAIL_WINDOW));
      if (peak > 0 && h[h.length - 1] < (1 - TRAIL_STOP) * peak) {
        stops.push({ side: 'sell', symbol, qty: p.qty, max_slippage_bps: MAX_SLIPPAGE_BPS });
      }
    }
    return stops;
  },
});
