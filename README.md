# Explicit constants for the 1 − ε Park–Pham theorem: a Lean formalization

This repository contains a Lean 4 + Mathlib proof of explicit-constant versions of the Park–Pham
(Kahn–Kalai) theorem with success probability 1 − ε. **The only unproved hypothesis is Bell's
Proposition 4 (= Park–Pham, JAMS 2024, Lemma 2.1), a published lemma, stated explicitly as
`BellProp4`.** The new step of the note is the master inequality (T2). It is *derived* from
`BellProp4` in a finite probability model. The numerical core and the case ℓ = 1 need no
hypothesis at all.

The accompanying note (AI-generated): *Explicit small constants in the Park–Pham theorem with success
probability 1 − ε*, aiXiv:2612.02573, https://aixiv.online/abs/2612.02573.

## The theorem

Let H be a hypergraph on a finite set X whose edges have at most ℓ elements, and suppose H is not
q-small. That is, there is no family G such that every edge of H contains a member of G and
Σ_{R∈G} q^{|R|} ≤ 1/2. Let X_p be the p-random subset of X. All logarithms are base 2.

Bell (EJC 30(2) P2.25, 2023, Thm 3) shows that P(X_p contains an edge of H) > 1 − ε when
p = 48·q·log(ℓ/ε). Here:

| claim | density p (coefficient of q) | range | status in Lean |
|---|---|---|---|
| (a1) | 5·log ℓ + 6·log(1/ε) + 61 | all ℓ ≥ 1, ε ∈ (0,1) | proved, given Bell's Prop. 4 |
| (a2) | 5·log ℓ + 5·log(1/ε) + 78 | all ℓ ≥ 1, ε ∈ (0,1) | proved, given Bell's Prop. 4 |
| ℓ = 2 | 6·log(1/ε) + 28 | edges of size ≤ 2 | proved, given Bell's Prop. 4 |
| master inequality (T2) | see below | all admissible schedules | proved, given Bell's Prop. 4 |
| ℓ = 1 | 2·ln 2·log(1/ε) | edges of size ≤ 1 | **proved outright** |
| headline | the piecewise bound (ℓ = 1, ℓ = 2, ℓ ≥ 3 → (a1)) is **strictly below** 48·log(ℓ/ε) | all integers ℓ ≥ 1, ε ∈ (0,1) | proved outright |

In every claim, any p with q·(bound) ≤ p ≤ 1 works.

## The statement

Everything the theorems depend on is in [`ParkPham/Statement.lean`](ParkPham/Statement.lean). It
imports only Mathlib. Excerpt:

```lean
def IsBounded {α : Type} (ℓ : ℕ) (H : Finset (Finset α)) : Prop := ∀ S ∈ H, S.card ≤ ℓ

def IsQSmall {α : Type} (q : ℝ) (H : Finset (Finset α)) : Prop :=
  ∃ G : Finset (Finset α), (∀ S ∈ H, ∃ R ∈ G, R ⊆ S) ∧ ∑ R ∈ G, q ^ R.card ≤ 1 / 2

/-- P(X_p contains an edge of H) -/
noncomputable def probContainsEdge {α : Type} [Fintype α] (p : ℝ) (H : Finset (Finset α)) : ℝ :=
  ∑ Y : Finset α, if ∃ S ∈ H, S ⊆ Y then p ^ Y.card * (1 - p) ^ (Fintype.card α - Y.card) else 0

def ThresholdBound (A B C : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] (H : Finset (Finset α)) (ℓ : ℕ) (q ε p : ℝ),
    1 ≤ ℓ → IsBounded ℓ H → 0 < q → ¬ IsQSmall q H → 0 < ε → ε < 1 →
    q * (A * Real.logb 2 ℓ + B * Real.logb 2 (1 / ε) + C) ≤ p → p ≤ 1 →
    1 - ε ≤ probContainsEdge p H

/-- c W S is a valid minimiser S' (Bell §2) -/
def IsFragmentChoice {α : Type} (H : Finset (Finset α))
    (c : Finset α → Finset α → Finset α) : Prop :=
  ∀ W S, S ∈ H → c W S ∈ H ∧ c W S ⊆ W ∪ S ∧
    ∀ S'' ∈ H, S'' ⊆ W ∪ S → (c W S \ W).card ≤ (S'' \ W).card

/-- 𝒰_t(H,W): the distinct fragments of size t -/
noncomputable def fragmentsOfSize {α : Type} (H : Finset (Finset α))
    (c : Finset α → Finset α → Finset α) (W : Finset α) (t : ℕ) : Finset (Finset α) :=
  (H.image fun S => c W S \ W).filter fun U => U.card = t

/-- The only unproved hypothesis. -/
def BellProp4 : Prop :=
  ∀ (α : Type) (Y : Finset α) (H : Finset (Finset α)) (ℓ : ℕ) (q L : ℝ) (w t : ℕ)
    (c : Finset α → Finset α → Finset α),
    IsFragmentChoice H c → (∀ S ∈ H, S ⊆ Y) → IsBounded ℓ H → 0 < q → q < 1 → 1 < L →
    (w : ℝ) = L * q * Y.card → 1 ≤ t → t ≤ ℓ →
    (∑ W ∈ Y.powersetCard w, ∑ _U ∈ fragmentsOfSize H c W t, q ^ t) / (Y.powersetCard w).card
      < (ℓ.choose t : ℝ) / L ^ t

def BellMaster : Prop := BellProp4 → MasterInequality
def BellA1 : Prop := BellProp4 → ThresholdBound 5 6 61
def BellA2 : Prop := BellProp4 → ThresholdBound 5 5 78
```

The file also contains:
- `BellL2` and `BellPiecewise` (the ℓ = 2 bound and the headline threshold, from `BellProp4`);
- `MainA1`, `MainA2`, `MainL2` and `MainPiecewise` (the same bounds from `MasterInequality`);
- `ClaimL1` and `HeadlineComparison`;
- the hypothesis-free numerical claims `ScheduleA1`, `ScheduleA2` and `ScheduleL2`.

The proofs are the theorems `bellMaster : BellMaster`, `bellA1`, `bellA2`, `bellL2`,
`bellPiecewise`, `mainA1`, …, `claimL1`, `headlineComparison`, `scheduleA1`, `scheduleA2` and
`scheduleL2`. Lean checks each one against its statement by type.

## Hypotheses, in plain words

**The one hypothesis: Bell's Proposition 4 (`BellProp4`).**
- Setup: a set W ⊆ Y and an edge S. Let S' be an edge inside W ∪ S that minimises |S' ∖ W|. Ties
  may be broken by any rule, and the hypothesis is required for every rule. The *fragment* is
  T(S,W) = S' ∖ W.
- Statement: suppose H is ℓ-bounded on the finite set Y, 0 < q < 1, L > 1, 1 ≤ t ≤ ℓ, and
  w = L·q·|Y| is an integer. Draw W uniformly from the w-element subsets of Y. Then the expected
  sum of q^t over the distinct fragments of size t is < C(ℓ,t)/L^t.
- This is Bell's Prop. 4 (EJC 2023), i.e. Park–Pham Lemma 2.1 (JAMS 2024), stated for an
  arbitrary finite ground set Y, an integer w, and every tie-breaking rule. The published proof
  covers this form:
  - The pairs (W, U) are encoded by Z = W ∪ U.
  - Any edge S'' ⊆ Z competes with S', so S'' ∖ W = U. Hence U is a t-subset of a fixed edge
    inside Z, whatever the tie rule. This gives at most C(|Y|, w+t)·C(ℓ,t) pairs.
  - Then C(|Y|,w+t)/C(|Y|,w)·q^t < L^{−t}.
  - In the degenerate cases (w > |Y|, w + t > |Y|, Y = ∅) the left side is 0.

**Master inequality (`MasterInequality`, tool T2; derived from `BellProp4`).** Bell's proof runs in rounds.
Each round removes a fresh random batch W of L·q·|X| elements and shrinks the edges to
"fragments". Fragments that are too large are put into a certificate family. A round fails if the
certificate weight it adds exceeds m times its expectation bound, and a failed round is retried.
The master inequality lets every stage k choose its own density L_k, Markov threshold m_k and
clearing range (σ_{k+1}, σ_k].

Fix a chain ℓ = σ₀ > σ₁ > ⋯ > σ_{K−1} = 1 > σ_K = 0 with numbers L_k > 1 and m_k > 1. Put
B_k = Σ_{t=σ_{k+1}+1}^{σ_k} C(σ_k, t)·L_k^{−t}, and fix β > 0. Assume
- (C1) Σ_k m_k·B_k ≤ 1/2, and
- (C2) 2^{L_k/β} < m_k for every k.

Then for every ℓ-bounded H that is not q-small, every ε ∈ (0,1) and every p with
q·Π ≤ p ≤ 1, P(X_p contains an edge) ≥ 1 − ε. Here

  Π = β·log(1/ε) + Σ_k [ L_k + (β/ln 2)·ln((m_k − 1)/(m_k − 2^{L_k/β})) ].

Lean proves `BellProp4 → MasterInequality` (theorem `bellMaster`) in a finite model of Bell's
process. The steps, one file each:
1. **The process** (`Process.lean`). Each round draws W uniformly among the subsets of size
   w = ⌈L_k·q·|Y|⌉ of the remaining set Y. Rounding up is harmless: Prop. 4 is applied with the
   effective density L' = w/(q|Y|) ≥ L_k.
2. **One round** (`Round.lean`). A round fails with probability < 1/m_k, by Prop. 4 and Markov.
3. **Retries** (`Retry.lean`). P(the process has not finished after using N elements)
   ≤ M·2^{−N/((q|X|+1)β)}, where M = ∏_k 2^{L_k/β}(1 − 1/m_k)/(1 − 2^{L_k/β}/m_k). This is the
   exponential-moment bound for the geometric number of retries, proved by strong induction.
4. **Certificates** (`Certificate.lean`).
   - Bell's certificate argument: on success the certificate family has weight ≤ Σ m_k·B_k ≤ 1/2.
     Since H is not q-small, the random set must therefore contain an edge.
   - The coupling identity: a uniform w-subset followed by a uniform subset of the rest is a
     uniform subset.
   - Together these give P(a uniform N-subset of X contains an edge) ≥ 1 − M·2^{−N/((q|X|+1)β)}.
5. **From N-subsets to X_p** (`Binomial2.lean`, `Master.lean`).
   - Condition X_p on its size. The bound then becomes 1 − M·(1 − p + p·2^{−1/((q|X|+1)β)})^{|X|}.
   - Add D dummy points that lie in no edge. This does not change P(X_p ⊇ edge), ℓ-boundedness or
     q-smallness. Let D → ∞. This gives P ≥ 1 − M·2^{−p/(qβ)}.
   - Finally, M = 2^{(Σ stage costs)/β}, so P ≥ 1 − ε as soon as p ≥ q·Π.

## What is proved without hypotheses

- **The numerical core (`ScheduleA1`, `ScheduleA2`, `ScheduleL2`).** For every ℓ ≥ 1 there is
  an explicit schedule satisfying (C1) and (C2) whose total stage cost is at most 5·log ℓ + 61
  (β = 6), resp. 5·log ℓ + 78 (β = 5). For ℓ = 2 the cost is at most 28 (β = 6).
  - Sizes ≤ 3 take unit steps; sizes in [4, 7] step to 3; larger sizes halve.
  - The parameters depend only on the dyadic level, and the halving chain visits each level at
    most once.
  - Every logarithm and real power is bounded through an exact rational certificate, checked by
    exact arithmetic (e.g. log₂ R ≤ a/1024 because R^1024 ≤ 2^a).
- **ℓ = 1.** A full proof in the finite probability model: (1 − p)^n ≤ e^{−pn}, together with
  n·q > 1/2 for the n singleton edges.
- **Headline comparison.** For ℓ ≥ 3 it reduces to 43·log 3 > 61, i.e. 2^61 < 3^43.

## Scope: what is not formalized

- The formal master inequality covers stage schedules whose last stage is exactly 1 → 0 (the paper allows any last stage
  ending at 0). All schedules used for the theorems below end in 1 → 0, so the threshold theorems are unaffected.
- The threshold theorems assume q·(bound) ≤ p ≤ 1; when the bound exceeds 1/q they say nothing (the paper's trivial case p = 1).
- Not in Lean: the δ-family theorem (coefficient 4.22 + δ, constant C_δ); the tail-form corollary; the sharpness half of the
  ℓ = 1 proposition (that 2 ln 2 cannot be lowered); the paper's halving and monotonicity lemmas as stated; the remarks on the
  floor 3.768 / 4.218 and the exact comparison ranges other than the headline comparison.

## Deviations from the hand computation (constants unchanged)

- The levels j ≥ 7 use L = 5 and m_j = 200·2^{j−7} instead of m = b^{−1/2}. With the rational
  rounding, the proved constants are 60.70 ≤ 61 (hand: 60.60) and 77.49 ≤ 78 (hand: 77.39).
- The halving bound is applied as "every binomial past the middle is at most the middle one" plus
  a geometric sum: B ≤ C(2h+1, h)·L^{−(h+1)}·L/(L−1), where h = ⌊σ/2⌋. This reproduces the hand
  values on each dyadic level.

## How to check it

```sh
# needs elan (https://github.com/leanprover/elan)
lake exe cache get     # download prebuilt Mathlib
lake build
lake env lean Axioms.lean
```

The last command prints, for each theorem,

    'ParkPham.mainA1' depends on axioms: [propext, Classical.choice, Quot.sound]

This means only Lean's three standard axioms are used: no `sorry`, no `native_decide` and no
added axioms. (`BellProp4` and `MasterInequality` are hypotheses of the theorems, not axioms.)

## Proof structure

| File | Content |
|---|---|
| `Statement.lean` | definitions, `MasterInequality`, the hypothesis `BellProp4`, all claims, sanity checks |
| `Numerics.lean` | rational certificates for 2^{n/d} and log₂; stage-cost bounds |
| `Binomial.lean` | bounds on B_k: unit stages, the stage [4,7] → 3, halving stages (T5–T6) |
| `Chain.lean` | the all-ℓ schedule, one term per dyadic level (T7), the generic schedule theorem |
| `Stages.lean` | per-stage lemmas: explicit stages, halving budget, tail levels j ≥ 7 |
| `ScheduleA1.lean`, `ScheduleA2.lean`, `ScheduleL2.lean` | the three parameter tables |
| `SingletonCase.lean` | ℓ = 1, proved outright |
| `Headline.lean` | comparison with 48·log(ℓ/ε) |
| `Main.lean` | the threshold bounds from the master inequality |
| `Process.lean`, `Round.lean`, `Retry.lean` | Bell's round process; one round (Prop. 4 + Markov); retries |
| `Certificate.lean` | coupling identity, certificate invariant, the uniform N-subset bound |
| `Binomial2.lean`, `Master.lean` | from N-subsets to X_p: binomial mixture, dummy points, limit; `BellProp4 → MasterInequality` |
| `MainBell.lean` | all threshold bounds from `BellProp4` |

## The paper

The accompanying AI-generated note is in `paper/` (`park-pham-explicit-constants.pdf`, LaTeX source `park-pham-explicit-constants.tex`); it is the version posted as aiXiv:2612.02573 v3 (https://aixiv.online/abs/2612.02573).

## Use of generative AI

The improved constants, the schedules and the master inequality were found by AI agents (Anthropic
Claude models, run in Claude Code) directed by the author in December 2026, and checked by
independent AI referee passes. This Lean formalization was written by an AI agent on 7 December
2026. Trust in the proved parts rests on the Lean check above, which anyone can rerun. **Bell's
Proposition 4 (= Park–Pham Lemma 2.1) is not formalized.** It is a published, peer-reviewed lemma,
and the theorems are conditional on it. The master inequality itself is formalized (from Prop. 4).

## Author

Jessica Liu, CUNY Graduate Center.

## License

Apache License 2.0 (see `LICENSE`).
