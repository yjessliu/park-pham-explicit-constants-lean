import Mathlib

/-!
# Statement: explicit constants for the `1 − ε` version of the Park–Pham theorem

Setting (Bell, *The Park–Pham theorem with optimal convergence rate*, EJC 30(2) P2.25, 2023).
`H` is a hypergraph (a finite family of finite sets) on a finite ground set `X`, every edge of size
at most `ℓ`.  `H` is *`q`-small* if there is a family `G` such that every edge of `H` contains a
member of `G` and `∑_{R ∈ G} q^{|R|} ≤ 1/2`.  `X_p` is the `p`-random subset of `X` (each element
independently with probability `p`).  All logarithms are base 2 (`Real.logb 2`).

Bell's Theorem 3: if `H` is not `q`-small and `p = 48·q·log₂(ℓ/ε)`, then `X_p` contains an edge of
`H` with probability `> 1 − ε`.

This file states:
* the *master inequality* `MasterInequality` (tool T2), proved from `BellProp4` in `Master.lean` (`bellMaster`); for any "schedule" of
  stages satisfying a budget condition (C1) and a growth condition (C2), density
  `p = q·Π` suffices, where `Π = β·log₂(1/ε) + ∑ₖ (stage cost)`;
* the purely numerical claims: for every `ℓ ≥ 1` there is a schedule satisfying (C1), (C2) whose
  total stage cost is at most `5·log₂ℓ + 61` (with `β = 6`), resp. `5·log₂ℓ + 78` (with `β = 5`),
  and one for `ℓ = 2` of cost at most `28` (with `β = 6`);
* the resulting threshold bounds, conditional on `MasterInequality`;
* the `ℓ = 1` bound `p = 2·ln 2·q·log₂(1/ε)`, unconditional;
* the comparison with Bell's `48·log₂(ℓ/ε)`.

All definitions below are meant to be read by a reviewer.
-/

open Finset

namespace ParkPham

/-! ## Hypergraphs, smallness, and the random set `X_p` -/

/-- Every edge of `H` has at most `ℓ` elements. -/
def IsBounded {α : Type} (ℓ : ℕ) (H : Finset (Finset α)) : Prop :=
  ∀ S ∈ H, S.card ≤ ℓ

/-- `H` is `q`-small: some family `G` "undercovers" `H` (every edge of `H` contains a member of
`G`) and has weight `∑_{R ∈ G} q^{|R|} ≤ 1/2`. -/
def IsQSmall {α : Type} (q : ℝ) (H : Finset (Finset α)) : Prop :=
  ∃ G : Finset (Finset α), (∀ S ∈ H, ∃ R ∈ G, R ⊆ S) ∧ ∑ R ∈ G, q ^ R.card ≤ 1 / 2

open scoped Classical in
/-- The probability that the `p`-random subset `X_p` of the ground set `α` contains an edge of `H`:
the sum, over all subsets `Y` that contain an edge, of `p^{|Y|}·(1−p)^{|X|−|Y|}`. -/
noncomputable def probContainsEdge {α : Type} [Fintype α] (p : ℝ) (H : Finset (Finset α)) : ℝ :=
  ∑ Y : Finset α, if ∃ S ∈ H, S ⊆ Y then p ^ Y.card * (1 - p) ^ (Fintype.card α - Y.card) else 0

/-! ## Schedules (Bell's rounds, with stage-dependent parameters) -/

/-- One stage of the round scheme: the current size bound `top = σₖ`, the size bound `next = σₖ₊₁`
reached after a successful round (the stage clears fragment sizes `t ∈ (σₖ₊₁, σₖ]`), the density
factor `L = Lₖ` (a round uses `Lₖ·q·|X|` fresh elements) and the Markov threshold factor `m = mₖ`. -/
structure Stage where
  top : ℕ
  next : ℕ
  L : ℝ
  m : ℝ

/-- `Bₖ = ∑_{t = σₖ₊₁+1}^{σₖ} C(σₖ, t)·Lₖ^{−t}`: the bound, from Bell's Proposition 4 (Park–Pham
Lemma 2.1), on the expected weight cleared by one round of the stage. -/
noncomputable def Stage.B (s : Stage) : ℝ :=
  ∑ t ∈ Ioc s.next s.top, (s.top.choose t : ℝ) / s.L ^ t

/-- The stages form a chain `ℓ = σ₀ > σ₁ > ⋯ > σ_{K−1} = 1 > σ_K = 0`. -/
def IsChain : ℕ → List Stage → Prop
  | _, [] => False
  | ℓ, [s] => s.top = ℓ ∧ s.top = 1 ∧ s.next = 0
  | ℓ, s :: t :: rest => s.top = ℓ ∧ s.next < s.top ∧ s.next = t.top ∧ IsChain t.top (t :: rest)

/-- Every stage has `Lₖ > 1` and `mₖ > 1`. -/
def StagesValid (sched : List Stage) : Prop :=
  ∀ s ∈ sched, 1 < s.L ∧ 1 < s.m

/-- Condition (C1): `∑ₖ mₖ·Bₖ ≤ 1/2`. -/
def BudgetCondition (sched : List Stage) : Prop :=
  (sched.map fun s => s.m * s.B).sum ≤ 1 / 2

/-- Condition (C2): `yₖ := 2^{Lₖ/β} < mₖ` for every stage. -/
def GrowthCondition (β : ℝ) (sched : List Stage) : Prop :=
  ∀ s ∈ sched, (2 : ℝ) ^ (s.L / β) < s.m

/-- The cost of a stage: `Lₖ + (β/ln 2)·ln((mₖ − 1)/(mₖ − 2^{Lₖ/β}))`. -/
noncomputable def stageCost (β : ℝ) (s : Stage) : ℝ :=
  s.L + (β / Real.log 2) * Real.log ((s.m - 1) / (s.m - (2 : ℝ) ^ (s.L / β)))

/-- Total stage cost `∑ₖ stageCost β sₖ`. -/
noncomputable def totalCost (β : ℝ) (sched : List Stage) : ℝ :=
  (sched.map (stageCost β)).sum

/-- `Π = β·log₂(1/ε) + ∑ₖ stageCost β sₖ`: the density (in units of `q`) that the master
inequality says is enough. -/
noncomputable def totalDensity (β ε : ℝ) (sched : List Stage) : ℝ :=
  β * Real.logb 2 (1 / ε) + totalCost β sched

/-! ## The hypothesis: the master inequality (T2)

This is the entry's master inequality (checked on paper by AI referees).  Its proof uses Bell's Proposition 4
(= Park–Pham Lemma 2.1), Markov's inequality per round, retries (a geometric number of rounds per
stage, controlled by an exponential moment), Bell's certificate argument and Bell's padding.
All of this is formalised in `Process.lean`, `Round.lean`, `Retry.lean`, `Certificate.lean`, `Binomial2.lean` and `Master.lean`,
with Bell's Proposition 4 (`BellProp4`) as the only hypothesis; `MainA1` etc. below also keep the master inequality as a
stand-alone hypothesis, and `BellA1` etc. remove it.
The conclusion is stated for every `p` with `q·Π ≤ p ≤ 1` (monotonicity of the increasing event
"contains an edge" in `p`, which the padding argument also gives directly). -/

/-- **Master inequality (hypothesis).** -/
def MasterInequality : Prop :=
  ∀ (β : ℝ) (ℓ : ℕ) (sched : List Stage), 0 < β → IsChain ℓ sched → StagesValid sched →
    BudgetCondition sched → GrowthCondition β sched →
    ∀ (α : Type) [Fintype α] (H : Finset (Finset α)) (q ε p : ℝ),
      IsBounded ℓ H → 0 < q → ¬ IsQSmall q H → 0 < ε → ε < 1 →
      q * totalDensity β ε sched ≤ p → p ≤ 1 → 1 - ε ≤ probContainsEdge p H

/-! ## Claims, part A: the numerical/analytic core (no hypothesis) -/

/-- A schedule from `ℓ` with (C1), (C2) for `β`, of total stage cost at most `bound`. -/
def GoodSchedule (β : ℝ) (ℓ : ℕ) (bound : ℝ) : Prop :=
  ∃ sched : List Stage, IsChain ℓ sched ∧ StagesValid sched ∧ BudgetCondition sched ∧
    GrowthCondition β sched ∧ totalCost β sched ≤ bound

/-- (a1), numerical core: `β = 6`, cost `≤ 5·log₂ℓ + 61` for every `ℓ ≥ 1`. -/
def ScheduleA1 : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → GoodSchedule 6 ℓ (5 * Real.logb 2 ℓ + 61)

/-- (a2), numerical core: `β = 5`, cost `≤ 5·log₂ℓ + 78` for every `ℓ ≥ 1`. -/
def ScheduleA2 : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → GoodSchedule 5 ℓ (5 * Real.logb 2 ℓ + 78)

/-- `ℓ = 2`, numerical core: `β = 6`, cost `≤ 28`. -/
def ScheduleL2 : Prop :=
  GoodSchedule 6 2 28

/-! ## Claims, part B: threshold bounds -/

/-- `p ≥ q·(A·log₂ℓ + B·log₂(1/ε) + C)` suffices for every `ℓ ≥ 1` and `ε ∈ (0,1)`. -/
def ThresholdBound (A B C : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] (H : Finset (Finset α)) (ℓ : ℕ) (q ε p : ℝ),
    1 ≤ ℓ → IsBounded ℓ H → 0 < q → ¬ IsQSmall q H → 0 < ε → ε < 1 →
    q * (A * Real.logb 2 ℓ + B * Real.logb 2 (1 / ε) + C) ≤ p → p ≤ 1 →
    1 - ε ≤ probContainsEdge p H

/-- (a1): given the master inequality, `p = q·[5·log₂ℓ + 6·log₂(1/ε) + 61]` suffices. -/
def MainA1 : Prop := MasterInequality → ThresholdBound 5 6 61

/-- (a2): given the master inequality, `p = q·[5·log₂ℓ + 5·log₂(1/ε) + 78]` suffices. -/
def MainA2 : Prop := MasterInequality → ThresholdBound 5 5 78

/-- `ℓ = 2`: given the master inequality, `p = q·[6·log₂(1/ε) + 28]` suffices when all edges
have size `≤ 2`. -/
def MainL2 : Prop :=
  MasterInequality →
    ∀ (α : Type) [Fintype α] (H : Finset (Finset α)) (q ε p : ℝ),
      IsBounded 2 H → 0 < q → ¬ IsQSmall q H → 0 < ε → ε < 1 →
      q * (6 * Real.logb 2 (1 / ε) + 28) ≤ p → p ≤ 1 → 1 - ε ≤ probContainsEdge p H

/-- `ℓ = 1` (no hypothesis): `p = 2·ln 2·q·log₂(1/ε)` suffices when all edges have size `≤ 1`. -/
def ClaimL1 : Prop :=
  ∀ (α : Type) [Fintype α] (H : Finset (Finset α)) (q ε p : ℝ),
    IsBounded 1 H → 0 < q → ¬ IsQSmall q H → 0 < ε → ε < 1 →
    q * (2 * Real.log 2 * Real.logb 2 (1 / ε)) ≤ p → p ≤ 1 → 1 - ε ≤ probContainsEdge p H

/-- The piecewise bound (coefficient of `q`): `2·ln 2·log₂(1/ε)` for `ℓ = 1`,
`6·log₂(1/ε) + 28` for `ℓ = 2`, `5·log₂ℓ + 6·log₂(1/ε) + 61` for `ℓ ≥ 3`. -/
noncomputable def piecewiseBound (ℓ : ℕ) (ε : ℝ) : ℝ :=
  if ℓ = 1 then 2 * Real.log 2 * Real.logb 2 (1 / ε)
  else if ℓ = 2 then 6 * Real.logb 2 (1 / ε) + 28
  else 5 * Real.logb 2 ℓ + 6 * Real.logb 2 (1 / ε) + 61

/-- Headline, threshold part: given the master inequality, `p = q·piecewiseBound ℓ ε` suffices. -/
def MainPiecewise : Prop :=
  MasterInequality →
    ∀ (α : Type) [Fintype α] (H : Finset (Finset α)) (ℓ : ℕ) (q ε p : ℝ),
      1 ≤ ℓ → IsBounded ℓ H → 0 < q → ¬ IsQSmall q H → 0 < ε → ε < 1 →
      q * piecewiseBound ℓ ε ≤ p → p ≤ 1 → 1 - ε ≤ probContainsEdge p H

/-- Headline, comparison part: the piecewise bound is strictly below Bell's `48·log₂(ℓ/ε)` for every
integer `ℓ ≥ 1` and every `ε ∈ (0,1)`. -/
def HeadlineComparison : Prop :=
  ∀ (ℓ : ℕ) (ε : ℝ), 1 ≤ ℓ → 0 < ε → ε < 1 → piecewiseBound ℓ ε < 48 * Real.logb 2 (ℓ / ε)

/-! ## Bell's Proposition 4 (= Park–Pham, Lemma 2.1), stated as a hypothesis

Bell, §2: for a set `W` and `S ∈ H`, let `S'` minimise `|S' ∖ W|` over `S' ∈ H` with
`S' ⊆ W ∪ S` ("break ties arbitrarily"), and put `T(S,W) = S' ∖ W` (the *fragment*).
`𝒰_t(H,W) = {T(S,W) : S ∈ H, |T(S,W)| = t}`.
Proposition 4: if `H` is `ℓ`-bounded, `L > 1`, `1 ≤ t ≤ ℓ` and `W` is uniform among the subsets
of the ground set `X` of size `L·q·|X|`, then `𝔼 ∑_{U ∈ 𝒰_t(H,W)} q^t < L^{−t}·C(ℓ,t)`.
Below, the ground set is a finite set `Y` (edges of `H` are subsets of `Y`), the expectation is
the average over `Y.powersetCard w`, the size `w = L·q·|Y|` is an integer, and the tie-breaking
rule is arbitrary (the statement is required for every rule). -/

open scoped Classical

/-- `c` is a valid choice of minimisers `S'` for `H`: `c W S ∈ H`, `c W S ⊆ W ∪ S`, and
`|c W S ∖ W|` is minimal among the edges of `H` contained in `W ∪ S`. -/
def IsFragmentChoice {α : Type} (H : Finset (Finset α))
    (c : Finset α → Finset α → Finset α) : Prop :=
  ∀ W S, S ∈ H → c W S ∈ H ∧ c W S ⊆ W ∪ S ∧
    ∀ S'' ∈ H, S'' ⊆ W ∪ S → (c W S \ W).card ≤ (S'' \ W).card

open scoped Classical in
/-- `𝒰_t(H,W)` for the choice `c`: the fragments `T(S,W) = c W S ∖ W` of size `t`. -/
noncomputable def fragmentsOfSize {α : Type} (H : Finset (Finset α))
    (c : Finset α → Finset α → Finset α) (W : Finset α) (t : ℕ) : Finset (Finset α) :=
  (H.image fun S => c W S \ W).filter fun U => U.card = t

/-- **Bell's Proposition 4 (hypothesis).** -/
def BellProp4 : Prop :=
  ∀ (α : Type) (Y : Finset α) (H : Finset (Finset α)) (ℓ : ℕ) (q L : ℝ) (w t : ℕ)
    (c : Finset α → Finset α → Finset α),
    IsFragmentChoice H c → (∀ S ∈ H, S ⊆ Y) → IsBounded ℓ H → 0 < q → q < 1 → 1 < L →
    (w : ℝ) = L * q * Y.card → 1 ≤ t → t ≤ ℓ →
    (∑ W ∈ Y.powersetCard w, ∑ _U ∈ fragmentsOfSize H c W t, q ^ t) / (Y.powersetCard w).card
      < (ℓ.choose t : ℝ) / L ^ t

/-! ## Main results with Bell's Proposition 4 as the only hypothesis -/

/-- The master inequality follows from Bell's Proposition 4. -/
def BellMaster : Prop := BellProp4 → MasterInequality

/-- (a1) from Bell's Proposition 4. -/
def BellA1 : Prop := BellProp4 → ThresholdBound 5 6 61

/-- (a2) from Bell's Proposition 4. -/
def BellA2 : Prop := BellProp4 → ThresholdBound 5 5 78

/-- `ℓ = 2` from Bell's Proposition 4. -/
def BellL2 : Prop :=
  BellProp4 →
    ∀ (α : Type) [Fintype α] (H : Finset (Finset α)) (q ε p : ℝ),
      IsBounded 2 H → 0 < q → ¬ IsQSmall q H → 0 < ε → ε < 1 →
      q * (6 * Real.logb 2 (1 / ε) + 28) ≤ p → p ≤ 1 → 1 - ε ≤ probContainsEdge p H

/-- Headline, threshold part, from Bell's Proposition 4. -/
def BellPiecewise : Prop :=
  BellProp4 →
    ∀ (α : Type) [Fintype α] (H : Finset (Finset α)) (ℓ : ℕ) (q ε p : ℝ),
      1 ≤ ℓ → IsBounded ℓ H → 0 < q → ¬ IsQSmall q H → 0 < ε → ε < 1 →
      q * piecewiseBound ℓ ε ≤ p → p ≤ 1 → 1 - ε ≤ probContainsEdge p H

/-! ## Sanity checks -/

/-- The empty hypergraph is `q`-small (for every `q`). -/
example (α : Type) (q : ℝ) : IsQSmall q (∅ : Finset (Finset α)) :=
  ⟨∅, by simp, by norm_num⟩

/-- A hypergraph containing the empty edge is never `q`-small. -/
example (α : Type) (q : ℝ) (hq : 0 ≤ q) : ¬ IsQSmall q ({∅} : Finset (Finset α)) := by
  rintro ⟨G, hG, hw⟩
  obtain ⟨R, hR, hsub⟩ := hG ∅ (by simp)
  have hR0 : R = ∅ := Finset.subset_empty.mp hsub
  subst hR0
  have := Finset.single_le_sum (f := fun R : Finset α => q ^ R.card)
    (fun R _ => pow_nonneg hq _) hR
  simp at this
  linarith

/-- On a one-point ground set with the single edge `{pt}`, `X_p` contains an edge with
probability `p` (here `p = 1/3`). -/
example : probContainsEdge (α := Unit) (1 / 3) {{()}} = 1 / 3 := by
  have hu : (Finset.univ : Finset (Finset Unit)) = {∅, {()}} := by decide
  rw [probContainsEdge, hu, Finset.sum_pair (by decide)]
  simp

end ParkPham
