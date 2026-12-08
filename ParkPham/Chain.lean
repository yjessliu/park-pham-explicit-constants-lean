import ParkPham.Binomial

/-!
# The schedule for all `ℓ` at once (tools T5–T7)

Sizes `σ ≤ 3` take unit steps `σ → σ − 1`; sizes `σ ∈ [4,7]` step straight to `3`; sizes `σ ≥ 8`
halve, `σ → ⌊σ/2⌋`.  The parameters `L, m` of the stage at `σ ≥ 4` depend only on the dyadic level
`j = ⌊log₂ σ⌋` of `σ`.  The halving chain visits each level `j ≥ 2` at most once, and from `ℓ ≥ 4`
it visits exactly the levels `2, …, ⌊log₂ ℓ⌋`.  So a single table of per-level bounds controls
the budget (C1) and the total cost for every `ℓ`.
-/

open Finset

namespace ParkPham

/-- The next size bound after a successful round at size `σ`. -/
def nextSize (σ : ℕ) : ℕ := if σ ≤ 3 then σ - 1 else if σ ≤ 7 then 3 else σ / 2

lemma nextSize_lt (σ : ℕ) (h : σ ≠ 0) : nextSize σ < σ := by
  unfold nextSize; split_ifs <;> omega

/-- A parameter table: unit stages `1, 2, 3` and per-level parameters for levels `j ≥ 2`. -/
structure Table where
  L1 : ℝ
  L2 : ℝ
  L3 : ℝ
  m1 : ℝ
  m2 : ℝ
  m3 : ℝ
  levL : ℕ → ℝ
  levM : ℕ → ℝ

namespace Table

variable (T : Table)

/-- Density factor at size `σ`. -/
noncomputable def Lof (σ : ℕ) : ℝ :=
  if σ = 1 then T.L1 else if σ = 2 then T.L2 else if σ = 3 then T.L3 else T.levL (Nat.log 2 σ)

/-- Markov factor at size `σ`. -/
noncomputable def mof (σ : ℕ) : ℝ :=
  if σ = 1 then T.m1 else if σ = 2 then T.m2 else if σ = 3 then T.m3 else T.levM (Nat.log 2 σ)

/-- The stage at size `σ`. -/
noncomputable def stage (σ : ℕ) : Stage := ⟨σ, nextSize σ, T.Lof σ, T.mof σ⟩

/-- The chain of stages from `σ` down to `0`. -/
noncomputable def chain (σ : ℕ) : List Stage :=
  if h : σ = 0 then [] else T.stage σ :: chain (nextSize σ)
termination_by σ
decreasing_by exact nextSize_lt σ h

lemma chain_zero : T.chain 0 = [] := by rw [chain]; simp

lemma chain_pos {σ : ℕ} (h : σ ≠ 0) : T.chain σ = T.stage σ :: T.chain (nextSize σ) := by
  rw [chain]; simp [h]

lemma isChain : ∀ σ : ℕ, 1 ≤ σ → IsChain σ (T.chain σ) := by
  intro σ
  induction σ using Nat.strong_induction_on with
  | _ σ ih =>
    intro hσ
    rw [T.chain_pos (by omega)]
    by_cases h1 : σ = 1
    · subst h1
      have : nextSize 1 = 0 := by decide
      rw [this, chain_zero]
      exact ⟨rfl, rfl, this⟩
    · have hn : 1 ≤ nextSize σ := by unfold nextSize; split_ifs <;> omega
      have hlt := nextSize_lt σ (by omega)
      rw [T.chain_pos (by omega)]
      refine ⟨rfl, hlt, rfl, ?_⟩
      have := ih _ hlt hn
      rw [T.chain_pos (by omega)] at this
      exact this

lemma mem_chain : ∀ σ : ℕ, ∀ s ∈ T.chain σ, ∃ τ, 1 ≤ τ ∧ τ ≤ σ ∧ s = T.stage τ := by
  intro σ
  induction σ using Nat.strong_induction_on with
  | _ σ ih =>
    intro s hs
    by_cases h0 : σ = 0
    · subst h0; rw [chain_zero] at hs; simp at hs
    · rw [T.chain_pos h0] at hs
      rcases List.mem_cons.mp hs with h | h
      · exact ⟨σ, by omega, le_rfl, h⟩
      · obtain ⟨τ, h1, h2, h3⟩ := ih _ (nextSize_lt σ h0) s h
        exact ⟨τ, h1, h2.trans (nextSize_lt σ h0).le, h3⟩

lemma sum_chain_pos (f : Stage → ℝ) {σ : ℕ} (h : σ ≠ 0) :
    ((T.chain σ).map f).sum = f (T.stage σ) + ((T.chain (nextSize σ)).map f).sum := by
  rw [T.chain_pos h]; simp

lemma sum_chain_three (f : Stage → ℝ) :
    ((T.chain 3).map f).sum = f (T.stage 3) + f (T.stage 2) + f (T.stage 1) := by
  have h3 : nextSize 3 = 2 := by decide
  have h2 : nextSize 2 = 1 := by decide
  have h1 : nextSize 1 = 0 := by decide
  rw [T.sum_chain_pos f (by norm_num), h3, T.sum_chain_pos f (by norm_num), h2,
    T.sum_chain_pos f (by norm_num), h1, chain_zero]
  simp; ring

/-- Sum of `f` over the chain from `σ ≤ 3`. -/
lemma sum_chain_small (f : Stage → ℝ) (u1 u2 u3 : ℝ) (h1 : f (T.stage 1) ≤ u1)
    (h2 : f (T.stage 2) ≤ u2) (h3 : f (T.stage 3) ≤ u3) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) :
    ∀ σ, 1 ≤ σ → σ ≤ 3 → ((T.chain σ).map f).sum ≤ u1 + u2 + u3 := by
  intro σ hσ1 hσ3
  have e1 : nextSize 1 = 0 := by decide
  have e2 : nextSize 2 = 1 := by decide
  interval_cases σ
  · rw [T.sum_chain_pos f (by norm_num), e1, chain_zero]; simp; linarith
  · rw [T.sum_chain_pos f (by norm_num), e2, T.sum_chain_pos f (by norm_num), e1, chain_zero]
    simp; linarith
  · rw [sum_chain_three]; linarith

/-- Sum of `f` over the chain from `σ ≥ 4`: unit part plus one term per visited level. -/
lemma sum_chain_large (f : Stage → ℝ) (u1 u2 u3 A : ℝ) (e : ℕ → ℝ) (h1 : f (T.stage 1) ≤ u1)
    (h2 : f (T.stage 2) ≤ u2) (h3 : f (T.stage 3) ≤ u3)
    (hlev : ∀ σ, 4 ≤ σ → f (T.stage σ) ≤ A + e (Nat.log 2 σ)) :
    ∀ σ, 4 ≤ σ → ((T.chain σ).map f).sum ≤
      u1 + u2 + u3 + ∑ j ∈ Icc 2 (Nat.log 2 σ), (A + e j) := by
  intro σ
  induction σ using Nat.strong_induction_on with
  | _ σ ih =>
    intro hσ
    rw [T.sum_chain_pos f (by omega)]
    by_cases h7 : σ ≤ 7
    · have hn : nextSize σ = 3 := by unfold nextSize; split_ifs <;> omega
      have hlog : Nat.log 2 σ = 2 := by
        rw [Nat.log_eq_iff (by norm_num)]; constructor <;> norm_num <;> omega
      rw [hn, sum_chain_three, hlog]
      have := hlev σ hσ
      rw [hlog] at this
      simp; linarith
    · have hn : nextSize σ = σ / 2 := by unfold nextSize; split_ifs <;> omega
      rw [hn]
      have hlt : σ / 2 < σ := by omega
      have IH := ih (σ / 2) hlt (by omega)
      have hlogd : Nat.log 2 (σ / 2) = Nat.log 2 σ - 1 := Nat.log_div_base 2 σ
      have hlog3 : 3 ≤ Nat.log 2 σ := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
      rw [hlogd] at IH
      have hJ : Nat.log 2 σ = (Nat.log 2 σ - 1) + 1 := by omega
      rw [hJ, Finset.sum_Icc_succ_top (by omega)]
      rw [← hJ]
      have := hlev σ hσ
      linarith

end Table

/-- `∑_{j=2}^{J} (A + e j) = A·(J − 1) + ∑_{j=2}^{J} e j` for `J ≥ 2`. -/
lemma sum_Icc_const_add (A : ℝ) (e : ℕ → ℝ) (J : ℕ) (hJ : 2 ≤ J) :
    ∑ j ∈ Icc 2 J, (A + e j) = A * ((J : ℝ) - 1) + ∑ j ∈ Icc 2 J, e j := by
  rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
  congr 1
  rw [mul_comm]; congr 1
  rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- Geometric tail: if `e j ≥ 0` for all `j`, and `e j = e₇ / 2^{j−7}` for `j ≥ 7`, then
`∑_{j=2}^{J} e j ≤ ∑_{j=2}^{6} e j + 2·e₇` for every `J`. -/
lemma sum_Icc_le_tail (e : ℕ → ℝ) (e7 : ℝ) (hnn : ∀ j, 0 ≤ e j)
    (htail : ∀ j, 7 ≤ j → e j = e7 / 2 ^ (j - 7)) (J : ℕ) :
    ∑ j ∈ Icc 2 J, e j ≤ ∑ j ∈ Icc 2 6, e j + 2 * e7 := by
  have he7 : 0 ≤ e7 := by have := hnn 7; rw [htail 7 le_rfl] at this; simpa using this
  -- exact formula for `J = 6 + n`
  have key : ∀ n : ℕ, ∑ j ∈ Icc 2 (6 + n), e j = ∑ j ∈ Icc 2 6, e j + 2 * e7 - e7 / 2 ^ n * 2
      + e7 * 0 := by
    intro n
    induction n with
    | zero => simp only [add_zero, pow_zero, div_one, mul_zero]; ring
    | succ n ih =>
      rw [show 6 + (n + 1) = (6 + n) + 1 by ring, Finset.sum_Icc_succ_top (by omega), ih,
        htail _ (by omega), show 6 + n + 1 - 7 = n by omega, pow_succ]
      field_simp
      ring
  by_cases hJ : J ≤ 6
  · calc ∑ j ∈ Icc 2 J, e j ≤ ∑ j ∈ Icc 2 6, e j := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro j; simp only [mem_Icc]; omega
          · intro j _ _; exact hnn j
      _ ≤ _ := by linarith
  · obtain ⟨n, rfl⟩ : ∃ n, J = 6 + n := ⟨J - 6, by omega⟩
    rw [key n]
    have : 0 ≤ e7 / 2 ^ n * 2 := by positivity
    linarith

/-- `⌊log₂ σ⌋ ≤ log₂ σ`. -/
lemma natLog_le_logb (σ : ℕ) (hσ : 1 ≤ σ) : ((Nat.log 2 σ : ℕ) : ℝ) ≤ Real.logb 2 σ := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hσ), Real.rpow_natCast]
  exact_mod_cast Nat.pow_log_le_self 2 (by omega)

namespace Table

variable (T : Table)

/-- **The generic schedule theorem.**  Per-stage hypotheses on the table give, for every `ℓ ≥ 1`,
a schedule from `ℓ` with (C1), (C2) and total cost `≤ A·log₂ℓ + C`. -/
theorem goodSchedule (β A C b1 b2 b3 c1 c2 c3 D E : ℝ) (d e : ℕ → ℝ)
    (hval : ∀ σ, 1 ≤ σ → 1 < T.Lof σ ∧ 1 < T.mof σ)
    (hC2 : ∀ σ, 1 ≤ σ → (2 : ℝ) ^ (T.Lof σ / β) < T.mof σ)
    (hb1 : (T.stage 1).m * (T.stage 1).B ≤ b1) (hb2 : (T.stage 2).m * (T.stage 2).B ≤ b2)
    (hb3 : (T.stage 3).m * (T.stage 3).B ≤ b3) (hb2' : 0 ≤ b2) (hb3' : 0 ≤ b3)
    (hblev : ∀ σ, 4 ≤ σ → (T.stage σ).m * (T.stage σ).B ≤ d (Nat.log 2 σ))
    (hD : ∀ J, ∑ j ∈ Icc 2 J, d j ≤ D) (hbud : b1 + b2 + b3 + D ≤ 1 / 2)
    (hc1 : stageCost β (T.stage 1) ≤ c1) (hc2 : stageCost β (T.stage 2) ≤ c2)
    (hc3 : stageCost β (T.stage 3) ≤ c3) (hc2' : 0 ≤ c2) (hc3' : 0 ≤ c3)
    (hclev : ∀ σ, 4 ≤ σ → stageCost β (T.stage σ) ≤ A + e (Nat.log 2 σ))
    (hE : ∀ J, ∑ j ∈ Icc 2 J, e j ≤ E) (hA : 0 ≤ A)
    (hCsmall : c1 + c2 + c3 ≤ C) (hClarge : c1 + c2 + c3 - A + E ≤ C) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → GoodSchedule β ℓ (A * Real.logb 2 ℓ + C) := by
  intro ℓ hℓ
  refine ⟨T.chain ℓ, T.isChain ℓ hℓ, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨τ, h1, -, rfl⟩ := T.mem_chain ℓ s hs
    exact hval τ h1
  · unfold BudgetCondition
    by_cases h3 : ℓ ≤ 3
    · have := T.sum_chain_small (fun s => s.m * s.B) b1 b2 b3 hb1 hb2 hb3 hb2' hb3' ℓ hℓ h3
      have hD0 := hD 0
      simp at hD0
      linarith
    · have := T.sum_chain_large (fun s => s.m * s.B) b1 b2 b3 0 d hb1 hb2 hb3
        (by intro σ hσ; simpa using hblev σ hσ) ℓ (by omega)
      simp only [zero_add] at this
      linarith [hD (Nat.log 2 ℓ)]
  · intro s hs
    obtain ⟨τ, h1, -, rfl⟩ := T.mem_chain ℓ s hs
    exact hC2 τ h1
  · unfold totalCost
    have hlogb : 0 ≤ Real.logb 2 (ℓ : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hℓ)
    by_cases h3 : ℓ ≤ 3
    · have := T.sum_chain_small (stageCost β) c1 c2 c3 hc1 hc2 hc3 hc2' hc3' ℓ hℓ h3
      nlinarith
    · have := T.sum_chain_large (stageCost β) c1 c2 c3 A e hc1 hc2 hc3 hclev ℓ (by omega)
      have hJ2 : 2 ≤ Nat.log 2 ℓ := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
      rw [sum_Icc_const_add A e _ hJ2] at this
      have hlog := natLog_le_logb ℓ hℓ
      have := hE (Nat.log 2 ℓ)
      nlinarith

end Table

end ParkPham
