import ParkPham.Chain

/-!
# Per-stage lemmas used by every parameter table

* `explicit_stage`: (C2) and the cost bound for a stage with explicit rational `L, m`, from two
  rational certificates (`ŷ = yN/10⁶ ≥ 2^{L/β}` and `((m−1)/(m−ŷ))^{1024} ≤ 2^a`);
* `halving_budget`: the budget `m·B` of a halving stage on dyadic level `j` is at most
  `m·g_L(2^{j−1})·L/(L−1)` (T6);
* `tail_stage`: the levels `j ≥ 7` use `L = 5`, `m = 200·2^{j−7}`; their budget is
  `≤ 10⁻⁵/2^{j−7}` and their cost is `≤ 5 + κ/2^{j−7}` (T3, T5).
-/

open Finset

namespace ParkPham

/-- (C2) and cost bound for an explicit stage from rational certificates. -/
lemma explicit_stage {β : ℝ} (s : Stage) (n d yN a : ℕ) (hβ : 0 < β) (hd : 0 < d)
    (hx : s.L / β = (n : ℝ) / d) (hy : (2 : ℝ) ^ n ≤ ((yN : ℝ) / 10 ^ 6) ^ d)
    (hym : (yN : ℝ) / 10 ^ 6 < s.m) (hm1 : 1 < s.m)
    (hcert : ((s.m - 1) / (s.m - (yN : ℝ) / 10 ^ 6)) ^ 1024 ≤ (2 : ℝ) ^ a) :
    (2 : ℝ) ^ (s.L / β) < s.m ∧ stageCost β s ≤ s.L + β * ((a : ℝ) / 1024) := by
  have hy' : (2 : ℝ) ^ (s.L / β) ≤ (yN : ℝ) / 10 ^ 6 :=
    two_rpow_le_of_pow hd hx (by positivity) hy
  refine ⟨lt_of_le_of_lt hy' hym, ?_⟩
  have := stageCost_le (a := a) (b := 1024) hβ (by norm_num) hy' hym hm1 hcert
  simpa using this

/-- A size on dyadic level `j` (i.e. `Nat.log 2 σ = j`) satisfies `2^j ≤ σ`. -/
lemma pow_le_of_log_eq {σ j : ℕ} (hσ : σ ≠ 0) (h : Nat.log 2 σ = j) : 2 ^ j ≤ σ := by
  rw [← h]; exact Nat.pow_log_le_self 2 hσ

/-- Budget of a halving stage on level `j ≥ 1` (T6). -/
lemma halving_budget (σ j : ℕ) (L m : ℝ) (hσ : σ ≠ 0) (hj : Nat.log 2 σ = j) (hj1 : 1 ≤ j)
    (hL : 4 ≤ L) (hm : 0 ≤ m) :
    m * (Stage.mk σ (σ / 2) L m).B ≤ m * (g L (2 ^ (j - 1)) * (L / (L - 1))) := by
  apply mul_le_mul_of_nonneg_left _ hm
  refine (B_halving_le σ L m (by linarith)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by apply div_nonneg <;> linarith)
  exact g_le_of_le L hL (half_ge_of_level hj1 (pow_le_of_log_eq hσ hj))

/-- `4·(4/5)^{64} ≤ 1`. -/
lemma four_mul_pow64_le : 4 * ((4 : ℝ) / 5) ^ 64 ≤ 1 := by norm_num

/-- Budget of a tail stage: level `j ≥ 7`, `L = 5`, `m = 200·2^{j−7}`. -/
lemma tail_budget (σ j : ℕ) (hσ : σ ≠ 0) (hj : Nat.log 2 σ = j) (hj7 : 7 ≤ j) :
    (200 * 2 ^ (j - 7) : ℝ) * (Stage.mk σ (σ / 2) 5 (200 * 2 ^ (j - 7))).B
      ≤ (1 / 100000) / 2 ^ (j - 7) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 7 := ⟨j - 7, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hB := (B_halving_le σ 5 (200 * 2 ^ k) (by norm_num))
  have hh : 2 ^ (k + 6) ≤ σ / 2 := by
    have := half_ge_of_level (j := k + 7) (by omega) (pow_le_of_log_eq hσ hj)
    simpa using this
  -- g₅(σ/2) ≤ (4/5)^{σ/2 − 32}·g₅(32), and σ/2 − 32 ≥ 32 + 64k
  have hk : 64 * k + 32 ≤ σ / 2 - 32 := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 6) = 64 * 2 ^ k := by rw [pow_add]; ring
    omega
  have hg : g 5 (σ / 2) ≤ ((4 : ℝ) / 5) ^ (σ / 2 - 32) * g 5 32 := by
    have := g_add_le 5 (by norm_num) 32 (σ / 2 - 32)
    rwa [show 32 + (σ / 2 - 32) = σ / 2 by omega] at this
  have hpow : ((4 : ℝ) / 5) ^ (σ / 2 - 32) ≤ ((4 : ℝ) / 5) ^ 32 * (1 / 4) ^ k := by
    calc ((4 : ℝ) / 5) ^ (σ / 2 - 32) ≤ ((4 : ℝ) / 5) ^ (64 * k + 32) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = ((4 : ℝ) / 5) ^ 32 * (((4 : ℝ) / 5) ^ 64) ^ k := by rw [← pow_mul]; ring
      _ ≤ ((4 : ℝ) / 5) ^ 32 * (1 / 4) ^ k := by
          gcongr
          linarith [four_mul_pow64_le]
  have hg32 : g 5 32 ≤ 4 / 100000 := by
    have hc : Nat.choose 65 32 = 3609714217008132870 := by decide
    norm_num [g, hc]
  have hg0 := g_nonneg 5 (by norm_num) 32
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h4k : ((1 : ℝ) / 4) ^ k * 2 ^ k * 2 ^ k = 1 := by
    rw [mul_assoc, ← mul_pow, ← mul_pow]; norm_num
  rw [le_div_iff₀ h2k]
  have hgσ : g 5 (σ / 2) ≤ ((4 : ℝ) / 5) ^ 32 * (1 / 4) ^ k * (4 / 100000) := by
    calc g 5 (σ / 2) ≤ ((4 : ℝ) / 5) ^ (σ / 2 - 32) * g 5 32 := hg
      _ ≤ ((4 : ℝ) / 5) ^ 32 * (1 / 4) ^ k * (4 / 100000) := by
          apply mul_le_mul hpow hg32 hg0 (by positivity)
  have hBnn : 0 ≤ (Stage.mk σ (σ / 2) 5 (200 * 2 ^ k)).B := by
    unfold Stage.B; apply sum_nonneg; intro t _; positivity
  calc (200 * 2 ^ k : ℝ) * (Stage.mk σ (σ / 2) 5 (200 * 2 ^ k)).B * 2 ^ k
      ≤ (200 * 2 ^ k : ℝ) * (g 5 (σ / 2) * (5 / (5 - 1))) * 2 ^ k := by gcongr
    _ ≤ (200 * 2 ^ k : ℝ) * ((((4 : ℝ) / 5) ^ 32 * (1 / 4) ^ k * (4 / 100000)) * (5 / (5 - 1)))
          * 2 ^ k := by gcongr
    _ = 200 * ((4 : ℝ) / 5) ^ 32 * (4 / 100000) * (5 / 4) * ((1 / 4) ^ k * 2 ^ k * 2 ^ k) := by
          ring
    _ ≤ 1 / 100000 := by rw [h4k]; norm_num

/-- `κ(β, ŷ) = β·(ŷ − 1)/((200 − ŷ)·0.6931471803)`: the cost excess of level `7`. -/
noncomputable def kappa (β yh : ℝ) : ℝ := β * ((yh - 1) / ((200 - yh) * 0.6931471803))

/-- Tail stage: validity, (C2), and cost `≤ 5 + κ/2^{j−7}`. -/
lemma tail_stage (β yh : ℝ) (σ j : ℕ) (hβ : 0 < β)
    (hy : (2 : ℝ) ^ ((5 : ℝ) / β) ≤ yh) (hyh : yh < 200) :
    (2 : ℝ) ^ ((5 : ℝ) / β) < 200 * 2 ^ (j - 7) ∧
    stageCost β (Stage.mk σ (σ / 2) 5 (200 * 2 ^ (j - 7))) ≤ 5 + kappa β yh / 2 ^ (j - 7) := by
  have h2k : (1 : ℝ) ≤ 2 ^ (j - 7) := one_le_pow₀ (by norm_num)
  have hy1 : 1 ≤ yh := le_trans (Real.one_le_rpow (by norm_num) (by positivity)) hy
  have hm : yh < 200 * 2 ^ (j - 7) := by nlinarith
  refine ⟨by linarith, ?_⟩
  have := stageCost_le_lin (s := Stage.mk σ (σ / 2) 5 (200 * 2 ^ (j - 7))) hβ (by norm_num) hy hm
  refine this.trans ?_
  dsimp only
  unfold kappa
  have hpos : (0 : ℝ) < 200 - yh := by linarith
  have hk : (2 : ℝ) ^ (j - 7) * (200 - yh) ≤ 200 * 2 ^ (j - 7) - yh := by nlinarith
  have hc : (0 : ℝ) < 0.6931471803 := by norm_num
  rw [add_le_add_iff_left]
  have e1 : β * ((yh - 1) / ((200 * 2 ^ (j - 7) - yh) * 0.6931471803))
      = β * (yh - 1) / ((200 * 2 ^ (j - 7) - yh) * 0.6931471803) := by ring
  have e2 : β * ((yh - 1) / ((200 - yh) * 0.6931471803)) / 2 ^ (j - 7)
      = β * (yh - 1) / ((200 - yh) * 0.6931471803 * 2 ^ (j - 7)) := by
    rw [mul_div_assoc, mul_div_assoc, div_div]
  rw [e1, e2, div_le_div_iff₀ (by nlinarith) (by positivity)]
  have hnum : 0 ≤ β * (yh - 1) := mul_nonneg hβ.le (by linarith)
  calc β * (yh - 1) * ((200 - yh) * 0.6931471803 * 2 ^ (j - 7))
      = β * (yh - 1) * (0.6931471803 * (2 ^ (j - 7) * (200 - yh))) := by ring
    _ ≤ β * (yh - 1) * (0.6931471803 * (200 * 2 ^ (j - 7) - yh)) := by gcongr
    _ = β * (yh - 1) * ((200 * 2 ^ (j - 7) - yh) * 0.6931471803) := by ring

end ParkPham
