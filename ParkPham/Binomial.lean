import ParkPham.Numerics

/-!
# Bounds on `Bₖ = ∑_{t ∈ (σₖ₊₁, σₖ]} C(σₖ, t)·L^{−t}`

* unit stages `s → s − 1`: `B = L^{−s}`;
* the stage `σ → 3` for `σ ∈ [4,7]`: `B(σ) ≤ B(7)`;
* halving stages `σ → ⌊σ/2⌋ = h`: `B ≤ g_L(h)·L/(L−1)` with `g_L(h) = C(2h+1,h)/L^{h+1}`
  (every binomial past the middle is at most the middle one, and a geometric sum), and
  `g_L(h+1) ≤ (4/L)·g_L(h)` (tools T5–T6).
-/

open Finset

namespace ParkPham

/-- Unit stage: `B = 1/L^k`. -/
lemma B_unit (k : ℕ) (L m : ℝ) (hk : 1 ≤ k) :
    (Stage.mk k (k - 1) L m).B = 1 / L ^ k := by
  have : Ioc (k - 1) k = {k} := by
    ext t; simp only [mem_Ioc, mem_singleton]; omega
  simp [Stage.B, this]

/-- The stage `σ → 3`, `σ ∈ [4,7]`: `B(σ) ≤ ∑_{t=4}^{7} C(7,t)/L^t`. -/
lemma B_level2_le (σ : ℕ) (L m : ℝ) (hL : 0 < L) (h4 : 4 ≤ σ) (h7 : σ ≤ 7) :
    (Stage.mk σ 3 L m).B ≤ ∑ t ∈ Ioc 3 7, ((Nat.choose 7 t : ℕ) : ℝ) / L ^ t := by
  unfold Stage.B
  dsimp only
  calc ∑ t ∈ Ioc 3 σ, ((σ.choose t : ℕ) : ℝ) / L ^ t
      ≤ ∑ t ∈ Ioc 3 σ, ((Nat.choose 7 t : ℕ) : ℝ) / L ^ t := by
        apply sum_le_sum; intro t _
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.choose_le_choose t h7
    _ ≤ ∑ t ∈ Ioc 3 7, ((Nat.choose 7 t : ℕ) : ℝ) / L ^ t := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro t; simp only [mem_Ioc]; omega
        · intro _ _ _; positivity

/-- `g_L(h) = C(2h+1, h)/L^{h+1}`. -/
noncomputable def g (L : ℝ) (h : ℕ) : ℝ := ((2 * h + 1).choose h : ℝ) / L ^ (h + 1)

/-- Halving stage `σ → ⌊σ/2⌋ = h`: `B ≤ g_L(h)·L/(L−1)`. -/
lemma B_halving_le (σ : ℕ) (L m : ℝ) (hL : 1 < L) :
    (Stage.mk σ (σ / 2) L m).B ≤ g L (σ / 2) * (L / (L - 1)) := by
  unfold Stage.B g
  dsimp only
  set h := σ / 2
  have hL0 : 0 < L := by linarith
  have hσ : σ ≤ 2 * h + 1 := by omega
  calc ∑ t ∈ Ioc h σ, ((σ.choose t : ℕ) : ℝ) / L ^ t
      ≤ ∑ t ∈ Ioc h σ, ((2 * h + 1).choose h : ℝ) * (1 / L) ^ t := by
        apply sum_le_sum; intro t _
        rw [div_pow, one_pow, mul_one_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h1 : σ.choose t ≤ σ.choose (σ / 2) := Nat.choose_le_middle t σ
        have h2 : σ.choose h ≤ (2 * h + 1).choose h := Nat.choose_le_choose h hσ
        exact_mod_cast h1.trans h2
    _ = ((2 * h + 1).choose h : ℝ) * ∑ t ∈ Ico (h + 1) (σ + 1), (1 / L) ^ t := by
        rw [mul_sum]
        congr 1
        ext t; simp only [mem_Ioc, mem_Ico]; omega
    _ ≤ ((2 * h + 1).choose h : ℝ) * ((1 / L) ^ (h + 1) / (1 - 1 / L)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply geom_sum_Ico_le_of_lt_one (by positivity)
        rw [div_lt_one hL0]; exact hL
    _ = ((2 * h + 1).choose h : ℝ) / L ^ (h + 1) * (L / (L - 1)) := by
        have : L - 1 ≠ 0 := by linarith
        have hLne : L ≠ 0 := hL0.ne'
        rw [one_div_pow, one_sub_div hLne, div_div_eq_mul_div, div_eq_mul_one_div _ (L ^ (h + 1))]
        field_simp

/-- `C(2h+3, h+1) ≤ 4·C(2h+1, h)`. -/
lemma choose_step (h : ℕ) : (2 * (h + 1) + 1).choose (h + 1) ≤ 4 * (2 * h + 1).choose h := by
  have e1 : (2 * h + 2 + 1) * (2 * h + 2).choose h = (2 * h + 3).choose (h + 1) * (h + 1) :=
    Nat.add_one_mul_choose_eq (2 * h + 2) h
  have e2 : (2 * h + 2).choose (h + 1) * (h + 1) = (2 * h + 2).choose h * (2 * h + 2 - h) :=
    Nat.choose_succ_right_eq (2 * h + 2) h
  have e3 : (2 * h + 1 + 1) * (2 * h + 1).choose h = (2 * h + 2).choose (h + 1) * (h + 1) :=
    Nat.add_one_mul_choose_eq (2 * h + 1) h
  have e4 : 2 * h + 2 - h = h + 2 := by omega
  rw [e4] at e2
  have hh : 2 * (h + 1) + 1 = 2 * h + 3 := by ring
  rw [hh]
  -- C(2h+3,h+1)·(h+1)·(h+2) = (2h+3)(2h+2)·C(2h+1,h)
  have key : (2 * h + 3).choose (h + 1) * ((h + 1) * (h + 2)) =
      (2 * h + 3) * (2 * h + 2) * (2 * h + 1).choose h := by
    have : (2 * h + 3).choose (h + 1) * (h + 1) * (h + 2)
        = (2 * h + 3) * ((2 * h + 2).choose h * (h + 2)) := by
      rw [← e1]; ring
    rw [← e2, mul_comm ((2 * h + 2).choose (h + 1)) (h + 1)] at this
    have e3' : (h + 1) * (2 * h + 2).choose (h + 1) = (2 * h + 2) * (2 * h + 1).choose h := by
      rw [mul_comm]; rw [← e3]
    rw [e3'] at this
    calc (2 * h + 3).choose (h + 1) * ((h + 1) * (h + 2))
        = (2 * h + 3).choose (h + 1) * (h + 1) * (h + 2) := by ring
      _ = _ := by rw [this]; ring
  have hpos : 0 < (h + 1) * (h + 2) := by positivity
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [key]
  have : (2 * h + 3) * (2 * h + 2) ≤ 4 * ((h + 1) * (h + 2)) := by nlinarith
  calc (2 * h + 3) * (2 * h + 2) * (2 * h + 1).choose h
      ≤ 4 * ((h + 1) * (h + 2)) * (2 * h + 1).choose h := Nat.mul_le_mul_right _ this
    _ = 4 * (2 * h + 1).choose h * ((h + 1) * (h + 2)) := by ring

/-- `g_L(h+1) ≤ (4/L)·g_L(h)`. -/
lemma g_succ_le (L : ℝ) (hL : 0 < L) (h : ℕ) : g L (h + 1) ≤ (4 / L) * g L h := by
  unfold g
  have hc : ((2 * (h + 1) + 1).choose (h + 1) : ℝ) ≤ 4 * ((2 * h + 1).choose h : ℝ) := by
    exact_mod_cast choose_step h
  rw [pow_succ L (h + 1)]
  rw [div_mul_div_comm, mul_comm L (L ^ (h + 1))]
  exact div_le_div_of_nonneg_right hc (by positivity)

lemma g_nonneg (L : ℝ) (hL : 0 < L) (h : ℕ) : 0 ≤ g L h := by unfold g; positivity

/-- `g_L(h₀ + k) ≤ (4/L)^k·g_L(h₀)`. -/
lemma g_add_le (L : ℝ) (hL : 0 < L) (h₀ k : ℕ) : g L (h₀ + k) ≤ (4 / L) ^ k * g L h₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc g L (h₀ + (k + 1)) = g L (h₀ + k + 1) := by rw [add_assoc]
      _ ≤ (4 / L) * g L (h₀ + k) := g_succ_le L hL _
      _ ≤ (4 / L) * ((4 / L) ^ k * g L h₀) := by gcongr
      _ = (4 / L) ^ (k + 1) * g L h₀ := by ring

/-- For `L ≥ 4`, `g_L` is antitone. -/
lemma g_le_of_le (L : ℝ) (hL : 4 ≤ L) {h₀ h : ℕ} (hh : h₀ ≤ h) : g L h ≤ g L h₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  have hL0 : 0 < L := by linarith
  refine (g_add_le L hL0 h₀ k).trans ?_
  have h1 : (4 / L) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one hL0]; exact hL)
  have := g_nonneg L hL0 h₀
  nlinarith

/-- A size `σ` on dyadic level `j ≥ 1` (i.e. `2^j ≤ σ`) has `2^{j−1} ≤ ⌊σ/2⌋`. -/
lemma half_ge_of_level {σ j : ℕ} (hj : 1 ≤ j) (h : 2 ^ j ≤ σ) : 2 ^ (j - 1) ≤ σ / 2 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  simpa [pow_succ, add_comm] using h

end ParkPham
