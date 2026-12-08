import ParkPham.Numerics

/-!
# Headline comparison with Bell's `48·log₂(ℓ/ε)`

With `x = log₂(1/ε) > 0` and `λ = log₂ ℓ`, Bell's bound is `48λ + 48x`.
* `ℓ = 1`: `2·ln 2·x < 48x`;
* `ℓ = 2`: `6x + 28 < 48 + 48x`;
* `ℓ ≥ 3`: `5λ + 6x + 61 < 48λ + 48x` because `43·log₂3 > 61` (`2^61 < 3^43`).
-/

namespace ParkPham

theorem headlineComparison : HeadlineComparison := by
  intro ℓ ε hℓ hε0 hε1
  have hx : 0 < Real.logb 2 (1 / ε) :=
    Real.logb_pos (by norm_num) (by rw [lt_div_iff₀ hε0]; linarith)
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hsplit : Real.logb 2 (ℓ / ε) = Real.logb 2 ℓ + Real.logb 2 (1 / ε) := by
    rw [div_eq_mul_one_div, Real.logb_mul hℓ0.ne' (by positivity)]
  rw [hsplit]
  unfold piecewiseBound
  by_cases h1 : ℓ = 1
  · subst h1
    simp only [↓reduceIte, Nat.cast_one, Real.logb_one, zero_add]
    have := Real.log_two_lt_d9
    nlinarith
  · by_cases h2 : ℓ = 2
    · subst h2
      simp only [OfNat.ofNat_ne_one, ↓reduceIte, Nat.cast_ofNat, Real.logb_self_eq_one
        (by norm_num : (1 : ℝ) < 2)]
      linarith
    · simp only [h1, h2, ↓reduceIte]
      have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 3 ≤ ℓ)
      -- `log₂ ℓ ≥ log₂ 3 ≥ 61/43`
      have hl3 : (61 : ℝ) / 43 ≤ Real.logb 2 ℓ := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hℓ0]
        have : (2 : ℝ) ^ ((61 : ℕ) / (43 : ℕ) : ℝ) ≤ 299 / 100 :=
          two_rpow_le_of_pow (by norm_num) rfl (by norm_num) (by norm_num)
        push_cast at this
        linarith
      nlinarith

end ParkPham
