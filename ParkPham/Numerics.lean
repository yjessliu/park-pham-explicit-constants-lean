import ParkPham.Statement

/-!
# Numerical helpers

All real numbers with logarithms or real powers are bounded through rational certificates:
* `2^{n/d} ≤ r`   follows from `2^n ≤ r^d`;
* `log₂ R ≤ a/b`  follows from `R^b ≤ 2^a`.
The resulting inequalities between rational powers are checked by `norm_num` (exact arithmetic).
-/

namespace ParkPham

/-- `2^{n/d} ≤ r` from the rational certificate `2^n ≤ r^d`. -/
lemma two_rpow_le_of_pow {x r : ℝ} {n d : ℕ} (hd : 0 < d) (hx : x = (n : ℝ) / d) (hr : 0 ≤ r)
    (h : (2 : ℝ) ^ n ≤ r ^ d) : (2 : ℝ) ^ x ≤ r := by
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ x := by positivity
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have key : ((2 : ℝ) ^ x) ^ d = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hx, div_mul_cancel₀ _ hd',
      Real.rpow_natCast]
  rw [← pow_le_pow_iff_left₀ hpos hr hd.ne', key]
  exact h

/-- `log₂ R ≤ a/b` from the rational certificate `R^b ≤ 2^a`. -/
lemma logb_le_of_pow {R : ℝ} {a b : ℕ} (hR : 0 < R) (hb : 0 < b) (h : R ^ b ≤ (2 : ℝ) ^ a) :
    Real.logb 2 R ≤ (a : ℝ) / b := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) hR]
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((a : ℝ) / b) := by positivity
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have key : ((2 : ℝ) ^ ((a : ℝ) / b)) ^ b = (2 : ℝ) ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hb',
      Real.rpow_natCast]
  rw [← pow_le_pow_iff_left₀ hR.le hpos hb.ne', key]
  exact h

/-- The stage cost in base-2 form: `L + β·log₂((m−1)/(m−y))`. -/
lemma stageCost_eq (β : ℝ) (s : Stage) :
    stageCost β s = s.L + β * Real.logb 2 ((s.m - 1) / (s.m - (2 : ℝ) ^ (s.L / β))) := by
  rw [stageCost, Real.logb]; ring

/-- Bound on one stage cost from certificates: `y = 2^{L/β} ≤ ŷ < m` and
`((m−1)/(m−ŷ))^b ≤ 2^a` give `cost ≤ L + β·a/b`. -/
lemma stageCost_le {β : ℝ} {s : Stage} {yh : ℝ} {a b : ℕ} (hβ : 0 < β) (hb : 0 < b)
    (hy : (2 : ℝ) ^ (s.L / β) ≤ yh) (hym : yh < s.m) (hm : 1 < s.m)
    (h : ((s.m - 1) / (s.m - yh)) ^ b ≤ (2 : ℝ) ^ a) :
    stageCost β s ≤ s.L + β * ((a : ℝ) / b) := by
  rw [stageCost_eq]
  have h1 : 0 < s.m - yh := by linarith
  have h2 : 0 < s.m - (2 : ℝ) ^ (s.L / β) := by linarith
  have hle : (s.m - 1) / (s.m - (2 : ℝ) ^ (s.L / β)) ≤ (s.m - 1) / (s.m - yh) :=
    div_le_div_of_nonneg_left (by linarith) h1 (by linarith)
  have hpos : 0 < (s.m - 1) / (s.m - (2 : ℝ) ^ (s.L / β)) := div_pos (by linarith) h2
  have := (Real.logb_le_logb_of_le (by norm_num) hpos hle).trans
    (logb_le_of_pow (div_pos (by linarith) h1) hb h)
  nlinarith

/-- Cruder bound for stages with a large threshold `m`: `cost ≤ L + β·(ŷ−1)/((m−ŷ)·0.6931471803)`. -/
lemma stageCost_le_lin {β : ℝ} {s : Stage} {yh : ℝ} (hβ : 0 < β) (hL : 0 ≤ s.L)
    (hy : (2 : ℝ) ^ (s.L / β) ≤ yh) (hym : yh < s.m) :
    stageCost β s ≤ s.L + β * ((yh - 1) / ((s.m - yh) * 0.6931471803)) := by
  rw [stageCost_eq]
  set y := (2 : ℝ) ^ (s.L / β)
  have hy1 : 1 ≤ y := Real.one_le_rpow (by norm_num) (div_nonneg hL hβ.le)
  have h1 : 0 < s.m - yh := by linarith
  have h2 : 0 < s.m - y := by linarith
  have hx : 0 < (s.m - 1) / (s.m - y) := div_pos (by linarith) h2
  have hlog : Real.log ((s.m - 1) / (s.m - y)) ≤ (yh - 1) / (s.m - yh) := by
    refine (Real.log_le_sub_one_of_pos hx).trans ?_
    rw [div_sub_one h2.ne']
    rw [div_le_div_iff₀ h2 h1]
    nlinarith
  have hl2 := Real.log_two_gt_d9
  have hlogpos : 0 ≤ Real.log ((s.m - 1) / (s.m - y)) :=
    Real.log_nonneg (by rw [le_div_iff₀ h2]; linarith)
  have : Real.logb 2 ((s.m - 1) / (s.m - y)) ≤ (yh - 1) / ((s.m - yh) * 0.6931471803) := by
    rw [Real.logb, div_le_div_iff₀ (by linarith) (by positivity)]
    have hyh : 0 ≤ yh - 1 := by linarith
    calc Real.log ((s.m - 1) / (s.m - y)) * ((s.m - yh) * 0.6931471803)
        ≤ (yh - 1) / (s.m - yh) * ((s.m - yh) * Real.log 2) := by
          apply mul_le_mul hlog (by nlinarith) (by positivity) (by positivity)
      _ = (yh - 1) * Real.log 2 := by field_simp
  nlinarith

end ParkPham
