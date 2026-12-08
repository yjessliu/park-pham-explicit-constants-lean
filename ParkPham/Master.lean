import ParkPham.Binomial2
import ParkPham.Numerics

/-!
# The master inequality from Bell's Proposition 4

`masterInequality_of_bell : BellProp4 → MasterInequality`.

Bell's padding: add `D` dummy points (in no edge).  For each `D` the binomial bound gives
`P(X_p ⊇ edge) ≥ 1 − M·exp(−p·c_D)` with `c_D → ln 2/(qβ)` as `D → ∞`; hence
`P(X_p ⊇ edge) ≥ 1 − M·2^{−p/(qβ)}`, and `M = 2^{(∑ stage costs)/β}` turns this into `≥ 1 − ε` for
`p ≥ q·Π`.
-/

open Finset Filter Topology
open scoped Classical

namespace ParkPham

variable {α : Type}

/-- `c(v) = (ln 2/((q+v)β)) / (1 + v·ln 2/((q+v)β))`; `c_D = c(1/(n+D))`. -/
noncomputable def cfun (q β v : ℝ) : ℝ :=
  (Real.log 2 / ((q + v) * β)) / (1 + v * (Real.log 2 / ((q + v) * β)))

/-- For each number `D` of dummy points. -/
lemma bound_D [Fintype α] (hP : BellProp4) (β q : ℝ) (hβ : 0 < β) (hq : 0 < q)
    (ℓ : ℕ) (sched : List Stage) (hch : IsChain ℓ sched) (hok : ∀ s ∈ sched, StageOK β q s)
    (hC1 : BudgetCondition sched) (H : Finset (Finset α)) (hB : IsBounded ℓ H)
    (hH : ¬ IsQSmall q H) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (D : ℕ) (hD : 1 ≤ D) :
    1 - Mfac β sched * Real.exp (-p * cfun q β (1 / ((Fintype.card α : ℝ) + D)))
      ≤ probContainsEdge p H := by
  have hb := binom_bound hP β q hβ hq ℓ sched hch hok hC1 (liftH D H) (liftH_bounded D ℓ H hB)
    (liftH_not_small D q hq.le H hH) p hp0 hp1
  rw [prob_liftH] at hb
  refine le_trans ?_ hb
  set N : ℕ := Fintype.card (α ⊕ Fin D) with hN
  have hNval : (N : ℝ) = (Fintype.card α : ℝ) + D := by
    rw [hN, Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  have hM : 0 ≤ Mfac β sched := le_trans zero_le_one (Mfac_ge_one β q hβ sched hok)
  set t : ℝ := Real.log 2 / ((q * N + 1) * β) with ht
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht0 : 0 ≤ t := by positivity
  have hr : (2 : ℝ) ^ (-(1 / (q * N + 1) / β)) = Real.exp (-t) := by
    rw [Real.rpow_def_of_pos (by norm_num), ht]; congr 1; field_simp
  rw [hr]
  set z := p * (1 - Real.exp (-t))
  have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hz0 : 0 ≤ z := mul_nonneg hp0 (by linarith)
  have hz1 : z ≤ 1 := by
    have : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have : 1 - Real.exp (-t) ≤ 1 := by linarith
    nlinarith
  have h1 : (1 - p + p * Real.exp (-t)) ^ N ≤ Real.exp (-(z * N)) := by
    rw [show 1 - p + p * Real.exp (-t) = 1 - z by ring]
    calc (1 - z) ^ N ≤ (Real.exp (-z)) ^ N :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg z) N
      _ = Real.exp (-(z * N)) := by rw [← Real.exp_nat_mul]; ring_nf
  -- `1 − e^{−t} ≥ t/(1+t)`
  have h2 : t / (1 + t) ≤ 1 - Real.exp (-t) := by
    have he : Real.exp (-t) ≤ 1 / (1 + t) := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have := Real.add_one_le_exp t; linarith
    have : 1 / (1 + t) = 1 - t / (1 + t) := by field_simp; ring
    linarith
  have hc : cfun q β (1 / ((Fintype.card α : ℝ) + D)) = N * t / (1 + t) := by
    rw [← hNval]
    unfold cfun
    rw [ht]
    have hN0 : (N : ℝ) ≠ 0 := by
      rw [hNval]; have : (1 : ℝ) ≤ D := by exact_mod_cast hD
      positivity
    field_simp
  have h3 : p * cfun q β (1 / ((Fintype.card α : ℝ) + D)) ≤ z * N := by
    rw [hc]
    have : N * t / (1 + t) = N * (t / (1 + t)) := by ring
    rw [this]
    have hN0 : (0 : ℝ) ≤ N := by positivity
    calc p * (N * (t / (1 + t))) = N * (p * (t / (1 + t))) := by ring
      _ ≤ N * (p * (1 - Real.exp (-t))) := by gcongr
      _ = z * N := by ring
  have h4 : Real.exp (-(z * N)) ≤ Real.exp (-p * cfun q β (1 / ((Fintype.card α : ℝ) + D))) :=
    Real.exp_le_exp.mpr (by linarith)
  have := mul_le_mul_of_nonneg_left (h1.trans h4) hM
  linarith

/-- Letting the number of dummy points go to infinity. -/
lemma bound_limit [Fintype α] (hP : BellProp4) (β q : ℝ) (hβ : 0 < β) (hq : 0 < q)
    (ℓ : ℕ) (sched : List Stage) (hch : IsChain ℓ sched) (hok : ∀ s ∈ sched, StageOK β q s)
    (hC1 : BudgetCondition sched) (H : Finset (Finset α)) (hB : IsBounded ℓ H)
    (hH : ¬ IsQSmall q H) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - Mfac β sched * (2 : ℝ) ^ (-(p / (q * β))) ≤ probContainsEdge p H := by
  have hv : Tendsto (fun D : ℕ => 1 / ((Fintype.card α : ℝ) + D)) atTop (𝓝 0) := by
    have : Tendsto (fun D : ℕ => (Fintype.card α : ℝ) + D) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    simp only [one_div]
    exact this.inv_tendsto_atTop
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont : ContinuousAt (fun v => 1 - Mfac β sched * Real.exp (-p * cfun q β v)) 0 := by
    unfold cfun
    have h0 : (q + 0) * β ≠ 0 := by positivity
    have h1 : (1 : ℝ) + 0 * (Real.log 2 / ((q + 0) * β)) ≠ 0 := by simp
    fun_prop (disch := assumption)
  have hlim := hcont.tendsto.comp hv
  have hval : (1 - Mfac β sched * Real.exp (-p * cfun q β 0)) =
      1 - Mfac β sched * (2 : ℝ) ^ (-(p / (q * β))) := by
    unfold cfun
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 3
    simp only [add_zero, zero_mul, add_zero, div_one]
    field_simp
  rw [← hval]
  refine le_of_tendsto hlim ?_
  rw [Filter.eventually_atTop]
  exact ⟨1, fun D hD => bound_D hP β q hβ hq ℓ sched hch hok hC1 H hB hH p hp0 hp1 D hD⟩

/-- `stageFactor = 2^{stageCost/β}`. -/
lemma stageFactor_eq (β : ℝ) (s : Stage) (hβ : 0 < β) (hL : 0 ≤ s.L) (hm : 1 < s.m)
    (hC2 : (2 : ℝ) ^ (s.L / β) < s.m) :
    stageFactor β s = (2 : ℝ) ^ (stageCost β s / β) := by
  have hy := y_ge_one β s hβ hL
  set y := (2 : ℝ) ^ (s.L / β) with hy'
  have hR : 0 < (s.m - 1) / (s.m - y) := div_pos (by linarith) (by linarith)
  rw [stageCost_eq, add_div, Real.rpow_add (by norm_num), ← hy',
    show β * Real.logb 2 ((s.m - 1) / (s.m - y)) / β = Real.logb 2 ((s.m - 1) / (s.m - y)) by
      field_simp,
    Real.rpow_logb (by norm_num) (by norm_num) hR]
  unfold stageFactor
  rw [← hy']
  have hm0 : s.m ≠ 0 := by linarith
  have hd : s.m - y ≠ 0 := by linarith
  have hm0' : 0 < s.m := by linarith
  have hd' : 1 - y / s.m = (s.m - y) / s.m := by field_simp
  have hd'' : 1 - 1 / s.m = (s.m - 1) / s.m := by field_simp
  rw [hd', hd'']
  field_simp

lemma Mfac_eq (β q : ℝ) (hβ : 0 < β) :
    ∀ rest : List Stage, (∀ s ∈ rest, StageOK β q s) →
      Mfac β rest = (2 : ℝ) ^ (totalCost β rest / β) := by
  intro rest
  induction rest with
  | nil => intro _; simp [Mfac, totalCost]
  | cons s rest ih =>
    intro h
    obtain ⟨hL, hm, hC2, _⟩ := h s (by simp)
    rw [Mfac_cons, ih (fun t ht => h t (by simp [ht])), stageFactor_eq β s hβ (by linarith) hm hC2]
    simp only [totalCost, List.map_cons, List.sum_cons]
    rw [add_div, Real.rpow_add (by norm_num)]

lemma stageCost_ge_L (β : ℝ) (s : Stage) (hβ : 0 < β) (hL : 0 ≤ s.L) (hm : 1 < s.m)
    (hC2 : (2 : ℝ) ^ (s.L / β) < s.m) : s.L ≤ stageCost β s := by
  rw [stageCost_eq]
  have hy := y_ge_one β s hβ hL
  have : 0 ≤ Real.logb 2 ((s.m - 1) / (s.m - (2 : ℝ) ^ (s.L / β))) := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ (by linarith)]; linarith
  nlinarith

/-- **The master inequality, derived from Bell's Proposition 4.** -/
theorem masterInequality_of_bell (hP : BellProp4) : MasterInequality := by
  intro β ℓ sched hβ hch hval hC1 hC2 α _ H q ε p hB hq hH hε0 hε1 hp hp1
  have hlogε : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have hcost_nn : ∀ s ∈ sched, 0 ≤ stageCost β s := by
    intro s hs
    obtain ⟨hL, hm⟩ := hval s hs
    linarith [stageCost_ge_L β s hβ (by linarith) hm (hC2 s hs)]
  have hPiL : ∀ s ∈ sched, s.L ≤ totalDensity β ε sched := by
    intro s hs
    obtain ⟨hL, hm⟩ := hval s hs
    have h1 := stageCost_ge_L β s hβ (by linarith) hm (hC2 s hs)
    have h2 : stageCost β s ≤ totalCost β sched := by
      unfold totalCost
      apply List.single_le_sum
      · intro x hx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        exact hcost_nn t ht
      · exact List.mem_map_of_mem hs
    unfold totalDensity
    have : 0 ≤ β * Real.logb 2 (1 / ε) := mul_nonneg hβ.le hlogε
    linarith
  have hok : ∀ s ∈ sched, StageOK β q s := by
    intro s hs
    obtain ⟨hL, hm⟩ := hval s hs
    refine ⟨hL, hm, hC2 s hs, ?_⟩
    have := mul_le_mul_of_nonneg_left (hPiL s hs) hq.le
    linarith
  have hPi0 : 0 ≤ totalDensity β ε sched := by
    unfold totalDensity totalCost
    have : 0 ≤ (sched.map (stageCost β)).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact hcost_nn t ht
    have : 0 ≤ β * Real.logb 2 (1 / ε) := mul_nonneg hβ.le hlogε
    linarith
  have hp0 : 0 ≤ p := le_trans (mul_nonneg hq.le hPi0) hp
  have hmain := bound_limit hP β q hβ hq ℓ sched hch hok hC1 H hB hH p hp0 hp1
  rw [Mfac_eq β q hβ sched hok] at hmain
  -- `2^{TC/β}·2^{−p/(qβ)} ≤ ε`
  have hexp : totalCost β sched / β + -(p / (q * β)) ≤ -Real.logb 2 (1 / ε) := by
    have : totalDensity β ε sched ≤ p / q := by rw [le_div_iff₀ hq]; linarith
    unfold totalDensity at this
    have h': p / (q * β) = (p / q) / β := by field_simp
    rw [h']
    rw [show totalCost β sched / β + -(p / q / β) = (totalCost β sched - p / q) / β by ring]
    rw [div_le_iff₀ hβ]
    nlinarith
  have hε : (2 : ℝ) ^ (totalCost β sched / β) * (2 : ℝ) ^ (-(p / (q * β))) ≤ ε := by
    rw [← Real.rpow_add (by norm_num)]
    calc (2 : ℝ) ^ (totalCost β sched / β + -(p / (q * β)))
        ≤ (2 : ℝ) ^ (-Real.logb 2 (1 / ε)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ε := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
            (by positivity)]
          field_simp
  linarith

end ParkPham
