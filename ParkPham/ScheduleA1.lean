import ParkPham.Stages

/-!
# (a1): `β = 6`, `A = 5`, `C = 61`

The table (the entry's (a1) table, with the levels `j ≥ 7` using `m = 200·2^{j−7}` instead of `b^{−1/2}`):

| stage | `L` | `m` |
|---|---|---|
| unit `1 → 0` | 7 | 2.52 |
| unit `2 → 1` | 9 | 4.86 |
| unit `3 → 2` | 6.5 | 5.4925 |
| level 2: `[4,7] → 3` | 10 | 9 |
| level 3 | 9 | 7 |
| level 4 | 7 | 8 |
| level 5 | 6 | 20 |
| level 6 | 5 | 40 |
| level `j ≥ 7` | 5 | `200·2^{j−7}` |
-/

open Finset

namespace ParkPham

set_option exponentiation.threshold 5000

/-- The (a1) parameter table. -/
noncomputable def tableA1 : Table where
  L1 := 7
  L2 := 9
  L3 := 13 / 2
  m1 := 63 / 25
  m2 := 243 / 50
  m3 := 2197 / 400
  levL := fun j => if j = 2 then 10 else if j = 3 then 9 else if j = 4 then 7 else
    if j = 5 then 6 else 5
  levM := fun j => if j = 2 then 9 else if j = 3 then 7 else if j = 4 then 8 else
    if j = 5 then 20 else if j = 6 then 40 else 200 * 2 ^ (j - 7)

/-- Per-level budget bounds. -/
noncomputable def dA1 (j : ℕ) : ℝ :=
  if j = 2 then 9 * ∑ t ∈ Ioc 3 7, ((Nat.choose 7 t : ℕ) : ℝ) / 10 ^ t
  else if j = 3 then 7 * (g 9 (2 ^ (3 - 1)) * (9 / (9 - 1)))
  else if j = 4 then 8 * (g 7 (2 ^ (4 - 1)) * (7 / (7 - 1)))
  else if j = 5 then 20 * (g 6 (2 ^ (5 - 1)) * (6 / (6 - 1)))
  else if j = 6 then 40 * (g 5 (2 ^ (6 - 1)) * (5 / (5 - 1)))
  else (1 / 100000) / 2 ^ (j - 7)

/-- `ŷ` for `L = 5`, `β = 6`. -/
noncomputable def yhA1 : ℝ := (1781798 : ℕ) / 10 ^ 6

/-- Per-level cost excess over `A = 5`. -/
noncomputable def eA1 (j : ℕ) : ℝ :=
  if j = 2 then 5 + 6 * ((470 : ℕ) / 1024)
  else if j = 3 then 4 + 6 * ((538 : ℕ) / 1024)
  else if j = 4 then 2 + 6 * ((291 : ℕ) / 1024)
  else if j = 5 then 1 + 6 * ((81 : ℕ) / 1024)
  else if j = 6 then 6 * ((31 : ℕ) / 1024)
  else kappa 6 yhA1 / 2 ^ (j - 7)

lemma stage_large (T : Table) {σ : ℕ} (hσ : 4 ≤ σ) :
    T.stage σ = ⟨σ, nextSize σ, T.levL (Nat.log 2 σ), T.levM (Nat.log 2 σ)⟩ := by
  simp only [Table.stage, Table.Lof, Table.mof]
  have h1 : σ ≠ 1 := by omega
  have h2 : σ ≠ 2 := by omega
  have h3 : σ ≠ 3 := by omega
  simp [h1, h2, h3]

lemma nextSize_level2 {σ : ℕ} (hσ : 4 ≤ σ) (h : Nat.log 2 σ = 2) : nextSize σ = 3 := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) σ
  rw [h] at this
  unfold nextSize; split_ifs <;> omega

lemma nextSize_level3 {σ : ℕ} (h : 3 ≤ Nat.log 2 σ) : nextSize σ = σ / 2 := by
  have : 2 ^ 3 ≤ σ := by
    have hσ : σ ≠ 0 := by intro h0; subst h0; simp at h
    exact (Nat.pow_le_pow_right (by norm_num) h).trans (Nat.pow_log_le_self 2 hσ)
  unfold nextSize; split_ifs <;> omega

lemma level_ge_two {σ : ℕ} (hσ : 4 ≤ σ) : 2 ≤ Nat.log 2 σ :=
  Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)

/-- Everything about one stage of size `σ ≥ 4` of the (a1) table. -/
lemma A1_large (σ : ℕ) (hσ : 4 ≤ σ) :
    1 < tableA1.Lof σ ∧ 1 < tableA1.mof σ ∧
    (2 : ℝ) ^ (tableA1.Lof σ / 6) < tableA1.mof σ ∧
    (tableA1.stage σ).m * (tableA1.stage σ).B ≤ dA1 (Nat.log 2 σ) ∧
    stageCost 6 (tableA1.stage σ) ≤ 5 + eA1 (Nat.log 2 σ) := by
  have hLof : tableA1.Lof σ = (tableA1.stage σ).L := rfl
  have hmof : tableA1.mof σ = (tableA1.stage σ).m := rfl
  rw [hLof, hmof, stage_large tableA1 hσ]
  have hσ0 : σ ≠ 0 := by omega
  have hj2 := level_ge_two hσ
  set j := Nat.log 2 σ with hj
  dsimp only
  rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j) with h | h | h | h | h | h
  · rw [nextSize_level2 hσ h]
    simp only [tableA1, dA1, eA1, h]
    norm_num
    have hc := explicit_stage (β := 6) ⟨σ, 3, 10, 9⟩ 5 3 3174803 470 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hc
    refine ⟨hc.1, ?_, by linarith [hc.2]⟩
    have := B_level2_le σ 10 9 (by norm_num) hσ (by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) σ
      rw [← hj, h] at this; omega)
    nlinarith
  · rw [nextSize_level3 (by omega)]
    simp only [tableA1, dA1, eA1, h]
    norm_num
    have hc := explicit_stage (β := 6) ⟨σ, σ / 2, 9, 7⟩ 3 2 2828428 538 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb := halving_budget σ 3 9 7 hσ0 h (by norm_num) (by norm_num) (by norm_num)
    norm_num at hc hb
    exact ⟨hc.1, by linarith, by linarith [hc.2]⟩
  · rw [nextSize_level3 (by omega)]
    simp only [tableA1, dA1, eA1, h]
    norm_num
    have hc := explicit_stage (β := 6) ⟨σ, σ / 2, 7, 8⟩ 7 6 2244925 291 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb := halving_budget σ 4 7 8 hσ0 h (by norm_num) (by norm_num) (by norm_num)
    norm_num at hc hb
    exact ⟨hc.1, by linarith, by linarith [hc.2]⟩
  · rw [nextSize_level3 (by omega)]
    simp only [tableA1, dA1, eA1, h]
    norm_num
    have hc := explicit_stage (β := 6) ⟨σ, σ / 2, 6, 20⟩ 1 1 2000000 81 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb := halving_budget σ 5 6 20 hσ0 h (by norm_num) (by norm_num) (by norm_num)
    have hc2 := hc.2
    push_cast at hc2
    norm_num at hb
    exact ⟨by linarith, by linarith⟩
  · rw [nextSize_level3 (by omega)]
    simp only [tableA1, dA1, eA1, h]
    norm_num
    have hc := explicit_stage (β := 6) ⟨σ, σ / 2, 5, 40⟩ 5 6 1781798 31 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb := halving_budget σ 6 5 40 hσ0 h (by norm_num) (by norm_num) (by norm_num)
    norm_num at hc hb
    exact ⟨hc.1, by linarith, by linarith [hc.2]⟩
  · rw [nextSize_level3 (by omega)]
    have n2 : j ≠ 2 := by omega
    have n3 : j ≠ 3 := by omega
    have n4 : j ≠ 4 := by omega
    have n5 : j ≠ 5 := by omega
    have n6 : j ≠ 6 := by omega
    simp only [tableA1, dA1, eA1, n2, n3, n4, n5, n6, ↓reduceIte]
    have hy : (2 : ℝ) ^ ((5 : ℝ) / 6) ≤ yhA1 :=
      two_rpow_le_of_pow (n := 5) (d := 6) (by norm_num) (by norm_num)
        (by unfold yhA1; positivity) (by norm_num [yhA1])
    have ht := tail_stage 6 yhA1 σ j (by norm_num) hy (by norm_num [yhA1])
    have hb := tail_budget σ j hσ0 rfl h
    have hpow : (1 : ℝ) ≤ 2 ^ (j - 7) := one_le_pow₀ (by norm_num)
    exact ⟨by norm_num, by linarith, ht.1, hb, ht.2⟩

lemma B_unit_of (k n : ℕ) (L m : ℝ) (h : n + 1 = k) : (Stage.mk k n L m).B = 1 / L ^ k := by
  subst h
  have := B_unit (n + 1) L m (by omega)
  simpa using this

lemma A1_stage1 : tableA1.stage 1 = ⟨1, 0, 7, 63 / 25⟩ := by
  simp [Table.stage, Table.Lof, Table.mof, tableA1, nextSize]

lemma A1_stage2 : tableA1.stage 2 = ⟨2, 1, 9, 243 / 50⟩ := by
  simp [Table.stage, Table.Lof, Table.mof, tableA1, nextSize]

lemma A1_stage3 : tableA1.stage 3 = ⟨3, 2, 13 / 2, 2197 / 400⟩ := by
  simp [Table.stage, Table.Lof, Table.mof, tableA1, nextSize]

lemma A1_unit1 : (2 : ℝ) ^ (tableA1.Lof 1 / 6) < tableA1.mof 1 ∧
    stageCost 6 (tableA1.stage 1) ≤ 7 + 6 * ((2527 : ℕ) / 1024) := by
  have hc := explicit_stage (β := 6) ⟨1, 0, 7, 63 / 25⟩ 7 6 2244925 2527 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hc.1, by rw [A1_stage1]; exact hc.2⟩

lemma A1_unit2 : (2 : ℝ) ^ (tableA1.Lof 2 / 6) < tableA1.mof 2 ∧
    stageCost 6 (tableA1.stage 2) ≤ 9 + 6 * ((950 : ℕ) / 1024) := by
  have hc := explicit_stage (β := 6) ⟨2, 1, 9, 243 / 50⟩ 3 2 2828428 950 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hc.1, by rw [A1_stage2]; exact hc.2⟩

lemma A1_unit3 : (2 : ℝ) ^ (tableA1.Lof 3 / 6) < tableA1.mof 3 ∧
    stageCost 6 (tableA1.stage 3) ≤ 13 / 2 + 6 * ((425 : ℕ) / 1024) := by
  have hc := explicit_stage (β := 6) ⟨3, 2, 13 / 2, 2197 / 400⟩ 13 12 2118927 425 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hc.1, by rw [A1_stage3]; exact hc.2⟩

lemma dA1_nonneg (j : ℕ) : 0 ≤ dA1 j := by
  unfold dA1 g; split_ifs <;> positivity

lemma dA1_tail (j : ℕ) (hj : 7 ≤ j) : dA1 j = (1 / 100000) / 2 ^ (j - 7) := by
  have n2 : j ≠ 2 := by omega
  have n3 : j ≠ 3 := by omega
  have n4 : j ≠ 4 := by omega
  have n5 : j ≠ 5 := by omega
  have n6 : j ≠ 6 := by omega
  simp only [dA1, n2, n3, n4, n5, n6, ↓reduceIte]

lemma yhA1_bounds : 1 ≤ yhA1 ∧ yhA1 < 200 := by
  unfold yhA1; constructor <;> norm_num

lemma eA1_nonneg (j : ℕ) : 0 ≤ eA1 j := by
  have := yhA1_bounds
  unfold eA1 kappa; split_ifs
  all_goals first
    | positivity
    | (apply div_nonneg _ (by positivity); apply mul_nonneg (by norm_num)
       apply div_nonneg (by linarith) (by nlinarith))

lemma eA1_tail (j : ℕ) (hj : 7 ≤ j) : eA1 j = kappa 6 yhA1 / 2 ^ (j - 7) := by
  have n2 : j ≠ 2 := by omega
  have n3 : j ≠ 3 := by omega
  have n4 : j ≠ 4 := by omega
  have n5 : j ≠ 5 := by omega
  have n6 : j ≠ 6 := by omega
  simp only [eA1, n2, n3, n4, n5, n6, ↓reduceIte]

lemma sum_dA1 : ∑ j ∈ Icc 2 6, dA1 j ≤ 591 / 10000 := by
  rw [show Icc 2 6 = {2, 3, 4, 5, 6} by decide]
  have hI : Ioc 3 7 = {4, 5, 6, 7} := by decide
  have c1 : Nat.choose 9 4 = 126 := by decide
  have c2 : Nat.choose 17 8 = 24310 := by decide
  have c3 : Nat.choose 33 16 = 1166803110 := by decide
  have c4 : Nat.choose 65 32 = 3609714217008132870 := by decide
  simp [dA1, g, Finset.sum_insert, c1, c2, c3, c4, hI, Nat.choose]
  norm_num

lemma sum_eA1 : ∑ j ∈ Icc 2 6, eA1 j = 12 + 6 * (1411 / 1024) := by
  rw [show Icc 2 6 = {2, 3, 4, 5, 6} by decide]
  simp [eA1, Finset.sum_insert]
  norm_num

lemma kappa_A1 : kappa 6 yhA1 ≤ 342 / 10000 := by
  unfold kappa yhA1; norm_num

/-- **(a1), numerical core.** -/
theorem scheduleA1 : ScheduleA1 := by
  intro ℓ hℓ
  have hu1 := A1_unit1
  have hu2 := A1_unit2
  have hu3 := A1_unit3
  have hmain := tableA1.goodSchedule 6 5 61 (9 / 25) (3 / 50) (1 / 50)
    (7 + 6 * ((2527 : ℕ) / 1024)) (9 + 6 * ((950 : ℕ) / 1024)) (13 / 2 + 6 * ((425 : ℕ) / 1024))
    (∑ j ∈ Icc 2 6, dA1 j + 2 * (1 / 100000)) (∑ j ∈ Icc 2 6, eA1 j + 2 * kappa 6 yhA1)
    dA1 eA1
    (by
      intro σ hσ
      rcases (by omega : σ = 1 ∨ σ = 2 ∨ σ = 3 ∨ 4 ≤ σ) with h | h | h | h
      · subst h; simp [Table.Lof, Table.mof, tableA1]; norm_num
      · subst h; simp [Table.Lof, Table.mof, tableA1]; norm_num
      · subst h; simp [Table.Lof, Table.mof, tableA1]; norm_num
      · exact ⟨(A1_large σ h).1, (A1_large σ h).2.1⟩)
    (by
      intro σ hσ
      rcases (by omega : σ = 1 ∨ σ = 2 ∨ σ = 3 ∨ 4 ≤ σ) with h | h | h | h
      · subst h; exact hu1.1
      · subst h; exact hu2.1
      · subst h; exact hu3.1
      · exact (A1_large σ h).2.2.1)
    (by rw [A1_stage1, B_unit_of 1 0 7 _ rfl]; norm_num)
    (by rw [A1_stage2, B_unit_of 2 1 9 _ rfl]; norm_num)
    (by rw [A1_stage3, B_unit_of 3 2 (13 / 2) _ rfl]; norm_num)
    (by norm_num) (by norm_num)
    (fun σ hσ => (A1_large σ hσ).2.2.2.1)
    (fun J => sum_Icc_le_tail dA1 _ dA1_nonneg dA1_tail J)
    (by linarith [sum_dA1])
    hu1.2 hu2.2 hu3.2 (by positivity) (by positivity)
    (fun σ hσ => (A1_large σ hσ).2.2.2.2)
    (fun J => sum_Icc_le_tail eA1 _ eA1_nonneg eA1_tail J)
    (by norm_num)
    (by push_cast; norm_num)
    (by rw [sum_eA1]; push_cast; linarith [kappa_A1])
  exact hmain ℓ hℓ

end ParkPham
