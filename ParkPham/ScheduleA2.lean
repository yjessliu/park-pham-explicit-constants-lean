import ParkPham.ScheduleA1

/-!
# (a2): `β = 5`, `A = 5`, `C = 78`

The table (the entry's (a2) table, with the levels `j ≥ 7` using `m = 200·2^{j−7}`):

| stage | `L` | `m` |
|---|---|---|
| unit `1 → 0` | 6.6 | 2.64 |
| unit `2 → 1` | 11 | 6.05 |
| unit `3 → 2` | 9 | 7.29 |
| level 2: `[4,7] → 3` | 13 | 18 |
| level 3 | 11 | 12 |
| level 4 | 8 | 12 |
| level 5 | 6 | 20 |
| level 6 | 5 | 40 |
| level `j ≥ 7` | 5 | `200·2^{j−7}` |
-/

open Finset

namespace ParkPham

set_option exponentiation.threshold 5000

/-- The (a2) parameter table. -/
noncomputable def tableA2 : Table where
  L1 := 33 / 5
  L2 := 11
  L3 := 9
  m1 := 66 / 25
  m2 := 121 / 20
  m3 := 729 / 100
  levL := fun j => if j = 2 then 13 else if j = 3 then 11 else if j = 4 then 8 else
    if j = 5 then 6 else 5
  levM := fun j => if j = 2 then 18 else if j = 3 then 12 else if j = 4 then 12 else
    if j = 5 then 20 else if j = 6 then 40 else 200 * 2 ^ (j - 7)

/-- Per-level budget bounds. -/
noncomputable def dA2 (j : ℕ) : ℝ :=
  if j = 2 then 18 * ∑ t ∈ Ioc 3 7, ((Nat.choose 7 t : ℕ) : ℝ) / 13 ^ t
  else if j = 3 then 12 * (g 11 (2 ^ (3 - 1)) * (11 / (11 - 1)))
  else if j = 4 then 12 * (g 8 (2 ^ (4 - 1)) * (8 / (8 - 1)))
  else if j = 5 then 20 * (g 6 (2 ^ (5 - 1)) * (6 / (6 - 1)))
  else if j = 6 then 40 * (g 5 (2 ^ (6 - 1)) * (5 / (5 - 1)))
  else (1 / 100000) / 2 ^ (j - 7)

/-- `ŷ` for `L = 5`, `β = 5`. -/
noncomputable def yhA2 : ℝ := (2000000 : ℕ) / 10 ^ 6

/-- Per-level cost excess over `A = 5`. -/
noncomputable def eA2 (j : ℕ) : ℝ :=
  if j = 2 then 8 + 5 * ((524 : ℕ) / 1024)
  else if j = 3 then 6 + 5 * ((586 : ℕ) / 1024)
  else if j = 4 then 3 + 5 * ((303 : ℕ) / 1024)
  else if j = 5 then 1 + 5 * ((106 : ℕ) / 1024)
  else if j = 6 then 5 * ((40 : ℕ) / 1024)
  else kappa 5 yhA2 / 2 ^ (j - 7)

/-- Everything about one stage of size `σ ≥ 4` of the (a2) table. -/
lemma A2_large (σ : ℕ) (hσ : 4 ≤ σ) :
    1 < tableA2.Lof σ ∧ 1 < tableA2.mof σ ∧
    (2 : ℝ) ^ (tableA2.Lof σ / 5) < tableA2.mof σ ∧
    (tableA2.stage σ).m * (tableA2.stage σ).B ≤ dA2 (Nat.log 2 σ) ∧
    stageCost 5 (tableA2.stage σ) ≤ 5 + eA2 (Nat.log 2 σ) := by
  have hLof : tableA2.Lof σ = (tableA2.stage σ).L := rfl
  have hmof : tableA2.mof σ = (tableA2.stage σ).m := rfl
  rw [hLof, hmof, stage_large tableA2 hσ]
  have hσ0 : σ ≠ 0 := by omega
  have hj2 := level_ge_two hσ
  set j := Nat.log 2 σ with hj
  dsimp only
  rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j) with h | h | h | h | h | h
  · rw [nextSize_level2 hσ h]
    simp only [tableA2, dA2, eA2, h, ↓reduceIte, Nat.reduceEqDiff]
    have hc := explicit_stage (β := 5) ⟨σ, 3, 13, 18⟩ 13 5 6062867 524 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb := B_level2_le σ 13 18 (by norm_num) hσ (by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) σ
      rw [← hj, h] at this; omega)
    have hc2 := hc.2
    push_cast at hc2
    refine ⟨by norm_num, by norm_num, hc.1, by nlinarith, by linarith⟩
  · rw [nextSize_level3 (by omega)]
    simp only [tableA2, dA2, eA2, h, ↓reduceIte, Nat.reduceEqDiff]
    have hc := explicit_stage (β := 5) ⟨σ, σ / 2, 11, 12⟩ 11 5 4594794 586 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb := halving_budget σ 3 11 12 hσ0 h (by norm_num) (by norm_num) (by norm_num)
    have hc2 := hc.2
    push_cast at hc2
    refine ⟨by norm_num, by norm_num, hc.1, hb, by linarith⟩
  · rw [nextSize_level3 (by omega)]
    simp only [tableA2, dA2, eA2, h, ↓reduceIte, Nat.reduceEqDiff]
    have hc := explicit_stage (β := 5) ⟨σ, σ / 2, 8, 12⟩ 8 5 3031434 303 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb := halving_budget σ 4 8 12 hσ0 h (by norm_num) (by norm_num) (by norm_num)
    have hc2 := hc.2
    push_cast at hc2
    refine ⟨by norm_num, by norm_num, hc.1, hb, by linarith⟩
  · rw [nextSize_level3 (by omega)]
    simp only [tableA2, dA2, eA2, h, ↓reduceIte, Nat.reduceEqDiff]
    have hc := explicit_stage (β := 5) ⟨σ, σ / 2, 6, 20⟩ 6 5 2297397 106 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb := halving_budget σ 5 6 20 hσ0 h (by norm_num) (by norm_num) (by norm_num)
    have hc2 := hc.2
    push_cast at hc2
    refine ⟨by norm_num, by norm_num, hc.1, hb, by linarith⟩
  · rw [nextSize_level3 (by omega)]
    simp only [tableA2, dA2, eA2, h, ↓reduceIte, Nat.reduceEqDiff]
    have hc := explicit_stage (β := 5) ⟨σ, σ / 2, 5, 40⟩ 1 1 2000000 40 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb := halving_budget σ 6 5 40 hσ0 h (by norm_num) (by norm_num) (by norm_num)
    have hc2 := hc.2
    push_cast at hc2
    refine ⟨by norm_num, by norm_num, hc.1, hb, by linarith⟩
  · rw [nextSize_level3 (by omega)]
    have n2 : j ≠ 2 := by omega
    have n3 : j ≠ 3 := by omega
    have n4 : j ≠ 4 := by omega
    have n5 : j ≠ 5 := by omega
    have n6 : j ≠ 6 := by omega
    simp only [tableA2, dA2, eA2, n2, n3, n4, n5, n6, ↓reduceIte]
    have hy : (2 : ℝ) ^ ((5 : ℝ) / 5) ≤ yhA2 :=
      two_rpow_le_of_pow (n := 1) (d := 1) (by norm_num) (by norm_num)
        (by unfold yhA2; positivity) (by norm_num [yhA2])
    have ht := tail_stage 5 yhA2 σ j (by norm_num) hy (by norm_num [yhA2])
    have hb := tail_budget σ j hσ0 rfl h
    have hpow : (1 : ℝ) ≤ 2 ^ (j - 7) := one_le_pow₀ (by norm_num)
    exact ⟨by norm_num, by linarith, ht.1, hb, ht.2⟩

lemma A2_stage1 : tableA2.stage 1 = ⟨1, 0, 33 / 5, 66 / 25⟩ := by
  simp [Table.stage, Table.Lof, Table.mof, tableA2, nextSize]

lemma A2_stage2 : tableA2.stage 2 = ⟨2, 1, 11, 121 / 20⟩ := by
  simp [Table.stage, Table.Lof, Table.mof, tableA2, nextSize]

lemma A2_stage3 : tableA2.stage 3 = ⟨3, 2, 9, 729 / 100⟩ := by
  simp [Table.stage, Table.Lof, Table.mof, tableA2, nextSize]

lemma A2_unit1 : (2 : ℝ) ^ (tableA2.Lof 1 / 5) < tableA2.mof 1 ∧
    stageCost 5 (tableA2.stage 1) ≤ 33 / 5 + 5 * ((3602 : ℕ) / 1024) := by
  have hc := explicit_stage (β := 5) ⟨1, 0, 33 / 5, 66 / 25⟩ 33 25 2496662 3602 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hc.1, by rw [A2_stage1]; exact hc.2⟩

lemma A2_unit2 : (2 : ℝ) ^ (tableA2.Lof 2 / 5) < tableA2.mof 2 ∧
    stageCost 5 (tableA2.stage 2) ≤ 11 + 5 * ((1840 : ℕ) / 1024) := by
  have hc := explicit_stage (β := 5) ⟨2, 1, 11, 121 / 20⟩ 11 5 4594794 1840 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hc.1, by rw [A2_stage2]; exact hc.2⟩

lemma A2_unit3 : (2 : ℝ) ^ (tableA2.Lof 3 / 5) < tableA2.mof 3 ∧
    stageCost 5 (tableA2.stage 3) ≤ 9 + 5 * ((743 : ℕ) / 1024) := by
  have hc := explicit_stage (β := 5) ⟨3, 2, 9, 729 / 100⟩ 9 5 3482203 743 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hc.1, by rw [A2_stage3]; exact hc.2⟩

lemma dA2_nonneg (j : ℕ) : 0 ≤ dA2 j := by
  unfold dA2 g; split_ifs <;> positivity

lemma dA2_tail (j : ℕ) (hj : 7 ≤ j) : dA2 j = (1 / 100000) / 2 ^ (j - 7) := by
  have n2 : j ≠ 2 := by omega
  have n3 : j ≠ 3 := by omega
  have n4 : j ≠ 4 := by omega
  have n5 : j ≠ 5 := by omega
  have n6 : j ≠ 6 := by omega
  simp only [dA2, n2, n3, n4, n5, n6, ↓reduceIte]

lemma yhA2_bounds : 1 ≤ yhA2 ∧ yhA2 < 200 := by
  unfold yhA2; constructor <;> norm_num

lemma eA2_nonneg (j : ℕ) : 0 ≤ eA2 j := by
  have := yhA2_bounds
  unfold eA2 kappa; split_ifs
  all_goals first
    | positivity
    | (apply div_nonneg _ (by positivity); apply mul_nonneg (by norm_num)
       apply div_nonneg (by linarith) (by nlinarith))

lemma eA2_tail (j : ℕ) (hj : 7 ≤ j) : eA2 j = kappa 5 yhA2 / 2 ^ (j - 7) := by
  have n2 : j ≠ 2 := by omega
  have n3 : j ≠ 3 := by omega
  have n4 : j ≠ 4 := by omega
  have n5 : j ≠ 5 := by omega
  have n6 : j ≠ 6 := by omega
  simp only [eA2, n2, n3, n4, n5, n6, ↓reduceIte]

lemma sum_dA2 : ∑ j ∈ Icc 2 6, dA2 j ≤ 392 / 10000 := by
  rw [show Icc 2 6 = {2, 3, 4, 5, 6} by decide]
  have hI : Ioc 3 7 = {4, 5, 6, 7} := by decide
  have c1 : Nat.choose 9 4 = 126 := by decide
  have c2 : Nat.choose 17 8 = 24310 := by decide
  have c3 : Nat.choose 33 16 = 1166803110 := by decide
  have c4 : Nat.choose 65 32 = 3609714217008132870 := by decide
  simp [dA2, g, Finset.sum_insert, c1, c2, c3, c4, hI, Nat.choose]
  norm_num

lemma sum_eA2 : ∑ j ∈ Icc 2 6, eA2 j = 18 + 5 * (1559 / 1024) := by
  rw [show Icc 2 6 = {2, 3, 4, 5, 6} by decide]
  simp [eA2, Finset.sum_insert]
  norm_num

lemma kappa_A2 : kappa 5 yhA2 ≤ 365 / 10000 := by
  unfold kappa yhA2; norm_num

/-- **(a2), numerical core.** -/
theorem scheduleA2 : ScheduleA2 := by
  intro ℓ hℓ
  have hu1 := A2_unit1
  have hu2 := A2_unit2
  have hu3 := A2_unit3
  have hmain := tableA2.goodSchedule 5 5 78 (2 / 5) (1 / 20) (1 / 100)
    (33 / 5 + 5 * ((3602 : ℕ) / 1024)) (11 + 5 * ((1840 : ℕ) / 1024)) (9 + 5 * ((743 : ℕ) / 1024))
    (∑ j ∈ Icc 2 6, dA2 j + 2 * (1 / 100000)) (∑ j ∈ Icc 2 6, eA2 j + 2 * kappa 5 yhA2)
    dA2 eA2
    (by
      intro σ hσ
      rcases (by omega : σ = 1 ∨ σ = 2 ∨ σ = 3 ∨ 4 ≤ σ) with h | h | h | h
      · subst h; simp [Table.Lof, Table.mof, tableA2]; norm_num
      · subst h; simp [Table.Lof, Table.mof, tableA2]; norm_num
      · subst h; simp [Table.Lof, Table.mof, tableA2]; norm_num
      · exact ⟨(A2_large σ h).1, (A2_large σ h).2.1⟩)
    (by
      intro σ hσ
      rcases (by omega : σ = 1 ∨ σ = 2 ∨ σ = 3 ∨ 4 ≤ σ) with h | h | h | h
      · subst h; exact hu1.1
      · subst h; exact hu2.1
      · subst h; exact hu3.1
      · exact (A2_large σ h).2.2.1)
    (by rw [A2_stage1, B_unit_of 1 0 (33 / 5) _ rfl]; norm_num)
    (by rw [A2_stage2, B_unit_of 2 1 11 _ rfl]; norm_num)
    (by rw [A2_stage3, B_unit_of 3 2 9 _ rfl]; norm_num)
    (by norm_num) (by norm_num)
    (fun σ hσ => (A2_large σ hσ).2.2.2.1)
    (fun J => sum_Icc_le_tail dA2 _ dA2_nonneg dA2_tail J)
    (by linarith [sum_dA2])
    hu1.2 hu2.2 hu3.2 (by positivity) (by positivity)
    (fun σ hσ => (A2_large σ hσ).2.2.2.2)
    (fun J => sum_Icc_le_tail eA2 _ eA2_nonneg eA2_tail J)
    (by norm_num)
    (by push_cast; norm_num)
    (by rw [sum_eA2]; push_cast; linarith [kappa_A2])
  exact hmain ℓ hℓ

end ParkPham
