import ParkPham.Stages

/-!
# `ℓ = 2`: `β = 6`, cost `≤ 28`

Two stages (the entry's refereed ℓ = 2 schedule): `2 → 1` with `(L, m) = (6.5, 3.8025)` (budget `0.09`) and
`1 → 0` with `(L, m) = (6, 2.46)` (budget `0.41`).  Total cost `≈ 26.91`.
-/

open Finset

namespace ParkPham

set_option exponentiation.threshold 5000

/-- The `ℓ = 2` schedule. -/
noncomputable def schedL2 : List Stage := [⟨2, 1, 13 / 2, 1521 / 400⟩, ⟨1, 0, 6, 123 / 50⟩]

lemma B_unit_eq (k n : ℕ) (L m : ℝ) (h : n + 1 = k) : (Stage.mk k n L m).B = 1 / L ^ k := by
  subst h
  have := B_unit (n + 1) L m (by omega)
  simpa using this

/-- **`ℓ = 2`, numerical core.** -/
theorem scheduleL2 : ScheduleL2 := by
  have hc1 := explicit_stage (β := 6) ⟨2, 1, 13 / 2, 1521 / 400⟩ 13 12 2118927 754 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := explicit_stage (β := 6) ⟨1, 0, 6, 123 / 50⟩ 1 1 2000000 1708 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨schedL2, ⟨rfl, by norm_num, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [schedL2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> norm_num
  · unfold BudgetCondition
    simp only [schedL2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [B_unit_eq 2 1 _ _ rfl, B_unit_eq 1 0 _ _ rfl]
    norm_num
  · intro s hs
    simp only [schedL2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hc1.1
    · exact hc2.1
  · unfold totalCost
    simp only [schedL2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have a := hc1.2
    have b := hc2.2
    push_cast at a b
    linarith

end ParkPham
