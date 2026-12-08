import ParkPham.ScheduleA2
import ParkPham.ScheduleL2
import ParkPham.SingletonCase
import ParkPham.Headline

/-!
# Main theorems: the threshold bounds, given the master inequality

Each bound follows by plugging the schedule of `ScheduleA1` / `ScheduleA2` / `ScheduleL2` into
`MasterInequality`: the schedule's density `Π = β·log₂(1/ε) + totalCost` is at most the claimed
coefficient of `q`.
-/

namespace ParkPham

/-- From a good schedule and the master inequality to a threshold bound. -/
lemma threshold_of_schedule (hM : MasterInequality) {β : ℝ} (hβ : 0 < β) {ℓ : ℕ} {bound : ℝ}
    (hS : GoodSchedule β ℓ bound) (α : Type) [Fintype α] (H : Finset (Finset α)) (q ε p : ℝ)
    (hB : IsBounded ℓ H) (hq : 0 < q) (hns : ¬ IsQSmall q H) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hp : q * (β * Real.logb 2 (1 / ε) + bound) ≤ p) (hp1 : p ≤ 1) :
    1 - ε ≤ probContainsEdge p H := by
  obtain ⟨sched, hc, hv, hb, hg, hcost⟩ := hS
  refine hM β ℓ sched hβ hc hv hb hg α H q ε p hB hq hns hε0 hε1 ?_ hp1
  unfold totalDensity
  have : q * (β * Real.logb 2 (1 / ε) + totalCost β sched)
      ≤ q * (β * Real.logb 2 (1 / ε) + bound) := by gcongr
  linarith

theorem mainA1 : MainA1 := by
  intro hM α _ H ℓ q ε p hℓ hB hq hns hε0 hε1 hp hp1
  exact threshold_of_schedule hM (by norm_num) (scheduleA1 ℓ hℓ) α H q ε p hB hq hns hε0 hε1
    (by linarith) hp1

theorem mainA2 : MainA2 := by
  intro hM α _ H ℓ q ε p hℓ hB hq hns hε0 hε1 hp hp1
  exact threshold_of_schedule hM (by norm_num) (scheduleA2 ℓ hℓ) α H q ε p hB hq hns hε0 hε1
    (by linarith) hp1

theorem mainL2 : MainL2 := by
  intro hM α _ H q ε p hB hq hns hε0 hε1 hp hp1
  exact threshold_of_schedule hM (by norm_num) scheduleL2 α H q ε p hB hq hns hε0 hε1
    (by linarith) hp1

theorem mainPiecewise : MainPiecewise := by
  intro hM α _ H ℓ q ε p hℓ hB hq hns hε0 hε1 hp hp1
  unfold piecewiseBound at hp
  by_cases h1 : ℓ = 1
  · subst h1
    simp only [↓reduceIte] at hp
    exact claimL1 α H q ε p hB hq hns hε0 hε1 hp hp1
  · by_cases h2 : ℓ = 2
    · subst h2
      simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hp
      exact mainL2 hM α H q ε p hB hq hns hε0 hε1 hp hp1
    · simp only [h1, h2, ↓reduceIte] at hp
      exact mainA1 hM α H ℓ q ε p hℓ hB hq hns hε0 hε1 hp hp1

end ParkPham
