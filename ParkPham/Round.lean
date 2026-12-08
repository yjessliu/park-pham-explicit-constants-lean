import ParkPham.Process

/-!
# One round: Bell's Proposition 4 + Markov

If `K` is `s.top`-bounded on `Y`, a round of stage `s` fails with probability `< 1/m`.
-/

open Finset
open scoped Classical

namespace ParkPham

variable {α : Type}

lemma roundSize_le_card (s : Stage) (q : ℝ) (Y : Finset α) (hq : 0 ≤ q) (hL : 0 ≤ s.L)
    (hLq : s.L * q ≤ 1) : roundSize s q Y ≤ Y.card := by
  unfold roundSize
  rw [Nat.ceil_le]
  have : (0 : ℝ) ≤ Y.card := by positivity
  nlinarith

lemma roundSize_le (s : Stage) (q : ℝ) (Y : Finset α) (hq : 0 ≤ q) (hL : 0 ≤ s.L) :
    (roundSize s q Y : ℝ) < s.L * q * Y.card + 1 :=
  Nat.ceil_lt_add_one (by positivity)

/-- The cleared weight, sorted by fragment size. -/
lemma clearedWeight_eq (s : Stage) (q : ℝ) (K : Finset (Finset α)) (W : Finset α) :
    clearedWeight s q K W =
      ∑ t ∈ Ioc s.next s.top, ∑ _U ∈ fragmentsOfSize K (pick K) W t, q ^ t := by
  unfold clearedWeight
  rw [← Finset.sum_fiberwise_of_maps_to (s := cleared s K W) (t := Ioc s.next s.top)
    (g := Finset.card) (fun U hU => (mem_filter.mp hU).2)]
  apply sum_congr rfl
  intro t ht
  have hset : (cleared s K W).filter (fun U => U.card = t) = fragmentsOfSize K (pick K) W t := by
    ext U
    simp only [cleared, fragmentsOfSize, fragments, frag, mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ ht⟩, h3⟩
  rw [hset]
  apply sum_congr rfl
  intro U hU
  rw [(mem_filter.mp hU).2]

lemma clearedWeight_nonneg (s : Stage) (q : ℝ) (hq : 0 ≤ q) (K : Finset (Finset α))
    (W : Finset α) : 0 ≤ clearedWeight s q K W := by
  unfold clearedWeight; apply sum_nonneg; intro U _; positivity

lemma stageB_pos (s : Stage) (hL : 0 < s.L) (hnt : s.next < s.top) : 0 < s.B := by
  unfold Stage.B
  apply sum_pos
  · intro t ht
    have : t ≤ s.top := (mem_Ioc.mp ht).2
    have : 0 < s.top.choose t := Nat.choose_pos this
    positivity
  · exact ⟨s.top, mem_Ioc.mpr ⟨hnt, le_rfl⟩⟩

/-- If `Y = ∅`, every round succeeds (nothing can be cleared). -/
lemma succeeds_of_empty (s : Stage) (q : ℝ) (K : Finset (Finset α)) (W : Finset α)
    (hK : ∀ S ∈ K, S ⊆ (∅ : Finset α)) (hL : 0 < s.L) (hm : 0 < s.m) :
    Succeeds s q K W := by
  unfold Succeeds clearedWeight
  have : cleared s K W = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro U hU hc
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hU
    have h1 := frag_subset K W S hS
    have h2 := hK S hS
    have : (frag K W S).card = 0 := by
      rw [card_eq_zero]; exact subset_empty.mp (h1.trans h2)
    rw [this] at hc
    simp at hc
  rw [this, sum_empty]
  by_cases hB : 0 ≤ s.B
  · positivity
  · -- `B` is a sum of nonnegative terms
    exfalso; apply hB; unfold Stage.B; apply sum_nonneg; intro t _; positivity

/-- **One round fails with probability `< 1/m`** (Bell's Prop. 4 + Markov). -/
lemma round_fail_lt (hP : BellProp4) (s : Stage) (q : ℝ) (Y : Finset α)
    (K : Finset (Finset α)) (hK : ∀ S ∈ K, S ⊆ Y) (hb : IsBounded s.top K) (hq : 0 < q)
    (hL : 1 < s.L) (hLq : s.L * q ≤ 1) (hm : 1 < s.m) (hnt : s.next < s.top) :
    avg (Y.powersetCard (roundSize s q Y)) (fun W => if Succeeds s q K W then 0 else 1)
      < 1 / s.m := by
  have hm0 : 0 < s.m := by linarith
  by_cases hY : Y = ∅
  · subst hY
    have : ∀ W, Succeeds s q K W := fun W => succeeds_of_empty s q K W hK (by linarith) hm0
    simp only [this, if_true]
    unfold avg; simp; positivity
  have hYc : (0 : ℝ) < Y.card := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hY)
  set w := roundSize s q Y with hw
  have hwL : s.L * q * Y.card ≤ w := Nat.le_ceil _
  have hwpos : (0 : ℝ) < w := lt_of_lt_of_le (by positivity) hwL
  set L' : ℝ := w / (q * Y.card) with hL'
  have hL'L : s.L ≤ L' := by rw [hL', le_div_iff₀ (by positivity)]; nlinarith
  have hL'1 : 1 < L' := lt_of_lt_of_le hL hL'L
  have hweq : (w : ℝ) = L' * q * Y.card := by rw [hL']; field_simp
  have hq1 : q < 1 := by nlinarith
  have hB := stageB_pos s (by linarith) hnt
  have hmB : 0 < s.m * s.B := mul_pos hm0 hB
  -- Markov: indicator ≤ weight / (m B)
  have hind : ∀ W ∈ Y.powersetCard w, (if Succeeds s q K W then (0 : ℝ) else 1)
      ≤ clearedWeight s q K W * (1 / (s.m * s.B)) := by
    intro W _
    split_ifs with h
    · exact mul_nonneg (clearedWeight_nonneg s q hq.le K W) (by positivity)
    · unfold Succeeds at h; push_neg at h
      rw [← div_eq_mul_one_div, le_div_iff₀ hmB]; linarith
  refine lt_of_le_of_lt (avg_le_avg _ hind) ?_
  rw [avg_mul_const]
  -- Prop. 4 summed over the cleared sizes
  have hsum : avg (Y.powersetCard w) (clearedWeight s q K) < s.B := by
    have : avg (Y.powersetCard w) (clearedWeight s q K) =
        ∑ t ∈ Ioc s.next s.top, avg (Y.powersetCard w)
          (fun W => ∑ _U ∈ fragmentsOfSize K (pick K) W t, q ^ t) := by
      unfold avg
      simp_rw [clearedWeight_eq]
      rw [sum_comm, sum_div]
    rw [this]
    unfold Stage.B
    apply sum_lt_sum_of_nonempty ⟨s.top, mem_Ioc.mpr ⟨hnt, le_rfl⟩⟩
    intro t ht
    obtain ⟨ht1, ht2⟩ := mem_Ioc.mp ht
    have h4 := hP α Y K s.top q L' w t (pick K) (pick_valid K) hK hb hq hq1 hL'1 hweq
      (by omega) ht2
    refine lt_of_lt_of_le h4 ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by linarith) hL'L t
  calc avg (Y.powersetCard w) (clearedWeight s q K) * (1 / (s.m * s.B))
      < s.B * (1 / (s.m * s.B)) := by gcongr
    _ = 1 / s.m := by field_simp

end ParkPham
