import ParkPham.Certificate
import ParkPham.SingletonCase

/-!
# From the uniform random set to `X_p`

* `uniform_bound`: `P(uniform N-subset contains an edge) ≥ 1 − M·2^{−N/((q|X|+1)β)}`.
* `prob_eq_mixture`: `P(X_p ⊇ edge) = ∑_k C(n,k) p^k (1−p)^{n−k}·P(uniform k-subset ⊇ edge)`.
* `binom_bound`: hence `P(X_p ⊇ edge) ≥ 1 − M·(1 − p + p·2^{−1/((q|X|+1)β)})^{|X|}`.
* padding: adding dummy points (in no edge) changes neither `P(X_p ⊇ edge)`, nor boundedness,
  nor `q`-smallness.
-/

open Finset
open scoped Classical

namespace ParkPham

variable {α : Type}

/-- Uniform bound. -/
theorem uniform_bound [Fintype α] (hP : BellProp4) (β q : ℝ) (hβ : 0 < β) (hq : 0 < q)
    (ℓ : ℕ) (sched : List Stage) (hch : IsChain ℓ sched) (hok : ∀ s ∈ sched, StageOK β q s)
    (hC1 : BudgetCondition sched) (H : Finset (Finset α)) (hB : IsBounded ℓ H)
    (hH : ¬ IsQSmall q H) (N : ℕ) :
    1 - Mfac β sched * (2 : ℝ) ^ (-((N : ℝ) / (q * Fintype.card α + 1) / β))
      ≤ Qp H univ N := by
  have hchOK : ChainOK sched := Or.inr (by
    cases sched with
    | nil => exact absurd hch (by simp [IsChain])
    | cons s rest =>
      have : s.top = ℓ := by
        cases rest with
        | nil => exact hch.1
        | cons t r => exact hch.1
      simpa [curTop, this] using hch)
  have htop : curTop sched = ℓ := by
    cases sched with
    | nil => exact absurd hch (by simp [IsChain])
    | cons s rest =>
      cases rest with
      | nil => exact hch.1
      | cons t r => exact hch.1
  have h1 := Qp_ge hP β q hβ hq H hH _ N sched univ H ∅ rfl hok hchOK (fun S _ => subset_univ S)
    (htop ▸ hB)
    ⟨fun S hS => Or.inr ⟨S, hS, le_rfl⟩, fun R hR => ⟨R, hR, by simp⟩,
      by unfold BudgetCondition at hC1; simpa [weight] using hC1⟩
  have h2 := failProb_le hP β q hβ hq _ N sched univ H rfl hok hchOK (fun S _ => subset_univ S)
    (htop ▸ hB)
  linarith

/-- Splitting the sum over all subsets by cardinality. -/
lemma prob_eq_mixture [Fintype α] (p : ℝ) (H : Finset (Finset α)) :
    probContainsEdge p H = ∑ k ∈ range (Fintype.card α + 1),
      ((Fintype.card α).choose k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card α - k) * Qp H univ k := by
  rw [probContainsEdge]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Finset α)))
    (t := range (Fintype.card α + 1)) (g := Finset.card)
    (fun Y _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ Y)))]
  apply sum_congr rfl
  intro k hk
  rw [show (univ : Finset (Finset α)).filter (fun Y => Y.card = k)
      = (univ : Finset α).powersetCard k by rw [powersetCard_eq_filter, powerset_univ]]
  have hkn : k ≤ Fintype.card α := Nat.lt_succ_iff.mp (mem_range.mp hk)
  unfold Qp avg
  rw [min_eq_left (by rw [card_univ]; exact hkn), card_powersetCard, card_univ]
  have hc : ((Fintype.card α).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkn).ne'
  have hrhs : ((Fintype.card α).choose k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card α - k) *
      ((∑ Z ∈ (univ : Finset α).powersetCard k,
        if ∃ S ∈ H, S ⊆ (univ : Finset α)ᶜ ∪ Z then (1 : ℝ) else 0) /
        ((Fintype.card α).choose k : ℝ))
      = p ^ k * (1 - p) ^ (Fintype.card α - k) * ∑ Z ∈ (univ : Finset α).powersetCard k,
        if ∃ S ∈ H, S ⊆ Z then (1 : ℝ) else 0 := by
    simp only [compl_univ, empty_union]
    field_simp
  rw [hrhs, mul_sum]
  apply sum_congr rfl
  intro Y hY
  rw [(mem_powersetCard.mp hY).2]
  split_ifs <;> ring

/-- Binomial mixture of the uniform bound. -/
theorem binom_bound [Fintype α] (hP : BellProp4) (β q : ℝ) (hβ : 0 < β) (hq : 0 < q)
    (ℓ : ℕ) (sched : List Stage) (hch : IsChain ℓ sched) (hok : ∀ s ∈ sched, StageOK β q s)
    (hC1 : BudgetCondition sched) (H : Finset (Finset α)) (hB : IsBounded ℓ H)
    (hH : ¬ IsQSmall q H) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - Mfac β sched * (1 - p + p * (2 : ℝ) ^ (-(1 / (q * Fintype.card α + 1) / β))) ^
      Fintype.card α ≤ probContainsEdge p H := by
  set n := Fintype.card α
  set r : ℝ := (2 : ℝ) ^ (-(1 / (q * n + 1) / β))
  set M := Mfac β sched
  have hr : ∀ k : ℕ, (2 : ℝ) ^ (-((k : ℝ) / (q * n + 1) / β)) = r ^ k := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [prob_eq_mixture]
  have hb : ∀ k ∈ range (n + 1), 0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
    intro k _; have : 0 ≤ 1 - p := by linarith
    positivity
  have hsum1 : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) = 1 := by
    have := (add_pow p (1 - p) n).symm
    rw [show p + (1 - p) = 1 by ring, one_pow] at this
    have h2 : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
        = ∑ m ∈ range (n + 1), p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ) :=
      sum_congr rfl (fun k _ => by ring)
    rw [h2, this]
  have hsumr : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * r ^ k
      = (1 - p + p * r) ^ n := by
    rw [show 1 - p + p * r = p * r + (1 - p) by ring, add_pow]
    apply sum_congr rfl; intro k _; rw [mul_pow]; ring
  calc 1 - M * (1 - p + p * r) ^ n
      = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (1 - M * r ^ k) := by
        rw [← hsumr, mul_sum]
        simp_rw [mul_sub, mul_one]
        rw [sum_sub_distrib, hsum1]
        congr 1; apply sum_congr rfl; intro k _; ring
    _ ≤ ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * Qp H univ k := by
        apply sum_le_sum; intro k hk
        apply mul_le_mul_of_nonneg_left _ (hb k hk)
        rw [← hr k]
        exact uniform_bound hP β q hβ hq ℓ sched hch hok hC1 H hB hH k

/-! ## Padding with dummy points -/

/-- `H` viewed on the ground set `α ⊕ Fin D` (`D` dummy points, in no edge). -/
noncomputable def liftH (D : ℕ) (H : Finset (Finset α)) : Finset (Finset (α ⊕ Fin D)) :=
  H.image fun S => S.map Function.Embedding.inl

lemma liftH_bounded (D ℓ : ℕ) (H : Finset (Finset α)) (hB : IsBounded ℓ H) :
    IsBounded ℓ (liftH D H) := by
  intro S' hS'
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'
  rw [card_map]; exact hB S hS

lemma liftH_not_small (D : ℕ) (q : ℝ) (hq : 0 ≤ q) (H : Finset (Finset α))
    (hH : ¬ IsQSmall q H) : ¬ IsQSmall q (liftH D H) := by
  rintro ⟨G', hG', hw⟩
  apply hH
  refine ⟨(G'.filter fun R => R.toRight = ∅).image Finset.toLeft, ?_, ?_⟩
  · intro S hS
    obtain ⟨R', hR', hsub⟩ := hG' (S.map Function.Embedding.inl) (mem_image_of_mem _ hS)
    rw [subset_map_inl] at hsub
    exact ⟨R'.toLeft, mem_image_of_mem _ (mem_filter.mpr ⟨hR', hsub.2⟩), hsub.1⟩
  · calc ∑ R ∈ (G'.filter fun R => R.toRight = ∅).image Finset.toLeft, q ^ R.card
        ≤ ∑ R' ∈ G'.filter (fun R => R.toRight = ∅), q ^ R'.toLeft.card :=
          sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = ∑ R' ∈ G'.filter (fun R => R.toRight = ∅), q ^ R'.card := by
          apply sum_congr rfl; intro R' hR'
          have h := card_toLeft_add_card_toRight (u := R')
          rw [(mem_filter.mp hR').2, card_empty, add_zero] at h
          rw [h]
      _ ≤ ∑ R' ∈ G', q ^ R'.card :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ 1 / 2 := hw

lemma prob_liftH [Fintype α] (D : ℕ) (p : ℝ) (H : Finset (Finset α)) :
    probContainsEdge p (liftH D H) = probContainsEdge p H := by
  unfold probContainsEdge
  rw [Fintype.sum_equiv (Finset.sumEquiv (α := α) (β := Fin D)).toEquiv _
    (fun AB => if ∃ S ∈ liftH D H, S ⊆ AB.1.disjSum AB.2 then
      p ^ (AB.1.disjSum AB.2).card * (1 - p) ^ (Fintype.card (α ⊕ Fin D) -
        (AB.1.disjSum AB.2).card) else 0)
    (fun Y => by simp [Finset.sumEquiv, toLeft_disjSum_toRight])]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro A _
  have hc : ∀ B : Finset (Fin D), (∃ S ∈ liftH D H, S ⊆ A.disjSum B) ↔ ∃ S ∈ H, S ⊆ A := by
    intro B
    constructor
    · rintro ⟨S', hS', hsub⟩
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'
      rw [map_inl_subset_iff_subset_toLeft, toLeft_disjSum] at hsub
      exact ⟨S, hS, hsub⟩
    · rintro ⟨S, hS, hsub⟩
      refine ⟨_, mem_image_of_mem _ hS, ?_⟩
      rw [map_inl_subset_iff_subset_toLeft, toLeft_disjSum]; exact hsub
  simp only [hc]
  split_ifs with h
  · have hA : A.card ≤ Fintype.card α := card_le_univ A
    have hw : ∀ B : Finset (Fin D),
        p ^ (A.disjSum B).card * (1 - p) ^ (Fintype.card (α ⊕ Fin D) - (A.disjSum B).card)
        = (p ^ A.card * (1 - p) ^ (Fintype.card α - A.card)) *
          (p ^ B.card * (1 - p) ^ (Fintype.card (Fin D) - B.card)) := by
      intro B
      have hB : B.card ≤ Fintype.card (Fin D) := card_le_univ B
      rw [card_disjSum, Fintype.card_sum, pow_add,
        show Fintype.card α + Fintype.card (Fin D) - (A.card + B.card)
          = (Fintype.card α - A.card) + (Fintype.card (Fin D) - B.card) by omega, pow_add]
      ring
    simp_rw [hw]
    rw [← mul_sum]
    rw [sum_weights (Fin D) p, mul_one]
  · simp

end ParkPham
