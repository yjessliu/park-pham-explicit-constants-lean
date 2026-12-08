import ParkPham.Statement

/-!
# `ℓ = 1` (tool T8), proved outright

If every edge has at most one element and `H` is not `q`-small, then either `∅ ∈ H` (and `X_p`
always contains an edge) or all edges are singletons `{x}`, `x ∈ U`.  Then `|U|·q > 1/2` (else the
singletons of `U` would witness smallness), and `X_p` misses every edge with probability
`(1−p)^{|U|} ≤ e^{−p|U|} ≤ ε` once `p ≥ 2q·ln(1/ε) = 2·ln 2·q·log₂(1/ε)`.
-/

open Finset
open scoped Classical

namespace ParkPham

/-- The weights `p^{|Y|}(1−p)^{n−|Y|}` sum to `1`. -/
lemma sum_weights (α : Type) [Fintype α] (p : ℝ) :
    ∑ Y : Finset α, p ^ Y.card * (1 - p) ^ (Fintype.card α - Y.card) = 1 := by
  have := Finset.sum_pow_mul_eq_add_pow p (1 - p) (Finset.univ : Finset α)
  rw [Finset.powerset_univ, Finset.card_univ] at this
  rw [this]; simp

/-- The weights of the subsets of `T` sum to `(1−p)^{n−|T|}`. -/
lemma sum_weights_subsets (α : Type) [Fintype α] (p : ℝ) (T : Finset α) :
    ∑ Y ∈ T.powerset, p ^ Y.card * (1 - p) ^ (Fintype.card α - Y.card)
      = (1 - p) ^ (Fintype.card α - T.card) := by
  have hT : T.card ≤ Fintype.card α := Finset.card_le_univ T
  have : ∀ Y ∈ T.powerset, p ^ Y.card * (1 - p) ^ (Fintype.card α - Y.card)
      = (p ^ Y.card * (1 - p) ^ (T.card - Y.card)) * (1 - p) ^ (Fintype.card α - T.card) := by
    intro Y hY
    have hY' : Y.card ≤ T.card := Finset.card_le_card (Finset.mem_powerset.mp hY)
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, Finset.sum_pow_mul_eq_add_pow]
  simp

theorem claimL1 : ClaimL1 := by
  intro α _ H q ε p hB hq hns hε0 hε1 hp hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogε : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  have hp0 : 0 ≤ p := by
    have : 0 ≤ q * (2 * Real.log 2 * Real.logb 2 (1 / ε)) := by
      apply mul_nonneg hq.le
      apply mul_nonneg (by positivity)
      exact Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
    linarith
  by_cases h0 : ∅ ∈ H
  · -- every `Y` contains the edge `∅`
    have : probContainsEdge p H = 1 := by
      have hs : probContainsEdge p H
          = ∑ Y : Finset α, p ^ Y.card * (1 - p) ^ (Fintype.card α - Y.card) := by
        rw [probContainsEdge]
        apply Finset.sum_congr rfl
        intro Y _
        exact if_pos ⟨∅, h0, Finset.empty_subset _⟩
      rw [hs, sum_weights]
    linarith
  · set U : Finset α := H.biUnion id with hU
    -- all edges are singletons
    have hsing : ∀ S ∈ H, ∃ x, S = {x} := by
      intro S hS
      have h1 := hB S hS
      have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => h0 (h ▸ hS))
      exact Finset.card_le_one_iff_subsingleton_coe.mp h1 |> fun _ =>
        Finset.card_eq_one.mp (le_antisymm h1 (Finset.card_pos.mpr hne))
    -- `|U|·q > 1/2`
    have hUq : 1 / 2 < (U.card : ℝ) * q := by
      by_contra hcon
      push_neg at hcon
      apply hns
      refine ⟨U.image (fun x => ({x} : Finset α)), ?_, ?_⟩
      · intro S hS
        obtain ⟨x, rfl⟩ := hsing S hS
        refine ⟨{x}, Finset.mem_image.mpr ⟨x, ?_, rfl⟩, le_rfl⟩
        rw [hU, Finset.mem_biUnion]; exact ⟨{x}, hS, by simp⟩
      · calc ∑ R ∈ U.image (fun x => ({x} : Finset α)), q ^ R.card
            = ∑ R ∈ U.image (fun x => ({x} : Finset α)), q := by
              apply Finset.sum_congr rfl; intro R hR
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hR; simp
          _ = ((U.image (fun x => ({x} : Finset α))).card : ℝ) * q := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (U.card : ℝ) * q := by
              apply mul_le_mul_of_nonneg_right _ hq.le
              exact_mod_cast Finset.card_image_le
          _ ≤ 1 / 2 := hcon
    -- `Y` contains an edge iff it meets `U`
    have hiff : ∀ Y : Finset α, (∃ S ∈ H, S ⊆ Y) ↔ ¬ Y ⊆ Uᶜ := by
      intro Y
      constructor
      · rintro ⟨S, hS, hSY⟩ hYU
        obtain ⟨x, rfl⟩ := hsing S hS
        have hx : x ∈ U := by rw [hU, Finset.mem_biUnion]; exact ⟨{x}, hS, by simp⟩
        have := hYU (hSY (Finset.mem_singleton_self x))
        simp at this; exact this hx
      · intro h
        rw [Finset.not_subset] at h
        obtain ⟨x, hxY, hxU⟩ := h
        simp only [Finset.mem_compl, not_not] at hxU
        rw [hU, Finset.mem_biUnion] at hxU
        obtain ⟨S, hS, hxS⟩ := hxU
        obtain ⟨y, rfl⟩ := hsing S hS
        simp only [id, Finset.mem_singleton] at hxS
        subst hxS
        exact ⟨{x}, hS, by simpa using hxY⟩
    -- probability of missing all edges
    have hmiss : probContainsEdge p H = 1 - (1 - p) ^ U.card := by
      have hsplit : ∀ Y : Finset α,
          (if ∃ S ∈ H, S ⊆ Y then p ^ Y.card * (1 - p) ^ (Fintype.card α - Y.card) else 0)
          = p ^ Y.card * (1 - p) ^ (Fintype.card α - Y.card)
            - (if Y ∈ Uᶜ.powerset then p ^ Y.card * (1 - p) ^ (Fintype.card α - Y.card)
               else 0) := by
        intro Y
        by_cases h : Y ⊆ Uᶜ
        · have h1 : ¬ ∃ S ∈ H, S ⊆ Y := fun hh => (hiff Y).mp hh h
          have h2 : Y ∈ Uᶜ.powerset := Finset.mem_powerset.mpr h
          rw [if_neg h1, if_pos h2]; ring
        · rw [if_pos ((hiff Y).mpr h), if_neg (fun h2 => h (Finset.mem_powerset.mp h2))]; ring
      rw [probContainsEdge, Finset.sum_congr rfl (fun Y _ => hsplit Y), Finset.sum_sub_distrib,
        sum_weights, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        sum_weights_subsets, Finset.card_compl]
      congr 2
      have := Finset.card_le_univ U
      omega
    -- `(1−p)^{|U|} ≤ e^{−p|U|} ≤ ε`
    have hpU : Real.log (1 / ε) ≤ p * U.card := by
      have hp' : 2 * q * Real.log (1 / ε) ≤ p := by
        have : 2 * Real.log 2 * Real.logb 2 (1 / ε) = 2 * Real.log (1 / ε) := by
          rw [Real.logb]; field_simp
        rw [this] at hp; linarith
      have hUq' : 1 < 2 * q * U.card := by linarith
      calc Real.log (1 / ε) = Real.log (1 / ε) * 1 := by ring
        _ ≤ Real.log (1 / ε) * (2 * q * U.card) := by gcongr
        _ = 2 * q * Real.log (1 / ε) * U.card := by ring
        _ ≤ p * U.card := by gcongr
    have hexp : (1 - p) ^ U.card ≤ ε := by
      calc (1 - p) ^ U.card ≤ (Real.exp (-p)) ^ U.card := by
            apply pow_le_pow_left₀ (by linarith)
            have := Real.add_one_le_exp (-p); linarith
        _ = Real.exp (-(p * U.card)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-Real.log (1 / ε)) := by gcongr
        _ = ε := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    rw [hmiss]; linarith

end ParkPham
