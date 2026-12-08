import ParkPham.Retry

/-!
# The certificate argument and the coupling with a uniform random set

* `sum_chunk` / `Qp_step`: a uniform `w`-subset `W` of `Y` followed by a uniform `(M−w)`-subset of
  `Y ∖ W` is a uniform `M`-subset of `Y` (double counting).  This is the coupling "rounds take the
  next elements of a uniformly random ordering", for adaptive round sizes.
* `Qp_ge`: Bell's certificate argument.  Along the process, every edge of `H` contains a cleared
  fragment or a current edge; every current edge `R` comes from an edge `S'` of `H` with
  `S' ⊆ (used elements) ∪ R`; and the cleared weight plus the remaining budget is `≤ 1/2`.  If all
  stages finish, the current hypergraph is `{∅}` (else `H` is `q`-small), so an edge of `H` is
  inside the used elements.  Hence a uniform `N`-subset contains an edge with probability
  `≥ 1 − failProb`.
-/

open Finset
open scoped Classical

namespace ParkPham

variable {α : Type}

/-! ## Chunking -/

lemma sum_chunk (Y : Finset α) (w k : ℕ) (f : Finset α → ℝ) :
    ∑ W ∈ Y.powersetCard w, ∑ V ∈ (Y \ W).powersetCard k, f (W ∪ V)
      = ((w + k).choose w : ℝ) * ∑ Z ∈ Y.powersetCard (w + k), f Z := by
  have h1 : ((w + k).choose w : ℝ) * ∑ Z ∈ Y.powersetCard (w + k), f Z
      = ∑ Z ∈ Y.powersetCard (w + k), ∑ _W ∈ Z.powersetCard w, f Z := by
    rw [mul_sum]
    apply sum_congr rfl
    intro Z hZ
    rw [sum_const, card_powersetCard, (mem_powersetCard.mp hZ).2, nsmul_eq_mul]
  rw [h1]
  symm
  rw [Finset.sum_comm' (t' := Y.powersetCard w)
    (s' := fun W => (Y.powersetCard (w + k)).filter (fun Z => W ⊆ Z))]
  · apply sum_congr rfl
    intro W hW
    obtain ⟨hWY, hWc⟩ := mem_powersetCard.mp hW
    apply Finset.sum_nbij' (fun Z => Z \ W) (fun V => W ∪ V)
    · intro Z hZ
      rw [mem_filter, mem_powersetCard] at hZ
      obtain ⟨⟨hZY, hZc⟩, hWZ⟩ := hZ
      rw [mem_powersetCard]
      refine ⟨sdiff_subset_sdiff hZY le_rfl, ?_⟩
      rw [card_sdiff_of_subset hWZ, hZc, hWc]; omega
    · intro V hV
      obtain ⟨hVY, hVc⟩ := mem_powersetCard.mp hV
      have hdisj : Disjoint W V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab
        subst hab; exact (mem_sdiff.mp (hVY hb)).2 ha
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨union_subset hWY (hVY.trans sdiff_subset), ?_⟩, subset_union_left⟩
      rw [card_union_of_disjoint hdisj, hWc, hVc]
    · intro Z hZ
      rw [mem_filter] at hZ
      exact union_sdiff_of_subset hZ.2
    · intro V hV
      obtain ⟨hVY, _⟩ := mem_powersetCard.mp hV
      ext x; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd h hx
        · exact h
      · intro h; exact ⟨Or.inr h, (mem_sdiff.mp (hVY h)).2⟩
    · intro Z hZ
      rw [mem_filter] at hZ
      simp only [union_sdiff_of_subset hZ.2]
  · intro Z W
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨⟨hZY, hZc⟩, hWZ, hWc⟩
      exact ⟨⟨⟨hZY, hZc⟩, hWZ⟩, hWZ.trans hZY, hWc⟩
    · rintro ⟨⟨⟨hZY, hZc⟩, hWZ⟩, _, hWc⟩
      exact ⟨⟨hZY, hZc⟩, hWZ, hWc⟩

lemma avg_chunk (Y : Finset α) (w M : ℕ) (hwM : w ≤ M) (hM : M ≤ Y.card) (f : Finset α → ℝ) :
    avg (Y.powersetCard M) f
      = avg (Y.powersetCard w) (fun W => avg ((Y \ W).powersetCard (M - w)) (fun V => f (W ∪ V))) := by
  unfold avg
  have hcardW : ∀ W ∈ Y.powersetCard w, ((Y \ W).powersetCard (M - w)).card
      = (Y.card - w).choose (M - w) := by
    intro W hW
    obtain ⟨hWY, hWc⟩ := mem_powersetCard.mp hW
    rw [card_powersetCard, card_sdiff_of_subset hWY, hWc]
  have hrw : ∑ W ∈ Y.powersetCard w,
      (∑ V ∈ (Y \ W).powersetCard (M - w), f (W ∪ V)) / (((Y \ W).powersetCard (M - w)).card : ℝ)
      = ∑ W ∈ Y.powersetCard w,
      (∑ V ∈ (Y \ W).powersetCard (M - w), f (W ∪ V)) / ((Y.card - w).choose (M - w) : ℝ) :=
    sum_congr rfl (fun W hW => by rw [hcardW W hW])
  rw [hrw, ← sum_div, div_div]
  have := sum_chunk Y w (M - w) f
  rw [show w + (M - w) = M by omega] at this
  rw [this, card_powersetCard, card_powersetCard]
  have hch : (Y.card.choose M : ℝ) * (M.choose w : ℝ)
      = (Y.card.choose w : ℝ) * ((Y.card - w).choose (M - w) : ℝ) := by
    exact_mod_cast Nat.choose_mul hwM
  have hpos1 : (0 : ℝ) < Y.card.choose M := by exact_mod_cast Nat.choose_pos hM
  have hpos2 : (0 : ℝ) < M.choose w := by exact_mod_cast Nat.choose_pos hwM
  rw [mul_comm ((((Y.card - w).choose (M - w) : ℕ)) : ℝ), ← hch]
  field_simp

lemma avg_congr {β : Type} (s : Finset β) {f g : β → ℝ} (h : ∀ x ∈ s, f x = g x) :
    avg s f = avg s g := by
  unfold avg; rw [sum_congr rfl h]

/-! ## The uniform random set -/

/-- `Qp H Y N`: probability that `(X ∖ Y) ∪ Z` contains an edge of `H`, for `Z` a uniform subset
of `Y` of size `min N |Y|`. -/
noncomputable def Qp [Fintype α] (H : Finset (Finset α)) (Y : Finset α) (N : ℕ) : ℝ :=
  avg (Y.powersetCard (min N Y.card)) fun Z => if ∃ S ∈ H, S ⊆ Yᶜ ∪ Z then 1 else 0

lemma Qp_nonneg [Fintype α] (H : Finset (Finset α)) (Y : Finset α) (N : ℕ) : 0 ≤ Qp H Y N :=
  avg_nonneg _ (fun _ _ => by split_ifs <;> norm_num)

lemma Qp_step [Fintype α] (H : Finset (Finset α)) (Y : Finset α) (N w : ℕ) (hwN : w ≤ N)
    (hwY : w ≤ Y.card) :
    Qp H Y N = avg (Y.powersetCard w) (fun W => Qp H (Y \ W) (N - w)) := by
  unfold Qp
  rw [avg_chunk Y w (min N Y.card) (le_min hwN hwY) (min_le_right _ _)]
  apply avg_congr
  intro W hW
  obtain ⟨hWY, hWc⟩ := mem_powersetCard.mp hW
  have hc : (Y \ W).card = Y.card - w := by rw [card_sdiff_of_subset hWY, hWc]
  have hmin : min (N - w) (Y \ W).card = min N Y.card - w := by rw [hc]; omega
  rw [hmin]
  apply avg_congr
  intro V _
  have : (Y \ W)ᶜ ∪ V = Yᶜ ∪ (W ∪ V) := by
    ext x; simp only [mem_union, mem_compl, mem_sdiff]
    constructor
    · rintro (h | h)
      · by_cases hx : x ∈ Y
        · exact Or.inr (Or.inl (by tauto))
        · exact Or.inl hx
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (fun h' => h h'.1)
      · exact Or.inl (fun h' => h'.2 h)
      · exact Or.inr h
  rw [this]

/-! ## The certificate invariant -/

/-- Weight `∑ q^{|R|}`. -/
noncomputable def weight (q : ℝ) (C : Finset (Finset α)) : ℝ := ∑ R ∈ C, q ^ R.card

/-- Bell's certificate invariant. -/
def CertInv [Fintype α] (q : ℝ) (H : Finset (Finset α)) (rest : List Stage) (Y : Finset α)
    (K C : Finset (Finset α)) : Prop :=
  (∀ S ∈ H, (∃ R ∈ C, R ⊆ S) ∨ (∃ R ∈ K, R ⊆ S)) ∧
  (∀ R ∈ K, ∃ S' ∈ H, S' ⊆ Yᶜ ∪ R) ∧
  weight q C + (rest.map fun s => s.m * s.B).sum ≤ 1 / 2

lemma weight_union_le (q : ℝ) (hq : 0 ≤ q) (C D : Finset (Finset α)) :
    weight q (C ∪ D) ≤ weight q C + weight q D := by
  unfold weight
  have := Finset.sum_union_inter (s₁ := C) (s₂ := D) (f := fun R => q ^ R.card)
  have h0 : 0 ≤ ∑ R ∈ C ∩ D, q ^ R.card := sum_nonneg (fun _ _ => by positivity)
  linarith

lemma compl_sub_aux [Fintype α] (Y W R : Finset α) (S' : Finset α) (h : S' ⊆ Yᶜ ∪ R) :
    S' ⊆ (Y \ W)ᶜ ∪ (R \ W) := by
  intro x hx
  have := h hx
  simp only [mem_union, mem_compl, mem_sdiff] at this ⊢
  by_cases hW : x ∈ W
  · exact Or.inl (fun h' => h'.2 hW)
  · rcases this with h1 | h1
    · exact Or.inl (fun h' => h1 h'.1)
    · exact Or.inr ⟨h1, hW⟩

/-- **Certificate + coupling.** -/
theorem Qp_ge [Fintype α] (hP : BellProp4) (β q : ℝ) (hβ : 0 < β) (hq : 0 < q)
    (H : Finset (Finset α)) (hH : ¬ IsQSmall q H) :
    ∀ (n : ℕ) (N : ℕ) (rest : List Stage) (Y : Finset α) (K C : Finset (Finset α)),
      N + rest.length = n →
      (∀ s ∈ rest, StageOK β q s) → ChainOK rest → (∀ S ∈ K, S ⊆ Y) →
      IsBounded (curTop rest) K → CertInv q H rest Y K C →
      1 - failProb q rest Y K N ≤ Qp H Y N := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N rest Y K C hn hok hch hKY hKb hinv
  obtain ⟨ha, hb, hc⟩ := hinv
  cases rest with
  | nil =>
    rw [failProb_nil, sub_zero]
    -- `K ⊆ {∅}`; `K = ∅` would make `H` `q`-small
    have hKe : ∅ ∈ K := by
      by_contra hne
      apply hH
      refine ⟨C, ?_, by simpa [weight] using hc⟩
      intro S hS
      rcases ha S hS with h | ⟨R, hR, _⟩
      · exact h
      · exfalso
        have : R.card ≤ 0 := hKb R hR
        rw [Nat.le_zero, card_eq_zero] at this
        exact hne (this ▸ hR)
    obtain ⟨S', hS'H, hS'⟩ := hb ∅ hKe
    have hne : (Y.powersetCard (min N Y.card)).Nonempty :=
      powersetCard_nonempty.mpr (min_le_right _ _)
    unfold Qp
    have : ∀ Z ∈ Y.powersetCard (min N Y.card),
        (if ∃ S ∈ H, S ⊆ Yᶜ ∪ Z then (1 : ℝ) else 0) = 1 := by
      intro Z _
      rw [if_pos ⟨S', hS'H, hS'.trans (by simp)⟩]
    rw [show avg (Y.powersetCard (min N Y.card))
        (fun Z => if ∃ S ∈ H, S ⊆ Yᶜ ∪ Z then (1 : ℝ) else 0)
        = avg (Y.powersetCard (min N Y.card)) (fun _ => (1 : ℝ)) from by
          unfold avg; congr 1; exact sum_congr rfl this]
    rw [avg_const hne]
  | cons s rest =>
  obtain ⟨hL, hm, hC2, hLq⟩ := hok s (by simp)
  have hok' : ∀ t ∈ rest, StageOK β q t := fun t ht => hok t (by simp [ht])
  obtain ⟨hch', hnext, hnt⟩ := chainOK_tail hch
  have hKb' : IsBounded s.top K := by simpa [curTop] using hKb
  rw [failProb_cons]
  set w := roundSize s q Y with hw
  by_cases hNw : N < w
  · rw [if_pos hNw]; simp only [sub_self]; exact Qp_nonneg H Y N
  rw [if_neg hNw]
  push_neg at hNw
  have hwY : w ≤ Y.card := roundSize_le_card s q Y hq.le (by linarith) hLq
  have hYw : (Y.powersetCard w).Nonempty := powersetCard_nonempty.mpr hwY
  rw [Qp_step H Y N w hNw hwY, ← avg_const_sub hYw]
  apply avg_le_avg
  intro W hW
  have hWY : W ⊆ Y := (mem_powersetCard.mp hW).1
  split_ifs with hs hw0
  · -- success
    have := ih (N - w + rest.length) (by simp at hn; omega) (N - w) rest (Y \ W)
      (succK s K W) (C ∪ cleared s K W) rfl hok' hch'
      (by
        intro U hU
        obtain ⟨hU1, _⟩ := mem_filter.mp hU
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hU1
        intro x hx
        simp only [frag, mem_sdiff] at hx
        exact mem_sdiff.mpr ⟨hKY _ (pick_mem K W S hS) hx.1, hx.2⟩)
      (by intro U hU; rw [← hnext]; exact (mem_filter.mp hU).2)
      (by
        refine ⟨?_, ?_, ?_⟩
        · intro S hS
          rcases ha S hS with ⟨R, hR, hRS⟩ | ⟨R, hR, hRS⟩
          · exact Or.inl ⟨R, mem_union_left _ hR, hRS⟩
          · have hT : frag K W R ∈ fragments K W := mem_image_of_mem _ hR
            have hTS : frag K W R ⊆ S := (frag_subset K W R hR).trans hRS
            by_cases hsz : (frag K W R).card ≤ s.next
            · exact Or.inr ⟨_, mem_filter.mpr ⟨hT, hsz⟩, hTS⟩
            · refine Or.inl ⟨_, mem_union_right _ (mem_filter.mpr ⟨hT, ?_⟩), hTS⟩
              rw [mem_Ioc]
              exact ⟨by omega, (card_le_card (frag_subset K W R hR)).trans (hKb' R hR)⟩
        · intro U hU
          obtain ⟨hU1, _⟩ := mem_filter.mp hU
          obtain ⟨S, hS, rfl⟩ := mem_image.mp hU1
          obtain ⟨S', hS'H, hS'⟩ := hb _ (pick_mem K W S hS)
          exact ⟨S', hS'H, compl_sub_aux Y W _ S' hS'⟩
        · have h1 := weight_union_le q hq.le C (cleared s K W)
          have h2 : weight q (cleared s K W) ≤ s.m * s.B := hs
          simp only [List.map_cons, List.sum_cons] at hc
          linarith)
    simpa using this
  · -- `w = 0` with a failed round: the bound `1 − 1 = 0` is trivial
    simp only [sub_self]; exact Qp_nonneg H _ _
  · -- failure: retry with `{S ∖ W}`
    have := ih (N - w + (rest.length + 1)) (by simp at hn; omega) (N - w) (s :: rest) (Y \ W)
      (failK K W) C rfl hok hch
      (by
        intro U hU
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hU
        exact sdiff_subset_sdiff (hKY S hS) le_rfl)
      (by
        intro U hU
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hU
        exact (card_le_card sdiff_subset).trans (hKb S hS))
      (by
        refine ⟨?_, ?_, hc⟩
        · intro S hS
          rcases ha S hS with h | ⟨R, hR, hRS⟩
          · exact Or.inl h
          · exact Or.inr ⟨R \ W, mem_image_of_mem _ hR, sdiff_subset.trans hRS⟩
        · intro U hU
          obtain ⟨R, hR, rfl⟩ := mem_image.mp hU
          obtain ⟨S', hS'H, hS'⟩ := hb R hR
          exact ⟨S', hS'H, compl_sub_aux Y W R S' hS'⟩)
    exact this

end ParkPham
