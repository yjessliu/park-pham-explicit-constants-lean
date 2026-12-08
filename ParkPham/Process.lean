import ParkPham.Statement

/-!
# Bell's round process in a finite probability model

The process (Bell §3, with stage-dependent parameters, the entry's master inequality).  A state is: the remaining
ground set `Y`, the current hypergraph `K` (edges ⊆ `Y`), the list `rest` of stages still to do,
and the number `N` of elements still allowed.  A round at stage `s` takes a uniformly random
`W ⊆ Y` of size `w = ⌈L·q·|Y|⌉`.  It *succeeds* if the weight of the cleared fragments (sizes in
`(s.next, s.top]`) is at most `m·B`; then `K` becomes the fragments of size `≤ s.next` and the
process moves to the next stage.  Otherwise `K` becomes `{S ∖ W}` and the stage is retried.

`failProb` is the probability that the process does *not* finish all stages within `N` elements
("uniform given the past" is built in: it is an iterated average over `powersetCard`).
-/

open Finset
open scoped Classical

namespace ParkPham

variable {α : Type}

/-! ## Averages -/

/-- Average of `f` over a finite set. -/
noncomputable def avg {β : Type} (s : Finset β) (f : β → ℝ) : ℝ := (∑ x ∈ s, f x) / s.card

lemma avg_le_avg {β : Type} (s : Finset β) {f g : β → ℝ} (h : ∀ x ∈ s, f x ≤ g x) :
    avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma avg_const {β : Type} {s : Finset β} (hs : s.Nonempty) (c : ℝ) : avg s (fun _ => c) = c := by
  unfold avg
  rw [sum_const, nsmul_eq_mul]
  have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp

lemma avg_add {β : Type} (s : Finset β) (f g : β → ℝ) :
    avg s (fun x => f x + g x) = avg s f + avg s g := by
  unfold avg; rw [sum_add_distrib, add_div]

lemma avg_mul_const {β : Type} (s : Finset β) (f : β → ℝ) (c : ℝ) :
    avg s (fun x => f x * c) = avg s f * c := by
  unfold avg; rw [← sum_mul]; ring

lemma avg_const_sub {β : Type} {s : Finset β} (hs : s.Nonempty) (f : β → ℝ) (c : ℝ) :
    avg s (fun x => c - f x) = c - avg s f := by
  unfold avg
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div]
  have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp

lemma avg_nonneg {β : Type} (s : Finset β) {f : β → ℝ} (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ avg s f :=
  div_nonneg (sum_nonneg h) (by positivity)

/-! ## Fragments with a fixed tie-breaking rule -/

/-- A minimiser `S'` of `|S' ∖ W|` over the edges `S' ∈ K` with `S' ⊆ W ∪ S`. -/
noncomputable def pick (K : Finset (Finset α)) (W S : Finset α) : Finset α :=
  if h : (K.filter fun S' => S' ⊆ W ∪ S).Nonempty then
    (Finset.exists_min_image _ (fun S' => (S' \ W).card) h).choose
  else S

lemma pick_valid (K : Finset (Finset α)) : IsFragmentChoice K (pick K) := by
  intro W S hS
  have hne : (K.filter fun S' => S' ⊆ W ∪ S).Nonempty :=
    ⟨S, mem_filter.mpr ⟨hS, subset_union_right⟩⟩
  have hspec := (Finset.exists_min_image _ (fun S' => (S' \ W).card) hne).choose_spec
  simp only [pick, dif_pos hne]
  obtain ⟨h1, h2⟩ := hspec
  rw [mem_filter] at h1
  refine ⟨h1.1, h1.2, fun S'' hS'' hsub => h2 S'' (mem_filter.mpr ⟨hS'', hsub⟩)⟩

/-- The fragment `T(S,W)`. -/
noncomputable def frag (K : Finset (Finset α)) (W S : Finset α) : Finset α := pick K W S \ W

/-- All fragments `{T(S,W) : S ∈ K}`. -/
noncomputable def fragments (K : Finset (Finset α)) (W : Finset α) : Finset (Finset α) :=
  K.image (frag K W)

lemma frag_subset (K : Finset (Finset α)) (W S : Finset α) (hS : S ∈ K) : frag K W S ⊆ S := by
  obtain ⟨_, h2, _⟩ := pick_valid K W S hS
  intro x hx
  simp only [frag, mem_sdiff] at hx
  have := h2 hx.1
  rw [mem_union] at this
  tauto

lemma pick_mem (K : Finset (Finset α)) (W S : Finset α) (hS : S ∈ K) : pick K W S ∈ K :=
  (pick_valid K W S hS).1

/-! ## One round -/

/-- Round size `⌈L·q·|Y|⌉`. -/
noncomputable def roundSize (s : Stage) (q : ℝ) (Y : Finset α) : ℕ := ⌈s.L * q * Y.card⌉₊

/-- The fragments cleared by stage `s` (sizes in `(s.next, s.top]`). -/
noncomputable def cleared (s : Stage) (K : Finset (Finset α)) (W : Finset α) :
    Finset (Finset α) :=
  (fragments K W).filter fun U => U.card ∈ Ioc s.next s.top

/-- Weight of the cleared fragments. -/
noncomputable def clearedWeight (s : Stage) (q : ℝ) (K : Finset (Finset α)) (W : Finset α) : ℝ :=
  ∑ U ∈ cleared s K W, q ^ U.card

/-- The round succeeds: cleared weight `≤ m·B`. -/
def Succeeds (s : Stage) (q : ℝ) (K : Finset (Finset α)) (W : Finset α) : Prop :=
  clearedWeight s q K W ≤ s.m * s.B

/-- Hypergraph after a successful round: fragments of size `≤ s.next`. -/
noncomputable def succK (s : Stage) (K : Finset (Finset α)) (W : Finset α) : Finset (Finset α) :=
  (fragments K W).filter fun U => U.card ≤ s.next

/-- Hypergraph after a failed round: `{S ∖ W : S ∈ K}`. -/
noncomputable def failK (K : Finset (Finset α)) (W : Finset α) : Finset (Finset α) :=
  K.image fun S => S \ W

/-! ## The process -/

/-- Probability that the process does not finish the stages `rest` within `N` elements. -/
noncomputable def failProb (q : ℝ) : List Stage → Finset α → Finset (Finset α) → ℕ → ℝ
  | [], _, _, _ => 0
  | s :: rest, Y, K, N =>
    if N < roundSize s q Y then 1 else
    avg (Y.powersetCard (roundSize s q Y)) fun W =>
      if Succeeds s q K W then failProb q rest (Y \ W) (succK s K W) (N - roundSize s q Y)
      else if h : roundSize s q Y = 0 then 1
      else failProb q (s :: rest) (Y \ W) (failK K W) (N - roundSize s q Y)
termination_by rest _ _ N => N + rest.length
decreasing_by
  all_goals simp_wf
  all_goals omega

lemma failProb_nil (q : ℝ) (Y : Finset α) (K : Finset (Finset α)) (N : ℕ) :
    failProb q [] Y K N = 0 := by
  rw [failProb]

lemma failProb_cons (q : ℝ) (s : Stage) (rest : List Stage) (Y : Finset α)
    (K : Finset (Finset α)) (N : ℕ) :
    failProb q (s :: rest) Y K N =
      if N < roundSize s q Y then 1 else
      avg (Y.powersetCard (roundSize s q Y)) fun W =>
        if Succeeds s q K W then failProb q rest (Y \ W) (succK s K W) (N - roundSize s q Y)
        else if roundSize s q Y = 0 then 1
        else failProb q (s :: rest) (Y \ W) (failK K W) (N - roundSize s q Y) := by
  rw [failProb]
  simp only [dite_eq_ite]

end ParkPham
