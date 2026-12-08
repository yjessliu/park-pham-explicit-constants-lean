import ParkPham.Round

/-!
# Retries: the exponential bound on the number of elements used (the new step of T2)

With `y = 2^{L/β}` and `M(rest) = ∏_{s ∈ rest} y_s·(1 − 1/m_s)/(1 − y_s/m_s)`, the process
fails to finish within `N` elements with probability at most `M(rest)·2^{−N/(u·β)}`, where
`u = q·|X| + 1` (a round of stage `s` uses `⌈L·q·|Y|⌉ ≤ L·u` elements).

This is the exponential-moment (MGF) bound for the geometric number of retries per stage,
proved here by induction on the element budget: one round costs a factor `2^{L/β} = y`, and
fails with probability `θ < 1/m`, so `y·((1−θ)·M(rest) + θ·M) ≤ M`.
-/

open Finset
open scoped Classical

namespace ParkPham

variable {α : Type}

/-- The per-stage factor `y·(1 − 1/m)/(1 − y/m)`, `y = 2^{L/β}`. -/
noncomputable def stageFactor (β : ℝ) (s : Stage) : ℝ :=
  (2 : ℝ) ^ (s.L / β) * (1 - 1 / s.m) / (1 - (2 : ℝ) ^ (s.L / β) / s.m)

/-- `M(rest) = ∏ stageFactor`. -/
noncomputable def Mfac (β : ℝ) (rest : List Stage) : ℝ := (rest.map (stageFactor β)).prod

/-- Top size of the current stage (`0` when all stages are done). -/
def curTop : List Stage → ℕ
  | [] => 0
  | s :: _ => s.top

/-- The remaining stages form a chain from the current top (or are empty). -/
def ChainOK (rest : List Stage) : Prop := rest = [] ∨ IsChain (curTop rest) rest

/-- Per-stage numerical conditions. -/
def StageOK (β q : ℝ) (s : Stage) : Prop :=
  1 < s.L ∧ 1 < s.m ∧ (2 : ℝ) ^ (s.L / β) < s.m ∧ s.L * q ≤ 1

lemma chainOK_tail {s : Stage} {rest : List Stage} (h : ChainOK (s :: rest)) :
    ChainOK rest ∧ s.next = curTop rest ∧ s.next < s.top := by
  rcases h with h | h
  · simp at h
  · cases rest with
    | nil =>
      obtain ⟨_, h1, h2⟩ := h
      exact ⟨Or.inl rfl, by simp [curTop, h2], by omega⟩
    | cons t rest' =>
      obtain ⟨_, h1, h2, h3⟩ := h
      exact ⟨Or.inr (by simpa [curTop] using h3), by simp [curTop, h2], h1⟩

lemma y_ge_one (β : ℝ) (s : Stage) (hβ : 0 < β) (hL : 0 ≤ s.L) : 1 ≤ (2 : ℝ) ^ (s.L / β) :=
  Real.one_le_rpow (by norm_num) (div_nonneg hL hβ.le)

lemma stageFactor_ge (β : ℝ) (s : Stage) (hβ : 0 < β) (hs : StageOK β 0 s ∨ True)
    (hL : 1 < s.L) (hm : 1 < s.m) (hC2 : (2 : ℝ) ^ (s.L / β) < s.m) :
    (2 : ℝ) ^ (s.L / β) ≤ stageFactor β s := by
  unfold stageFactor
  have hy := y_ge_one β s hβ (by linarith)
  set y := (2 : ℝ) ^ (s.L / β)
  have h1 : 0 < 1 - y / s.m := by rw [sub_pos, div_lt_one (by linarith)]; exact hC2
  rw [le_div_iff₀ h1]
  have : y / s.m ≥ 1 / s.m := div_le_div_of_nonneg_right hy (by linarith)
  have hy0 : 0 ≤ y := by positivity
  nlinarith

lemma Mfac_ge_one (β q : ℝ) (hβ : 0 < β) :
    ∀ rest : List Stage, (∀ s ∈ rest, StageOK β q s) → 1 ≤ Mfac β rest := by
  intro rest
  induction rest with
  | nil => intro _; simp [Mfac]
  | cons s rest ih =>
    intro h
    have hs := h s (by simp)
    have ih' := ih (fun t ht => h t (by simp [ht]))
    have hf := stageFactor_ge β s hβ (Or.inr trivial) hs.1 hs.2.1 hs.2.2.1
    have hy := y_ge_one β s hβ (by linarith [hs.1])
    simp only [Mfac, List.map_cons, List.prod_cons] at ih' ⊢
    nlinarith

lemma Mfac_cons (β : ℝ) (s : Stage) (rest : List Stage) :
    Mfac β (s :: rest) = stageFactor β s * Mfac β rest := by
  simp [Mfac]

/-- **Retry bound.** -/
theorem failProb_le [Fintype α] (hP : BellProp4) (β q : ℝ) (hβ : 0 < β) (hq : 0 < q) :
    ∀ (n : ℕ) (N : ℕ) (rest : List Stage) (Y : Finset α) (K : Finset (Finset α)),
      N + rest.length = n →
      (∀ s ∈ rest, StageOK β q s) → ChainOK rest → (∀ S ∈ K, S ⊆ Y) →
      IsBounded (curTop rest) K →
      failProb q rest Y K N ≤
        Mfac β rest * (2 : ℝ) ^ (-((N : ℝ) / (q * Fintype.card α + 1) / β)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N rest Y K hn hok hch hKY hKb
  set u : ℝ := q * Fintype.card α + 1 with hu
  have hu0 : 0 < u := by positivity
  cases rest with
  | nil => rw [failProb_nil]; simp [Mfac]; positivity
  | cons s rest =>
  obtain ⟨hL, hm, hC2, hLq⟩ := hok s (by simp)
  have hok' : ∀ t ∈ rest, StageOK β q t := fun t ht => hok t (by simp [ht])
  obtain ⟨hch', hnext, hnt⟩ := chainOK_tail hch
  have hM' := Mfac_ge_one β q hβ rest hok'
  have hfac := stageFactor_ge β s hβ (Or.inr trivial) hL hm hC2
  have hy1 := y_ge_one β s hβ (by linarith)
  rw [Mfac_cons]
  set y := (2 : ℝ) ^ (s.L / β) with hy
  set M' := Mfac β rest
  set F := stageFactor β s
  set w := roundSize s q Y with hw
  -- `w ≤ L·u`
  have hwLu : (w : ℝ) ≤ s.L * u := by
    have h1 := roundSize_le s q Y hq.le (by linarith)
    have h2 : (Y.card : ℝ) ≤ Fintype.card α := by exact_mod_cast card_le_univ Y
    have h3 : s.L * q * Y.card ≤ s.L * q * Fintype.card α :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : s.L * q * Fintype.card α + 1 ≤ s.L * u := by
      rw [hu]; nlinarith
    linarith
  have hpow_w : (2 : ℝ) ^ ((w : ℝ) / u / β) ≤ y := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [div_div, div_le_div_iff₀ (by positivity) hβ]
    nlinarith
  rw [failProb_cons]
  by_cases hNw : N < roundSize s q Y
  · -- not enough elements left: bound `1`
    rw [if_pos hNw]
    have : (2 : ℝ) ^ ((N : ℝ) / u / β) ≤ y := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [div_div, div_le_div_iff₀ (by positivity) hβ]
      have : (N : ℝ) ≤ w := by exact_mod_cast hNw.le
      nlinarith
    rw [Real.rpow_neg (by norm_num)]
    rw [le_mul_inv_iff₀ (by positivity)]
    nlinarith
  · rw [if_neg hNw]
    push_neg at hNw
    have hYw : Y.powersetCard w |>.Nonempty :=
      powersetCard_nonempty.mpr (roundSize_le_card s q Y hq.le (by linarith) hLq)
    set E : ℝ := (2 : ℝ) ^ (-(((N - w : ℕ) : ℝ) / u / β)) with hE
    have hE0 : 0 ≤ E := by positivity
    -- pointwise bound
    have hpt : ∀ W ∈ Y.powersetCard w,
        (if Succeeds s q K W then failProb q rest (Y \ W) (succK s K W) (N - w)
          else if w = 0 then 1
          else failProb q (s :: rest) (Y \ W) (failK K W) (N - w))
        ≤ M' * E + (if Succeeds s q K W then 0 else 1) * ((F * M' - M') * E) := by
      intro W hW
      have hWY : W ⊆ Y := (mem_powersetCard.mp hW).1
      split_ifs with hs hw0
      · -- success: next stage
        have := ih (N - w + rest.length) (by simp at hn; omega) (N - w) rest (Y \ W)
          (succK s K W) rfl hok' hch'
          (by
            intro U hU
            obtain ⟨hU1, _⟩ := mem_filter.mp hU
            obtain ⟨S, hS, rfl⟩ := mem_image.mp hU1
            intro x hx
            simp only [frag, mem_sdiff] at hx
            exact mem_sdiff.mpr ⟨hKY _ (pick_mem K W S hS) hx.1, hx.2⟩)
          (by
            intro U hU
            rw [← hnext]; exact (mem_filter.mp hU).2)
        simpa using this
      · -- `w = 0` forces `Y = ∅`, where every round succeeds
        exfalso
        have hY0 : Y = ∅ := by
          have : s.L * q * Y.card ≤ 0 := by
            have h0 : s.L * q * Y.card ≤ (w : ℝ) := Nat.le_ceil _
            rw [hw0] at h0; simpa using h0
          have hc : (Y.card : ℝ) ≤ 0 := by
            by_contra hc; push_neg at hc
            have : 0 < s.L * q * Y.card := by positivity
            linarith
          exact card_eq_zero.mp (by exact_mod_cast le_antisymm hc (by positivity))
        subst hY0
        exact hs (succeeds_of_empty s q K W hKY (by linarith) (by linarith))
      · -- failure: retry
        have := ih (N - w + (rest.length + 1)) (by simp at hn; omega) (N - w) (s :: rest)
          (Y \ W) (failK K W) rfl hok hch
          (by
            intro U hU
            obtain ⟨S, hS, rfl⟩ := mem_image.mp hU
            exact sdiff_subset_sdiff (hKY S hS) le_rfl)
          (by
            intro U hU
            obtain ⟨S, hS, rfl⟩ := mem_image.mp hU
            exact (card_le_card sdiff_subset).trans (hKb S hS))
        rw [Mfac_cons] at this
        simp only [one_mul]
        linarith
    refine (avg_le_avg _ hpt).trans ?_
    rw [avg_add, avg_const hYw]
    have hind := round_fail_lt hP s q Y K hKY (by simpa [curTop] using hKb) hq hL hLq hm hnt
    have hFM : 0 ≤ (F * M' - M') * E := by
      apply mul_nonneg _ hE0; nlinarith
    rw [avg_mul_const]
    have hθ : avg (Y.powersetCard w) (fun W => if Succeeds s q K W then (0 : ℝ) else 1)
        * ((F * M' - M') * E) ≤ 1 / s.m * ((F * M' - M') * E) :=
      mul_le_mul_of_nonneg_right hind.le hFM
    -- `E ≤ 2^{−N/(uβ)}·y`
    have hNw' : (((N - w : ℕ) : ℝ)) = N - w := by
      rw [Nat.cast_sub hNw]
    have hEy : E ≤ (2 : ℝ) ^ (-((N : ℝ) / u / β)) * y := by
      rw [hE, hNw']
      have : -(((N : ℝ) - w) / u / β) = -((N : ℝ) / u / β) + (w : ℝ) / u / β := by ring
      rw [this, Real.rpow_add (by norm_num)]
      exact mul_le_mul_of_nonneg_left hpow_w (by positivity)
    -- the factor identity `y·(M'(1 − 1/m) + F·M'/m) = F·M'`
    have hden : 0 < 1 - y / s.m := by rw [sub_pos, div_lt_one (by linarith)]; exact hC2
    have hFid : y * (M' * (1 - 1 / s.m) + F * M' / s.m) = F * M' := by
      have hFdef : F * (1 - y / s.m) = y * (1 - 1 / s.m) := by
        show stageFactor β s * (1 - y / s.m) = _
        unfold stageFactor
        exact div_mul_cancel₀ _ hden.ne'
      have hm0 : s.m ≠ 0 := by linarith
      field_simp
      field_simp at hFdef
      nlinarith [hFdef]
    have hP2 : 0 < (2 : ℝ) ^ (-((N : ℝ) / u / β)) := by positivity
    calc M' * E + avg (Y.powersetCard w) (fun W => if Succeeds s q K W then (0 : ℝ) else 1)
          * ((F * M' - M') * E)
        ≤ M' * E + 1 / s.m * ((F * M' - M') * E) := by linarith
      _ = (M' * (1 - 1 / s.m) + F * M' / s.m) * E := by ring
      _ ≤ (M' * (1 - 1 / s.m) + F * M' / s.m) * ((2 : ℝ) ^ (-((N : ℝ) / u / β)) * y) := by
          apply mul_le_mul_of_nonneg_left hEy
          have : 0 ≤ 1 - 1 / s.m := by
            rw [sub_nonneg, div_le_one (by linarith)]; linarith
          have : 0 ≤ F * M' / s.m := by
            apply div_nonneg _ (by linarith); nlinarith
          nlinarith
      _ = (y * (M' * (1 - 1 / s.m) + F * M' / s.m)) * (2 : ℝ) ^ (-((N : ℝ) / u / β)) := by
          ring
      _ = F * M' * (2 : ℝ) ^ (-((N : ℝ) / u / β)) := by rw [hFid]

end ParkPham
