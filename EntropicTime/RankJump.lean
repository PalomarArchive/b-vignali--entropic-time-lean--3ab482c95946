module

public import EntropicTime.Defs
public import Mathlib

/-! Moving one point of a uniform linear extension: the finite combinatorial estimate. -/

@[expose] public section

open Finset

namespace RankJump

variable {α : Type*} [Fintype α] [PartialOrder α]

noncomputable instance : Fintype (LinExt α) := by classical infer_instance

lemma cyc_val {N : ℕ} {m n : Fin N} (h : m ≤ n) (k : Fin N) :
    ((Fin.cycleIcc m n k : Fin N) : ℕ) =
      if k < m then (k : ℕ) else if k < n then (k : ℕ) + 1 else if k = n then (m : ℕ) else k := by
  have : NeZero N := ⟨fun h0 => by have := k.2; omega⟩
  split_ifs with h1 h2 h3
  · rw [Fin.cycleIcc_of_lt h1]
  · rw [Fin.cycleIcc_of_ge_of_lt (not_lt.1 h1) h2]
    have := n.2
    have h2' : (k : ℕ) < n := h2
    rw [Fin.val_add_one_of_lt' (by omega)]
  · subst h3; rw [Fin.cycleIcc_of_last h]
  · rw [Fin.cycleIcc_of_gt (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h3))]

/-- Moving `x` down to a place above all its predecessors keeps a linear extension. -/
lemma move_strictMono {x : α} (L : LinExt α) (m : Fin (Fintype.card α)) (hm : m ≤ L.1 x)
    (hp : ∀ y, y < x → L.1 y < m) :
    StrictMono (L.1.trans (Fin.cycleIcc m (L.1 x))) := by
  intro y y' hy
  have h0 : (L.1 y : ℕ) < L.1 y' := L.2 hy
  have hm' : (m : ℕ) ≤ L.1 x := hm
  show ((Fin.cycleIcc m (L.1 x) (L.1 y) : Fin _) : ℕ) < (Fin.cycleIcc m (L.1 x) (L.1 y') : Fin _)
  rw [cyc_val hm, cyc_val hm]
  by_cases hx' : y' = x
  · subst hx'
    have := hp y hy
    have h2 : (L.1 y : ℕ) < m := this
    rw [ite_eq_left this, ite_eq_right (not_lt.2 hm), ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    exact h2
  · have hne' : L.1 y' ≠ L.1 x := fun h => hx' (L.1.injective h)
    simp only [Fin.lt_def, Fin.ext_iff] at *
    split_ifs <;> omega

/-- Number of integers `p + 1`, `p < N`, in `[s, t)`. -/
lemma card_places_ge {N : ℕ} {s t : ℝ} (hs : 0 < s) (ht : t ≤ N + 1) :
    t - s - 1 ≤ #{p : Fin N | s ≤ ((p : ℕ) : ℝ) + 1 ∧ ((p : ℕ) : ℝ) + 1 < t} := by
  classical
  rcases le_or_gt t s with hst | hst
  · have : (0 : ℝ) ≤ #{p : Fin N | s ≤ ((p : ℕ) : ℝ) + 1 ∧ ((p : ℕ) : ℝ) + 1 < t} := by positivity
    linarith
  have hsub : Finset.Ico ⌈s⌉₊ ⌈t⌉₊ ⊆
      ({p : Fin N | s ≤ ((p : ℕ) : ℝ) + 1 ∧ ((p : ℕ) : ℝ) + 1 < t} : Finset (Fin N)).image
        (fun p : Fin N => (p : ℕ) + 1) := by
    intro q hq
    rw [Finset.mem_Ico] at hq
    have h1 : s ≤ q := Nat.ceil_le.1 hq.1
    have h2 : (q : ℝ) < t := Nat.lt_ceil.1 hq.2
    have h3 : 0 < q := by
      have : (0 : ℝ) < q := lt_of_lt_of_le hs h1
      exact_mod_cast this
    have h4 : q < N + 1 := by
      have : (q : ℝ) < (N + 1 : ℕ) := by push_cast; linarith
      exact_mod_cast this
    have h5 : ((q - 1 : ℕ) : ℝ) + 1 = q := by
      have : q - 1 + 1 = q := by omega
      exact_mod_cast this
    refine Finset.mem_image.2 ⟨⟨q - 1, by omega⟩, ?_, by simp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h5]; exact ⟨h1, h2⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Nat.card_Ico] at hc
  have h6 : (⌈t⌉₊ : ℝ) ≤ #{p : Fin N | s ≤ ((p : ℕ) : ℝ) + 1 ∧ ((p : ℕ) : ℝ) + 1 < t} + ⌈s⌉₊ := by
    have h7 : ⌈t⌉₊ ≤ #{p : Fin N | s ≤ ((p : ℕ) : ℝ) + 1 ∧ ((p : ℕ) : ℝ) + 1 < t} + ⌈s⌉₊ :=
      Nat.sub_le_iff_le_add.1 hc
    exact_mod_cast h7
  have := Nat.le_ceil t
  have := Nat.ceil_lt_add_one hs.le
  linarith

/-- Number of integers `p + 1`, `p < N`, at distance at most `r` from `c`. -/
lemma card_window_le {N : ℕ} {c r : ℝ} (hr : 0 ≤ r) :
    (#{p : Fin N | |((p : ℕ) : ℝ) + 1 - c| ≤ r} : ℝ) ≤ 2 * r + 1 := by
  classical
  have hsub : ({p : Fin N | |((p : ℕ) : ℝ) + 1 - c| ≤ r} : Finset (Fin N)).image
      (fun p : Fin N => ((p : ℕ) : ℤ) + 1) ⊆ Finset.Icc ⌈c - r⌉ ⌊c + r⌋ := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_le] at hp
    rw [Finset.mem_Icc]
    refine ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩ <;> push_cast <;> linarith
  have hinj : Function.Injective (fun p : Fin N => ((p : ℕ) : ℤ) + 1) := by
    intro p q h; ext; simpa using h
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Int.card_Icc] at hc
  have h1 := Int.floor_le (c + r)
  have h2 := Int.le_ceil (c - r)
  rcases le_or_gt 0 (⌊c + r⌋ + 1 - ⌈c - r⌉) with h | h
  · have h3 : (#{p : Fin N | |((p : ℕ) : ℝ) + 1 - c| ≤ r} : ℤ) ≤ ⌊c + r⌋ + 1 - ⌈c - r⌉ := by omega
    have h4 : (#{p : Fin N | |((p : ℕ) : ℝ) + 1 - c| ≤ r} : ℝ) ≤ ⌊c + r⌋ + 1 - ⌈c - r⌉ := by
      exact_mod_cast h3
    linarith
  · have h3 : #{p : Fin N | |((p : ℕ) : ℝ) + 1 - c| ≤ r} = 0 := by omega
    rw [h3]; push_cast; linarith

open Classical in
/-- **Moving one point.** -/
theorem moving_one_point (τ : α → ℝ) (K : Set α) {x z : α} {a b η : ℝ}
    (hxK : x ∈ K) (hzK : z ∈ K) (hpred : ∀ y, y < x → y < z)
    (hx : b ≤ τ x) (hz : τ z ≤ a) (hη : 0 ≤ η) :
    ((b - a - 2 * η) * Fintype.card α - 1) * Fintype.card (LinExt α) ≤
      ((b - a) * Fintype.card α) * #{L : LinExt α | Bad τ η K L} := by
  set N := Fintype.card α with hN
  have hNpos : (0 : ℝ) < N := by
    have : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨x⟩
    exact_mod_cast this
  set B : Finset (LinExt α) := {L | Bad τ η K L}
  set G : Finset (LinExt α) := {L | ¬ Bad τ η K L}
  have hBG : #B + #G = Fintype.card (LinExt α) :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun L : LinExt α => Bad τ η K L)
  have hBG' : (Fintype.card (LinExt α) : ℝ) = #B + #G := by exact_mod_cast hBG.symm
  have good : ∀ L ∈ G, ∀ y ∈ K, |((L.1 y : ℕ) : ℝ) + 1 - τ y * N| ≤ η * N := by
    intro L hL y hy
    have h : ¬ Bad τ η K L := (Finset.mem_filter.1 hL).2
    have h1 : |(rank L y : ℝ) / N - τ y| ≤ η := by
      by_contra hc
      exact h ⟨y, hy, not_le.1 hc⟩
    have h2 : (rank L y : ℝ) / N - τ y = (((L.1 y : ℕ) : ℝ) + 1 - τ y * N) / N := by
      unfold rank; push_cast; field_simp
    rwa [h2, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos] at h1
  rcases G.eq_empty_or_nonempty with hG | ⟨L₀, hL₀⟩
  · rw [hG, Finset.card_empty] at hBG'
    rw [hBG']
    push_cast
    have : (0 : ℝ) ≤ #B := by positivity
    nlinarith [mul_nonneg hη hNpos.le, mul_nonneg (mul_nonneg hη hNpos.le) this]
  set M : Finset (Fin N) := {p | (a + η) * N ≤ ((p : ℕ) : ℝ) + 1 ∧ ((p : ℕ) : ℝ) + 1 < (b - η) * N}
  set W : Finset (Fin N) := {p | |((p : ℕ) : ℝ) + 1 - τ x * N| ≤ η * N}
  have hzle : ∀ L ∈ G, ((L.1 z : ℕ) : ℝ) + 1 ≤ (a + η) * N := by
    intro L hL
    have h := (abs_le.1 (good L hL z hzK)).2
    have : τ z * N ≤ a * N := mul_le_mul_of_nonneg_right hz hNpos.le
    linarith
  have hxge : ∀ L ∈ G, (b - η) * N ≤ ((L.1 x : ℕ) : ℝ) + 1 := by
    intro L hL
    have h := (abs_le.1 (good L hL x hxK)).1
    have : b * N ≤ τ x * N := mul_le_mul_of_nonneg_right hx hNpos.le
    linarith
  have hMcard : (b - a - 2 * η) * N - 1 ≤ #M := by
    have h1 : (0 : ℝ) < (a + η) * N := by
      have := hzle L₀ hL₀
      have h0 : (0 : ℝ) ≤ ((L₀.1 z : ℕ) : ℝ) := by positivity
      linarith
    have h2 : (b - η) * N ≤ (N : ℝ) + 1 := by
      have := hxge L₀ hL₀
      have h0 : ((L₀.1 x : ℕ) : ℝ) ≤ N := by exact_mod_cast (L₀.1 x).2.le
      linarith
    have := card_places_ge (N := N) h1 h2
    calc (b - a - 2 * η) * N - 1 = (b - η) * N - (a + η) * N - 1 := by ring
      _ ≤ _ := this
  have hWcard : (#W : ℝ) ≤ 2 * (η * N) + 1 := card_window_le (mul_nonneg hη hNpos.le)
  -- the moved extension
  have hlt : ∀ L ∈ G, ∀ m ∈ M, m < L.1 x := by
    intro L hL m hm
    have h1 := (Finset.mem_filter.1 hm).2.2
    have h2 := hxge L hL
    have h3 : ((m : ℕ) : ℝ) < ((L.1 x : ℕ) : ℝ) := by linarith
    exact_mod_cast h3
  have hpr : ∀ L ∈ G, ∀ m ∈ M, ∀ y, y < x → L.1 y < m := by
    intro L hL m hm y hy
    have h1 := (Finset.mem_filter.1 hm).2.1
    have h2 := hzle L hL
    have h3 : ((L.1 z : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := by linarith
    have h4 : L.1 z ≤ m := by exact_mod_cast h3
    exact lt_of_lt_of_le (L.2 (hpred y hy)) h4
  let f : LinExt α × Fin N → LinExt α × Fin N := fun q =>
    if h : q.2 ≤ q.1.1 x ∧ ∀ y, y < x → q.1.1 y < q.2 then
      (⟨q.1.1.trans (Fin.cycleIcc q.2 (q.1.1 x)), move_strictMono q.1 q.2 h.1 h.2⟩, q.1.1 x)
    else q
  have hf : ∀ L ∈ G, ∀ m ∈ M, ∃ h, f (L, m) =
      (⟨L.1.trans (Fin.cycleIcc m (L.1 x)), h⟩, L.1 x) := by
    intro L hL m hm
    have h : m ≤ L.1 x ∧ ∀ y, y < x → L.1 y < m := ⟨(hlt L hL m hm).le, hpr L hL m hm⟩
    exact ⟨move_strictMono L m h.1 h.2, dite_eq_left h⟩
  have hcard : #(G ×ˢ M) ≤ #(B ×ˢ W) := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · rintro ⟨L, m⟩ hq
      obtain ⟨hL, hm⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hq)
      obtain ⟨h, he⟩ := hf L hL m hm
      rw [he]
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨?_, ?_⟩)
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hxK, ?_⟩
        have hv : L.1.trans (Fin.cycleIcc m (L.1 x)) x = m := by
          have : NeZero N := ⟨by rintro h0; rw [h0] at hNpos; simp at hNpos⟩
          exact Fin.cycleIcc_of_last (hlt L hL m hm).le
        have h1 := (Finset.mem_filter.1 hm).2.2
        have h2 : b * N ≤ τ x * N := mul_le_mul_of_nonneg_right hx hNpos.le
        unfold rank
        simp only [hv]
        rw [lt_abs]; right
        push_cast
        have : ((m : ℕ) + 1 : ℝ) / N < τ x - η := by
          rw [div_lt_iff₀ hNpos]; linarith
        linarith
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, good L hL x hxK⟩
    · rintro ⟨L, m⟩ hq ⟨L', m'⟩ hq' heq
      obtain ⟨hL, hm⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hq)
      obtain ⟨hL', hm'⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hq')
      obtain ⟨h, he⟩ := hf L hL m hm
      obtain ⟨h', he'⟩ := hf L' hL' m' hm'
      rw [he, he'] at heq
      have h1 : L.1.trans (Fin.cycleIcc m (L.1 x)) = L'.1.trans (Fin.cycleIcc m' (L'.1 x)) :=
        congrArg Subtype.val (congrArg Prod.fst heq)
      have h2 : L.1 x = L'.1 x := congrArg Prod.snd heq
      have : NeZero N := ⟨by rintro h0; rw [h0] at hNpos; simp at hNpos⟩
      have h3 : m = m' := by
        have := DFunLike.congr_fun h1 x
        simp only [Equiv.trans_apply] at this
        rwa [Fin.cycleIcc_of_last (hlt L hL m hm).le,
          Fin.cycleIcc_of_last (hlt L' hL' m' hm').le] at this
      subst h3
      rw [← h2] at h1
      have h4 : L.1 = L'.1 := by
        ext y
        have := DFunLike.congr_fun h1 y
        simp only [Equiv.trans_apply] at this
        exact congrArg Fin.val ((Fin.cycleIcc m (L.1 x)).injective this)
      exact Prod.ext (Subtype.ext h4) rfl
  rw [Finset.card_product, Finset.card_product] at hcard
  have hcard' : (#G : ℝ) * #M ≤ #B * #W := by exact_mod_cast hcard
  have hB0 : (0 : ℝ) ≤ #B := by positivity
  have hG0 : (0 : ℝ) ≤ #G := by positivity
  have h1 := mul_le_mul_of_nonneg_left hMcard hG0
  have h2 := mul_le_mul_of_nonneg_left hWcard hB0
  rw [hBG']
  nlinarith

end RankJump
