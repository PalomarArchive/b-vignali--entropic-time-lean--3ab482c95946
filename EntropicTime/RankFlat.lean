module

public import Mathlib
public import EntropicTime.RankSuper

/-!
# Convergence of the ranks: flattening a profile by translations and reflections

`flatten` is the step that replaces, in the local upper bound, the differentiability of a general
isotone function, the compactness of the class of isotone functions and the semicontinuity of the
entropy.
-/

@[expose] public section

open Finset

namespace EntropicTime.RankLimit

/-! ## Sorted lists whose counting functions are close -/

lemma sorted_shift {n U : ℕ} {a b : Fin n → ℝ} (ha : Monotone a) (hb : Monotone b)
    (h : ∀ t, #{i | b i ≤ t} ≤ #{i | a i ≤ t} + U) (j k : Fin n) (hjk : (j : ℕ) + U ≤ k) :
    a j ≤ b k := by
  by_contra hc
  push Not at hc
  have h1 : (k : ℕ) + 1 ≤ #{i | b i ≤ b k} := by
    calc (k : ℕ) + 1 = #(Iic k) := by simp
      _ ≤ _ := card_le_card fun i hi => by simpa using hb (mem_Iic.1 hi)
  have h2 : #{i | a i ≤ b k} ≤ j := by
    calc _ ≤ #(Iio j) := card_le_card fun i hi => by
          rw [mem_filter] at hi
          rw [mem_Iio]
          by_contra hij
          exact absurd (ha (not_lt.1 hij)) (not_le.2 (hi.2.trans_lt hc))
      _ = j := by simp
  have := h (b k)
  omega

/-- If the counting functions of two increasing families differ by at most `U`, the families differ
by at most `U` times the length of the range, in `ℓ¹` norm (one side). -/
lemma sum_pos_part_le {n U : ℕ} {a b : Fin n → ℝ} {m V : ℝ} (hV : 0 ≤ V) (ha : Monotone a)
    (hb : Monotone b) (hma : ∀ i, a i ≤ m + V) (hmb : ∀ i, m ≤ b i) (hmb' : ∀ i, b i ≤ m + V)
    (h : ∀ t, #{i | b i ≤ t} ≤ #{i | a i ≤ t} + U) :
    ∑ i, max (a i - b i) 0 ≤ U * V := by
  -- extension of `b` to the integers
  let B : ℕ → ℝ := fun k => if hk : k < n then b ⟨k, hk⟩ else m + V
  have hB : ∀ k, m ≤ B k ∧ B k ≤ m + V := fun k => by
    simp only [B]; split_ifs
    · exact ⟨hmb _, hmb' _⟩
    · constructor <;> linarith
  have hBm : Monotone B := monotone_nat_of_le_succ fun k => by
    by_cases h1 : k + 1 < n
    · simp only [B, h1, (by omega : k < n), dite_true]
      exact hb (Fin.mk_le_mk.2 (Nat.le_succ k))
    · simp only [B, h1, dite_false]
      exact (hB k).2
  have h1 : ∀ i : Fin n, max (a i - b i) 0 ≤ B (i + U) - B i := fun i => by
    have h2 : B i = b i := by simp [B]
    refine max_le ?_ (sub_nonneg.2 (hBm (Nat.le_add_right _ _)))
    rw [h2]
    refine sub_le_sub_right ?_ _
    by_cases h3 : (i : ℕ) + U < n
    · simp only [B, h3, dite_true]
      exact sorted_shift ha hb h i ⟨_, h3⟩ le_rfl
    · simp only [B, h3, dite_false]; exact hma i
  have h2 : ∀ U : ℕ, ∑ i : Fin n, (B (i + U) - B i) ≤ U * V := by
    intro U
    induction U with
    | zero => simp
    | succ U ih =>
      have h3 : ∑ i : Fin n, (B (i + (U + 1)) - B (i + U)) ≤ V := by
        rw [Fin.sum_univ_eq_sum_range (fun i => B (i + (U + 1)) - B (i + U)) n]
        have := sum_range_sub (fun i => B (i + U)) n
        simp only [add_right_comm _ 1 U] at this
        simp only [← add_assoc, this]
        linarith [(hB (n + U)).2, (hB (0 + U)).1]
      calc _ = ∑ i : Fin n, (B (i + (U + 1)) - B (i + U)) + ∑ i : Fin n, (B (i + U) - B i) := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
        _ ≤ V + U * V := add_le_add h3 ih
        _ = _ := by push_cast; ring
  exact (sum_le_sum fun i _ => h1 i).trans (h2 U)

/-! ## Second differences -/

section Second
variable {Z : Type*} [AddCommGroup Z] [DecidableEq Z]

/-- The translate of a finite set. -/
def tr (W : Finset Z) (x : Z) : Finset Z := W.image (· + x)

lemma sum_tr (W : Finset Z) (x : Z) (g : Z → ℝ) : ∑ q ∈ tr W x, g q = ∑ q ∈ W, g (q + x) :=
  sum_image fun _ _ _ _ h => add_right_cancel h

omit [AddCommGroup Z] in
lemma abs_sum_sub_le (A B : Finset Z) (g : Z → ℝ) {c : ℝ} (hg : ∀ z, |g z| ≤ c) :
    |∑ q ∈ A, g q - ∑ q ∈ B, g q| ≤ #(symmDiff A B) * c := by
  have h1 : ∑ q ∈ A, g q - ∑ q ∈ B, g q = ∑ q ∈ A \ B, g q - ∑ q ∈ B \ A, g q := by
    rw [← sum_sdiff_sub_sum_sdiff]
  have h2 : ∀ S : Finset Z, |∑ q ∈ S, g q| ≤ #S * c := fun S =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun z _ => hg z).trans_eq
      (nsmul_eq_mul _ _))
  have h3 : #(symmDiff A B) = #(A \ B) + #(B \ A) :=
    card_union_of_disjoint disjoint_sdiff_sdiff
  rw [h1, h3]
  push_cast
  linarith [abs_sub (∑ q ∈ A \ B, g q) (∑ q ∈ B \ A, g q), h2 (A \ B), h2 (B \ A)]

/-- The second difference of a double average is the product of two boundary terms. -/
lemma second_difference (W : Finset Z) (x : Z) (g : Z → ℝ) (hg : ∀ z, 0 ≤ g z ∧ g z ≤ 1) :
    |∑ p ∈ W, ∑ q ∈ W, (g (p + q + x) + g (p + q - x) - 2 * g (p + q))| ≤
      #(symmDiff (tr W x) W) * #(symmDiff W (tr W (-x))) := by
  let h : Z → ℝ := fun z => ∑ q ∈ W, g (z + q) - ∑ q ∈ tr W (-x), g (z + q)
  have hh : ∀ z, |h z| ≤ #(symmDiff W (tr W (-x))) := fun z => by
    have := abs_sum_sub_le W (tr W (-x)) (fun q => g (z + q)) (c := 1)
      fun q => by rw [abs_of_nonneg (hg _).1]; exact (hg _).2
    simpa using this
  have h1 : ∑ p ∈ W, ∑ q ∈ W, (g (p + q + x) + g (p + q - x) - 2 * g (p + q)) =
      ∑ p ∈ tr W x, h p - ∑ p ∈ W, h p := by
    rw [sum_tr, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [h, sum_tr, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [show p + x + q = p + q + x by abel, show p + x + (q + -x) = p + q by abel,
      show p + (q + -x) = p + q - x by abel]
    ring
  rw [h1]
  exact abs_sum_sub_le _ _ h hh

end Second

/-! ## Flattening -/

section Flatten
variable {Z : Type*} [AddCommGroup Z] [DecidableEq Z]

/-- The pair of profiles `(f₀, f₁)` seen from `a` in the direction `s = ± 1`. -/
def view (f₀ f₁ : Z → ℝ) (a : Z) (s : ℤ) : Z ⊕ Z → ℝ :=
  Sum.elim (fun x => f₀ (a + s • x)) fun x => f₁ (a + s • x)

/-- **Flattening.** Let `f₀, f₁` be functions on a lattice `Z` with values in `[m, m + V]`;
`f₀` is a
lower bound and `f₁` an upper bound of the labels, cell by cell; only the cells `p + q ± x`, `p, q ∈
W`, `x ∈ C`, are used. Let `G φ` be the mean log-volume of the
labelings of one column of cells `C` between the bounds `φ = (φ₀, φ₁)`. Suppose that `G` is
supermodular (`labelVol_supermodular`), invariant by reflection, and that for bounds in an interval
`[α, β]` it is at most `κ (β - α) + K` (flat case). Then the average of `G` over the columns that
start at the points `p + q`, `p, q ∈ W`, is at most its value for the mean increment of the profile,
up to an error in `V (|∂W| / |W|) ²`. No regularity of the profile is assumed. -/
theorem flatten (W C : Finset Z) (f₀ f₁ : Z → ℝ) {m V κ K : ℝ} {U : ℕ} (hV : 0 ≤ V) (hκ : 0 ≤ κ)
    (h0C : 0 ∈ C)
    (h₀ : ∀ p ∈ W, ∀ q ∈ W, ∀ s ∈ ({1, -1} : Finset ℤ), ∀ x ∈ C,
      m ≤ f₀ (p + q + s • x) ∧ f₀ (p + q + s • x) ≤ m + V)
    (h₁ : ∀ p ∈ W, ∀ q ∈ W, ∀ s ∈ ({1, -1} : Finset ℤ), ∀ x ∈ C,
      m ≤ f₁ (p + q + s • x) ∧ f₁ (p + q + s • x) ≤ m + V)
    (hU : ∀ x ∈ C, #(symmDiff (tr W x) W) * #(symmDiff W (tr W (-x))) ≤ U)
    {S : Set (Z ⊕ Z → ℝ)} (hsup : ∀ f ∈ S, ∀ g ∈ S, f ⊔ g ∈ S) (hinf : ∀ f ∈ S, ∀ g ∈ S, f ⊓ g ∈ S)
    (hS : ∀ p ∈ W, ∀ q ∈ W, ∀ s ∈ ({1, -1} : Finset ℤ), view f₀ f₁ (p + q) s ∈ S) {G : (Z ⊕ Z →
        ℝ) → ℝ}
    (hG : ∀ f ∈ S, ∀ g ∈ S, G f + G g ≤ G (f ⊔ g) + G (f ⊓ g))
    (hrefl : ∀ p ∈ W, ∀ q ∈ W, G (view f₀ f₁ (p + q) (-1)) = G (view f₀ f₁ (p + q) 1))
    (hflat : ∀ φ ∈ S, ∀ α β, (∀ x ∈ C, α ≤ φ (.inl x)) → (∀ x ∈ C, φ (.inr x) ≤ β) → α ≤ β →
      G φ ≤ κ * (β - α) + K) (hle : ∀ p ∈ W, ∀ q ∈ W, f₀ (p + q) ≤ f₁ (p + q)) :
    ∑ p ∈ W, ∑ q ∈ W, G (view f₀ f₁ (p + q) 1) ≤
      κ * (∑ p ∈ W, ∑ q ∈ W, (f₁ (p + q) - f₀ (p + q)) + #C * (U * V)) + #W ^ 2 * K := by
  classical
  -- the family, indexed by `p, q` and a sign
  let I : List ((Z × Z) × ℤ) := ((W ×ˢ W) ×ˢ ({1, -1} : Finset ℤ)).toList
  let L : List (Z ⊕ Z → ℝ) := I.map fun i => view f₀ f₁ (i.1.1 + i.1.2) i.2
  have memI : ∀ i ∈ I, i.1.1 ∈ W ∧ i.1.2 ∈ W ∧ i.2 ∈ ({1, -1} : Finset ℤ) := fun i hi => by
    have h := mem_toList.1 hi
    rw [mem_product, mem_product] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have sumI : ∀ F : (Z × Z) × ℤ → ℝ,
      (I.map F).sum = ∑ p ∈ W, ∑ q ∈ W, (F ((p, q), 1) + F ((p, q), -1)) := fun F => by
    rw [sum_map_toList, sum_product, sum_product]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [sum_pair (by norm_num)]
  obtain ⟨L', hL'S, hsort, hperm, hsum⟩ := exists_sorted hsup hinf hG L fun f hf => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    exact hS _ (memI i hi).1 _ (memI i hi).2.1 _ (memI i hi).2.2
  have hLsum : (L.map G).sum = 2 * ∑ p ∈ W, ∑ q ∈ W, G (view f₀ f₁ (p + q) 1) := by
    simp only [L, List.map_map]
    rw [sumI, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    simp only [Function.comp, hrefl p hp q hq]; ring
  set n := L'.length with hn
  let φ : Fin n → (Z ⊕ Z → ℝ) := fun i => L'.get i
  have hφ : Monotone φ := fun i j hij => by
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact List.pairwise_iff_get.1 hsort i j hij
  have sumL' : ∀ F : (Z ⊕ Z → ℝ) → ℝ, (L'.map F).sum = ∑ i, F (φ i) := fun F => by
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_get (by simp [hn]) fun i h1 h2 => by simp [φ]
  have hlen : (n : ℝ) = 2 * #W ^ 2 := by
    have h1 : L'.length = L.length := by simpa using (hperm (.inl 0)).length_eq
    have h2 : L.length = #((W ×ˢ W) ×ˢ ({1, -1} : Finset ℤ)) := by simp [L, I]
    rw [hn, h1, h2, card_product, card_product, card_pair (by norm_num)]
    push_cast; ring
  -- sums of the values at one point
  have sumx : ∀ x (F : ℝ → ℝ), ∑ i, F (φ i x) = (L.map fun f => F (f x)).sum := fun x F => by
    rw [← sumL' fun f => F (f x)]
    have := ((hperm x).map F).sum_eq
    simpa [List.map_map, Function.comp_def] using this
  have rng : ∀ x : Z ⊕ Z, Sum.elim id id x ∈ C → ∀ i, m ≤ φ i x ∧ φ i x ≤ m + V := fun x hx i => by
    have h1 : φ i x ∈ L'.map (· x) := List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩
    obtain ⟨f, hf, hfx⟩ := List.mem_map.1 ((hperm x).mem_iff.1 h1)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    rw [← hfx]
    rcases x with x | x
    · exact h₀ _ (memI j hj).1 _ (memI j hj).2.1 _ (memI j hj).2.2 x hx
    · exact h₁ _ (memI j hj).1 _ (memI j hj).2.1 _ (memI j hj).2.2 x hx
  -- the counting functions at `x` and at `0`
  have count : ∀ x t, (#{i | φ i x ≤ t} : ℝ) = (L.map fun f => if f x ≤ t then (1 :
      ℝ) else 0).sum :=
    fun x t => by rw [← sumx x fun y => if y ≤ t then (1 : ℝ) else 0]; simp
  have cnt : ∀ (e : Z → Z ⊕ Z) (f : Z → ℝ), (∀ a s x, view f₀ f₁ a s (e x) = f (a + s • x)) →
      ∀ x ∈ C, ∀ t, |(#{i | φ i (e x) ≤ t} : ℝ) - #{i | φ i (e 0) ≤ t}| ≤ U := by
    intro e f hf x hx t
    let g : Z → ℝ := fun z => if f z ≤ t then 1 else 0
    have h1 := second_difference W x g fun z => by simp only [g]; split_ifs <;> norm_num
    refine le_trans (le_of_eq ?_) (h1.trans (by exact_mod_cast hU x hx))
    congr 1
    rw [count, count]
    simp only [L, List.map_map]
    rw [sumI, sumI, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [Function.comp, hf, one_smul, neg_smul, smul_zero, add_zero, g,
      ← sub_eq_add_neg]
    ring
  have near : ∀ (e : Z → Z ⊕ Z) (f : Z → ℝ), (∀ x, Sum.elim id id (e x) = x) →
      (∀ a s x, view f₀ f₁ a s (e x) = f (a + s • x)) → ∀ x ∈ C, ∑ i,
          max (φ i (e x) - φ i (e 0)) 0 ≤ U * V ∧
        ∑ i, max (φ i (e 0) - φ i (e x)) 0 ≤ U * V := by
    intro e f he hf x hx
    have h1 := cnt e f hf x hx
    have hx' : Sum.elim id id (e x) ∈ C := by rwa [he]
    have h0' : Sum.elim id id (e 0) ∈ C := by rwa [he]
    constructor
    · refine sum_pos_part_le hV (fun i j h => hφ h _) (fun i j h => hφ h _) (fun i => (rng _ hx'
        i).2)
        (fun i => (rng _ h0' i).1) (fun i => (rng _ h0' i).2) fun t => ?_
      have := (abs_le.1 (h1 t)).1
      have h2 : (#{i | φ i (e 0) ≤ t} : ℝ) ≤ #{i | φ i (e x) ≤ t} + U := by linarith
      exact_mod_cast h2
    · refine sum_pos_part_le hV (fun i j h => hφ h _) (fun i j h => hφ h _) (fun i => (rng _ h0'
        i).2)
        (fun i => (rng _ hx' i).1) (fun i => (rng _ hx' i).2) fun t => ?_
      have := (abs_le.1 (h1 t)).2
      have h2 : (#{i | φ i (e x) ≤ t} : ℝ) ≤ #{i | φ i (e 0) ≤ t} + U := by linarith
      exact_mod_cast h2
  -- each sorted profile is almost flat
  let dn : Fin n → ℝ := fun i => ∑ x ∈ C, max (φ i (.inl 0) - φ i (.inl x)) 0
  let up : Fin n → ℝ := fun i => ∑ x ∈ C, max (φ i (.inr x) - φ i (.inr 0)) 0
  have hdn : ∑ i, dn i ≤ #C * (U * V) := by
    rw [sum_comm]
    exact (sum_le_card_nsmul _ _ _ fun x hx => (near Sum.inl f₀ (fun _ => rfl) (fun _ _ _ => rfl) x
        hx).2).trans_eq
      (nsmul_eq_mul _ _)
  have hup : ∑ i, up i ≤ #C * (U * V) := by
    rw [sum_comm]
    exact (sum_le_card_nsmul _ _ _ fun x hx => (near Sum.inr f₁ (fun _ => rfl) (fun _ _ _ => rfl) x
        hx).1).trans_eq
      (nsmul_eq_mul _ _)
  -- the order `φ₀ ≤ φ₁` at the origin is kept by the sorting
  have h01 : ∀ i, φ i (.inl 0) ≤ φ i (.inr 0) := fun i => by
    refine sorted_shift (U := 0) (fun i j h => hφ h _) (fun i j h => hφ h _) (fun t => ?_) i i
      (by simp)
    have h1 : (#{i | φ i (.inr 0) ≤ t} : ℝ) ≤ #{i | φ i (.inl 0) ≤ t} := by
      rw [count, count]
      refine List.sum_le_sum fun f hf => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
      have h2 : view f₀ f₁ (j.1.1 + j.1.2) j.2 (.inl 0) ≤ view f₀ f₁ (j.1.1 +
          j.1.2) j.2 (.inr 0) := by
        simpa [view] using hle _ (memI j hj).1 _ (memI j hj).2.1
      split_ifs with h3 h4 <;> first | exact absurd (h2.trans h3) h4 | norm_num
    simpa using (by exact_mod_cast h1 : #{i | φ i (.inr 0) ≤ t} ≤ #{i | φ i (.inl 0) ≤ t})
  have hGi : ∀ i, G (φ i) ≤ κ * ((φ i (.inr 0) + up i) - (φ i (.inl 0) - dn i)) + K := fun i => by
    have pos : ∀ F : Z → ℝ, ∀ x ∈ C, max (F x) 0 ≤ ∑ x ∈ C, max (F x) 0 := fun F x hx =>
      single_le_sum (f := fun x => max (F x) 0) (fun _ _ => le_max_right _ _) hx
    have hd0 : 0 ≤ dn i := sum_nonneg fun _ _ => le_max_right _ _
    have hu0 : 0 ≤ up i := sum_nonneg fun _ _ => le_max_right _ _
    refine hflat _ (hL'S _ (List.get_mem _ _)) _ _ (fun x hx => ?_) (fun x hx => ?_)
      (by linarith [h01 i])
    · linarith [pos (fun x => φ i (.inl 0) - φ i (.inl x)) x hx,
        le_max_left (φ i (.inl 0) - φ i (.inl x)) 0]
    · linarith [pos (fun x => φ i (.inr x) - φ i (.inr 0)) x hx,
        le_max_left (φ i (.inr x) - φ i (.inr 0)) 0]
  have h0sum : ∀ (e : Z → Z ⊕ Z) (f : Z → ℝ), (∀ a s x, view f₀ f₁ a s (e x) = f (a + s • x)) →
      ∑ i, φ i (e 0) = 2 * ∑ p ∈ W, ∑ q ∈ W, f (p + q) := fun e f hf => by
    rw [sumx (e 0) fun y => y]
    simp only [L, List.map_map]
    rw [sumI, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    simp only [Function.comp, hf, smul_zero, add_zero]; ring
  have htot : (L'.map G).sum ≤ κ * (2 * (∑ p ∈ W, ∑ q ∈ W, (f₁ (p + q) - f₀ (p + q)) +
      #C * (U * V))) + 2 * #W ^ 2 * K := by
    rw [sumL' G]
    refine (sum_le_sum fun i _ => hGi i).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hlen]
    refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ hκ) _
    simp only [sum_sub_distrib, sum_add_distrib]
    rw [h0sum Sum.inl f₀ fun _ _ _ => rfl, h0sum Sum.inr f₁ fun _ _ _ => rfl]
    linarith
  rw [hLsum] at hsum
  linarith

end Flatten

end EntropicTime.RankLimit
