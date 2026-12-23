module

public import Mathlib
public import EntropicTime.RankDefs
public import EntropicTime.RankGlue

/-!
# Volumes of labelings (deterministic part of the convergence of the ranks)

* Independence of disjoint sets of coordinates (`vol_indep`, `vol_prod`), comparison of volumes by
  sections (`vol_fiber`), diagonal affine maps (`vol_affine`), change of dimension (`vol_reindex`).
* Two-sided bounds, monotony, products over a partition, levels, cuts (`lvolOn_mem`, `lvolOn_mono`,
  `lvolOn_le_sum`, `lvolOn_const`, `lvol_ge_levels`, `lvolOn_ge_cuts`).
* The order polytope is a union of simplices of volume `1 / n!`, one for each linear extension
  (`vol_labelings_sum`, `vol_lab_eq_card`).
* Insertion of a point (`lvolOn_insert_unit`, `lvolOn_insert`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Nat

namespace EntropicTime.RankLimit

/-! ## Sets of labelings and independence -/

section Basic
variable {n : ℕ} {r : Fin n → Fin n → Prop}

/-- The constraints on the labels of the points of `s`. -/
def volCore (r : Fin n → Fin n → Prop) (s : Set (Fin n)) (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {l | (∀ i ∈ s, ∀ j ∈ s, r i j → l i ≤ l j) ∧ ∀ i ∈ s, l i ∈ Icc (a i) (b i)}

/-- The labels of the points of `t` are in `[0, 1]`. -/
def volCube (t : Set (Fin n)) : Set (Fin n → ℝ) := {l | ∀ i ∈ t, l i ∈ Icc (0 : ℝ) 1}

/-- The labelings of `s` between `a` and `b`; the other labels are free in `[0, 1]`. -/
def volLab (r : Fin n → Fin n → Prop) (s : Set (Fin n)) (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  volCore r s a b ∩ volCube sᶜ

open Classical in
lemma vol_labelings_eq (r : Fin n → Fin n → Prop) (s : Set (Fin n)) (a b : Fin n → ℝ) :
    labelings (fun i j => i ∈ s ∧ j ∈ s ∧ r i j) (s.piecewise a 0) (s.piecewise b 1) =
      volLab r s a b := by
  ext l
  simp only [labelings, volLab, volCore, volCube, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun i hi j hj h => h1 i j ⟨hi, hj, h⟩, fun i hi => ⟨?_, ?_⟩⟩, fun i hi => ⟨?_, ?_⟩⟩
    · simpa [hi] using h2 i
    · simpa [hi] using h3 i
    · simpa [hi] using h2 i
    · simpa [hi] using h3 i
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun i j h => h1 i h.1 j h.2.1 h.2.2, fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ s
      · simpa [hi] using (h2 i hi).1
      · simpa [hi] using (h3 i hi).1
    · by_cases hi : i ∈ s
      · simpa [hi] using (h2 i hi).2
      · simpa [hi] using (h3 i hi).2

lemma vol_lvolOn_eq (r : Fin n → Fin n → Prop) (s : Set (Fin n)) (a b : Fin n → ℝ) :
    lvolOn r s a b = Real.log (volume (volLab r s a b)).toReal := by
  rw [lvolOn, vol_labelings_eq]

lemma vol_isClosed_core (r : Fin n → Fin n → Prop) (s : Set (Fin n)) (a b : Fin n → ℝ) :
    IsClosed (volCore r s a b) := by
  have : volCore r s a b = (⋂ i ∈ s, ⋂ j ∈ s, ⋂ _ : r i j, {l | l i ≤ l j}) ∩
      ⋂ i ∈ s, {l | l i ∈ Icc (a i) (b i)} := by
    ext l; simp [volCore]
  rw [this]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_biInter fun i _ => isClosed_biInter fun j _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j)
  · exact isClosed_biInter fun i _ => isClosed_Icc.preimage (continuous_apply i)

lemma vol_isClosed_cube (t : Set (Fin n)) : IsClosed (volCube t) := by
  have : volCube t = ⋂ i ∈ t, {l | l i ∈ Icc (0 : ℝ) 1} := by ext l; simp [volCube]
  rw [this]
  exact isClosed_biInter fun i _ => isClosed_Icc.preimage (continuous_apply i)

lemma vol_measurable_lab (r : Fin n → Fin n → Prop) (s : Set (Fin n)) (a b : Fin n → ℝ) :
    MeasurableSet (volLab r s a b) :=
  ((vol_isClosed_core r s a b).inter (vol_isClosed_cube _)).measurableSet

open Classical in
lemma vol_lab_subset_Icc (r : Fin n → Fin n → Prop) (s : Set (Fin n)) (a b : Fin n → ℝ) :
    volLab r s a b ⊆ Icc (s.piecewise a 0) (s.piecewise b 1) := by
  rw [← vol_labelings_eq]
  exact fun l hl => ⟨hl.2.1, hl.2.2⟩

lemma vol_lab_ne_top (r : Fin n → Fin n → Prop) (s : Set (Fin n)) (a b : Fin n → ℝ) :
    volume (volLab r s a b) ≠ ∞ := by
  classical
  exact ((measure_mono (vol_lab_subset_Icc r s a b)).trans_lt isCompact_Icc.measure_lt_top).ne

/-- The set `E` depends only on the coordinates in `A`. -/
def VolDep (A : Set (Fin n)) (E : Set (Fin n → ℝ)) : Prop :=
  ∀ l l' : Fin n → ℝ, (∀ i ∈ A, l i = l' i) → l ∈ E → l' ∈ E

lemma VolDep.mono {A B : Set (Fin n)} {E : Set (Fin n → ℝ)} (h : VolDep A E) (hAB : A ⊆ B) :
    VolDep B E := fun l l' hl => h l l' fun i hi => hl i (hAB hi)

lemma VolDep.inter {A : Set (Fin n)} {E F : Set (Fin n → ℝ)} (h : VolDep A E) (h' : VolDep A F) :
    VolDep A (E ∩ F) := fun l l' hl hE => ⟨h l l' hl hE.1, h' l l' hl hE.2⟩

lemma volDep_core (r : Fin n → Fin n → Prop) (s : Set (Fin n)) (a b : Fin n → ℝ) :
    VolDep s (volCore r s a b) := fun l l' h hl =>
  ⟨fun i hi j hj hij => by rw [← h i hi, ← h j hj]; exact hl.1 i hi j hj hij,
    fun i hi => by rw [← h i hi]; exact hl.2 i hi⟩

lemma volDep_cube (s : Set (Fin n)) : VolDep s (volCube s) := fun l l' h hl i hi => by
  rw [← h i hi]; exact hl i hi

open Classical in
/-- The part of the coordinates in `A`. -/
noncomputable def volExt (A : Set (Fin n)) (y : A → ℝ) : Fin n → ℝ :=
  fun i => if h : i ∈ A then y ⟨i, h⟩ else 0

lemma vol_measurable_ext (A : Set (Fin n)) : Measurable (volExt A) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i ∈ A
  · simpa [volExt, h] using measurable_pi_apply _
  · simp [volExt, h]

lemma vol_ext_apply {A : Set (Fin n)} (y : A → ℝ) (i : A) : volExt A y i = y i := by
  simp [volExt]

lemma vol_inter_eq (A : Set (Fin n)) [i₁ : Fintype A] [i₂ : Fintype ↥Aᶜ] {E F : Set (Fin n → ℝ)}
    (hEA : VolDep A E) (hFA : VolDep Aᶜ F) :
    volume (E ∩ F) = volume (volExt A ⁻¹' E) * volume (volExt Aᶜ ⁻¹' F) := by
  classical
  obtain rfl : i₁ = Subtype.fintype (fun i => i ∈ A) := Subsingleton.elim _ _
  obtain rfl : i₂ = Subtype.fintype (fun i => ¬ i ∈ A) := Subsingleton.elim _ _
  have mp := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun i => i ∈ A)
  have h : E ∩ F = (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun i => i ∈ A)) ⁻¹'
      ((volExt A ⁻¹' E) ×ˢ (volExt Aᶜ ⁻¹' F)) := by
    ext l
    simp only [mem_inter_iff, mem_preimage, mem_prod]
    refine and_congr ⟨hEA _ _ fun i hi => ?_, hEA _ _ fun i hi => ?_⟩
      ⟨hFA _ _ fun i hi => ?_, hFA _ _ fun i hi => ?_⟩
    · exact (vol_ext_apply (A := A) (fun j => l j) ⟨i, hi⟩).symm
    · exact vol_ext_apply (A := A) (fun j => l j) ⟨i, hi⟩
    · exact (vol_ext_apply (A := Aᶜ) (fun j => l j) ⟨i, hi⟩).symm
    · exact vol_ext_apply (A := Aᶜ) (fun j => l j) ⟨i, hi⟩
  rw [h, mp.measure_preimage_equiv]
  exact Measure.prod_prod _ _

lemma vol_cube_ext (A : Set (Fin n)) [Fintype A] : volume (volExt A ⁻¹' volCube A) = 1 := by
  have : volExt A ⁻¹' volCube A = Icc 0 1 := by
    ext y
    simp only [mem_preimage, volCube, mem_ofPred_eq, mem_Icc, Pi.le_def]
    constructor
    · intro h
      exact ⟨fun i => by simpa [vol_ext_apply] using (h i i.2).1,
        fun i => by simpa [vol_ext_apply] using (h i i.2).2⟩
    · rintro ⟨h1, h2⟩ i hi
      have := vol_ext_apply y ⟨i, hi⟩
      simp only at this
      rw [this]
      exact ⟨h1 _, h2 _⟩
  rw [this, Real.volume_Icc_pi]
  simp

lemma vol_inter_cube (A : Set (Fin n)) [Fintype A] {E : Set (Fin n → ℝ)}
    (hEA : VolDep A E) : volume (E ∩ volCube Aᶜ) = volume (volExt A ⁻¹' E) := by
  classical
  rw [vol_inter_eq A hEA (volDep_cube _), vol_cube_ext,
    mul_one]

/-- **Independence of disjoint sets of coordinates.** -/
lemma vol_indep (A : Set (Fin n)) {E F : Set (Fin n → ℝ)} (hEA : VolDep A E) (hFA : VolDep Aᶜ F) :
    volume (E ∩ F) = volume (E ∩ volCube Aᶜ) * volume (F ∩ volCube A) := by
  classical
  have h := vol_inter_cube Aᶜ hFA
  rw [compl_compl] at h
  rw [vol_inter_eq A hEA hFA, vol_inter_cube A hEA, h]

lemma vol_cube_univ : volume (volCube (univ : Set (Fin n))) = 1 := by
  have : volCube (univ : Set (Fin n)) = Icc 0 1 := by
    ext l; simp [volCube, Pi.le_def, forall_and]
  rw [this, Real.volume_Icc_pi]; simp

/-- Independence for a finite family. -/
lemma vol_prod {κ : Type*} [DecidableEq κ] (t : Finset κ) {E : κ → Set (Fin n → ℝ)}
    {B : κ → Set (Fin n)} (hEB : ∀ k, VolDep (B k) (E k))
    (hB : ∀ k l, k ≠ l → Disjoint (B k) (B l)) :
    volume ((⋂ k ∈ t, E k) ∩ volCube (⋃ k ∈ t, B k)ᶜ) = ∏ k ∈ t, volume (E k ∩ volCube (B k)ᶜ) := by
  induction t using Finset.induction_on with
  | empty => simp [vol_cube_univ]
  | insert a t ha ih =>
    have h1 : (⋂ k ∈ insert a t, E k) ∩ volCube (⋃ k ∈ insert a t, B k)ᶜ =
        E a ∩ ((⋂ k ∈ t, E k) ∩ volCube (⋃ k ∈ insert a t, B k)ᶜ) := by
      rw [Finset.set_biInter_insert, inter_assoc]
    have h2 : ∀ k ∈ t, B k ⊆ (B a)ᶜ := fun k hk =>
      (hB k a fun h => ha (h ▸ hk)).subset_compl_right
    have h3 : VolDep (B a)ᶜ ((⋂ k ∈ t, E k) ∩ volCube (⋃ k ∈ insert a t, B k)ᶜ) := by
      refine VolDep.inter ?_ ((volDep_cube _).mono ?_)
      · intro l l' hl h
        simp only [mem_iInter] at h ⊢
        exact fun k hk => ((hEB k).mono (h2 k hk)) l l' hl (h k hk)
      · exact compl_subset_compl.2 (subset_biUnion_of_mem (u := B) (Finset.mem_insert_self a t))
    rw [h1, vol_indep (B a) (hEB a) h3,
      Finset.prod_insert ha, ← ih]
    congr 2
    rw [inter_assoc]
    congr 1
    ext l
    simp only [volCube, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists,
      Finset.mem_insert, forall_eq_or_imp]
    constructor
    · rintro ⟨h5, h6⟩ i hi
      by_cases hia : i ∈ B a
      · exact h6 i hia
      · exact h5 i ⟨hia, hi⟩
    · intro h5
      exact ⟨fun i hi => h5 i hi.2, fun i hi => h5 i fun k hk hik => h2 k hk hik hi⟩

/-- Comparison of two volumes by the sections in the direction of the coordinate `i`. -/
lemma vol_fiber {E F : Set (Fin n → ℝ)} (hE : MeasurableSet E) (hF : MeasurableSet F) (i : Fin n)
    {c C : ℝ≥0∞} (h : ∀ l ∈ E, c * volume {t : ℝ | Function.update l i t ∈ E} ≤
      C * volume {t : ℝ | Function.update l i t ∈ F}) :
    c * volume E ≤ C * volume F := by
  classical
  have key : ∀ (c : ℝ≥0∞) {E : Set (Fin n → ℝ)}, MeasurableSet E → ∀ x : Fin n → ℝ,
      (∫⋯∫⁻_{i}, (fun l => c * E.indicator 1 l) ∂fun _ => (volume : Measure ℝ)) x =
        c * volume {t : ℝ | Function.update x i t ∈ E} := by
    intro c E hE x
    have hm : MeasurableSet {t : ℝ | Function.update x i t ∈ E} :=
      hE.preimage (measurable_update x)
    rw [lmarginal_singleton]
    change ∫⁻ t : ℝ, c * E.indicator 1 (Function.update x i t) = _
    rw [← lintegral_indicator_one hm]
    exact lintegral_const_mul c ((measurable_one.indicator hE).comp (measurable_update x))
  have m : ∀ (c : ℝ≥0∞) {E : Set (Fin n → ℝ)}, MeasurableSet E →
      Measurable fun l => c * E.indicator (1 : (Fin n → ℝ) → ℝ≥0∞) l := fun c E hE =>
    (measurable_one.indicator hE).const_mul c
  have h1 := lintegral_le_of_lmarginal_le (μ := fun _ : Fin n => (volume : Measure ℝ)) {i} (m c hE)
    (m C hF) fun x => by
      rw [key c hE, key C hF]
      rcases eq_empty_or_nonempty {t : ℝ | Function.update x i t ∈ E} with h0 | ⟨t, ht⟩
      · simp [h0]
      · simpa using h _ ht
  rw [← volume_pi, lintegral_const_mul _ (measurable_one.indicator hE),
    lintegral_const_mul _ (measurable_one.indicator hF), lintegral_indicator_one hE,
    lintegral_indicator_one hF] at h1
  exact h1

/-- Volume of the image by a diagonal affine map. -/
lemma vol_affine {c d : Fin n → ℝ} (hc : ∀ i, 0 < c i) (S : Set (Fin n → ℝ)) :
    volume ((fun l : Fin n → ℝ => fun i => c i * l i + d i) '' S) =
      ENNReal.ofReal (∏ i, c i) * volume S := by
  have h1 : (fun l : Fin n → ℝ => fun i => c i * l i + d i) =
      (fun l => l + d) ∘ (Matrix.toLin' (Matrix.diagonal c)) := by
    funext l i
    simp [Matrix.mulVec_diagonal]
  rw [h1, image_comp, image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap, LinearMap.det_toLin', Matrix.det_diagonal,
    abs_of_pos (Finset.prod_pos fun i _ => hc i)]

end Basic

/-! ## Basic bounds -/

section Volume
variable {n : ℕ} {r : Fin n → Fin n → Prop}

/-- Reindexing: the volume for `s` is the volume of an order polytope in dimension `m = |s|`. -/
lemma vol_reindex (r : Fin n → Fin n → Prop) (s : Set (Fin n)) (a b : Fin n → ℝ) {m : ℕ}
    (e : Fin m ≃ s) : volume (volLab r s a b) =
      volume (labelings (fun i j => r (e i) (e j)) (fun i => a (e i)) fun i => b (e i)) := by
  classical
  rw [volLab, vol_inter_cube s (volDep_core r s a b),
    ← (volume_measurePreserving_piCongrLeft (fun _ : s => ℝ) e).measure_preimage_equiv]
  congr 1
  ext l
  have h : ∀ i, volExt s (MeasurableEquiv.piCongrLeft (fun _ : s => ℝ) e l) (e i) = l i := by
    intro i
    rw [vol_ext_apply]
    exact Equiv.piCongrLeft_apply_apply (fun _ : s => ℝ) e l i
  simp only [mem_preimage, volCore, labelings, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
    · simpa only [h] using h1 _ (e i).2 _ (e j).2 hij
    · simpa only [h] using (h2 _ (e i).2).1
    · simpa only [h] using (h2 _ (e i).2).2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi j hj hij => ?_, fun i hi => ?_⟩
    · have := h1 (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) (by simpa using hij)
      rw [← h, ← h] at this
      simpa using this
    · have h4 := h2 (e.symm ⟨i, hi⟩)
      have h5 := h3 (e.symm ⟨i, hi⟩)
      rw [← h] at h4 h5
      exact ⟨by simpa using h4, by simpa using h5⟩

lemma vol_exists_linExt (r : Fin n → Fin n → Prop) [IsStrictOrder (Fin n) r] :
    ∃ e : Equiv.Perm (Fin n), ∀ i j, r i j → e i < e j := by
  classical
  let _ : PartialOrder (Fin n) := partialOrderOfSO r
  obtain ⟨L, hL⟩ := RankJump.linExt_nonempty (Fin n)
  refine ⟨L.trans (finCongr (Fintype.card_fin n)), fun i j h => ?_⟩
  have : L i < L j := hL h
  simpa using this

/-- The labels `0` and `1` are admissible with margin `1`. -/
theorem admissible_unit (s : Set (Fin n)) : Admissible r s 0 1 1 :=
  ⟨fun _ _ _ _ _ => ⟨le_rfl, le_rfl⟩, 0, fun _ _ _ _ _ => le_rfl, fun _ _ => by simp⟩

theorem lvolOn_univ : lvolOn r univ 0 1 = lvol r := by
  classical
  simp [lvolOn, lvol]

lemma Admissible.vol_mono {s s' : Set (Fin n)} {a b : Fin n → ℝ} {δ δ' : ℝ}
    (h : Admissible r s a b δ) (hs : s' ⊆ s) (hδ : δ' ≤ δ) : Admissible r s' a b δ' := by
  obtain ⟨h1, θ, h2, h3⟩ := h
  exact ⟨fun i hi j hj => h1 i (hs hi) j (hs hj), θ, fun i hi j hj => h2 i (hs hi) j (hs hj),
    fun i hi => ⟨(h3 i (hs hi)).1, by linarith [(h3 i (hs hi)).2]⟩⟩

lemma vol_lab_ge [IsStrictOrder (Fin n) r] {s : Set (Fin n)} {a b : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (h : Admissible r s a b δ) :
    ENNReal.ofReal ((δ / (n + 2)) ^ n) ≤ volume (volLab r s a b) := by
  classical
  obtain ⟨-, θ, h2, h3⟩ := h
  obtain ⟨e, he⟩ := vol_exists_linExt r
  have hn : (0 : ℝ) < n + 2 := by positivity
  set w := δ / (n + 2) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := by rw [hw, div_le_one hn]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsub : Icc (s.piecewise (fun i => θ i + w * (e i : ℕ)) 0)
      (s.piecewise (fun i => θ i + w * ((e i : ℕ) + 1)) 1) ⊆ volLab r s a b := by
    rintro l ⟨h4, h5⟩
    have h6 : ∀ i ∈ s, θ i + w * (e i : ℕ) ≤ l i ∧ l i ≤ θ i + w * ((e i : ℕ) + 1) := fun i hi =>
      ⟨by simpa [hi] using h4 i, by simpa [hi] using h5 i⟩
    refine ⟨⟨fun i hi j hj hij => ?_, fun i hi => ⟨?_, ?_⟩⟩, fun i hi => ?_⟩
    · have h7 : ((e i : ℕ) : ℝ) + 1 ≤ (e j : ℕ) := by exact_mod_cast he i j hij
      have := mul_le_mul_of_nonneg_left h7 hw0.le
      linarith [(h6 i hi).2, (h6 j hj).1, h2 i hi j hj hij]
    · have : 0 ≤ w * (e i : ℕ) := by positivity
      linarith [(h6 i hi).1, (h3 i hi).1]
    · have h7 : ((e i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (e i).2
      have h8 : w * ((e i : ℕ) + 1) ≤ w * (n + 2) := mul_le_mul_of_nonneg_left (by linarith) hw0.le
      have h9 : w * (n + 2) = δ := by rw [hw]; field_simp
      linarith [(h6 i hi).2, (h3 i hi).2]
    · have hi' : i ∉ s := hi
      exact ⟨by simpa [hi'] using h4 i, by simpa [hi'] using h5 i⟩
  refine le_trans ?_ (measure_mono hsub)
  rw [Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg]
  · refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans (le_of_eq (by simp : w ^ n = ∏ _i : Fin n, w)) ?_
    refine Finset.prod_le_prod₀ (fun _ _ => hw0.le) fun i _ => ?_
    by_cases hi : i ∈ s
    · simp only [hi, piecewise_eq_of_mem]; linarith
    · simpa [hi] using hw1
  · intro i _
    by_cases hi : i ∈ s
    · simp only [hi, piecewise_eq_of_mem]; linarith
    · simp [hi]

lemma vol_lab_pos [IsStrictOrder (Fin n) r] {s : Set (Fin n)} {a b : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : Admissible r s a b δ) : 0 < volume (volLab r s a b) := by
  have h1 : 0 < min δ 1 := lt_min hδ one_pos
  refine lt_of_lt_of_le ?_ (vol_lab_ge h1 (min_le_right _ _)
    (h.vol_mono subset_rfl (min_le_left _ _)))
  exact ENNReal.ofReal_pos.2 (by positivity)

lemma vol_toReal_pos [IsStrictOrder (Fin n) r] {s : Set (Fin n)} {a b : Fin n → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (h : Admissible r s a b δ) : 0 < (volume (volLab r s a b)).toReal :=
  ENNReal.toReal_pos (vol_lab_pos hδ h).ne' (vol_lab_ne_top r s a b)

lemma vol_unit_pos [IsStrictOrder (Fin n) r] (s : Set (Fin n)) :
    0 < (volume (volLab r s 0 1)).toReal := vol_toReal_pos one_pos (admissible_unit s)

/-- Two-sided bound; in particular the volume is positive. -/
theorem lvolOn_mem [IsStrictOrder (Fin n) r] {s : Set (Fin n)} {a b : Fin n → ℝ} {δ B : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB : 1 ≤ B) (h : Admissible r s a b δ)
    (hb : ∀ i ∈ s, b i - a i ≤ B) :
    0 < volume (labelings (fun i j => i ∈ s ∧ j ∈ s ∧ r i j) (open Classical in s.piecewise a 0)
      (open Classical in s.piecewise b 1)) ∧
    -(n * Real.log ((n + 2) / δ)) ≤ lvolOn r s a b ∧ lvolOn r s a b ≤ n * Real.log B := by
  classical
  have hn : (0 : ℝ) < n + 2 := by positivity
  refine ⟨by rw [vol_labelings_eq]; exact vol_lab_pos hδ h, ?_, ?_⟩
  · have h1 := ENNReal.toReal_mono (vol_lab_ne_top r s a b) (vol_lab_ge hδ hδ1 h)
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    rw [vol_lvolOn_eq]
    refine le_trans (le_of_eq ?_) h2
    rw [← inv_div (n + 2 : ℝ) δ, Real.log_inv]; ring
  · have h1 : volume (volLab r s a b) ≤ ENNReal.ofReal (B ^ n) := by
      refine (measure_mono (vol_lab_subset_Icc r s a b)).trans ?_
      rw [Real.volume_Icc_pi, ENNReal.ofReal_pow (by linarith)]
      refine (Finset.prod_le_prod (g := fun _ => ENNReal.ofReal B) fun i _ => ?_).trans_eq (by simp)
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hi : i ∈ s
      · simpa [hi] using hb i hi
      · simpa [hi] using hB
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (by positivity)] at h2
    rw [vol_lvolOn_eq, ← Real.log_pow]
    exact Real.log_le_log (vol_toReal_pos hδ h) h2

/-- Fewer relations and wider bounds. -/
theorem lvolOn_mono [IsStrictOrder (Fin n) r] {r' : Fin n → Fin n → Prop} {s : Set (Fin n)}
    {a b a' b' : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (h : Admissible r s a b δ)
    (hr : ∀ i ∈ s, ∀ j ∈ s, r' i j → r i j) (ha : ∀ i ∈ s, a' i ≤ a i) (hb : ∀ i ∈ s, b i ≤ b' i) :
    lvolOn r s a b ≤ lvolOn r' s a' b' := by
  rw [vol_lvolOn_eq, vol_lvolOn_eq]
  refine Real.log_le_log (vol_toReal_pos hδ h) (ENNReal.toReal_mono (vol_lab_ne_top _ _ _ _)
    (measure_mono ?_))
  rintro l ⟨⟨h1, h2⟩, h3⟩
  exact ⟨⟨fun i hi j hj hij => h1 i hi j hj (hr i hi j hj hij),
    fun i hi => ⟨(ha i hi).trans (h2 i hi).1, (h2 i hi).2.trans (hb i hi)⟩⟩, h3⟩

/-- Forget the relations between the parts `{f = k}`. -/
theorem lvolOn_le_sum [IsStrictOrder (Fin n) r] {κ : Type*} [DecidableEq κ] (f : Fin n → κ)
    (t : Finset κ) {s : Set (Fin n)} {a b : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : Admissible r s a b δ) (hf : ∀ i ∈ s, f i ∈ t) :
    lvolOn r s a b ≤ ∑ k ∈ t, lvolOn r (s ∩ f ⁻¹' {k}) a b := by
  have hp := vol_prod t (E := fun k => volCore r (s ∩ f ⁻¹' {k}) a b) (B := fun k => s ∩ f ⁻¹' {k})
    (fun k => volDep_core _ _ _ _) fun k l hkl => by
      rw [Set.disjoint_left]
      rintro i ⟨-, h1⟩ ⟨-, h2⟩
      exact hkl (h1.symm.trans h2)
  have hu : (⋃ k ∈ t, s ∩ f ⁻¹' {k}) = s := by
    ext i
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, exists_prop]
    exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨f i, hf i h, h, rfl⟩⟩
  rw [hu] at hp
  have hsub : volLab r s a b ⊆ (⋂ k ∈ t, volCore r (s ∩ f ⁻¹' {k}) a b) ∩ volCube sᶜ := by
    rintro l ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h3⟩
    simp only [mem_iInter]
    exact fun k _ => ⟨fun i hi j hj => h1 i hi.1 j hj.1, fun i hi => h2 i hi.1⟩
  have h1 := (measure_mono hsub).trans_eq hp
  have h2 : ∀ k ∈ t, (volume (volLab r (s ∩ f ⁻¹' {k}) a b)).toReal ≠ 0 := fun k _ =>
    (vol_toReal_pos hδ (h.vol_mono inter_subset_left le_rfl)).ne'
  simp only [vol_lvolOn_eq]
  rw [← Real.log_prod h2, ← ENNReal.toReal_prod]
  exact Real.log_le_log (vol_toReal_pos hδ h) (ENNReal.toReal_mono
    (ENNReal.prod_ne_top fun k _ => vol_lab_ne_top _ _ _ _) h1)

/-- Labels in a constant interval. -/
theorem lvolOn_const [IsStrictOrder (Fin n) r] (s : Set (Fin n)) {a b : Fin n → ℝ} {α β : ℝ}
    (h : α < β) (ha : ∀ i ∈ s, a i = α) (hb : ∀ i ∈ s, b i = β) :
    lvolOn r s a b = s.ncard * Real.log (β - α) + lvolOn r s 0 1 := by
  classical
  have hβ : 0 < β - α := sub_pos.2 h
  let c : Fin n → ℝ := fun i => if i ∈ s then β - α else 1
  let d : Fin n → ℝ := fun i => if i ∈ s then α else 0
  have hc : ∀ i, 0 < c i := fun i => by simp only [c]; split_ifs <;> [exact hβ; exact one_pos]
  have himg : volLab r s a b =
      (fun l : Fin n → ℝ => fun i => c i * l i + d i) '' volLab r s 0 1 := by
    ext l
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun i => (l i - d i) / c i,
        ⟨⟨fun i hi j hj hij => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩, ?_⟩
      · simp only [c, d, hi, hj, ite_true]
        have := h1 i hi j hj hij
        gcongr
      · have := h2 i hi
        rw [ha i hi, hb i hi] at this
        simp only [c, d, hi, ite_true, Pi.zero_apply, Pi.one_apply]
        exact ⟨div_nonneg (by linarith [this.1]) hβ.le, (div_le_one hβ).2 (by linarith [this.2])⟩
      · have hi' : i ∉ s := hi
        simpa [c, d, hi'] using h3 i hi
      · funext i
        have := (hc i).ne'
        field_simp
        ring
    · rintro ⟨l, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      refine ⟨⟨fun i hi j hj hij => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
      · simp only [c, d, hi, hj, ite_true]
        have := h1 i hi j hj hij
        gcongr
      · have := h2 i hi
        rw [ha i hi, hb i hi]
        simp only [c, d, hi, ite_true]
        simp only [Pi.zero_apply, Pi.one_apply, mem_Icc] at this
        constructor <;> nlinarith [this.1, this.2]
      · have hi' : i ∉ s := hi
        simpa [c, d, hi'] using h3 i hi
  have hprod : ∏ i, c i = (β - α) ^ s.ncard := by
    simp only [c]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    rw [Set.ncard_eq_toFinset_card' s]
    congr 1
    ext i; simp
  rw [vol_lvolOn_eq, vol_lvolOn_eq, himg, vol_affine hc, ENNReal.toReal_mul, hprod,
    ENNReal.toReal_ofReal (by positivity), Real.log_mul (by positivity) (vol_unit_pos s).ne',
    Real.log_pow]

/-- Levels of an isotone function: the labels of the level `k` are taken in `[k h, (k + 1) h]`. -/
theorem lvol_ge_levels [IsStrictOrder (Fin n) r] (g : Fin n → ℕ) (hg : ∀ i j, r i j → g i ≤ g j)
    {M : ℕ} (hM : ∀ i, g i < M) {h : ℝ} (hh : 0 < h) (hhM : M * h ≤ 1) :
    n * Real.log h + ∑ k ∈ Finset.range M, lvolOn r (g ⁻¹' {k}) 0 1 ≤ lvol r := by
  let a : ℕ → Fin n → ℝ := fun k _ => k * h
  let b : ℕ → Fin n → ℝ := fun k _ => (k + 1) * h
  have hp := vol_prod (Finset.range M) (E := fun k => volCore r (g ⁻¹' {k}) (a k) (b k))
    (B := fun k => g ⁻¹' {k}) (fun k => volDep_core _ _ _ _) fun k l hkl => by
      rw [Set.disjoint_left]
      exact fun i h1 h2 => hkl (h1.symm.trans h2)
  have hu : (⋃ k ∈ Finset.range M, g ⁻¹' {k}) = univ := by
    ext i; simp [hM i]
  have hsub : (⋂ k ∈ Finset.range M, volCore r (g ⁻¹' {k}) (a k) (b k)) ∩
      volCube (⋃ k ∈ Finset.range M, g ⁻¹' {k})ᶜ ⊆ volLab r univ 0 1 := by
    rw [hu]
    rintro l ⟨h1, h2⟩
    simp only [mem_iInter, Finset.mem_range] at h1
    have h3 : ∀ i, (g i : ℝ) * h ≤ l i ∧ l i ≤ (g i + 1) * h := fun i =>
      (h1 (g i) (hM i)).2 i rfl
    refine ⟨⟨fun i _ j _ hij => ?_, fun i _ => ⟨?_, ?_⟩⟩, h2⟩
    · rcases (hg i j hij).eq_or_lt with h4 | h4
      · exact (h1 (g j) (hM j)).1 i h4 j rfl hij
      · have h5 : ((g i : ℝ) + 1) ≤ g j := by exact_mod_cast h4
        exact (h3 i).2.trans ((mul_le_mul_of_nonneg_right h5 hh.le).trans (h3 j).1)
    · exact (by positivity : (0 : ℝ) ≤ g i * h).trans (h3 i).1
    · have h5 : ((g i : ℝ) + 1) ≤ M := by exact_mod_cast hM i
      exact (h3 i).2.trans ((mul_le_mul_of_nonneg_right h5 hh.le).trans hhM)
  have hlog : ∀ k, lvolOn r (g ⁻¹' {k}) (a k) (b k) =
      (g ⁻¹' {k}).ncard * Real.log h + lvolOn r (g ⁻¹' {k}) 0 1 := fun k => by
    rw [lvolOn_const (r := r) (g ⁻¹' {k}) (α := k * h) (β := (k + 1) * h) (by linarith)
      (fun _ _ => rfl) fun _ _ => rfl]
    congr 3; ring
  have hcard : (n : ℝ) = ∑ k ∈ Finset.range M, ((g ⁻¹' {k}).ncard : ℝ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.range M)
      fun i _ => by simpa using hM i
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rw [← Nat.cast_sum]
    refine congrArg _ (h1.trans (Finset.sum_congr rfl fun k _ => ?_))
    rw [← Set.ncard_coe_finset]
    congr 1; ext i; simp
  have hpos : ∀ k, 0 < (volume (volLab r (g ⁻¹' {k}) (a k) (b k))).toReal := fun k =>
    vol_toReal_pos hh ⟨fun _ _ _ _ _ => ⟨le_rfl, le_rfl⟩, a k, fun _ _ _ _ _ => le_rfl,
      fun i _ => ⟨le_rfl, by simp only [a, b]; linarith⟩⟩
  have h1 : ∏ k ∈ Finset.range M, volume (volLab r (g ⁻¹' {k}) (a k) (b k)) ≤
      volume (volLab r univ 0 1) := hp.symm.trans_le (measure_mono hsub)
  have h2 := ENNReal.toReal_mono (vol_lab_ne_top _ _ _ _) h1
  rw [ENNReal.toReal_prod] at h2
  have h3 := Real.log_le_log (Finset.prod_pos fun k _ => hpos k) h2
  rw [Real.log_prod fun k _ => (hpos k).ne'] at h3
  rw [← lvolOn_univ, vol_lvolOn_eq r univ, hcard, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) h3
  rw [← hlog, vol_lvolOn_eq]

lemma vol_poly_eq (r : Fin n → Fin n → Prop) (s : Set (Fin n)) : poly r s = volLab r s 0 1 := by
  ext l
  simp only [poly, volLab, volCore, volCube, mem_ofPred_eq, mem_inter_iff, mem_compl_iff,
    Pi.zero_apply, Pi.one_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2, fun i _ => h1 i⟩, fun i _ => h1 i⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun i => by by_cases hi : i ∈ s; exacts [h2 i hi, h3 i hi], h1⟩

/-- Logarithmic version of `glue`. -/
lemma vol_glue_log [IsStrictOrder (Fin n) r] (s A : Set (Fin n))
    (hA : ∀ i ∈ s, ∀ j ∈ s, r i j → j ∈ A → i ∈ A) (T : Finset (Fin n))
    (hT : ∀ i ∈ s, ∀ j ∈ s, r i j → i ∈ A → j ∉ A → i ∈ T ∧ j ∈ T) :
    lvolOn r (s ∩ A) 0 1 + lvolOn r (s ∩ Aᶜ) 0 1 - Real.log 2 * T.card ≤ lvolOn r s 0 1 := by
  classical
  set r' : Fin n → Fin n → Prop := fun i j => i ∈ s ∧ j ∈ s ∧ r i j with hr'
  have h1 := glue r' (fun i j k h h' => ⟨h.1, h'.2.1, _root_.trans h.2.2 h'.2.2⟩) (A ∪ sᶜ)
    (fun i j h hj => Or.inl (hA i h.1 j h.2.1 h.2.2 (hj.resolve_right fun h' => h' h.2.1))) T
    fun i j h hi hj => hT i h.1 j h.2.1 h.2.2 (hi.resolve_right fun h' => h' h.1)
      fun h' => hj (Or.inl h')
  have hs : (A ∪ sᶜ)ᶜ = s ∩ Aᶜ := by ext i; simp [and_comm]
  have h2 : poly r' (A ∪ sᶜ) ∩ poly r' (A ∪ sᶜ)ᶜ =
      volCore r (s ∩ A) 0 1 ∩ volLab r (s ∩ Aᶜ) 0 1 := by
    rw [hs]
    ext l
    simp only [poly, volLab, volCore, volCube, mem_ofPred_eq, mem_inter_iff, mem_compl_iff,
      Pi.zero_apply, Pi.one_apply, hr', mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨fun i hi j hj hij => h2 i (Or.inl hi.2) j (Or.inl hj.2) ⟨hi.1, hj.1, hij⟩,
        fun i _ => h1 i⟩, ⟨fun i hi j hj hij => h4 i hi j hj ⟨hi.1, hj.1, hij⟩, fun i _ => h1 i⟩,
        fun i _ => h1 i⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
      have h6 : ∀ i, l i ∈ Icc (0 : ℝ) 1 := fun i => by
        by_cases hi : i ∈ s ∧ i ∉ A
        exacts [h4 i hi, h5 i hi]
      refine ⟨⟨h6, fun i hi j hj hij => ?_⟩, h6, fun i hi j hj hij => h3 i hi j hj hij.2.2⟩
      exact h1 i ⟨hij.1, hi.resolve_right fun h' => h' hij.1⟩ j
        ⟨hij.2.1, hj.resolve_right fun h' => h' hij.2.1⟩ hij.2.2
  have h3 : volume (volCore r (s ∩ A) 0 1 ∩ volLab r (s ∩ Aᶜ) 0 1) =
      volume (volLab r (s ∩ A) 0 1) * volume (volLab r (s ∩ Aᶜ) 0 1) := by
    have h4 : volCore r (s ∩ A) 0 1 ∩ volLab r (s ∩ Aᶜ) 0 1 = volCore r (s ∩ A) 0 1 ∩
        (volCore r (s ∩ Aᶜ) 0 1 ∩ volCube (s ∩ A ∪ s ∩ Aᶜ)ᶜ) := by
      ext l
      simp only [volLab, volCore, volCube, mem_inter_iff, mem_ofPred_eq, Pi.zero_apply,
        Pi.one_apply]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun i hi => h3 i fun h => hi (Or.inr h)⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun i hi => ?_⟩
        by_cases h : i ∈ s ∩ A
        · exact h1.2 i h
        · exact h3 i fun h' => h'.elim h hi
    rw [h4, vol_indep (s ∩ A) (volDep_core _ _ _ _) (((volDep_core _ _ _ _).mono ?_).inter
      ((volDep_cube _).mono ?_))]
    · congr 2
      ext l
      simp only [volLab, volCore, volCube, mem_inter_iff, mem_ofPred_eq, Pi.zero_apply,
        Pi.one_apply]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun i hi => ?_⟩
        by_cases h : i ∈ s ∩ A
        · exact h3 i h
        · exact h2 i fun h' => h'.elim h hi
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun i hi => h2 i fun h => hi (Or.inr h)⟩, fun i hi => h2 i fun h => h.2 hi.2⟩
    · exact fun i hi h => hi.2 h.2
    · exact compl_subset_compl.2 subset_union_left
  have h5 : poly r' univ = volLab r s 0 1 := by
    rw [← vol_labelings_eq]
    ext l
    simp only [poly, labelings, mem_ofPred_eq, mem_univ, true_implies, hr']
    have h6 : (∀ i, l i ∈ Icc (0 : ℝ) 1) ↔ (∀ i, (s.piecewise 0 0 : Fin n → ℝ) i ≤ l i) ∧
        ∀ i, l i ≤ (s.piecewise 1 1 : Fin n → ℝ) i := by
      simp [piecewise_same, forall_and]
    rw [h6]
    tauto
  rw [h2, h3, h5] at h1
  have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (vol_lab_ne_top _ _ _ _)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h6
  have p1 := vol_unit_pos (r := r) (s ∩ A)
  have p2 := vol_unit_pos (r := r) (s ∩ Aᶜ)
  have h7 := Real.log_le_log (mul_pos p1 p2) h6
  rw [Real.log_mul p1.ne' p2.ne', Real.log_mul (by positivity) (vol_unit_pos s).ne',
    Real.log_pow] at h7
  simp only [vol_lvolOn_eq]
  linarith

open Classical in
/-- Cuts by the levels of an isotone function: each cut costs `log 2` for each point that has a
relation across the cut. -/
theorem lvolOn_ge_cuts [IsStrictOrder (Fin n) r] (s : Set (Fin n)) (g : Fin n → ℤ)
    (hg : ∀ i ∈ s, ∀ j ∈ s, r i j → g i ≤ g j) (t : Finset ℤ) (ht : ∀ i ∈ s, g i ∈ t) :
    ∑ k ∈ t, lvolOn r (s ∩ g ⁻¹' {k}) 0 1 - Real.log 2 * ∑ k ∈ t,
      (Finset.card {i | i ∈ s ∧ ∃ j ∈ s, (r i j ∧ g i ≤ k ∧ k < g j) ∨
        (r j i ∧ g j ≤ k ∧ k < g i)} : ℝ)
      ≤ lvolOn r s 0 1 := by
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  induction t using Finset.induction_on_min generalizing s with
  | empty =>
    have hs : s = ∅ := eq_empty_iff_forall_notMem.2 fun i hi => by simpa using ht i hi
    subst hs
    have : volLab r ∅ 0 1 = volCube univ := by ext l; simp [volLab, volCore, volCube]
    simp [vol_lvolOn_eq, this, vol_cube_univ]
  | insert m t hm ih =>
    have hmt : m ∉ t := fun h => lt_irrefl _ (hm m h)
    set A : Set (Fin n) := g ⁻¹' {m} with hA
    have hge : ∀ i ∈ s, m ≤ g i := fun i hi => by
      rcases Finset.mem_insert.1 (ht i hi) with h | h
      · exact h.ge
      · exact (hm _ h).le
    have h1 := ih (s ∩ Aᶜ) (fun i hi j hj => hg i hi.1 j hj.1) fun i hi =>
      (Finset.mem_insert.1 (ht i hi.1)).resolve_left hi.2
    set c : Set (Fin n) → ℤ → Finset (Fin n) := fun s k => {i | i ∈ s ∧ ∃ j ∈ s,
      (r i j ∧ g i ≤ k ∧ k < g j) ∨ (r j i ∧ g j ≤ k ∧ k < g i)} with hc
    have h2 := vol_glue_log (r := r) s A (fun i hi j hj hij hjA =>
        le_antisymm ((hg i hi j hj hij).trans (le_of_eq hjA)) (hge i hi)) (c s m)
      fun i hi j hj hij hiA hjA => by
        have h3 : g i ≤ m := le_of_eq hiA
        have h4 : m < g j := lt_of_le_of_ne (hge j hj) fun h => hjA h.symm
        simp only [hc, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hi, j, hj, Or.inl ⟨hij, h3, h4⟩⟩, hj, i, hi, Or.inr ⟨hij, h3, h4⟩⟩
    have h3 : ∀ k ∈ t, lvolOn r (s ∩ Aᶜ ∩ g ⁻¹' {k}) 0 1 = lvolOn r (s ∩ g ⁻¹' {k}) 0 1 := by
      intro k hk
      congr 1
      ext i
      simp only [hA, mem_inter_iff, mem_compl_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => hmt (h' ▸ h.2 ▸ hk)⟩, h.2⟩⟩
    have h4 : ∑ k ∈ t, ((c (s ∩ Aᶜ) k).card : ℝ) ≤ ∑ k ∈ t, ((c s k).card : ℝ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      refine Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)
      simp only [hc, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      obtain ⟨hi, j, hj, h⟩ := hi
      exact ⟨hi.1, j, hj.1, h⟩
    rw [Finset.sum_congr rfl h3] at h1
    change _ - Real.log 2 * ∑ k ∈ insert m t, ((c s k).card : ℝ) ≤ _
    change _ - Real.log 2 * ∑ k ∈ t, ((c (s ∩ Aᶜ) k).card : ℝ) ≤ _ at h1
    rw [Finset.sum_insert hmt, Finset.sum_insert hmt]
    have h5 := mul_le_mul_of_nonneg_left h4 hl2
    linarith

end Volume

/-! ## Volumes and permutations -/

section Perm
variable {n : ℕ}

/-- The labels in `[0, 1]` whose order is given by `σ`. -/
def volSimplex (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {l | (∀ i, l i ∈ Icc (0 : ℝ) 1) ∧ ∀ i j, σ i < σ j → l i < l j}

/-- Sets of labels that are invariant by the permutations. -/
def VolSym (S : Set (Fin n → ℝ)) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (l : Fin n → ℝ), l ∈ S → (fun i => l (π i)) ∈ S

lemma vol_measurable_simplex (σ : Equiv.Perm (Fin n)) : MeasurableSet (volSimplex σ) := by
  have : volSimplex σ = (⋂ i, {l | l i ∈ Icc (0 : ℝ) 1}) ∩
      ⋂ i, ⋂ j, ⋂ _ : σ i < σ j, {l | l i < l j} := by
    ext l; simp [volSimplex]
  rw [this]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_) (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_)
  · exact measurableSet_Icc.preimage (measurable_pi_apply i)
  · exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

lemma vol_simplex_one (σ : Equiv.Perm (Fin n)) {S : Set (Fin n → ℝ)} (hS : VolSym S) :
    volume (volSimplex σ ∩ S) = volume (volSimplex 1 ∩ S) := by
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ).measure_preimage_equiv
    (volSimplex 1 ∩ S)]
  congr 1
  ext l
  have h : ∀ i, MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ l (σ i) = l i := fun i =>
    Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) σ l i
  set l' := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ l with hl'
  have h1 : l = fun i => l' (σ i) := funext fun i => (h i).symm
  have h2 : l' = fun i => l (σ⁻¹ i) := funext fun i => by rw [← h]; simp
  simp only [mem_inter_iff, mem_preimage, volSimplex, mem_ofPred_eq, ← hl']
  refine and_congr (and_congr ⟨fun h3 i => ?_, fun h3 i => ?_⟩ ⟨fun h3 i j hij => ?_,
    fun h3 i j hij => ?_⟩) ⟨fun h3 => ?_, fun h3 => ?_⟩
  · rw [h2]; exact h3 _
  · rw [h1]; exact h3 _
  · rw [h2]; exact h3 _ _ (by simpa using hij)
  · rw [h1]; exact h3 _ _ hij
  · rw [h2]; exact hS _ _ h3
  · rw [h1]; exact hS _ _ h3

lemma vol_exists_perm {f : Fin n → ℝ} (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, σ i < σ j ↔ f i < f j := by
  have h1 := Tuple.monotone_sort f
  have h2 : StrictMono (f ∘ Tuple.sort f) := h1.strictMono_of_injective
    (hf.comp (Tuple.sort f).injective)
  exact ⟨(Tuple.sort f).symm, fun i j => by simpa using (h2.lt_iff_lt
    (a := (Tuple.sort f).symm i) (b := (Tuple.sort f).symm j)).symm⟩

lemma vol_perm_unique {σ τ : Equiv.Perm (Fin n)} (h : ∀ i j, σ i < σ j → τ i < τ j) : σ = τ := by
  have h1 : StrictMono (fun i => τ (σ.symm i)) := fun i j hij => h _ _ (by simpa using hij)
  have h2 := (h1.range_inj_of_wellFoundedLT strictMono_id).1
    (by rw [range_id]; exact (σ.symm.trans τ).surjective.range_eq)
  ext i
  have := congrFun h2 (σ i)
  simp only [Equiv.symm_apply_apply, id] at this
  rw [this]

lemma vol_diag_null {i j : Fin n} (hij : i ≠ j) :
    volume {l : Fin n → ℝ | l i = l j} = 0 := by
  let p : (Fin n → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) -
    (LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ)
  have h : {l : Fin n → ℝ | l i = l j} = (LinearMap.ker p : Set (Fin n → ℝ)) := by
    ext l; simp [p, sub_eq_zero]
  rw [h]
  refine Measure.addHaar_submodule _ _ fun htop => ?_
  have h1 : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ LinearMap.ker p := htop ▸ Submodule.mem_top
  simp [p, hij.symm] at h1

lemma vol_ae_injective : ∀ᵐ l : Fin n → ℝ, Function.Injective l := by
  have h : ∀ᵐ l : Fin n → ℝ, ∀ i j, i ≠ j → l i ≠ l j := by
    simp only [ae_all_iff]
    exact fun i j hij => by simpa [ae_iff] using vol_diag_null hij
  filter_upwards [h] with l hl i j hij
  by_contra hne
  exact hl i j hne hij

open Classical in
/-- Decomposition of an order polytope along the linear extensions. -/
lemma vol_labelings_sum {r : Fin n → Fin n → Prop} (hr : ∀ i j, r i j → i ≠ j)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    volume (labelings r 0 1 ∩ S) =
      ∑ σ : Equiv.Perm (Fin n) with ∀ i j, r i j → σ i < σ j, volume (volSimplex σ ∩ S) := by
  rw [← measure_biUnion_finset]
  · refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [vol_ae_injective] with l hl
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨σ, hσ⟩ := vol_exists_perm hl
      exact ⟨σ, fun i j hij => (hσ i j).2 (lt_of_le_of_ne (h1.1 i j hij) (hl.ne (hr i j hij))),
        ⟨fun i => ⟨h1.2.1 i, h1.2.2 i⟩, fun i j => (hσ i j).1⟩, h2⟩
    · rintro ⟨σ, hσ, h1, h2⟩
      exact ⟨⟨fun i j hij => (h1.2 i j (hσ i j hij)).le, fun i => (h1.1 i).1, fun i => (h1.1 i).2⟩,
        h2⟩
  · intro σ _ τ _ hne
    refine Set.disjoint_left.2 fun l h1 h2 => hne (vol_perm_unique fun i j hij => ?_)
    by_contra hc
    have h3 := h1.1.2 i j hij
    rcases (not_lt.1 hc).lt_or_eq with h4 | h4
    · exact lt_asymm h3 (h2.1.2 j i h4)
    · rw [τ.injective h4] at h3; exact lt_irrefl _ h3
  · exact fun σ _ => (vol_measurable_simplex σ).inter hS

/-- Each simplex carries the proportion `1 / n!` of a symmetric set. -/
lemma vol_simplex_inter (σ : Equiv.Perm (Fin n)) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hS' : VolSym S) : (n ! : ℝ≥0∞) * volume (volSimplex σ ∩ S) = volume (Icc 0 1 ∩ S) := by
  classical
  have h := vol_labelings_sum (r := fun _ _ : Fin n => False) (fun _ _ h => h.elim) hS
  have h1 : labelings (fun _ _ : Fin n => False) 0 1 = Icc 0 1 := by
    ext l; simp [labelings, Pi.le_def]
  rw [h1] at h
  rw [h, Finset.sum_congr rfl fun τ _ => (vol_simplex_one τ hS').trans (vol_simplex_one σ hS').symm]
  simp [Fintype.card_perm]

lemma vol_simplex (σ : Equiv.Perm (Fin n)) : volume (volSimplex σ) = (n ! : ℝ≥0∞)⁻¹ := by
  have h := vol_simplex_inter σ MeasurableSet.univ fun _ _ _ => mem_univ _
  rw [inter_univ, inter_univ, Real.volume_Icc_pi] at h
  simp only [Pi.one_apply, Pi.zero_apply, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h)

open Classical in
/-- The permutations that extend `r` on `s`. -/
noncomputable def volPerm (r : Fin n → Fin n → Prop) (s : Set (Fin n)) :
    Finset (Equiv.Perm (Fin n)) := {σ | ∀ i ∈ s, ∀ j ∈ s, r i j → σ i < σ j}

variable {r : Fin n → Fin n → Prop}

lemma mem_volPerm {s : Set (Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ volPerm r s ↔ ∀ i ∈ s, ∀ j ∈ s, r i j → σ i < σ j := by simp [volPerm]

lemma vol_lab_eq_card [IsStrictOrder (Fin n) r] (s : Set (Fin n)) :
    (volume (volLab r s 0 1)).toReal = (volPerm r s).card / n ! := by
  classical
  have h := vol_labelings_sum (r := fun i j => i ∈ s ∧ j ∈ s ∧ r i j)
    (fun i j h hij => irrefl (r := r) i (by simpa [← hij] using h.2.2)) MeasurableSet.univ
  have h1 : labelings (fun i j => i ∈ s ∧ j ∈ s ∧ r i j) 0 1 = volLab r s 0 1 := by
    rw [← vol_labelings_eq]
    congr 1 <;> · ext i; by_cases hi : i ∈ s <;> simp [hi]
  simp only [inter_univ, h1, vol_simplex, Finset.sum_const, nsmul_eq_mul] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_eq_mul_inv]
  congr 3
  ext σ
  simp only [mem_volPerm, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i hi j hj hij => h i j ⟨hi, hj, hij⟩, fun h i j hij => h i hij.1 j hij.2.1 hij.2.2⟩

lemma volPerm_nonempty [IsStrictOrder (Fin n) r] (s : Set (Fin n)) : (volPerm r s).Nonempty := by
  obtain ⟨e, he⟩ := vol_exists_linExt r
  exact ⟨e, mem_volPerm.2 fun i _ j _ => he i j⟩

/-- Move the point `i` just after its last predecessor in `s`. -/
lemma vol_exists_move [IsStrictOrder (Fin n) r] {s : Set (Fin n)} (i : Fin n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ volPerm r s) :
    ∃ τ ∈ volPerm r (insert i s), ∀ a b, a ≠ i → b ≠ i → (τ a < τ b ↔ σ a < σ b) := by
  classical
  rw [mem_volPerm] at hσ
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, (∀ j ∈ s, r j i → ((σ j : ℕ) : ℤ) ≤ m) ∧
      ∀ j ∈ s, r i j → m < ((σ j : ℕ) : ℤ) := by
    let P : Finset (Fin n) := {j | j ∈ s ∧ r j i}
    rcases P.eq_empty_or_nonempty with h | h
    · refine ⟨-1, fun j hj hji => ?_, fun j _ _ => by omega⟩
      have : j ∈ P := by simp [P, hj, hji]
      simp [h] at this
    · obtain ⟨j₀, h0, hmax⟩ := P.exists_max_image (fun j => ((σ j : ℕ) : ℤ)) h
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at h0 hmax
      refine ⟨_, fun j hj hji => hmax j ⟨hj, hji⟩, fun j hj hij => ?_⟩
      exact_mod_cast hσ j₀ h0.1 j hj (_root_.trans h0.2 hij)
  let f : Fin n → ℤ := fun j => if j = i then 2 * m + 1 else 2 * ((σ j : ℕ) : ℤ)
  have hfi : f i = 2 * m + 1 := by simp [f]
  have hfj : ∀ j, j ≠ i → f j = 2 * ((σ j : ℕ) : ℤ) := fun j hj => by simp [f, hj]
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · rw [ha, hfi, hfj b hb] at hab; omega
    · rw [hb, hfi, hfj a ha] at hab; omega
    · rw [hfj a ha, hfj b hb] at hab
      exact σ.injective (Fin.ext (by omega))
  obtain ⟨τ, hτ⟩ := vol_exists_perm (f := fun j => (f j : ℝ)) (Int.cast_injective.comp hinj)
  simp only [Int.cast_lt] at hτ
  refine ⟨τ, mem_volPerm.2 fun a ha b hb hab => ?_, fun a b ha hb => ?_⟩
  · rw [hτ]
    by_cases ha' : a = i <;> by_cases hb' : b = i
    · subst ha' hb'; exact absurd hab (irrefl _)
    · subst ha'
      have := hm2 b (hb.resolve_left hb') hab
      rw [hfi, hfj b hb']; omega
    · subst hb'
      have := hm1 a (ha.resolve_left ha') hab
      rw [hfi, hfj a ha']; omega
    · have := hσ a (ha.resolve_left ha') b (hb.resolve_left hb') hab
      rw [hfj a ha', hfj b hb']; omega
  · rw [hτ, hfj a ha, hfj b hb]; omega

lemma vol_perm_val (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ((σ j : ℕ)) = (Finset.univ.filter fun k => σ k < σ j).card := by
  have h : (Finset.univ.filter fun k => σ k < σ j).map σ.toEmbedding = Finset.Iio (σ j) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact ⟨by rintro ⟨a, h, rfl⟩; exact h, fun h => ⟨σ.symm k, by simpa using h, by simp⟩⟩
  rw [← Finset.card_map σ.toEmbedding, h, Fin.card_Iio]

/-- A permutation is known by the place of `i` and the order of the other points. -/
lemma vol_perm_ext_of {σ τ : Equiv.Perm (Fin n)} (i : Fin n) (hi : σ i = τ i)
    (h : ∀ a b, a ≠ i → b ≠ i → (σ a < σ b ↔ τ a < τ b)) : σ = τ := by
  classical
  have key : ∀ (σ τ : Equiv.Perm (Fin n)), σ i = τ i →
      (∀ a b, a ≠ i → b ≠ i → (σ a < σ b ↔ τ a < τ b)) → ∀ j, j ≠ i → σ j < σ i → τ j < τ i := by
    intro σ τ hi h j hj h1
    by_contra h2
    have h3 : τ i < τ j := lt_of_le_of_ne (not_lt.1 h2) (τ.injective.ne hj.symm)
    have h4 : insert i (Finset.univ.filter fun k => σ k < σ j) ⊆
        Finset.univ.filter fun k => τ k < τ j := by
      intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · simpa using h3
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact (h k j (fun h' => lt_asymm h1 (h' ▸ hk)) hj).1 hk
    have h4' : (Finset.univ.filter fun k => τ k < τ j) ⊆
        insert i (Finset.univ.filter fun k => σ k < σ j) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hk ⊢
      by_cases hki : k = i
      · exact Or.inl hki
      · exact Or.inr ((h k j hki hj).2 hk)
    have h5 := congrArg Finset.card (h4.antisymm h4')
    rw [Finset.card_insert_of_notMem (by simpa using h1.le), ← vol_perm_val, ← vol_perm_val] at h5
    rw [Fin.lt_def] at h1 h3
    rw [← hi] at h3
    omega
  refine vol_perm_unique fun a b hab => ?_
  by_cases ha : a = i <;> by_cases hb : b = i
  · subst ha hb; exact absurd hab (lt_irrefl _)
  · subst ha
    refine lt_of_le_of_ne (not_lt.1 fun h1 => ?_) (τ.injective.ne (Ne.symm hb))
    exact lt_asymm hab (key τ σ hi.symm (fun a b ha hb => (h a b ha hb).symm) b hb h1)
  · subst hb; exact key σ τ hi h a ha hab
  · exact (h a b ha hb).1 hab

lemma volPerm_card_le [IsStrictOrder (Fin n) r] (s : Set (Fin n)) (i : Fin n) :
    (volPerm r s).card ≤ n * (volPerm r (insert i s)).card := by
  classical
  have h : ∀ σ : Equiv.Perm (Fin n), ∃ τ, σ ∈ volPerm r s → τ ∈ volPerm r (insert i s) ∧
      ∀ a b, a ≠ i → b ≠ i → (τ a < τ b ↔ σ a < σ b) := fun σ => by
    by_cases hσ : σ ∈ volPerm r s
    · obtain ⟨τ, h1, h2⟩ := vol_exists_move i hσ
      exact ⟨τ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨σ, fun h => absurd h hσ⟩
  choose T hT using h
  have h1 := Finset.card_le_card_of_injOn (s := volPerm r s)
    (t := (Finset.univ : Finset (Fin n)) ×ˢ volPerm r (insert i s)) (fun σ => (σ i, T σ))
    (fun σ hσ => by simpa using (hT σ hσ).1) fun σ hσ τ hτ hst => by
      simp only [Prod.mk.injEq] at hst
      refine vol_perm_ext_of i hst.1 fun a b ha hb => ?_
      rw [← (hT σ hσ).2 a b ha hb, ← (hT τ hτ).2 a b ha hb, hst.2]
  simpa [Finset.card_product] using h1

/-- Insertion of a point, labels in `[0, 1]`. -/
theorem lvolOn_insert_unit [IsStrictOrder (Fin n) r] {s : Set (Fin n)} {i : Fin n} (_hi : i ∉ s) :
    lvolOn r s 0 1 - Real.log n ≤ lvolOn r (insert i s) 0 1 ∧
      lvolOn r (insert i s) 0 1 ≤ lvolOn r s 0 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have p1 : (0 : ℝ) < (volPerm r s).card := by exact_mod_cast (volPerm_nonempty s).card_pos
  have p2 : (0 : ℝ) < (volPerm r (insert i s)).card := by
    exact_mod_cast (volPerm_nonempty (insert i s)).card_pos
  simp only [vol_lvolOn_eq, vol_lab_eq_card]
  constructor
  · rw [← Real.log_div (by positivity) hn.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_div, mul_comm, ← div_div]
    refine div_le_div_of_nonneg_right ?_ hf.le
    rw [div_le_iff₀ hn, mul_comm]
    exact_mod_cast volPerm_card_le s i
  · refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hf.le)
    refine Nat.cast_le.2 (Finset.card_le_card fun σ hσ => ?_)
    rw [mem_volPerm] at hσ ⊢
    exact fun a ha b hb => hσ a (Or.inr ha) b (Or.inr hb)

/-- The number of linear extensions is at least one. -/
theorem neg_log_factorial_le [IsStrictOrder (Fin n) r] (s : Set (Fin n)) :
    -Real.log (s.ncard.factorial) ≤ lvolOn r s 0 1 ∧ lvolOn r s 0 1 ≤ 0 := by
  classical
  refine ⟨?_, by simpa using (lvolOn_mem (r := r) (s := s) one_pos le_rfl le_rfl (admissible_unit s)
    (fun i _ => by simp)).2.2⟩
  have hs : Fintype.card s = s.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let e : Fin s.ncard ≃ s := (Fintype.equivFinOfCardEq hs).symm
  let r' : Fin s.ncard → Fin s.ncard → Prop := fun i j => r (e i) (e j)
  have : IsStrictOrder (Fin s.ncard) r' :=
    { irrefl := fun i => irrefl (r := r) _, trans := fun i j k h h' => _root_.trans (r := r) h h' }
  have h1 : volume (volLab r s 0 1) = volume (volLab r' univ 0 1) := by
    rw [vol_reindex r s 0 1 e, ← vol_labelings_eq]
    simp only [mem_univ, true_and, piecewise_univ]
    rfl
  have hf : (0 : ℝ) < s.ncard ! := by exact_mod_cast s.ncard.factorial_pos
  rw [vol_lvolOn_eq, h1, vol_lab_eq_card, ← Real.log_inv]
  refine Real.log_le_log (by positivity) ?_
  rw [inv_eq_one_div]
  refine div_le_div_of_nonneg_right ?_ hf.le
  exact_mod_cast (volPerm_nonempty (r := r') univ).card_pos

/-! ## Insertion of a point, general bounds -/

lemma vol_insert_le {s : Set (Fin n)} {i : Fin n} (hi : i ∉ s) {a b : Fin n → ℝ} {B : ℝ}
    (hb : b i - a i ≤ B) :
    volume (volLab r (insert i s) a b) ≤ ENNReal.ofReal B * volume (volLab r s a b) := by
  have h := vol_fiber (vol_measurable_lab r (insert i s) a b) (vol_measurable_lab r s a b) i
    (c := 1) (C := ENNReal.ofReal B) fun l hl => by
      have hne : ∀ j ∈ s, j ≠ i := fun j hj h => hi (h ▸ hj)
      have h1 : {t : ℝ | Function.update l i t ∈ volLab r (insert i s) a b} ⊆ Icc (a i) (b i) := by
        intro t ht
        simpa using ht.1.2 i (mem_insert i s)
      have h2 : Icc (0 : ℝ) 1 ⊆ {t : ℝ | Function.update l i t ∈ volLab r s a b} := by
        intro t ht
        refine ⟨⟨fun j hj k hk hjk => ?_, fun j hj => ?_⟩, fun j hj => ?_⟩
        · rw [Function.update_of_ne (hne j hj), Function.update_of_ne (hne k hk)]
          exact hl.1.1 j (Or.inr hj) k (Or.inr hk) hjk
        · rw [Function.update_of_ne (hne j hj)]
          exact hl.1.2 j (Or.inr hj)
        · by_cases h : j = i
          · subst h; simpa using ht
          · rw [Function.update_of_ne h]
            exact hl.2 j fun h' => h'.elim h hj
      calc _ ≤ volume (Icc (a i) (b i)) := by rw [one_mul]; exact measure_mono h1
        _ ≤ ENNReal.ofReal B * volume (Icc (0 : ℝ) 1) := by
            rw [Real.volume_Icc, Real.volume_Icc]
            simpa using ENNReal.ofReal_le_ofReal hb
        _ ≤ _ := by gcongr
  rwa [one_mul] at h

lemma vol_insert_ge [IsStrictOrder (Fin n) r] {s : Set (Fin n)} {i : Fin n} (hi : i ∉ s)
    {a b : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (h : Admissible r (insert i s) a b δ) :
    ENNReal.ofReal (δ / (n + 1) ^ 2) * (ENNReal.ofReal (Real.exp (-1)) * volume (volLab r s a b)) ≤
      volume (volLab r (insert i s) a b) := by
  classical
  obtain ⟨hab, θ, h2, h3⟩ := h
  obtain ⟨e, he⟩ := vol_exists_linExt r
  have hne : ∀ j ∈ s, j ≠ i := fun j hj h => hi (h ▸ hj)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
  set ε : ℝ := 1 / (n + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεn : ε * (n + 1) = 1 := by rw [hε]; field_simp
  have hε1 : 0 < 1 - ε := by nlinarith
  set u := δ * ε with hu
  have hu0 : 0 < u := by positivity
  have hw : δ / (n + 1) ^ 2 = ε * u := by rw [hu, hε]; field_simp
  -- the reference labeling
  let σ : Fin n → ℝ := fun j => θ j + u * ((e j : ℕ) + 1)
  have hσ1 : ∀ j ∈ insert i s, a j + u ≤ σ j := fun j hj => by
    have : 0 ≤ u * (e j : ℕ) := by positivity
    simp only [σ]; linarith [(h3 j hj).1]
  have hσ2 : ∀ j ∈ insert i s, σ j + u ≤ b j := fun j hj => by
    have h4 : ((e j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (e j).2
    have h5 : u * ((e j : ℕ) + 1 + 1) ≤ u * (n + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hu0.le
    have h6 : u * (n + 1) = δ := by rw [hu, mul_assoc, hεn, mul_one]
    simp only [σ]; linarith [(h3 j hj).2]
  have hσ3 : ∀ j ∈ insert i s, ∀ k ∈ insert i s, r j k → σ j + u ≤ σ k := fun j hj k hk hjk => by
    have h4 : ((e j : ℕ) : ℝ) + 1 ≤ (e k : ℕ) := by exact_mod_cast he j k hjk
    have h5 := mul_le_mul_of_nonneg_left h4 hu0.le
    simp only [σ]; linarith [h2 j hj k hk hjk]
  -- the contraction
  let c : Fin n → ℝ := fun j => if j ∈ s then 1 - ε else 1
  let d : Fin n → ℝ := fun j => if j ∈ s then ε * σ j else 0
  have hc : ∀ j, 0 < c j := fun j => by simp only [c]; split_ifs <;> [exact hε1; exact one_pos]
  have himg := vol_affine (d := d) hc (volLab r s a b)
  set E := (fun l : Fin n → ℝ => fun j => c j * l j + d j) '' volLab r s a b with hE
  have hEm : MeasurableSet E := by
    have h4 : E = (fun l : Fin n → ℝ => fun j => (c j)⁻¹ * (l j - d j)) ⁻¹' volLab r s a b := by
      ext l
      constructor
      · rintro ⟨l, hl, rfl⟩
        have h5 : (fun j => (c j)⁻¹ * (c j * l j + d j - d j)) = l := funext fun j => by
          rw [add_sub_cancel_right, inv_mul_cancel_left₀ (hc j).ne']
        rw [mem_preimage, h5]
        exact hl
      · intro hl
        refine ⟨_, hl, funext fun j => ?_⟩
        have := (hc j).ne'
        field_simp; ring
    rw [h4]
    exact (vol_measurable_lab r s a b).preimage (by fun_prop)
  have hprod : Real.exp (-1) ≤ ∏ j, c j := by
    have h4 : (1 - ε) ^ n ≤ ∏ j, c j := by
      refine le_trans (le_of_eq (by simp : (1 - ε) ^ n = ∏ _j : Fin n, (1 - ε))) ?_
      refine Finset.prod_le_prod₀ (fun _ _ => hε1.le) fun j _ => ?_
      simp only [c]; split_ifs <;> linarith
    refine le_trans ?_ h4
    rw [← Real.exp_log (pow_pos hε1 n), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have h5 := Real.one_sub_inv_le_log_of_pos hε1
    have h6 : (n : ℝ) * (1 - (1 - ε)⁻¹) = -1 := by
      have h7 : 1 - ε = n / (n + 1) := by rw [hε]; field_simp; ring
      rw [h7]; field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ n)]
  have hfib := vol_fiber hEm (vol_measurable_lab r (insert i s) a b) i
    (c := ENNReal.ofReal (ε * u)) (C := 1) fun l hl => by
      obtain ⟨l', hl', rfl⟩ := hl
      set l : Fin n → ℝ := fun j => c j * l' j + d j with hl
      have hls : ∀ j ∈ s, l j = (1 - ε) * l' j + ε * σ j := fun j hj => by simp [hl, c, d, hj]
      have hln : ∀ j, j ∉ s → l j = l' j := fun j hj => by simp [hl, c, d, hj]
      have h1 : volume {t : ℝ | Function.update l i t ∈ E} ≤ 1 := by
        have : {t : ℝ | Function.update l i t ∈ E} ⊆ Icc 0 1 := by
          rintro t ⟨l'', hl'', h5⟩
          have h6 := congrFun h5 i
          simp only [Function.update_self, c, d, hi, ite_false, one_mul, add_zero] at h6
          exact h6 ▸ hl''.2 i hi
        exact (measure_mono this).trans (by simp)
      -- the free interval
      let P : Finset (Fin n) := insert i (Finset.univ.filter fun j => j ∈ s ∧ r j i)
      let g : Fin n → ℝ := fun j => if j = i then a i else l j
      obtain ⟨j₀, hj₀, hmax⟩ := P.exists_max_image g ⟨i, by simp [P]⟩
      have hgi : g i = a i := by simp [g]
      have hgj : ∀ j ∈ s, g j = l j := fun j hj => by simp [g, hne j hj]
      have hai : a i ≤ g j₀ := hgi ▸ hmax i (by simp [P])
      have hpj : ∀ j ∈ s, r j i → l j ≤ g j₀ := fun j hj hji =>
        hgj j hj ▸ hmax j (by simp [P, hj, hji])
      have hii := mem_insert i s
      have hub : ∀ j ∈ s, ε * u ≤ ε * (b j - σ j) := fun j hj =>
        mul_le_mul_of_nonneg_left (by linarith [hσ2 j (Or.inr hj)]) hε0.le
      have hj₀' : j₀ = i ∨ j₀ ∈ s ∧ r j₀ i := by simpa [P] using hj₀
      have hbi : g j₀ + ε * u ≤ b i := by
        rcases hj₀' with h5 | ⟨h5, h6⟩
        · rw [h5, hgi]
          have h7 := hσ1 i hii
          have h8 := hσ2 i hii
          nlinarith
        · rw [hgj _ h5, hls _ h5]
          have h7 := (hab j₀ (Or.inr h5) i hii h6).2
          have h8 := (hl'.1.2 j₀ h5).2
          have h9 := hσ3 j₀ (Or.inr h5) i hii h6
          have h10 := hσ2 i hii
          nlinarith [mul_le_mul_of_nonneg_left (h8.trans h7) hε1.le,
            mul_le_mul_of_nonneg_left (show σ j₀ + u ≤ b i by linarith) hε0.le]
      have hpk : ∀ k ∈ s, r i k → g j₀ + ε * u ≤ l k := fun k hk hik => by
        rw [hls k hk]
        have h10 := (hl'.1.2 k hk).1
        rcases hj₀' with h5 | ⟨h5, h6⟩
        · rw [h5, hgi]
          have h7 := (hab i hii k (Or.inr hk) hik).1
          have h8 := hσ1 k (Or.inr hk)
          nlinarith [mul_le_mul_of_nonneg_left (h7.trans h10) hε1.le,
            mul_le_mul_of_nonneg_left (show a i + u ≤ σ k by linarith) hε0.le]
        · rw [hgj _ h5, hls _ h5]
          have h7 : r j₀ k := _root_.trans h6 hik
          have h8 := hl'.1.1 j₀ h5 k hk h7
          have h9 := hσ3 j₀ (Or.inr h5) k (Or.inr hk) h7
          nlinarith [mul_le_mul_of_nonneg_left h8 hε1.le, mul_le_mul_of_nonneg_left h9 hε0.le]
      have h2 : Icc (g j₀) (g j₀ + ε * u) ⊆
          {t : ℝ | Function.update l i t ∈ volLab r (insert i s) a b} := by
        rintro t ⟨ht1, ht2⟩
        refine ⟨⟨fun j hj k hk hjk => ?_, fun j hj => ?_⟩, fun j hj => ?_⟩
        · rcases hj with rfl | hj <;> rcases hk with rfl | hk
          · exact le_rfl
          · rw [Function.update_self, Function.update_of_ne (hne k hk)]
            exact ht2.trans (hpk k hk hjk)
          · rw [Function.update_self, Function.update_of_ne (hne j hj)]
            exact (hpj j hj hjk).trans ht1
          · rw [Function.update_of_ne (hne k hk), Function.update_of_ne (hne j hj), hls j hj,
              hls k hk]
            have h8 := hl'.1.1 j hj k hk hjk
            have h9 := hσ3 j (Or.inr hj) k (Or.inr hk) hjk
            nlinarith [mul_le_mul_of_nonneg_left h8 hε1.le, mul_le_mul_of_nonneg_left h9 hε0.le,
              mul_pos hε0 hu0]
        · rcases hj with rfl | hj
          · rw [Function.update_self]
            exact ⟨hai.trans ht1, ht2.trans hbi⟩
          · rw [Function.update_of_ne (hne j hj), hls j hj]
            obtain ⟨h8, h9⟩ := hl'.1.2 j hj
            have h10 := hσ1 j (Or.inr hj)
            have h11 := hσ2 j (Or.inr hj)
            constructor
            · nlinarith [mul_le_mul_of_nonneg_left h8 hε1.le,
                mul_le_mul_of_nonneg_left h10 hε0.le, mul_pos hε0 hu0]
            · nlinarith [mul_le_mul_of_nonneg_left h9 hε1.le,
                mul_le_mul_of_nonneg_left h11 hε0.le, mul_pos hε0 hu0]
        · have hj' : j ≠ i ∧ j ∉ s := ⟨fun h => hj (Or.inl h), fun h => hj (Or.inr h)⟩
          rw [Function.update_of_ne hj'.1, hln j hj'.2]
          exact hl'.2 j hj'.2
      calc _ ≤ ENNReal.ofReal (ε * u) * 1 := by gcongr
        _ = volume (Icc (g j₀) (g j₀ + ε * u)) := by rw [Real.volume_Icc, mul_one]; congr 1; ring
        _ ≤ _ := by rw [one_mul]; exact measure_mono h2
  rw [one_mul] at hfib
  refine le_trans ?_ hfib
  rw [hw, himg]
  gcongr

/-- Insertion of a point, isotone admissible bounds. -/
theorem lvolOn_insert [IsStrictOrder (Fin n) r] {s : Set (Fin n)} {i : Fin n} (hi : i ∉ s)
    {a b : Fin n → ℝ} {δ B : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB : 1 ≤ B)
    (h : Admissible r (insert i s) a b δ) (hb : ∀ j ∈ insert i s, b j - a j ≤ B) :
    |lvolOn r (insert i s) a b - lvolOn r s a b| ≤
      2 * Real.log (n + 2) + Real.log B - Real.log δ + 1 := by
  have p1 := vol_toReal_pos hδ h
  have p2 := vol_toReal_pos hδ (h.vol_mono (subset_insert i s) le_rfl)
  have t2 := vol_lab_ne_top r s a b
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top t2)
    (vol_insert_le (r := r) hi (hb i (mem_insert i s)))
  have h2 := ENNReal.toReal_mono (vol_lab_ne_top r (insert i s) a b) (vol_insert_ge hi hδ h)
  have hw : 0 < δ / ((n : ℝ) + 1) ^ 2 := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
  have h3 := Real.log_le_log p1 h1
  have h4 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by linarith) p2.ne'] at h3
  rw [Real.log_mul hw.ne' (by positivity), Real.log_mul (Real.exp_pos _).ne' p2.ne', Real.log_exp,
    Real.log_div hδ.ne' (by positivity), Real.log_pow] at h4
  have h5 : Real.log ((n : ℝ) + 1) ≤ Real.log (n + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have h6 : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h7 := Real.log_nonneg hB
  have h8 := Real.log_nonpos hδ.le hδ1
  push_cast at h4
  rw [vol_lvolOn_eq, vol_lvolOn_eq, abs_le]
  constructor <;> linarith

end Perm

end EntropicTime.RankLimit
