module

public import Mathlib
public import EntropicTime.RankConst
public import EntropicTime.RankProfile

/-!
# Splitting a sample into blocks

A scheme is a finite family of disjoint blocks of the (marked) sample space, with isotone admissible
bounds for the labels in each block; all the other points form the remainder, with labels in `[0,
1]`.
* `Scheme.volume_le`: the volume of the labelings that respect the bounds is at most the exponential
  of the sum `Scheme.H` of the log-volumes of the blocks.
* `Scheme.H_update`: this sum changes by `O(log N)` when one point is changed.
* `measure_marks_le`: an event for the points alone is controlled by an event for the marked points.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.RankLimit

lemma lvolOn_congr {n : ℕ} {r r' : Fin n → Fin n → Prop} {s : Set (Fin n)} {a b a' b' : Fin n → ℝ}
    (hr : ∀ i ∈ s, ∀ j ∈ s, r i j ↔ r' i j) (ha : ∀ i ∈ s, a i = a' i) (hb : ∀ i ∈ s, b i = b' i) :
    lvolOn r s a b = lvolOn r' s a' b' := by
  classical
  have h1 : (fun i j => i ∈ s ∧ j ∈ s ∧ r i j) = fun i j => i ∈ s ∧ j ∈ s ∧ r' i j := by
    ext i j
    exact and_congr_right fun hi => and_congr_right fun hj => hr i hi j hj
  have h2 : s.piecewise a 0 = s.piecewise a' 0 := by
    ext i; by_cases hi : i ∈ s <;> simp [hi, ha i]
  have h3 : s.piecewise b 1 = s.piecewise b' 1 := by
    ext i; by_cases hi : i ∈ s <;> simp [hi, hb i]
  unfold lvolOn
  rw [h1, h2, h3]

variable {Z : Type*} [MeasurableSpace Z] {d : ℕ} (π : Z → Pt d)

/-- The strict causal order of the marked points. -/
def markR : Set (Z × Z) := {z | (π z.1, π z.2) ∈ minkR d}

/-- The bounds `A, B` are isotone on `S`, and admissible with margin `δ` and width at most `2`. -/
structure IsBlock (δ : ℝ) (S : Set Z) (A B : Z → ℝ) : Prop where
  meas : MeasurableSet S
  measA : Measurable A
  measB : Measurable B
  mono : ∀ z ∈ S, ∀ z' ∈ S, CausalLE (π z) (π z') → A z ≤ A z' ∧ B z ≤ B z'
  adm : ∃ θ : Z → ℝ, (∀ z ∈ S, ∀ z' ∈ S, CausalLE (π z) (π z') → θ z ≤ θ z') ∧
    ∀ z ∈ S, A z ≤ θ z ∧ θ z + δ ≤ B z
  width : ∀ z ∈ S, B z - A z ≤ 2

variable {π} {δ : ℝ}

lemma IsBlock.admissible {S : Set Z} {A B : Z → ℝ} (h : IsBlock π δ S A B) {N : ℕ} (x : Fin N → Z)
    {s : Set (Fin N)} (hs : ∀ i ∈ s, x i ∈ S) : Admissible (rel (markR π) x) s (A ∘ x) (B ∘ x) δ :=
        by
  obtain ⟨θ, h1, h2⟩ := h.adm
  exact ⟨fun i hi j hj hij => h.mono _ (hs i hi) _ (hs j hj) hij.1, θ ∘ x,
    fun i hi j hj hij => h1 _ (hs i hi) _ (hs j hj) hij.1, fun i hi => h2 _ (hs i hi)⟩

/-- The bound of `lvolOn_insert`. -/
noncomputable def insCost (δ : ℝ) (N : ℕ) : ℝ := 2 * Real.log (N + 2) + Real.log 2 - Real.log δ + 1

lemma insCost_nonneg (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) : 0 ≤ insCost δ N := by
  have h1 := Real.log_nonpos hδ.le hδ1
  have h2 : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith)
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  unfold insCost; linarith

lemma IsBlock.update {S : Set Z} {A B : Z → ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : IsBlock π δ S A B)
    {N : ℕ} (x : Fin N → Z) (i : Fin N) (z : Z) :
    |lvolOn (rel (markR π) (Function.update x i z)) {j | Function.update x i z j ∈ S}
        (A ∘ Function.update x i z) (B ∘ Function.update x i z) -
      lvolOn (rel (markR π) x) {j | x j ∈ S} (A ∘ x) (B ∘ x)| ≤ 2 * insCost δ N := by
  have key : ∀ y : Fin N → Z, |lvolOn (rel (markR π) y) {j | y j ∈ S} (A ∘ y) (B ∘ y) -
      lvolOn (rel (markR π) y) {j | y j ∈ S ∧ j ≠ i} (A ∘ y) (B ∘ y)| ≤ insCost δ N := by
    intro y
    have : IsStrictOrder (Fin N) (rel (markR π) y) := isStrictOrder_minkR π y
    by_cases hi : y i ∈ S
    · have h1 : {j | y j ∈ S} = insert i {j | y j ∈ S ∧ j ≠ i} := by
        ext j
        simp only [mem_ofPred_eq, mem_insert_iff]
        by_cases hj : j = i
        · simp [hj, hi]
        · simp [hj]
      rw [h1]
      exact lvolOn_insert (by simp) hδ hδ1 one_le_two (h.admissible y (by rw [← h1]; simp))
        (by rw [← h1]; exact fun j hj => h.width _ hj)
    · have h1 : {j | y j ∈ S} = {j | y j ∈ S ∧ j ≠ i} := by
        ext j
        simp only [mem_ofPred_eq]
        refine ⟨fun hj => ⟨hj, ?_⟩, And.left⟩
        rintro rfl; exact hi hj
      rw [← h1, sub_self, abs_zero]
      exact insCost_nonneg hδ hδ1 N
  have h2 : lvolOn (rel (markR π) (Function.update x i z)) {j | Function.update x i z j ∈ S ∧ j ≠ i}
      (A ∘ Function.update x i z) (B ∘ Function.update x i z) =
      lvolOn (rel (markR π) x) {j | x j ∈ S ∧ j ≠ i} (A ∘ x) (B ∘ x) := by
    have h3 : {j | Function.update x i z j ∈ S ∧ j ≠ i} = {j | x j ∈ S ∧ j ≠ i} := by
      ext j
      simp only [mem_ofPred_eq]
      refine and_congr_left fun hj => ?_
      rw [Function.update_of_ne hj]
    rw [h3]
    refine lvolOn_congr (fun j hj l hl => ?_) (fun j hj => ?_) fun j hj => ?_
    · unfold rel; rw [Function.update_of_ne hj.2, Function.update_of_ne hl.2]
    · simp only [Function.comp, Function.update_of_ne hj.2]
    · simp only [Function.comp, Function.update_of_ne hj.2]
  have h4 := key (Function.update x i z)
  have h5 := key x
  rw [h2] at h4
  rw [abs_le] at *
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

variable (π δ) in
/-- A finite family of disjoint blocks. -/
structure Scheme (κ : Type) where
  S : κ → Set Z
  A : κ → Z → ℝ
  B : κ → Z → ℝ
  block : ∀ c, IsBlock π δ (S c) (A c) (B c)
  disj : ∀ c c', c ≠ c' → Disjoint (S c) (S c')

namespace Scheme
variable {κ : Type} [Fintype κ] (𝒮 : Scheme π δ κ)

/-- The remainder. -/
def rest : Set Z := {z | ∀ c, z ∉ 𝒮.S c}

omit [Fintype κ] in
lemma measurableSet_rest [Countable κ] : MeasurableSet 𝒮.rest := by
  have : 𝒮.rest = ⋂ c, (𝒮.S c)ᶜ := by ext z; simp [rest]
  rw [this]
  exact MeasurableSet.iInter fun c => (𝒮.block c).meas.compl

/-- The sum of the log-volumes of the blocks and of the remainder. -/
noncomputable def H {N : ℕ} (x : Fin N → Z) : ℝ :=
  ∑ c, lvolOn (rel (markR π) x) {i | x i ∈ 𝒮.S c} (𝒮.A c ∘ x) (𝒮.B c ∘ x) +
    lvolOn (rel (markR π) x) {i | x i ∈ 𝒮.rest} 0 1

omit [Fintype κ] in
lemma isBlock_rest [Countable κ] (hδ1 : δ ≤ 1) : IsBlock π δ 𝒮.rest (fun _ => 0) fun _ => 1 where
  meas := 𝒮.measurableSet_rest
  measA := measurable_const
  measB := measurable_const
  mono _ _ _ _ _ := ⟨le_rfl, le_rfl⟩
  adm := ⟨fun _ => 0, fun _ _ _ _ _ => le_rfl, fun _ _ => ⟨le_rfl, by linarith⟩⟩
  width _ _ := by norm_num

lemma H_update (hδ : 0 < δ) (hδ1 : δ ≤ 1) {N : ℕ} (x : Fin N → Z) (i : Fin N) (z : Z) :
    |𝒮.H (Function.update x i z) - 𝒮.H x| ≤ (Fintype.card κ + 1) * (2 * insCost δ N) := by
  have h1 := fun c => (𝒮.block c).update hδ hδ1 x i z
  have h2 := (𝒮.isBlock_rest hδ1).update hδ hδ1 x i z
  have h3 : 𝒮.H (Function.update x i z) - 𝒮.H x =
      ∑ c, (lvolOn (rel (markR π) (Function.update x i z)) {j | Function.update x i z j ∈ 𝒮.S c}
        (𝒮.A c ∘ Function.update x i z) (𝒮.B c ∘ Function.update x i z) -
        lvolOn (rel (markR π) x) {j | x j ∈ 𝒮.S c} (𝒮.A c ∘ x) (𝒮.B c ∘ x)) +
      (lvolOn (rel (markR π) (Function.update x i z)) {j | Function.update x i z j ∈ 𝒮.rest}
        ((fun _ => (0 : ℝ)) ∘ Function.update x i z) ((fun _ => (1 : ℝ)) ∘ Function.update x i z) -
        lvolOn (rel (markR π) x) {j | x j ∈ 𝒮.rest} ((fun _ => (0 : ℝ)) ∘ x)
          ((fun _ => (1 : ℝ)) ∘ x)) := by
    rw [Finset.sum_sub_distrib]
    unfold H
    exact add_sub_add_comm _ _ _ _
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul, one_mul]
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_) h2
  exact (Finset.sum_le_sum fun c _ => h1 c).trans_eq (by simp)

lemma measurable_H (hm : Measurable π) (N : ℕ) : Measurable (𝒮.H (N := N)) := by
  have hR : MeasurableSet (markR π) :=
    (measurableSet_minkR d).preimage ((hm.comp measurable_fst).prodMk (hm.comp measurable_snd))
  refine Measurable.add (Finset.measurable_sum _ fun c _ => ?_) ?_
  · exact measurable_lvolOn hR (𝒮.block c).meas (𝒮.block c).measA (𝒮.block c).measB N
  · exact measurable_lvolOn hR 𝒮.measurableSet_rest measurable_const measurable_const N

/-- **Volume of the labelings that respect the bounds of the blocks.** -/
theorem volume_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) {N : ℕ} (x : Fin N → Z) :
    volume {l : Fin N → ℝ | l ∈ labelings (rel (markR π) x) 0 1 ∧
      ∀ c, ∀ i, x i ∈ 𝒮.S c → 𝒮.A c (x i) ≤ l i ∧ l i ≤ 𝒮.B c (x i)} ≤
      ENNReal.ofReal (Real.exp (𝒮.H x)) := by
  classical
  have : IsStrictOrder (Fin N) (rel (markR π) x) := isStrictOrder_minkR π x
  -- the block of each index
  let f : Fin N → Option κ := fun i => if h : ∃ c, x i ∈ 𝒮.S c then some h.choose else none
  have hf : ∀ i c, f i = some c ↔ x i ∈ 𝒮.S c := by
    intro i c
    simp only [f]
    split_ifs with h
    · rw [Option.some_inj]
      refine ⟨fun h1 => h1 ▸ h.choose_spec, fun h1 => ?_⟩
      by_contra h2
      exact disjoint_left.1 (𝒮.disj _ _ h2) h.choose_spec h1
    · simp only [false_iff]
      exact fun h1 => h ⟨c, h1⟩
  have hf0 : ∀ i, f i = none ↔ x i ∈ 𝒮.rest := by
    intro i
    constructor
    · intro h c hc
      rw [(hf i c).2 hc] at h; simp at h
    · intro h
      simp only [f]
      rw [dite_eq_right]
      rintro ⟨c, hc⟩; exact h c hc
  let A' : Option κ → Fin N → ℝ := fun o => o.elim 0 fun c => 𝒮.A c ∘ x
  let B' : Option κ → Fin N → ℝ := fun o => o.elim 1 fun c => 𝒮.B c ∘ x
  let a : Fin N → ℝ := fun i => A' (f i) i
  let b : Fin N → ℝ := fun i => B' (f i) i
  let r' : Fin N → Fin N → Prop := fun i j => rel (markR π) x i j ∧ f i = f j
  have hr' : IsStrictOrder (Fin N) r' :=
    { irrefl := fun i h => irrefl_of (rel (markR π) x) i h.1
      trans := fun i j l h h' => ⟨trans_of (rel (markR π) x) h.1 h'.1, h.2.trans h'.2⟩ }
  have hadm : ∀ o, Admissible (rel (markR π) x) (f ⁻¹' {o}) (A' o) (B' o) δ := by
    rintro (_ | c)
    · exact (𝒮.isBlock_rest hδ1).admissible x fun i hi => (hf0 i).1 hi
    · exact (𝒮.block c).admissible x fun i hi => (hf i c).1 hi
  have hA : Admissible r' univ a b δ := by
    choose h1 θ h2 h3 using hadm
    refine ⟨fun i _ j _ hij => ?_, fun i => θ (f i) i, fun i _ j _ hij => ?_,
        fun i _ => h3 (f i) i rfl⟩
    · have := h1 (f i) i rfl j hij.2.symm hij.1
      simpa only [a, b, ← hij.2] using this
    · have := h2 (f i) i rfl j hij.2.symm hij.1
      simpa only [← hij.2] using this
  have hb : ∀ i, b i - a i ≤ 2 := by
    intro i
    simp only [a, b]
    rcases h : f i with _ | c
    · simp [A', B']
    · exact (𝒮.block c).width _ ((hf i c).1 h)
  have h1 : lvolOn r' univ a b ≤ 𝒮.H x := by
    refine (lvolOn_le_sum f Finset.univ hδ hA fun _ _ => Finset.mem_univ _).trans ?_
    rw [Fintype.sum_option, add_comm]
    refine add_le_add (Finset.sum_le_sum fun c _ => le_of_eq ?_) (le_of_eq ?_)
    · have h2 : {i | x i ∈ 𝒮.S c} = univ ∩ f ⁻¹' {some c} := by
        ext i; simp [hf]
      rw [h2]
      refine lvolOn_congr (fun i hi j hj => ?_) (fun i hi => ?_) fun i hi => ?_
      · exact and_iff_left (hi.2.trans hj.2.symm)
      · have : f i = some c := hi.2
        simp only [a, this]; rfl
      · have : f i = some c := hi.2
        simp only [b, this]; rfl
    · have h2 : {i | x i ∈ 𝒮.rest} = univ ∩ f ⁻¹' {none} := by
        ext i; simp [hf0]
      rw [h2]
      refine lvolOn_congr (fun i hi j hj => ?_) (fun i hi => ?_) fun i hi => ?_
      · exact and_iff_left (hi.2.trans hj.2.symm)
      · have : f i = none := hi.2
        simp only [a, this]; rfl
      · have : f i = none := hi.2
        simp only [b, this]; rfl
  have hpos := (lvolOn_mem hδ hδ1 one_le_two hA fun i _ => hb i).1
  simp only [mem_univ, true_and, piecewise_univ] at hpos
  have hfin : volume (labelings r' a b) ≠ ∞ := by
    have h : labelings r' a b ⊆ Icc a b := fun l hl => ⟨hl.2.1, hl.2.2⟩
    exact ((measure_mono h).trans_lt isCompact_Icc.measure_lt_top).ne
  have hsub : {l : Fin N → ℝ | l ∈ labelings (rel (markR π) x) 0 1 ∧
      ∀ c, ∀ i, x i ∈ 𝒮.S c → 𝒮.A c (x i) ≤ l i ∧ l i ≤ 𝒮.B c (x i)} ⊆ labelings r' a b := by
    rintro l ⟨hl, h2⟩
    refine ⟨fun i j hij => hl.1 i j hij.1, fun i => ?_, fun i => ?_⟩
    · simp only [a]
      rcases h : f i with _ | c
      · exact hl.2.1 i
      · exact (h2 c i ((hf i c).1 h)).1
    · simp only [b]
      rcases h : f i with _ | c
      · exact hl.2.2 i
      · exact (h2 c i ((hf i c).1 h)).2
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.exp_log (ENNReal.toReal_pos hpos.ne' hfin)]
  refine Real.exp_le_exp.2 (le_trans (le_of_eq ?_) h1)
  simp [lvolOn]

end Scheme

/-! ### Marks -/

/-- An event for the points is controlled by an event for the points and their marks. -/
theorem measure_marks_le {E M : Type*} [MeasurableSpace E] [MeasurableSpace M] (μ : Measure E)
    [IsProbabilityMeasure μ] (τ : Measure M) [IsProbabilityMeasure τ] {N : ℕ} {S : Set (Fin N → E)}
    {T : Set (Fin N → E × M)} (h : ∀ x, (fun i => (x i).1) ∈ S → x ∈ T) :
    Measure.pi (fun _ => μ) S ≤ Measure.pi (fun _ => μ.prod τ) T := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow E M (Fin N)
  have he : MeasurePreserving e (Measure.pi fun _ => μ.prod τ)
      ((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => τ)) :=
    measurePreserving_arrowProdEquivProdArrow E M (Fin N) (fun _ => μ) fun _ => τ
  have h1 : S ×ˢ (univ : Set (Fin N → M)) ⊆ e.symm ⁻¹' T := by
    rintro ⟨x, m⟩ ⟨hx, -⟩
    exact h _ hx
  calc _ = ((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => τ)) (S ×ˢ univ) := by
        rw [Measure.prod_prod, measure_univ, mul_one]
    _ ≤ _ := measure_mono h1
    _ = _ := (he.symm e).measure_preimage_equiv T

lemma eventually_insCost_le (δ : ℝ) :
    ∀ᶠ N : ℕ in atTop, insCost δ N ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have h2 := tendsto_natCast_atTop_atTop (R := ℝ).eventually h1
  have h3 : ∀ᶠ N : ℕ in atTop, 2 * (2 * Real.log 3 + Real.log 2 - Real.log δ + 1) ≤
      (N : ℝ) ^ (1 / 8 : ℝ) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [h2, h3, eventually_ge_atTop 1] with N h4 h5 h6
  have h7 : (1 : ℝ) ≤ N := by exact_mod_cast h6
  rw [Real.norm_of_nonneg (Real.log_nonneg h7), Real.norm_of_nonneg (by positivity)] at h4
  have h8 : Real.log ((N : ℝ) + 2) ≤ Real.log 3 + Real.log N := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  unfold insCost
  linarith

/-- **Concentration for finitely many schemes.** -/
theorem scheme_concentration (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : Measurable π) (ν : Measure Z)
    [IsProbabilityMeasure ν] (n : ℕ) {η : ℝ} (hη : 0 < η) (I : Type) [Fintype I] :
    ∀ᶠ N : ℕ in atTop, ∀ (κ : I → Type) [∀ i, Fintype (κ i)] (_ : ∀ i, Fintype.card (κ i) ≤ n)
      (𝒮 : ∀ i, Scheme π δ (κ i)),
      Measure.pi (fun _ : Fin N => ν) {x | ∃ i, ∫ y, (𝒮 i).H y ∂Measure.pi (fun _ : Fin N => ν) +
          η * N ≤
        (𝒮 i).H x} ≤ ENNReal.ofReal (Real.exp (-√N)) := by
  set A : ℝ := 8 * (n + 1) ^ 2 with hA
  have hA0 : 0 < A := by positivity
  set L : ℝ := Real.log (2 * Fintype.card I + 1) with hL
  have hy : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_insCost_le δ, hy.eventually_ge_atTop (max 1 (max L (2 * A / η ^ 2))),
    eventually_ge_atTop 1] with N h1 h2 h3 κ _ hκ 𝒮
  set y : ℝ := (N : ℝ) ^ (1 / 8 : ℝ) with hyd
  have hN0 : (0 : ℝ) < N := by exact_mod_cast h3
  have hy1 : 1 ≤ y := (le_max_left _ _).trans h2
  have hyL : L ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans h2
  have hyA : 2 * A / η ^ 2 ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans h2
  have hy8 : y ^ 8 = N := by
    rw [hyd, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hy4 : √(N : ℝ) = y ^ 4 := by
    rw [← hy8, show y ^ 8 = (y ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hc0 := insCost_nonneg hδ hδ1 N
  set c : ℝ := (n + 1) * (2 * insCost δ N) with hc
  have hcy : 0 ≤ c := by positivity
  have hcy' : 2 * c ^ 2 ≤ A * y ^ 2 := by
    have : c ≤ (n + 1) * (2 * y) := by rw [hc]; gcongr
    calc 2 * c ^ 2 ≤ 2 * ((n + 1) * (2 * y)) ^ 2 := by gcongr
      _ = A * y ^ 2 := by rw [hA]; ring
  have hcpos : 0 < c := by
    have h5 := Real.log_nonpos hδ.le hδ1
    have h6 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h7 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have : 0 < insCost δ N := by unfold insCost; linarith
    positivity
  -- one scheme
  have key : ∀ i, Measure.pi (fun _ : Fin N => ν)
      {x | ∫ y, (𝒮 i).H y ∂Measure.pi (fun _ : Fin N => ν) + η * N ≤ (𝒮 i).H x} ≤
      ENNReal.ofReal (2 * Real.exp (-(L + √N))) := by
    intro i
    have h5 := mcdiarmid ν ((𝒮 i).measurable_H hm N) (c := c) (t := η * N) (fun x j z =>
      ((𝒮 i).H_update hδ hδ1 x j z).trans (by
        rw [hc]
        have : (Fintype.card (κ i) : ℝ) ≤ n := by exact_mod_cast hκ i
        gcongr)) (by positivity)
    refine (measure_mono fun x hx => ?_).trans (h5.trans (ENNReal.ofReal_le_ofReal ?_))
    · have hx' : _ + η * N ≤ (𝒮 i).H x := hx
      exact (le_sub_iff_add_le'.2 hx').trans (le_abs_self _)
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
      rw [hy4, le_div_iff₀ (by positivity)]
      have h6 : 2 * A ≤ y * η ^ 2 := (div_le_iff₀ (by positivity)).1 hyA
      calc (L + y ^ 4) * (2 * N * c ^ 2) = (L + y ^ 4) * N * (2 * c ^ 2) := by ring
        _ ≤ (y ^ 4 + y ^ 4) * N * (A * y ^ 2) := by
            have : L ≤ y ^ 4 := hyL.trans (le_self_pow₀ hy1 (by norm_num))
            gcongr
        _ = 2 * A * (N * y ^ 6) := by ring
        _ ≤ y * η ^ 2 * (N * y ^ 6) := by gcongr
        _ = η ^ 2 * N * y ^ 7 := by ring
        _ ≤ η ^ 2 * N * y ^ 8 := by
            have : y ^ 7 ≤ y ^ 8 := pow_le_pow_right₀ hy1 (by norm_num)
            gcongr
        _ = (η * N) ^ 2 := by rw [hy8]; ring
  calc _ ≤ Measure.pi (fun _ : Fin N => ν) (⋃ i, {x |
        ∫ y, (𝒮 i).H y ∂Measure.pi (fun _ : Fin N => ν) + η * N ≤ (𝒮 i).H x}) :=
        measure_mono fun x hx => mem_iUnion.2 hx
    _ ≤ ∑ i, _ := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : I, ENNReal.ofReal (2 * Real.exp (-(L + √N))) := Finset.sum_le_sum fun i _ => key i
    _ = ENNReal.ofReal (Fintype.card I * (2 * Real.exp (-(L + √N)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal <| by
        have h5 : (0 : ℝ) < 2 * Fintype.card I + 1 := by positivity
        rw [neg_add, Real.exp_add, Real.exp_neg L, hL, Real.exp_log h5]
        have h6 := Real.exp_pos (-√(N : ℝ))
        calc _ = (2 * Fintype.card I / (2 * Fintype.card I + 1) : ℝ) * Real.exp (-√(N : ℝ)) := by
              field_simp
          _ ≤ 1 * Real.exp (-√(N : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ((div_le_one h5).2 (by linarith)) h6.le
          _ = _ := one_mul _

end EntropicTime.RankLimit
