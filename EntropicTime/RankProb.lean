module

public import Mathlib
public import EntropicTime.RankDefs
public import EntropicTime.RankVolume

/-!
# Random samples (probabilistic part of the convergence of the ranks)

* The relations of a sample are strict orders, the log-volumes are measurable (`measurable_lvolOn`).
* The theorem of bounded differences (`mcdiarmid`), from Hoeffding's lemma by induction.
* The points of the sample in a region are a binomial number of independent points
  (`integral_lvolOn`); one-sided comparison with Poisson weights (`neg_lvolOn_le_poi`).
* The ranks deviate only if the labels do (`rankDev_le_labels`): given the linear extension, the
  sorted labels are the order statistics of independent uniform variables.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Nat

namespace EntropicTime.RankLimit

section Prob
variable {Z : Type*} [MeasurableSpace Z]

/-! ## Orders and measurability -/

lemma prob_minkR_irrefl {d : ℕ} (x : Pt d) : (x, x) ∉ minkR d := fun h => h.2 rfl

lemma prob_minkR_trans {d : ℕ} {x y z : Pt d} (h : (x, y) ∈ minkR d) (h' : (y, z) ∈ minkR d) :
    (x, z) ∈ minkR d := by
  refine ⟨Leaves.causalLE_trans h.1 h'.1, ?_⟩
  rintro (rfl : x = z)
  refine h.2 ?_
  have h1 : ‖(split (y - x)).2‖ ≤ (y - x) 0 := h.1
  have h2 : ‖(split (x - y)).2‖ ≤ (x - y) 0 := h'.1
  have h3 := norm_nonneg (split (y - x)).2
  have h4 := norm_nonneg (split (x - y)).2
  simp only [Pi.sub_apply] at h1 h2
  have h5 : ‖(split (y - x)).2‖ = 0 := by linarith
  have h6 : y 0 = x 0 := by linarith
  have h7 : (split (y - x)).2 = 0 := norm_eq_zero.1 h5
  funext i
  refine Fin.cases h6.symm (fun j => ?_) i
  have h8 : (split (y - x)).2 j = 0 := by rw [h7]; rfl
  have h9 : y j.succ - x j.succ = 0 := h8
  change x j.succ = y j.succ
  linarith

omit [MeasurableSpace Z] in
instance isStrictOrder_minkR {Y : Type*} {d N : ℕ} (π : Y → Pt d) (x : Fin N → Y) :
    IsStrictOrder (Fin N) (rel {z : Y × Y | (π z.1, π z.2) ∈ minkR d} x) where
  irrefl _ h := prob_minkR_irrefl _ h
  trans _ _ _ h h' := prob_minkR_trans h h'

instance isStrictOrder_minkR' {d N : ℕ} (x : Fin N → Pt d) :
    IsStrictOrder (Fin N) (rel (minkR d) x) where
  irrefl _ h := prob_minkR_irrefl _ h
  trans _ _ _ h h' := prob_minkR_trans h h'

instance isStrictOrder_torusR {d N : ℕ} (x : Fin N → Pt d) :
    IsStrictOrder (Fin N) (rel (torusR d) x) where
  irrefl i h := @lt_irrefl _ (Leaves.causalPreorder d) (x i) h
  trans i j k h h' := @lt_trans _ (Leaves.causalPreorder d) (x i) (x j) (x k) h h'

lemma prob_continuous_split {d : ℕ} : Continuous (split : Pt d → _) := by
  unfold split
  fun_prop

lemma prob_measurableSet_causalLE {d : ℕ} {α : Type*} [MeasurableSpace α] {f g : α → Pt d}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {z | CausalLE (f z) (g z)} := by
  have h : Measurable fun z => split (g z - f z) :=
    prob_continuous_split.measurable.comp (hg.sub hf)
  exact measurableSet_le h.snd.norm h.fst

theorem measurableSet_minkR (d : ℕ) : MeasurableSet (minkR d) :=
  (prob_measurableSet_causalLE measurable_fst measurable_snd).inter
    (measurableSet_eq_fun measurable_fst measurable_snd).compl

theorem measurableSet_torusR (d : ℕ) : MeasurableSet (torusR d) := by
  have h : torusR d = (⋃ k : Fin d → ℤ, {z : Pt d × Pt d | CausalLE z.1 (z.2 + shift k)}) \
      ⋃ k : Fin d → ℤ, {z : Pt d × Pt d | CausalLE z.2 (z.1 + shift k)} := by
    ext z
    rw [Set.mem_sdiff, mem_iUnion, mem_iUnion]
    rfl
  rw [h]
  refine (MeasurableSet.iUnion fun k => ?_).diff (MeasurableSet.iUnion fun k => ?_)
  · exact prob_measurableSet_causalLE measurable_fst (measurable_snd.add_const _)
  · exact prob_measurableSet_causalLE measurable_snd (measurable_fst.add_const _)

theorem measurable_lvolOn {R : Set (Z × Z)} (hR : MeasurableSet R) {S : Set Z}
    (hS : MeasurableSet S) {φ₀ φ₁ : Z → ℝ} (h₀ : Measurable φ₀) (h₁ : Measurable φ₁) (N : ℕ) :
    Measurable fun x : Fin N → Z => lvolOn (rel R x) {i | x i ∈ S} (φ₀ ∘ x) (φ₁ ∘ x) := by
  let W : Set ((Fin N → Z) × (Fin N → ℝ)) :=
    {p | p.2 ∈ volLab (rel R p.1) {i | p.1 i ∈ S} (φ₀ ∘ p.1) (φ₁ ∘ p.1)}
  have hx : ∀ i, Measurable fun p : (Fin N → Z) × (Fin N → ℝ) => p.1 i := fun i =>
    (measurable_pi_apply i).comp measurable_fst
  have hl : ∀ i, Measurable fun p : (Fin N → Z) × (Fin N → ℝ) => p.2 i := fun i =>
    (measurable_pi_apply i).comp measurable_snd
  have hSi : ∀ i, MeasurableSet {p : (Fin N → Z) × (Fin N → ℝ) | p.1 i ∈ S} := fun i => hx i hS
  have hW : MeasurableSet W := by
    have : W = ((⋂ i, ⋂ j, ({p | p.1 i ∈ S}ᶜ ∪ ({p | p.1 j ∈ S}ᶜ ∪ ({p | (p.1 i, p.1 j) ∈ R}ᶜ ∪
        {p | p.2 i ≤ p.2 j})))) ∩ ⋂ i, ({p | p.1 i ∈ S}ᶜ ∪
        ({p | φ₀ (p.1 i) ≤ p.2 i} ∩ {p | p.2 i ≤ φ₁ (p.1 i)}))) ∩
        ⋂ i, ({p | p.1 i ∈ S} ∪ {p | p.2 i ∈ Icc (0 : ℝ) 1}) := by
      ext p
      simp only [W, volLab, volCore, volCube, rel, mem_ofPred_eq, mem_inter_iff, mem_iInter,
        mem_union, mem_compl_iff, Function.comp, mem_Icc]
      refine and_congr (and_congr ⟨fun h i j => ?_, fun h i hi j hj hij => ?_⟩
        ⟨fun h i => ?_, fun h i hi => ?_⟩) ⟨fun h i => ?_, fun h i hi => ?_⟩
      · by_cases hi : p.1 i ∈ S <;> by_cases hj : p.1 j ∈ S <;> by_cases hij : (p.1 i, p.1 j) ∈ R
        · exact Or.inr (Or.inr (Or.inr (h i hi j hj hij)))
        all_goals simp [hi, hj, hij]
      · simpa [hi, hj, hij] using h i j
      · by_cases hi : p.1 i ∈ S
        exacts [Or.inr (h i hi), Or.inl hi]
      · exact (h i).resolve_left fun h' => h' hi
      · by_cases hi : p.1 i ∈ S
        exacts [Or.inl hi, Or.inr (h i hi)]
      · exact (h i).resolve_left hi
    rw [this]
    refine ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
      (MeasurableSet.iInter fun i => ?_)).inter (MeasurableSet.iInter fun i => ?_)
    · exact (hSi i).compl.union ((hSi j).compl.union
        ((((hx i).prodMk (hx j)) hR).compl.union (measurableSet_le (hl i) (hl j))))
    · exact (hSi i).compl.union ((measurableSet_le (h₀.comp (hx i)) (hl i)).inter
        (measurableSet_le (hl i) (h₁.comp (hx i))))
    · exact (hSi i).union (hl i measurableSet_Icc)
  have h := (measurable_measure_prodMk_left
    (ν := (volume : Measure (Fin N → ℝ))) hW).ennreal_toReal.log
  have h2 : (fun x : Fin N → Z => lvolOn (rel R x) {i | x i ∈ S} (φ₀ ∘ x) (φ₁ ∘ x)) =
      fun x => Real.log (volume (Prod.mk x ⁻¹' W)).toReal := by
    funext x
    rw [vol_lvolOn_eq]
    rfl
  rw [h2]
  exact h

/-! ## Bounded differences -/

omit [MeasurableSpace Z] in
lemma prob_bounded {N : ℕ} {f : (Fin N → Z) → ℝ} {c : ℝ}
    (hc : ∀ x i z, |f (Function.update x i z) - f x| ≤ c) (x y : Fin N → Z) :
    |f y - f x| ≤ N * c := by
  classical
  have key : ∀ T : Finset (Fin N), |f (T.piecewise y x) - f x| ≤ T.card * c := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      rw [Finset.piecewise_insert, Finset.card_insert_of_notMem hj]
      have h1 := hc (T.piecewise y x) j (y j)
      have h2 := abs_sub_le (f (Function.update (T.piecewise y x) j (y j)))
        (f (T.piecewise y x)) (f x)
      push_cast
      linarith
  simpa using key Finset.univ

/-- The exponential moments in the theorem of bounded differences. -/
lemma prob_mcdiarmid_mgf (ν : Measure Z) [IsProbabilityMeasure ν] {c : ℝ} (hc0 : 0 ≤ c) (t : ℝ) :
    ∀ (N : ℕ) {f : (Fin N → Z) → ℝ}, Measurable f →
      (∀ x i z, |f (Function.update x i z) - f x| ≤ c) →
      ∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi fun _ => ν)) ∂(Measure.pi fun _ : Fin N => ν) ≤
        Real.exp (N * c ^ 2 * t ^ 2 / 2) := by
  have hbd : ∀ {α : Type _} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ}
      {B : ℝ}, Measurable g → (∀ x, |g x| ≤ B) → Integrable g μ := fun μ _ g B hg hB =>
    Integrable.of_bound hg.aestronglyMeasurable B (Eventually.of_forall hB)
  intro N
  induction N with
  | zero =>
    intro f hf _
    have h : ∀ x, f x = f default := fun x => congrArg f (Subsingleton.elim _ _)
    simp [h]
  | succ N ih =>
    intro f hf hc
    have hne : Nonempty Z := nonempty_of_isProbabilityMeasure ν
    obtain ⟨z₀⟩ := hne
    let P : Measure (Fin N → Z) := Measure.pi fun _ => ν
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => ν) 0).symm
    have hchange : ∀ g : (Fin (N + 1) → Z) → ℝ, ∫ x, g x ∂(Measure.pi fun _ => ν) =
        ∫ p, g (Fin.cons p.1 p.2) ∂(ν.prod P) := by
      intro g
      rw [← mp.integral_comp' g]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    have hcons : Measurable fun p : Z × (Fin N → Z) => (Fin.cons p.1 p.2 : Fin (N + 1) → Z) := by
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using measurable_fst
      · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
    let F : Z × (Fin N → Z) → ℝ := fun p => f (Fin.cons p.1 p.2)
    have hF : Measurable F := hf.comp hcons
    obtain ⟨B, hB⟩ : ∃ B, ∀ x, |f x| ≤ B := by
      refine ⟨|f fun _ => z₀| + (N + 1 : ℕ) * c, fun x => ?_⟩
      have h1 := prob_bounded hc (fun _ => z₀) x
      have h2 := abs_sub_abs_le_abs_sub (f x) (f fun _ => z₀)
      linarith
    let g : Z → ℝ := fun z => ∫ y, F (z, y) ∂P
    have hg : Measurable g := (hF.stronglyMeasurable.integral_prod_right').measurable
    have hFi : ∀ z, Integrable (fun y => F (z, y)) P := fun z =>
      hbd P (hF.comp measurable_prodMk_left) fun y => hB _
    have hgB : ∀ z, |g z| ≤ B := fun z => by
      have := norm_integral_le_of_norm_le_const (μ := P) (f := fun y => F (z, y)) (C := B)
        (Eventually.of_forall fun y => hB _)
      simpa using this
    have hgg : ∀ z z', |g z - g z'| ≤ c := fun z z' => by
      have h1 : g z - g z' = ∫ y, (F (z, y) - F (z', y)) ∂P :=
        (integral_sub (hFi z) (hFi z')).symm
      rw [h1]
      have := norm_integral_le_of_norm_le_const (μ := P) (f := fun y => F (z, y) - F (z', y))
        (C := c)
        (Eventually.of_forall fun y => by
          have h2 := hc (Fin.cons z' y) 0 z
          rw [Fin.update_cons_zero] at h2
          exact h2)
      simpa using this
    have hmean : ∫ x, f x ∂(Measure.pi fun _ => ν) = ∫ z, g z ∂ν := by
      rw [hchange]
      exact integral_prod _ (hbd (ν.prod P) hF fun p => hB _)
    set m := ∫ x, f x ∂(Measure.pi fun _ : Fin (N + 1) => ν) with hm
    -- the first coordinate
    have hsub : ∫ z, Real.exp (t * (g z - m)) ∂ν ≤ Real.exp (c ^ 2 * t ^ 2 / 2) := by
      have h1 := (hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := g) (a := g z₀ - c) (b := g z₀ + c)
        hg.aemeasurable (Eventually.of_forall fun z => by
          have := abs_le.1 (hgg z z₀)
          constructor <;> linarith [this.1, this.2])).mgf_le t
      rw [← hmean] at h1
      refine h1.trans (le_of_eq ?_)
      congr 3
      have : g z₀ + c - (g z₀ - c) = 2 * c := by ring
      rw [this]
      push_cast
      rw [Real.norm_of_nonneg (by positivity)]
      ring
    have hexpb : ∀ {α : Type _} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
        {h : α → ℝ} {B : ℝ}, Measurable h → (∀ x, |h x| ≤ B) →
        Integrable (fun x => Real.exp (t * h x)) μ := by
      intro α _ μ _ h B hh hB
      refine hbd μ (hh.const_mul t).exp (B := Real.exp (|t| * B)) fun x => ?_
      rw [Real.abs_exp]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg t)
    have hFm : Integrable (fun p => Real.exp (t * (F p - m))) (ν.prod P) :=
      hexpb (ν.prod P) (B := B + |m|) (hF.sub_const m) fun p =>
        (abs_sub _ _).trans (add_le_add_left (hB _) _)
    have hgm : Integrable (fun z => Real.exp (t * (g z - m))) ν :=
      hexpb ν (B := B + |m|) (hg.sub_const m) fun z =>
        (abs_sub _ _).trans (add_le_add_left (hgB _) _)
    rw [hchange]
    change ∫ p, Real.exp (t * (F p - m)) ∂(ν.prod P) ≤ _
    rw [integral_prod _ hFm]
    have hin : ∀ z, ∫ y, Real.exp (t * (F (z, y) - m)) ∂P ≤
        Real.exp (N * c ^ 2 * t ^ 2 / 2) * Real.exp (t * (g z - m)) := by
      intro z
      have h1 := ih (f := fun y => F (z, y)) (hF.comp measurable_prodMk_left) fun y i w => by
        have h2 := hc (Fin.cons z y) i.succ w
        rw [← Fin.cons_update] at h2
        exact h2
      have h2 : ∀ y, Real.exp (t * (F (z, y) - m)) =
          Real.exp (t * (F (z, y) - g z)) * Real.exp (t * (g z - m)) := fun y => by
        rw [← Real.exp_add]; congr 1; ring
      simp only [h2]
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    calc _ ≤ ∫ z, Real.exp (N * c ^ 2 * t ^ 2 / 2) * Real.exp (t * (g z - m)) ∂ν :=
          integral_mono hFm.integral_prod_left (hgm.const_mul _) hin
      _ = Real.exp (N * c ^ 2 * t ^ 2 / 2) * ∫ z, Real.exp (t * (g z - m)) ∂ν :=
          integral_const_mul _ _
      _ ≤ Real.exp (N * c ^ 2 * t ^ 2 / 2) * Real.exp (c ^ 2 * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Bounded differences.** -/
theorem mcdiarmid (ν : Measure Z) [IsProbabilityMeasure ν] {N : ℕ} {f : (Fin N → Z) → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : ∀ x i z, |f (Function.update x i z) - f x| ≤ c) {t : ℝ}
    (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin N => ν) {x | t ≤ |f x - ∫ y, f y ∂Measure.pi fun _ => ν|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * N * c ^ 2)))) := by
  have hone : ∀ {s : Set (Fin N → Z)}, Measure.pi (fun _ : Fin N => ν) s ≤ ENNReal.ofReal 2 :=
    fun {s} => prob_le_one.trans (by simp)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hone
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc (fun _ => z₀) ⟨0, hN⟩ z₀)
  set P : Measure (Fin N → Z) := Measure.pi fun _ => ν
  set m := ∫ y, f y ∂P with hm
  let c' : NNReal := ⟨c, hc0⟩
  have hc' : (c' : ℝ) = c := rfl
  have hsg : HasSubgaussianMGF (fun x => f x - m) (N * c' ^ 2 : NNReal) P := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · refine Integrable.of_bound ((hf.sub_const m).const_mul t).exp.aestronglyMeasurable
        (Real.exp (|t| * (|f fun _ => z₀| + N * c + |m|))) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, Real.abs_exp]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
      have h1 := prob_bounded hc (fun _ => z₀) x
      have h2 := abs_sub_abs_le_abs_sub (f x) (f fun _ => z₀)
      have h3 := abs_sub (f x) m
      linarith
    · exact (prob_mcdiarmid_mgf ν hc0 t N hf hc).trans (le_of_eq (by push_cast; rw [hc']))
  have h1 := hsg.measure_ge_le ht
  have h2 := hsg.neg.measure_ge_le ht
  have he : -t ^ 2 / (2 * ((N * c' ^ 2 : NNReal) : ℝ)) = -(t ^ 2 / (2 * N * c ^ 2)) := by
    push_cast
    rw [hc', neg_div]; congr 2; ring
  rw [he] at h1 h2
  have hsub : {x | t ≤ |f x - m|} ⊆ {x | t ≤ f x - m} ∪ {x | t ≤ (-fun x => f x - m) x} := by
    intro x hx
    exact le_abs.1 (show t ≤ |f x - m| from hx)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact add_le_add ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2 h1)
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2 h2)

set_option linter.unusedSectionVars false in
/-- Changing one point of the sample changes the log-volume by at most `log N`. -/
theorem lvol_update {R : Set (Z × Z)} {N : ℕ} [∀ x : Fin N → Z, IsStrictOrder (Fin N) (rel R x)]
    (x : Fin N → Z) (i : Fin N) (z : Z) :
    |lvol (rel R (Function.update x i z)) - lvol (rel R x)| ≤ Real.log N := by
  have hu : insert i ({i}ᶜ : Set (Fin N)) = univ := by
    ext j; by_cases h : j = i <;> simp [h]
  have h : ∀ y : Fin N → Z, lvolOn (rel R y) {i}ᶜ 0 1 - Real.log N ≤ lvol (rel R y) ∧
      lvol (rel R y) ≤ lvolOn (rel R y) {i}ᶜ 0 1 := fun y => by
    have := lvolOn_insert_unit (r := rel R y) (s := {i}ᶜ) (i := i) (by simp)
    rwa [hu, lvolOn_univ] at this
  have h1 : lvolOn (rel R (Function.update x i z)) {i}ᶜ 0 1 = lvolOn (rel R x) {i}ᶜ 0 1 := by
    rw [vol_lvolOn_eq, vol_lvolOn_eq]
    congr 3
    ext l
    simp only [volLab, volCore, mem_inter_iff, mem_ofPred_eq, rel]
    refine and_congr_left fun _ => and_congr_left fun _ => ?_
    refine forall₂_congr fun a ha => forall₂_congr fun b hb => ?_
    rw [Function.update_of_ne ha, Function.update_of_ne hb]
  have h2 := h x
  have h3 := h (Function.update x i z)
  rw [h1] at h3
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

end Prob

section Restrict
variable {Z : Type*} [MeasurableSpace Z]

/-! ## Product measures -/

lemma prob_pi_smul {m : ℕ} (μ : Measure Z) [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Measure.pi (fun _ : Fin m => c • μ) = c ^ m • Measure.pi fun _ : Fin m => μ := by
  have : IsFiniteMeasure (c • μ) := Measure.smul_finite μ hc
  refine Measure.pi_eq fun s _ => ?_
  simp [Measure.pi_pi, Finset.prod_mul_distrib]

lemma prob_restrict_eq (ν : Measure Z) [IsFiniteMeasure ν] (S : Set Z) :
    ν.restrict S = ν S • ν[|S] := by
  rcases eq_or_ne (ν S) 0 with h | h
  · rw [h, zero_smul, Measure.restrict_eq_zero.2 h]
  · rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]

lemma prob_isFinite_cond (ν : Measure Z) (S : Set Z) : IsFiniteMeasure ν[|S] :=
  ⟨by
    have : ν[|S] univ ≤ 1 := by
      rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_le_one _
    exact this.trans_lt ENNReal.one_lt_top⟩

lemma prob_pi_mono {m : ℕ} {μ μ' : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (h : μ ≤ μ') :
    Measure.pi (fun _ : Fin m => μ) ≤ Measure.pi fun _ : Fin m => μ' := by
  induction m with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ m ih =>
    have h1 := ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm).map_eq
    have h2 := ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ') 0).symm).map_eq
    rw [← h1, ← h2]
    exact Measure.map_mono (Measure.prod_mono h ih) (MeasurableEquiv.measurable _)

/-- Integral of a function of the coordinates `i` with `p i`, on the set where exactly these
coordinates are in `S`. -/
lemma prob_integral_piece (ν : Measure Z) [IsProbabilityMeasure ν] {S : Set Z}
    (hS : MeasurableSet S) {N m : ℕ} (p : Fin N → Prop) (e : Fin m ≃ {i // p i})
    (H : (Fin m → Z) → ℝ) :
    ∫ x in {x : Fin N → Z | ∀ i, x i ∈ S ↔ p i}, H (fun j => x (e j)) ∂(Measure.pi fun _ => ν) =
      ((1 - ν.real S) ^ (N - m) * ν.real S ^ m) * ∫ y, H y ∂(Measure.pi fun _ => ν[|S]) := by
  classical
  have := prob_isFinite_cond ν S
  let T : Fin N → Set Z := fun i => if p i then S else Sᶜ
  have h1 : {x : Fin N → Z | ∀ i, x i ∈ S ↔ p i} = univ.pi T := by
    ext x
    simp only [mem_ofPred_eq, mem_univ_pi, T]
    refine forall_congr' fun i => ?_
    by_cases hi : p i <;> simp [hi]
  rw [h1, Measure.restrict_pi_pi]
  let μ : Fin N → Measure Z := fun i => ν.restrict (T i)
  have h2 : ∫ x, H (fun j => x (e j)) ∂(Measure.pi μ) =
      ∫ q : ({i // p i} → Z) × ({i // ¬ p i} → Z), H (fun j => q.1 (e j))
        ∂((Measure.pi fun i : {i // p i} => μ i).prod (Measure.pi fun i : {i // ¬ p i} => μ i)) :=
    (measurePreserving_piEquivPiSubtypeProd μ p).integral_comp'
      (g := fun q : ({i // p i} → Z) × ({i // ¬ p i} → Z) => H (fun j => q.1 (e j)))
  change ∫ x, H (fun j => x (e j)) ∂(Measure.pi μ) = _
  rw [h2, integral_fun_fst (f := fun y : {i // p i} → Z => H (fun j => y (e j)))]
  have h3 : (Measure.pi fun i : {i // ¬ p i} => μ i).real univ = (1 - ν.real S) ^ (N - m) := by
    rw [Measure.real, Measure.pi_univ, ENNReal.toReal_prod]
    have : ∀ i : {i // ¬ p i}, (μ i univ).toReal = 1 - ν.real S := fun i => by
      simp only [μ, T, i.2, ite_false, Measure.restrict_apply_univ]
      exact probReal_compl_eq_one_sub hS
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_const, Finset.card_univ,
      Fintype.card_subtype_compl, ← Fintype.card_congr e, Fintype.card_fin, Fintype.card_fin]
  have h4 : (Measure.pi fun i : {i // p i} => μ i) =
      Measure.pi fun _ : {i // p i} => ν.restrict S := by
    congr 1
    funext i
    simp [μ, T, i.2]
  have h5 : ∫ y : {i // p i} → Z, H (fun j => y (e j)) ∂(Measure.pi fun _ => ν.restrict S) =
      ∫ y, H y ∂(Measure.pi fun _ : Fin m => ν.restrict S) := by
    rw [← (measurePreserving_piCongrLeft (fun _ : {i // p i} => ν.restrict S) e).integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun y => congrArg H (funext fun j => ?_))
    exact Equiv.piCongrLeft_apply_apply (fun _ : {i // p i} => Z) e y j
  rw [h3, h4, h5, prob_restrict_eq, prob_pi_smul _ (measure_ne_top _ _), integral_smul_measure,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_pow, mul_assoc]
  rfl

/-- The points of the sample that fall in `S`: a binomial number of independent points. -/
theorem integral_lvolOn (ν : Measure Z) [IsProbabilityMeasure ν] {R : Set (Z × Z)}
    (hR : MeasurableSet R) {S : Set Z} (hS : MeasurableSet S) {φ₀ φ₁ : Z → ℝ} (h₀ : Measurable φ₀)
    (h₁ : Measurable φ₁) (N : ℕ)
    (hb : ∃ B : ℝ, ∀ n ≤ N, ∀ y : Fin n → Z,
      |lvolOn (rel R y) {i | y i ∈ S} (φ₀ ∘ y) (φ₁ ∘ y)| ≤ B) :
    ∫ x : Fin N → Z, lvolOn (rel R x) {i | x i ∈ S} (φ₀ ∘ x) (φ₁ ∘ x) ∂(Measure.pi fun _ => ν) =
      ∑ n ∈ Finset.range (N + 1), (N.choose n * (ν.real S) ^ n * (1 - ν.real S) ^ (N - n)) *
        ∫ y : Fin n → Z, lvolOn (rel R y) univ (φ₀ ∘ y) (φ₁ ∘ y) ∂(Measure.pi fun _ => ν[|S]) := by
  classical
  obtain ⟨B, hB⟩ := hb
  let H : ∀ m : ℕ, (Fin m → Z) → ℝ := fun m y => lvolOn (rel R y) univ (φ₀ ∘ y) (φ₁ ∘ y)
  let F : (Fin N → Z) → ℝ := fun x => lvolOn (rel R x) {i | x i ∈ S} (φ₀ ∘ x) (φ₁ ∘ x)
  let D : Finset (Fin N) → Set (Fin N → Z) := fun s => {x | ∀ i, x i ∈ S ↔ i ∈ s}
  have hF : Integrable F (Measure.pi fun _ => ν) :=
    Integrable.of_bound (measurable_lvolOn hR hS h₀ h₁ N).aestronglyMeasurable B
      (Eventually.of_forall fun x => hB N le_rfl x)
  have hDm : ∀ s, MeasurableSet (D s) := fun s => by
    have : D s = ⋂ i, {x | x i ∈ S ↔ i ∈ s} := by ext x; simp [D]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    have hm : MeasurableSet ((fun x : Fin N → Z => x i) ⁻¹' S) := measurable_pi_apply i hS
    by_cases hi : i ∈ s
    · have h1 : {x : Fin N → Z | x i ∈ S ↔ i ∈ s} = (fun x : Fin N → Z => x i) ⁻¹' S := by
        ext x; simp [hi]
      rwa [h1]
    · have h1 : {x : Fin N → Z | x i ∈ S ↔ i ∈ s} = ((fun x : Fin N → Z => x i) ⁻¹' S)ᶜ := by
        ext x; simp [hi]
      rw [h1]
      exact hm.compl
  have hDu : (⋃ s, D s) = univ := by
    refine eq_univ_of_forall fun x =>
      mem_iUnion.2 ⟨Finset.univ.filter fun i => x i ∈ S, fun i => ?_⟩
    simp
  have hDd : Pairwise (Function.onFun Disjoint D) := fun s t hst => by
    refine Set.disjoint_left.2 fun x h1 h2 => hst (Finset.ext fun i => ?_)
    rw [← h1 i, ← h2 i]
  have hFH : ∀ s : Finset (Fin N), ∀ x ∈ D s, F x = H s.card fun j => x (s.equivFin.symm j) := by
    intro s x hx
    have h1 : {i | x i ∈ S} = (s : Set (Fin N)) := by ext i; simpa using hx i
    simp only [F, H]
    rw [h1, vol_lvolOn_eq, vol_lvolOn_eq, vol_reindex _ (s : Set (Fin N)) _ _ (m := s.card)
      s.equivFin.symm, ← vol_labelings_eq]
    simp only [mem_univ, true_and, piecewise_univ]
    rfl
  change ∫ x, F x ∂(Measure.pi fun _ => ν) = _
  rw [← setIntegral_univ, ← hDu, integral_iUnion_fintype hDm hDd fun s => hF.integrableOn]
  let G : ℕ → ℝ := fun n => ((1 - ν.real S) ^ (N - n) * ν.real S ^ n) *
        ∫ y, H n y ∂(Measure.pi fun _ => ν[|S])
  have h2 : ∀ s : Finset (Fin N), ∫ x in D s, F x ∂(Measure.pi fun _ => ν) = G s.card := fun s => by
    rw [setIntegral_congr_fun (hDm s) (hFH s)]
    exact prob_integral_piece ν hS (fun i => i ∈ s) s.equivFin.symm (H s.card)
  rw [Finset.sum_congr rfl fun s _ => h2 s, ← Finset.powerset_univ, Finset.sum_powerset_apply_card,
    Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [G, H, nsmul_eq_mul]
  ring

/-! ## Comparison with Poisson weights -/

omit [MeasurableSpace Z] in
lemma prob_lvolOn_unit_abs {R : Set (Z × Z)} {n N : ℕ} (hn : n ≤ N) (y : Fin n → Z)
    [IsStrictOrder (Fin n) (rel R y)] (s : Set (Fin n)) :
    0 ≤ -lvolOn (rel R y) s 0 1 ∧ -lvolOn (rel R y) s 0 1 ≤ Real.log (N !) := by
  have h := neg_log_factorial_le (r := rel R y) s
  have h1 : s.ncard ≤ N := ((Set.ncard_le_ncard (subset_univ s)).trans (by simp)).trans hn
  have h2 : Real.log (s.ncard !) ≤ Real.log (N !) :=
    Real.log_le_log (by exact_mod_cast s.ncard.factorial_pos)
      (by exact_mod_cast Nat.factorial_le h1)
  constructor <;> linarith [h.1, h.2]

lemma prob_measurable_lvol {d : ℕ} (n : ℕ) :
    Measurable fun x : Fin n → Pt d => lvol (rel (minkR d) x) := by
  have h := measurable_lvolOn (measurableSet_minkR d) MeasurableSet.univ
    (measurable_const (a := (0 : ℝ))) (measurable_const (a := (1 : ℝ))) n
  refine Eq.mp (congrArg _ (funext fun x => ?_)) h
  rw [← lvolOn_univ]
  congr 1

lemma prob_neg_lvol_mem {d n : ℕ} (x : Fin n → Pt d) :
    0 ≤ -lvol (rel (minkR d) x) ∧ -lvol (rel (minkR d) x) ≤ Real.log (n !) := by
  rw [← lvolOn_univ]; exact prob_lvolOn_unit_abs le_rfl x univ

lemma prob_neg_meanLog_mem {d : ℕ} {S : Set (Pt d)} (hS0 : volume S ≠ 0) (hS1 : volume S ≠ ∞)
    (n : ℕ) : 0 ≤ -meanLog S n ∧ -meanLog S n ≤ Real.log (n !) := by
  have : IsProbabilityMeasure (volume[|S] : Measure (Pt d)) :=
    cond_isProbabilityMeasure_of_finite hS0 hS1
  rw [meanLog, ← integral_neg]
  refine ⟨integral_nonneg fun x => (prob_neg_lvol_mem x).1, ?_⟩
  have hi : Integrable (fun x : Fin n → Pt d => -lvol (rel (minkR d) x))
      (Measure.pi fun _ => volume[|S]) :=
    Integrable.of_bound (prob_measurable_lvol n).neg.aestronglyMeasurable (Real.log (n !))
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (prob_neg_lvol_mem x).1]
        exact (prob_neg_lvol_mem x).2)
  simpa using integral_mono hi (integrable_const (Real.log (n !))) fun x => (prob_neg_lvol_mem x).2

lemma prob_poi_summable {d : ℕ} {S : Set (Pt d)} (hS0 : volume S ≠ 0) (hS1 : volume S ≠ ∞)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    Summable fun n : ℕ => Real.exp (-μ) * μ ^ n / n ! * -meanLog S n := by
  -- `log n! ≤ n ^ 2 ≤ 2 * 2 ^ n`
  have h1 : Summable fun n : ℕ => Real.exp (-μ) * (2 * ((2 * μ) ^ n / n !)) :=
    ((Real.summable_pow_div_factorial (2 * μ)).mul_left 2).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h1
  · have := (prob_neg_meanLog_mem hS0 hS1 n).1
    positivity
  · have h2 : -meanLog S n ≤ 2 * 2 ^ n := by
      refine (prob_neg_meanLog_mem hS0 hS1 n).2.trans ?_
      have h3 : Real.log (n !) ≤ n * Real.log n := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by exact_mod_cast n.factorial_pos)
          (by exact_mod_cast Nat.factorial_le_pow n)
      have h4 : (n : ℝ) * Real.log n ≤ n * n :=
        mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n)) (Nat.cast_nonneg n)
      have h5 : ∀ n : ℕ, n * n ≤ 2 * 2 ^ n := by
        intro n
        rcases Nat.lt_or_ge n 4 with h | h
        · interval_cases n <;> norm_num
        · induction n, h using Nat.le_induction with
          | base => norm_num
          | succ n hn ih => rw [pow_succ]; nlinarith
      have h6 : (n : ℝ) * n ≤ 2 * 2 ^ n := by exact_mod_cast h5 n
      linarith
    calc _ ≤ Real.exp (-μ) * μ ^ n / n ! * (2 * 2 ^ n) := by gcongr
      _ = _ := by rw [mul_pow]; ring

/-- Comparison with a Poisson number of uniform points, one-sided (the log-volume is
nonpositive). -/
theorem neg_lvolOn_le_poi {d : ℕ} (ν : Measure (Pt d)) [IsProbabilityMeasure ν] {P S : Set (Pt d)}
    (hP : MeasurableSet P) (_hS : MeasurableSet S) (hS0 : volume S ≠ 0) (hS1 : volume S ≠ ∞) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (h : ν.restrict P ≤ ENNReal.ofReal Λ • volume.restrict S) (N : ℕ) {μ : ℝ}
    (hμ : μ = N * Λ * volume.real S * Real.exp (ν.real P)) :
    -∫ x : Fin N → Pt d, lvolOn (rel (minkR d) x) {i | x i ∈ P} 0 1 ∂(Measure.pi fun _ => ν) ≤
      Real.exp (μ - N * ν.real P) * -poi μ (meanLog S) := by
  have hint := integral_lvolOn ν (measurableSet_minkR d) hP (measurable_const (a := (0 : ℝ)))
    (measurable_const (a := (1 : ℝ))) N ⟨Real.log (N !), fun n hn y => by
      have := prob_lvolOn_unit_abs (R := minkR d) hn y {i | y i ∈ P}
      rw [← abs_neg]
      exact (abs_of_nonneg this.1).trans_le this.2⟩
  have hint' : ∫ x : Fin N → Pt d, lvolOn (rel (minkR d) x) {i | x i ∈ P} 0 1
      ∂(Measure.pi fun _ => ν) = ∑ n ∈ Finset.range (N + 1),
      (N.choose n * (ν.real P) ^ n * (1 - ν.real P) ^ (N - n)) *
        ∫ y : Fin n → Pt d, lvol (rel (minkR d) y) ∂(Measure.pi fun _ => ν[|P]) := by
    simp only [← lvolOn_univ]
    exact hint
  set p := ν.real P with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hV : 0 ≤ volume.real S := measureReal_nonneg
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have := prob_isFinite_cond ν P
  have : IsProbabilityMeasure (volume[|S] : Measure (Pt d)) :=
    cond_isProbabilityMeasure_of_finite hS0 hS1
  have : IsFiniteMeasure (volume.restrict S : Measure (Pt d)) := ⟨by simpa using hS1.lt_top⟩
  have hvS : (volume.restrict S : Measure (Pt d)) = volume S • volume[|S] := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hS0 hS1, one_smul]
  -- comparison for a fixed number of points
  have hn : ∀ n : ℕ, p ^ n * ∫ y : Fin n → Pt d, -lvol (rel (minkR d) y)
      ∂(Measure.pi fun _ => ν[|P]) ≤ (Λ * volume.real S) ^ n * -meanLog S n := by
    intro n
    have h1 : p ^ n * ∫ y : Fin n → Pt d, -lvol (rel (minkR d) y) ∂(Measure.pi fun _ => ν[|P]) =
        ∫ y : Fin n → Pt d, -lvol (rel (minkR d) y) ∂(Measure.pi fun _ => ν.restrict P) := by
      rw [prob_restrict_eq, prob_pi_smul _ (measure_ne_top _ _), integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_pow]
      rfl
    have hfin : ENNReal.ofReal Λ * volume S ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS1
    have h2 : (Λ * volume.real S) ^ n * -meanLog S n = ∫ y : Fin n → Pt d,
        -lvol (rel (minkR d) y) ∂(Measure.pi fun _ => ENNReal.ofReal Λ • volume.restrict S) := by
      rw [hvS, smul_smul, prob_pi_smul _ hfin, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hΛ, integral_neg]
      rfl
    rw [h1, h2]
    have : IsFiniteMeasure (ENNReal.ofReal Λ • volume.restrict S : Measure (Pt d)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    refine integral_mono_measure (prob_pi_mono h) (Eventually.of_forall fun y =>
      (prob_neg_lvol_mem y).1) ?_
    exact Integrable.of_bound (prob_measurable_lvol n).neg.aestronglyMeasurable (Real.log (n !))
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (prob_neg_lvol_mem x).1]
        exact (prob_neg_lvol_mem x).2)
  have hterm : ∀ n ∈ Finset.range (N + 1), -((N.choose n * p ^ n * (1 - p) ^ (N - n)) *
      ∫ y : Fin n → Pt d, lvol (rel (minkR d) y) ∂(Measure.pi fun _ => ν[|P])) ≤
      Real.exp (μ - N * p) * (Real.exp (-μ) * μ ^ n / n ! * -meanLog S n) := by
    intro n hnN
    have hnN' : n ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hnN)
    have h1 := hn n
    rw [integral_neg] at h1
    have h2 : (N.choose n : ℝ) ≤ N ^ n / n ! := Nat.choose_le_pow_div n N
    have h3 : (1 - p) ^ (N - n) ≤ Real.exp (-(N * p) + n * p) := by
      calc (1 - p) ^ (N - n) ≤ Real.exp (-p) ^ (N - n) :=
            pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) _
        _ = _ := by rw [← Real.exp_nat_mul, Nat.cast_sub hnN']; congr 1; ring
    have h4 := (prob_neg_meanLog_mem hS0 hS1 n).1
    have h5 : 0 ≤ (1 - p) ^ (N - n) := pow_nonneg (by linarith) _
    calc _ = N.choose n * (1 - p) ^ (N - n) *
          (p ^ n * -∫ y : Fin n → Pt d, lvol (rel (minkR d) y) ∂(Measure.pi fun _ => ν[|P])) := by
          ring
      _ ≤ N.choose n * (1 - p) ^ (N - n) * ((Λ * volume.real S) ^ n * -meanLog S n) := by gcongr
      _ ≤ N ^ n / n ! * Real.exp (-(N * p) + n * p) * ((Λ * volume.real S) ^ n * -meanLog S n) := by
          have h6 : 0 ≤ (Λ * volume.real S) ^ n * -meanLog S n := by positivity
          gcongr
      _ = _ := by
          have h7 : Real.exp (μ - N * p) * Real.exp (-μ) = Real.exp (-(N * p)) := by
            rw [← Real.exp_add]; congr 1; ring
          have h8 : μ ^ n = N ^ n * (Λ * volume.real S) ^ n * Real.exp (n * p) := by
            rw [hμ, Real.exp_nat_mul]; ring
          rw [Real.exp_add, ← h7, h8]; ring
  rw [hint', ← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hs := prob_poi_summable hS0 hS1 hμ0
  refine (hs.sum_le_tsum _ fun n _ => ?_).trans (le_of_eq ?_)
  · have := (prob_neg_meanLog_mem hS0 hS1 n).1
    positivity
  · rw [poi, ← tsum_neg]
    exact tsum_congr fun n => by ring

end Restrict

section Ranks

/-! ## Ranks and labels -/

open Classical in
/-- The proportion of the labels that are at most `t`. -/
noncomputable def probCdf {N : ℕ} (l : Fin N → ℝ) (t : ℝ) : ℝ :=
  (Finset.card {j | l j ≤ t} : ℝ) / N

lemma prob_cdf_mono {N : ℕ} (l : Fin N → ℝ) {s t : ℝ} (h : s ≤ t) : probCdf l s ≤ probCdf l t := by
  classical
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_))
    (Nat.cast_nonneg N)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.trans h

lemma prob_cdf_eq_sum {N : ℕ} (l : Fin N → ℝ) (t : ℝ) :
    probCdf l t = ∑ j, (Iic t).indicator (fun _ => (1 : ℝ) / N) (l j) := by
  classical
  rw [probCdf, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_div, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by simp [indicator]

/-- The sets of labels whose empirical distribution function is `η`-close to the identity at the
labels. -/
def probGood (N : ℕ) (η : ℝ) : Set (Fin N → ℝ) := {l | ∀ i, |probCdf l (l i) - l i| ≤ η}

lemma prob_measurableSet_good (N : ℕ) (η : ℝ) : MeasurableSet (probGood N η) := by
  have h : ∀ i, Measurable fun l : Fin N → ℝ => probCdf l (l i) := fun i => by
    simp only [prob_cdf_eq_sum]
    refine Finset.measurable_sum _ fun j _ => ?_
    have h1 : (fun l : Fin N → ℝ => (Iic (l i)).indicator (fun _ => (1 : ℝ) / N) (l j)) =
        {l : Fin N → ℝ | l j ≤ l i}.indicator fun _ => (1 : ℝ) / N := by
      funext l; simp [indicator]
    rw [h1]
    exact measurable_const.indicator
      (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))
  have h2 : probGood N η = ⋂ i, {l | |probCdf l (l i) - l i| ≤ η} := by ext l; simp [probGood]
  rw [h2]
  refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
  exact ((h i).sub (measurable_pi_apply i)).abs

lemma prob_cdf_perm {N : ℕ} (π : Equiv.Perm (Fin N)) (l : Fin N → ℝ) (t : ℝ) :
    probCdf (fun i => l (π i)) t = probCdf l t := by
  rw [prob_cdf_eq_sum, prob_cdf_eq_sum]
  exact Equiv.sum_comp π fun j => (Iic t).indicator (fun _ => (1 : ℝ) / N) (l j)

lemma prob_good_sym (N : ℕ) (η : ℝ) : VolSym (probGood N η) := fun π l hl i => by
  rw [prob_cdf_perm]; exact hl (π i)

/-- On the simplex of `σ`, the empirical distribution function at a label is its rank. -/
lemma prob_cdf_simplex {N : ℕ} {σ : Equiv.Perm (Fin N)} {l : Fin N → ℝ} (hl : l ∈ volSimplex σ)
    (i : Fin N) : probCdf l (l i) = ((σ i : ℕ) + 1 : ℝ) / N := by
  classical
  have h : (Finset.univ.filter fun j => l j ≤ l i) =
      insert i (Finset.univ.filter fun j => σ j < σ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      exact absurd (hl.2 i j (lt_of_le_of_ne hc.2 (σ.injective.ne hc.1.symm))) (not_lt.2 h)
    · rintro (rfl | h)
      exacts [le_rfl, (hl.2 j i h).le]
  rw [probCdf]
  congr 1
  have h2 : (Finset.univ.filter fun j => l j ≤ l i).card = (σ i : ℕ) + 1 := by
    rw [h, Finset.card_insert_of_notMem (by simp), ← vol_perm_val]
  convert congrArg (Nat.cast (R := ℝ)) h2 using 1
  push_cast; rfl

lemma prob_cube_eq (N : ℕ) : Measure.pi (fun _ : Fin N => (volume : Measure ℝ).restrict (Icc 0 1)) =
    (volume : Measure (Fin N → ℝ)).restrict (Icc 0 1) := by
  rw [volume_pi, ← pi_univ_Icc, Measure.restrict_pi_pi]
  rfl

/-- The empirical distribution function at a fixed level. -/
lemma prob_cdf_dev {N : ℕ} (hN : 0 < N) {t η : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hη : 0 ≤ η) :
    volume (Icc (0 : Fin N → ℝ) 1 ∩ {l | η ≤ |probCdf l t - t|}) ≤
      ENNReal.ofReal (2 * Real.exp (-(η ^ 2 / 2 * N))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hm : Measurable fun l : Fin N → ℝ => probCdf l t := by
    simp only [prob_cdf_eq_sum]
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply j)
  have hi : ∀ j : Fin N, Integrable (fun l : Fin N → ℝ =>
      (Iic t).indicator (fun _ => (1 : ℝ) / N) (l j)) (Measure.pi fun _ => ν) := fun j => by
    refine Integrable.of_bound ((measurable_const.indicator measurableSet_Iic).comp
      (measurable_pi_apply j)).aestronglyMeasurable (1 / N) (Eventually.of_forall fun l => ?_)
    exact (norm_indicator_le_norm_self _ _).trans (by simp)
  have hmean : ∫ l, probCdf l t ∂(Measure.pi fun _ : Fin N => ν) = t := by
    simp only [prob_cdf_eq_sum]
    rw [integral_finsetSum _ fun j _ => hi j]
    have h1 : ∀ j : Fin N, ∫ l : Fin N → ℝ, (Iic t).indicator (fun _ => (1 : ℝ) / N) (l j)
        ∂(Measure.pi fun _ => ν) = t / N := fun j => by
      have h2 := (measurePreserving_eval (fun _ : Fin N => ν) j).map_eq
      have h3 : ∫ s, (Iic t).indicator (fun _ => (1 : ℝ) / N) s
          ∂((Measure.pi fun _ : Fin N => ν).map (Function.eval j)) =
          ∫ l : Fin N → ℝ, (Iic t).indicator (fun _ => (1 : ℝ) / N) (l j)
            ∂(Measure.pi fun _ => ν) :=
        integral_map (measurable_pi_apply j).aemeasurable
          (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
      rw [h2] at h3
      refine h3.symm.trans ?_
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have h4 : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
        ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
      rw [h4]
      simp [ht.1, div_eq_mul_inv]
    rw [Finset.sum_congr rfl fun j _ => h1 j]
    simp; field_simp
  have hc : ∀ (l : Fin N → ℝ) (i : Fin N) (z : ℝ),
      |probCdf (Function.update l i z) t - probCdf l t| ≤ 1 / N := fun l i z => by
    rw [prob_cdf_eq_sum, prob_cdf_eq_sum, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i (fun j _ hj => by rw [Function.update_of_ne hj, sub_self]) (by simp)]
    have h1 : (0 : ℝ) ≤ 1 / N := by positivity
    rw [Function.update_self]
    by_cases h2 : z ≤ t <;> by_cases h3 : l i ≤ t <;> simp [indicator, h2, h3]
  have h := mcdiarmid ν hm hc hη
  rw [hmean, prob_cube_eq, Measure.restrict_apply (measurableSet_le measurable_const
    (hm.sub_const t).abs), inter_comm] at h
  refine h.trans (le_of_eq ?_)
  congr 4
  field_simp

/-- For `N` large, the good labels have probability at least one half. -/
lemma prob_good_ge {η : ℝ} (hη : 0 < η) : ∀ᶠ N : ℕ in atTop,
    1 ≤ 2 * volume (Icc (0 : Fin N → ℝ) 1 ∩ probGood N η) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / η)
  have hK0 : (0 : ℝ) < K := (by positivity : (0 : ℝ) < 2 / η).trans hK
  have hKη : 1 / (K : ℝ) ≤ η / 2 := by
    rw [div_lt_iff₀ hη] at hK
    rw [div_le_iff₀ hK0]; linarith
  have hlim : Tendsto (fun N : ℕ => ((K : ℝ) + 1) * (2 * Real.exp (-((η / 2) ^ 2 / 2 * N)))) atTop
      (𝓝 (((K : ℝ) + 1) * (2 * 0))) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))).const_mul 2).const_mul _
  rw [mul_zero, mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop 0] with N hN hN0
  let D : ℕ → Set (Fin N → ℝ) := fun k => Icc 0 1 ∩ {l | η / 2 ≤ |probCdf l (k / K) - k / K|}
  have hsub : Icc (0 : Fin N → ℝ) 1 ⊆
      (Icc 0 1 ∩ probGood N η) ∪ ⋃ k ∈ Finset.range (K + 1), D k := by
    intro l hl
    by_cases h : ∃ k ∈ Finset.range (K + 1), l ∈ D k
    · obtain ⟨k, hk, h⟩ := h
      exact Or.inr (mem_iUnion₂.2 ⟨k, hk, h⟩)
    · refine Or.inl ⟨hl, fun i => ?_⟩
      have h1 : ∀ k : ℕ, k ≤ K → |probCdf l (k / K) - k / K| < η / 2 := fun k hk => by
        by_contra hc
        exact h ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), hl, not_lt.1 hc⟩
      have h0 : 0 ≤ l i := hl.1 i
      have h1' : l i ≤ 1 := hl.2 i
      have h2 : l i * K ≤ K := by nlinarith
      have h3 : ⌊l i * K⌋₊ ≤ K := Nat.floor_le_of_le h2
      have h4 : ⌈l i * K⌉₊ ≤ K := Nat.ceil_le.2 h2
      have h5 : (⌊l i * K⌋₊ : ℝ) / K ≤ l i := by
        rw [div_le_iff₀ hK0]; exact Nat.floor_le (by positivity)
      have h6 : l i ≤ (⌈l i * K⌉₊ : ℝ) / K := by
        rw [le_div_iff₀ hK0]; exact Nat.le_ceil _
      have h7 : l i - 1 / K ≤ (⌊l i * K⌋₊ : ℝ) / K := by
        rw [le_div_iff₀ hK0, sub_mul, one_div_mul_cancel hK0.ne']
        linarith [Nat.lt_floor_add_one (l i * K)]
      have h8 : (⌈l i * K⌉₊ : ℝ) / K ≤ l i + 1 / K := by
        rw [div_le_iff₀ hK0, add_mul, one_div_mul_cancel hK0.ne']
        exact (Nat.ceil_lt_add_one (by positivity)).le
      have h9 := abs_lt.1 (h1 _ h3)
      have h10 := abs_lt.1 (h1 _ h4)
      have h11 := prob_cdf_mono l h5
      have h12 := prob_cdf_mono l h6
      rw [abs_le]
      constructor <;> linarith [h9.1, h9.2, h10.1, h10.2]
  have h1 : volume (⋃ k ∈ Finset.range (K + 1), D k) ≤ ENNReal.ofReal (1 / 2) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (2 * Real.exp (-((η / 2) ^ 2 / 2 * N))))
      fun k hk => prob_cdf_dev hN0 ⟨by positivity, ?_⟩ (by positivity)).trans ?_
    · rw [div_le_one hK0]
      exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    · rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      exact hN.le
  have h2 : (1 : ℝ≥0∞) ≤ volume (Icc (0 : Fin N → ℝ) 1 ∩ probGood N η) +
      ENNReal.ofReal (1 / 2) := by
    calc (1 : ℝ≥0∞) = volume (Icc (0 : Fin N → ℝ) 1) := by rw [Real.volume_Icc_pi]; simp
      _ ≤ _ := (measure_mono hsub).trans ((measure_union_le _ _).trans (by gcongr))
  have h3 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [h3] at h2
  have h4 : (2⁻¹ : ℝ≥0∞) ≤ volume (Icc (0 : Fin N → ℝ) 1 ∩ probGood N η) := by
    have h5 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ ≤ volume (Icc (0 : Fin N → ℝ) 1 ∩ probGood N η) + 2⁻¹ := by
      rwa [ENNReal.inv_two_add_inv_two]
    exact (ENNReal.add_le_add_iff_right (by simp)).1 h5
  calc (1 : ℝ≥0∞) = 2 * 2⁻¹ := (ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ _ := by gcongr

open Classical in
/-- The bound for one relation, in terms of permutations. -/
lemma prob_card_le {N : ℕ} {r : Fin N → Fin N → Prop} [IsStrictOrder (Fin N) r] {δ : ℝ}
    (v : Fin N → ℝ) (hN : 1 ≤ 2 * volume (Icc (0 : Fin N → ℝ) 1 ∩ probGood N (δ / 2))) :
    (((volPerm r univ).filter fun σ => ∃ i, δ < |((σ i : ℕ) + 1 : ℝ) / N - v i|).card : ℝ) /
      (volPerm r univ).card ≤
      2 * ((volume {l | l ∈ labelings r 0 1 ∧ ∃ i, δ / 2 < |l i - v i|}).toReal /
        (volume (labelings r 0 1)).toReal) := by
  set A := (volPerm r univ).filter fun σ => ∃ i, δ < |((σ i : ℕ) + 1 : ℝ) / N - v i| with hA
  let D : Set (Fin N → ℝ) := {l | ∃ i, δ / 2 < |l i - v i|}
  have hD : MeasurableSet D := by
    have : D = ⋃ i, {l | δ / 2 < |l i - v i|} := by ext l; simp [D]
    rw [this]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_lt measurable_const ((measurable_pi_apply i).sub_const _).abs
  have hfin : ∀ S, volume (labelings r 0 1 ∩ S) ≠ ∞ := fun S => by
    have hs : labelings r 0 1 ∩ S ⊆ Icc 0 1 := fun l hl => ⟨hl.1.2.1, hl.1.2.2⟩
    exact ((measure_mono hs).trans_lt isCompact_Icc.measure_lt_top).ne
  have hlab : volLab r univ 0 1 = labelings r 0 1 := by
    rw [← vol_labelings_eq]; simp
  have hvol : (volume (labelings r 0 1)).toReal = (volPerm r univ).card / N ! := by
    rw [← hlab, vol_lab_eq_card]
  have hf : (0 : ℝ) < N ! := by exact_mod_cast N.factorial_pos
  have hP : (0 : ℝ) < (volPerm r univ).card := by exact_mod_cast (volPerm_nonempty univ).card_pos
  -- each bad simplex contributes at least one half of its volume
  have h1 : ∀ σ ∈ A, ((N ! : ℝ≥0∞))⁻¹ ≤ 2 * volume (volSimplex σ ∩ D) := by
    intro σ hσ
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hσ).2
    have h2 : volSimplex σ ∩ probGood N (δ / 2) ⊆ volSimplex σ ∩ D := by
      rintro l ⟨h3, h4⟩
      refine ⟨h3, i, ?_⟩
      have h5 := h4 i
      rw [prob_cdf_simplex h3] at h5
      have h6 := abs_sub_le (((σ i : ℕ) + 1 : ℝ) / N) (l i) (v i)
      linarith
    have h3 := vol_simplex_inter σ (prob_measurableSet_good N (δ / 2)) (prob_good_sym N _)
    have h4 : (N ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    rw [← h3] at hN
    calc ((N ! : ℝ≥0∞))⁻¹ = (N ! : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (N ! : ℝ≥0∞)⁻¹ * (2 * (N ! * volume (volSimplex σ ∩ probGood N (δ / 2)))) := by gcongr
      _ = ((N ! : ℝ≥0∞)⁻¹ * N !) * (2 * volume (volSimplex σ ∩ probGood N (δ / 2))) := by ring
      _ = 2 * volume (volSimplex σ ∩ probGood N (δ / 2)) := by
          rw [ENNReal.inv_mul_cancel h4 (ENNReal.natCast_ne_top _), one_mul]
      _ ≤ _ := by gcongr
  have h2 : (A.card : ℝ≥0∞) * (N ! : ℝ≥0∞)⁻¹ ≤ 2 * volume (labelings r 0 1 ∩ D) := by
    rw [vol_labelings_sum (fun i j hij h => irrefl (r := r) i (by simpa [← h] using hij)) hD,
      Finset.mul_sum]
    calc _ = ∑ σ ∈ A, (N ! : ℝ≥0∞)⁻¹ := by simp
      _ ≤ ∑ σ ∈ A, 2 * volume (volSimplex σ ∩ D) := Finset.sum_le_sum h1
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset fun σ hσ => ?_
          have h3 := mem_volPerm.1 (Finset.mem_filter.1 hσ).1
          simpa using fun i j => h3 i (mem_univ i) j (mem_univ j)
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hfin D)) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at h3
  change _ ≤ 2 * ((volume (labelings r 0 1 ∩ D)).toReal / _)
  rw [hvol, ← mul_div_assoc, div_le_div_iff₀ hP (by positivity)]
  have h4 : (A.card : ℝ) * ((volPerm r univ).card / N !) =
      (A.card * (N ! : ℝ)⁻¹) * (volPerm r univ).card := by ring
  rw [h4]
  exact mul_le_mul_of_nonneg_right h3 hP.le

/-- **Ranks and labels.** Given the sample, the ranks deviate only if the labels do. -/
theorem rankDev_le_labels {d : ℕ} {u : Pt d → ℝ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ x : Fin N → Pt d,
      Leaves.rankDev u δ x ≤ 2 * ((volume {l | l ∈ labelings (rel (torusR d) x) 0 1 ∧
        ∃ i, δ / 2 < |l i - u (x i)|}).toReal /
          (volume (labelings (rel (torusR d) x) 0 1)).toReal) := by
  classical
  filter_upwards [prob_good_ge (half_pos hδ)] with N hN x
  refine le_trans ?_ (prob_card_le (r := rel (torusR d) x) (fun i => u (x i)) hN)
  unfold Leaves.rankDev RankJump.devProb
  let _ : PartialOrder (Fin N) := @RankJump.sampleOrder _ (Leaves.causalPreorder d) N x
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N := finCongr (Fintype.card_fin N)
  let Φ : RankJump.LinExt (Fin N) → Equiv.Perm (Fin N) := fun L => L.1.trans e
  have hΦ : Function.Injective Φ := fun L L' h => Subtype.ext (Equiv.ext fun i => by
    have := congrArg (fun σ : Equiv.Perm (Fin N) => σ i) h
    exact e.injective this)
  have hmem : ∀ L, Φ L ∈ volPerm (rel (torusR d) x) univ := fun L =>
    mem_volPerm.2 fun i _ j _ hij => by
      have h1 : L.1 i < L.1 j := L.2 hij
      simpa [Φ, e] using h1
  have hsurj : ∀ σ ∈ volPerm (rel (torusR d) x) univ, ∃ L, Φ L = σ := fun σ hσ => by
    refine ⟨⟨σ.trans e.symm, fun i j hij => ?_⟩, Equiv.ext fun i => by simp [Φ]⟩
    have h1 : σ i < σ j := mem_volPerm.1 hσ i (mem_univ i) j (mem_univ j) hij
    simpa [e] using h1
  have hcard : Fintype.card (RankJump.LinExt (Fin N)) = (volPerm (rel (torusR d) x) univ).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun L _ => Φ L) (fun L _ => hmem L) (fun L _ L' _ h => hΦ h)
      fun σ hσ => ?_
    obtain ⟨L, hL⟩ := hsurj σ hσ
    exact ⟨L, Finset.mem_univ _, hL⟩
  refine div_le_div₀ (Nat.cast_nonneg _) ?_ (by exact_mod_cast (volPerm_nonempty univ).card_pos)
    (by rw [← hcard])
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn Φ (fun L hL => ?_) hΦ.injOn)
  have hL' : RankJump.Bad (u ∘ x) δ (x ⁻¹' univ) L :=
    (Finset.mem_filter.1 (Finset.mem_coe.1 hL)).2
  obtain ⟨i, -, hi⟩ := hL'
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hmem L, i, ?_⟩)
  have h1 : ((Φ L i : ℕ) : ℝ) + 1 = (RankJump.rank L i : ℝ) := by
    simp [Φ, e, RankJump.rank]
  rw [h1]
  simpa [Fintype.card_fin] using hi

end Ranks

end EntropicTime.RankLimit
