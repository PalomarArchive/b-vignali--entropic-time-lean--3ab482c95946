module

public import Mathlib
public import EntropicTime.GradAC1

/-!
# The pointwise differential and the distributional derivative, part 2: one timelike direction

Let `Y` be a constant timelike vector with time component `1`. The derivative of an isotone function `σ` in
the direction `Y`, in the sense of distributions in the open slab, is `dσ(Y) dx + s`, where `dσ` is the
pointwise differential and `s` is a positive singular measure.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace EntropicTime.GradAC
open EntropicTime.Sobolev

variable {d : ℕ}

/-- The coordinates of the slab adapted to the direction `Y`: `(a, t) ↦ (0, a) + t Y`. -/
def gl (Y : Fin (d + 1) → ℝ) (h0 : Y 0 = 1) : (Fin d → ℝ) × ℝ ≃ₜ (Fin (d + 1) → ℝ) where
  toFun z := pt 0 z.1 + z.2 • Y
  invFun x := (fun i => x i.succ - x 0 * Y i.succ, x 0)
  left_inv z := by
    ext i
    · simp [h0]
    · simp [h0]
  right_inv x := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [h0]
    · simp
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i <;> simp <;> fun_prop
  continuous_invFun := by fun_prop

section
variable (Y : Fin (d + 1) → ℝ) (h0 : Y 0 = 1)

@[simp] lemma gl_zero (z : (Fin d → ℝ) × ℝ) : gl Y h0 z 0 = z.2 := by simp [gl, h0]

lemma gl_add (a : Fin d → ℝ) (t s : ℝ) : gl Y h0 (a, t + s) = gl Y h0 (a, t) + s • Y := by
  change pt 0 a + (t + s) • Y = pt 0 a + t • Y + s • Y
  rw [add_smul, add_assoc]

lemma hasDerivAt_gl (a : Fin d → ℝ) (t : ℝ) : HasDerivAt (fun t => gl Y h0 (a, t)) Y t := by
  have := ((hasDerivAt_id t).smul_const Y).const_add (pt 0 a)
  simpa [gl] using this

lemma measurePreserving_gl : MeasurePreserving (gl Y h0) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (fun p : ℝ × (Fin d → ℝ) => (p.1, p.2 + fun i : Fin d => p.1 * Y i.succ))
      (volume.prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id volume).skew_product (g := fun t a => a + fun i : Fin d => t * Y i.succ)
      (by unfold Function.uncurry; fun_prop) (ae_of_all _ fun t => ?_)
    exact map_add_right_eq_self volume _
  have h2 := (measurePreserving_pt (d := d)).comp (h1.comp (Measure.measurePreserving_swap
    (μ := (volume : Measure (Fin d → ℝ))) (ν := (volume : Measure ℝ))))
  convert h2 using 1
  ext z i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [gl, h0]
  · simp [gl]
end

section
variable {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) {Y : Fin (d + 1) → ℝ} (h0 : Y 0 = 1)
  (hY : Timelike (split Y))
include hw h0 hY

omit hw h0 in
lemma causalLE_smul (x : Fin (d + 1) → ℝ) {s : ℝ} (hs : 0 ≤ s) : CausalLE x (x + s • Y) := by
  rw [CausalLE, add_sub_cancel_left, split_smul]
  simp only [Causal, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs,
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (le_of_lt hY) hs

omit hw in
lemma causalLE_smul_e₀ (x : Fin (d + 1) → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    CausalLE (x + s • Y) (x + (2 * s) • e₀ d) := by
  have h1 : ‖(split Y).2‖ < 1 := by have := hY; rwa [Timelike, show (split Y).1 = 1 from h0] at this
  have e : split (x + (2 * s) • e₀ d - (x + s • Y)) = (s, -(s • (split Y).2)) := by
    ext i
    · simp [split, h0]; ring
    · simp [split]
  rw [CausalLE, e, Causal]
  simp only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  exact mul_le_of_le_one_right hs h1.le

/-- The restriction of `rc w` to the lines of direction `Y`. -/
noncomputable def lineF (a : Fin d → ℝ) : StieltjesFunction ℝ where
  toFun t := rc w (gl Y h0 (a, t))
  mono' s t hst := by
    have := (isGlobal_rc hw).isotone _ _ (causalLE_smul hY (gl Y h0 (a, s)) (sub_nonneg.2 hst))
    rwa [← gl_add, add_sub_cancel] at this
  right_continuous' t := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt
      (show rc w (gl Y h0 (a, t)) < rc w (gl Y h0 (a, t)) + ε by linarith)
    refine ⟨1 / ((n : ℝ) + 1) / 4, by positivity, fun {t'} ht' hd => ?_⟩
    have ht' : t ≤ t' := ht'
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht')] at hd
    have e1 : gl Y h0 (a, t') = gl Y h0 (a, t) + (t' - t) • Y := by rw [← gl_add, add_sub_cancel]
    have h1 := (isGlobal_rc hw).isotone _ _
      (causalLE_smul hY (gl Y h0 (a, t)) (sub_nonneg.2 ht'))
    have h2 := (isGlobal_rc hw).isotone _ _
      (causalLE_smul_e₀ h0 hY (gl Y h0 (a, t)) (sub_nonneg.2 ht'))
    have h3 := rc_le hw (x := gl Y h0 (a, t) + (2 * (t' - t)) • e₀ d)
      (show 0 < 1 / ((n : ℝ) + 1) - 2 * (t' - t) by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    rw [add_assoc, ← add_smul, add_sub_cancel] at h3
    rw [← e1] at h1 h2
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
end

lemma lineF_apply {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) {Y : Fin (d + 1) → ℝ} (h0 : Y 0 = 1)
    (hY : Timelike (split Y)) (a : Fin d → ℝ) (t : ℝ) :
    lineF hw h0 hY a t = rc w (gl Y h0 (a, t)) := rfl

lemma rc_ext_neg (σ : (Fin (d + 1) → ℝ) → ℝ) {x : Fin (d + 1) → ℝ} (hx : x 0 < 0)
    (hw : IsGlobal (ext σ)) : rc (ext σ) x = 0 := by
  refine le_antisymm ?_ ((isGlobal_rc hw).mem_Icc x).1
  have := rc_le hw (x := x) (neg_pos.2 hx)
  rwa [ext_of_le σ (by simp)] at this

lemma rc_ext_ge (σ : (Fin (d + 1) → ℝ) → ℝ) {x : Fin (d + 1) → ℝ} (hx : 1 ≤ x 0)
    (hw : IsGlobal (ext σ)) : rc (ext σ) x = 1 := by
  refine le_antisymm ((isGlobal_rc hw).mem_Icc x).2 ?_
  have := le_rc hw x
  rwa [ext_of_ge σ hx] at this

/-- Almost everywhere in the slab, `rc (ext σ)` is differentiable with the same value and the same
differential as `σ`. -/
lemma ae_rc {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) : ∀ᵐ x, x ∈ openSlab d →
    DifferentiableAt ℝ (rc (ext σ)) x ∧ rc (ext σ) x = σ x ∧ grad (rc (ext σ)) x = grad σ x := by
  have h := isGlobal_ext_of_isotone hσ
  filter_upwards [h.ae_differentiableAt, (isGlobal_rc h).ae_differentiableAt] with x h3 h4 hx
  have e1 := rc_eq_of_continuousAt h h3.continuousAt
  refine ⟨h4, by rw [e1, ext_of_mem _ hx], ?_⟩
  rw [← grad_ext σ hx]
  exact grad_congr hx (fderiv_eq_of_le (le_rc h) e1 h3 h4)

lemma fderiv_eq_pair (f : (Fin (d + 1) → ℝ) → ℝ) {x : Fin (d + 1) → ℝ} (hx : x ∈ openSlab d)
    (v : Fin (d + 1) → ℝ) : fderiv ℝ f x v = pair (grad f x) (split v) := by
  rw [← fderivWithin_of_mem_nhds (slab_mem_nhds hx), fderivWithin_eq_pair]

/-- A test function on the open slab: of class `C¹`, with compact support in the open slab. -/
structure IsTest (φ : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ 1 φ
  compact : HasCompactSupport φ
  supp : tsupport φ ⊆ openSlab d

lemma IsTest.zero {φ : (Fin (d + 1) → ℝ) → ℝ} (h : IsTest φ) {x : Fin (d + 1) → ℝ}
    (hx : x ∉ openSlab d) : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (h.supp h')

lemma IsTest.fderiv_zero {φ : (Fin (d + 1) → ℝ) → ℝ} (h : IsTest φ) {x : Fin (d + 1) → ℝ}
    (hx : x ∉ openSlab d) : fderiv ℝ φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hx (h.supp (tsupport_fderiv_subset ℝ h'))

/-- **The derivative of an isotone function in a timelike direction.** -/
theorem exists_direction {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) {Y : Fin (d + 1) → ℝ}
    (h0 : Y 0 = 1) (hY : Timelike (split Y)) :
    ∃ s : Measure (Fin (d + 1) → ℝ), s ⟂ₘ volume ∧ (∀ᵐ x ∂s, x ∈ openSlab d) ∧
      IsFiniteMeasureOnCompacts s ∧ ∀ φ, IsTest φ →
        Integrable (fun x => pair (grad σ x) (split Y) * φ x) ∧
        -∫ x, σ x * fderiv ℝ φ x Y = (∫ x, pair (grad σ x) (split Y) * φ x) + ∫ x, φ x ∂s := by
  have hw := isGlobal_ext_of_isotone hσ
  set w := ext σ
  set G := gl Y h0
  have hG := measurePreserving_gl Y h0
  have hGm : MeasurableEmbedding G := G.measurableEmbedding
  have hm : ∀ q, Measurable fun a => lineF hw h0 hY a q := fun q =>
    (measurable_rc hw).comp (hGm.measurable.comp measurable_prodMk_right)
  have hb : ∀ a, Tendsto (lineF hw h0 hY a) atBot (𝓝 0) := fun a =>
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      rw [lineF_apply, rc_ext_neg σ (by simpa using ht) hw])
  have ht : ∀ a, Tendsto (lineF hw h0 hY a) atTop (𝓝 1) := fun a =>
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [lineF_apply, rc_ext_ge σ (by simpa using ht) hw])
  set g : (Fin (d + 1) → ℝ) → ℝ := fun x => pair ((openSlab d).indicator (grad σ) x) (split Y)
  have hgm : Measurable g := by
    have := measurable_grad_indicator σ
    exact (this.fst.mul_const _).add (this.snd.inner measurable_const)
  have hgeq : ∀ x ∈ openSlab d, g x = pair (grad σ x) (split Y) := fun x hx => by
    simp only [g, indicator_of_mem hx]
  have hae : ∀ᵐ z ∂((volume : Measure (Fin d → ℝ)).prod (volume : Measure ℝ)), G z ∈ openSlab d →
      DifferentiableAt ℝ (rc w) (G z) ∧ rc w (G z) = σ (G z) ∧ grad (rc w) (G z) = grad σ (G z) :=
    hG.quasiMeasurePreserving.ae (ae_rc hσ)
  have hDF : ∀ᵐ a : Fin d → ℝ, ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (lineF hw h0 hY a) (g (G (a, t))) t := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae] with a ha
    filter_upwards [ha] with t h1 ht
    have hx : G (a, t) ∈ openSlab d := by simpa [openSlab, G] using ht
    obtain ⟨h2, -, h3⟩ := h1 hx
    rw [hgeq _ hx, ← h3, ← fderiv_eq_pair _ hx]
    exact h2.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_gl Y h0 a t)
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := exists_singular hm hb ht volume (hgm.comp hGm.measurable) hDF
  have hfin : IsFiniteMeasureOnCompacts
      ((volume : Measure (Fin d → ℝ)) ⊗ₘ stKer (lineF hw h0 hY) hm hb ht) := by
    refine ⟨fun K hK => ?_⟩
    have h1 : K ⊆ (Prod.fst '' K) ×ˢ univ := fun z hz => ⟨mem_image_of_mem _ hz, trivial⟩
    have hK' := hK.image continuous_fst
    refine (measure_mono h1).trans_lt ?_
    rw [Measure.compProd_apply_prod hK'.measurableSet MeasurableSet.univ]
    simpa using hK'.measure_lt_top
  refine ⟨s.map G, ?_, ?_, ⟨fun K hK => ?_⟩, fun φ hφ => ?_⟩
  · obtain ⟨N, hN, h1, h2⟩ := hs1
    have e : ∀ S, G ⁻¹' (G.symm ⁻¹' S) = S := fun S => by ext z; simp
    have hN' : MeasurableSet (G.symm ⁻¹' N) := G.symm.continuous.measurable hN
    refine ⟨G.symm ⁻¹' N, hN', ?_, ?_⟩
    · rw [hGm.map_apply, e, h1]
    · rw [← preimage_compl, ← hG.map_eq, hGm.map_apply, e, h2]
  · refine (hGm.ae_map_iff (p := fun x => x ∈ openSlab d)).2 (hs2.mono fun z hz => ?_)
    simpa [openSlab, G] using hz
  · rw [hGm.map_apply]
    exact (hs3 _).trans_lt (G.isCompact_preimage.2 hK).measure_lt_top
  · have hcomp : HasCompactSupport (φ ∘ G) := hφ.compact.comp_homeomorph G
    have hcont : Continuous (φ ∘ G) := hφ.smooth.continuous.comp G.continuous
    have hdg : ∀ a, ContDiff ℝ 1 fun t : ℝ => G (a, t) := fun a => by
      have : (fun t : ℝ => G (a, t)) = fun t => pt 0 a + t • Y := rfl
      rw [this]; fun_prop
    have hdφ : ∀ a t, deriv (fun t => φ (G (a, t))) t = fderiv ℝ φ (G (a, t)) Y := fun a t =>
      ((hφ.smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_gl Y h0 a t)).deriv
    obtain ⟨i1, e1⟩ := hs4 (φ ∘ G) (hcont.integrable_of_hasCompactSupport hcomp)
      (fun a => hφ.smooth.comp (hdg a))
      (fun a => hcomp.comp_isClosedEmbedding (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        (by fun_prop) (Prod.mk_right_injective a) (isClosedMap_prodMk_left a)))
      (fun z hz => hφ.zero (by simpa [openSlab, G] using hz))
    have hg0 : ∀ x, g x * φ x = pair (grad σ x) (split Y) * φ x := fun x => by
      by_cases hx : x ∈ openSlab d
      · rw [hgeq x hx]
      · rw [hφ.zero hx, mul_zero, mul_zero]
    have i2 : Integrable fun x => g x * φ x := (hG.integrable_comp_emb hGm).1 i1
    have e2 : ∫ x, g x * φ x = ∫ z, g (G z) * φ (G z) ∂((volume : Measure (Fin d → ℝ)).prod volume) :=
      (hG.integral_comp hGm (fun x => g x * φ x)).symm
    -- the left side
    have hdc : Continuous fun x => fderiv ℝ φ x Y :=
      (hφ.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdi : Integrable fun x => fderiv ℝ φ x Y :=
      hdc.integrable_of_hasCompactSupport (hφ.compact.fderiv_apply (𝕜 := ℝ) Y)
    have i3 : Integrable fun x => rc w x * fderiv ℝ φ x Y := by
      refine hdi.bdd_mul (c := 1) (measurable_rc hw).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      have := (isGlobal_rc hw).mem_Icc x
      rw [Real.norm_of_nonneg this.1]; exact this.2
    have e3 : ∫ x, σ x * fderiv ℝ φ x Y = ∫ x, rc w x * fderiv ℝ φ x Y := by
      refine integral_congr_ae ?_
      filter_upwards [ae_rc hσ] with x hx
      by_cases h : x ∈ openSlab d
      · rw [(hx h).2.1]
      · rw [hφ.fderiv_zero h]; simp
    have e4 : ∫ x, rc w x * fderiv ℝ φ x Y =
        ∫ a : Fin d → ℝ, ∫ t : ℝ, rc w (G (a, t)) * fderiv ℝ φ (G (a, t)) Y := by
      rw [← hG.integral_comp hGm (fun x => rc w x * fderiv ℝ φ x Y)]
      exact integral_prod _ ((hG.integrable_comp_emb hGm).2 i3)
    simp only [← hg0]
    refine ⟨i2, ?_⟩
    rw [e3, e4, hGm.integral_map]
    simp only [Function.comp_apply, hdφ, lineF_apply] at e1
    refine e1.trans ?_
    congr 1
    exact e2.symm

end EntropicTime.GradAC
