module

public import Mathlib
public import EntropicTime.ComplementUnique
public import EntropicTime.ComplementProfile
public import EntropicTime.ComplementKL

/-!
# Complements: the entropy deficit and the stability of the maximizer

Theorem 7.11 and Theorem 7.12 of the article, on the flat slab `[0, 1] × ℝ ^ d / ℤ ^ d`.

Differences with the article.
* The region is the flat slab, instead of a globally hyperbolic slab with a general metric.
* The optimal current is given by its trajectories: the measure `μ` is foliated by the trajectories of
  `A (du)` (`IsFoliated`). In the article the trajectories come from Smirnov's decomposition of an optimal
  current (Theorem 7.8), which is not formalized. The curves are parametrized by the value `h` of the
  maximizer, they may jump, and `μ` may have a defect.
* The trajectories live in the covering `[0, 1] × ℝ ^ d`: for a density on the torus, `μ` is the law of the lifted
  trajectories (`ComplementTorus.lean` gives the statements for `ρ dx` on the torus).
* `μ` is any probability that is absolutely continuous on the slab; the density is not bounded and may
  vanish.
* The set of labels is a standard Borel space in the statements on the mutual information.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory InformationTheory
open scoped ENNReal

namespace EntropicTime.Complement
open EntropicTime.Sobolev

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure (Fin (d + 1) → ℝ)} {α : Measure Ω}
  {Γ : Ω × ℝ → (Fin (d + 1) → ℝ)} {u U : (Fin (d + 1) → ℝ) → ℝ}

/-- `u` is a maximizer calibrated by trajectories: `μ` is foliated by the trajectories of `A (du)`, and the
entropy of `u` is finite. By `IsFoliated.calibration`, `u` maximizes the entropy among all isotone
functions. -/
structure IsCalibrated (μ : Measure (Fin (d + 1) → ℝ)) (u : (Fin (d + 1) → ℝ) → ℝ) (α : Measure Ω)
    (Γ : Ω × ℝ → (Fin (d + 1) → ℝ)) : Prop where
  ac : μ ≪ volume.restrict (openSlab d)
  isotone : IsIsotone u
  foliated : IsFoliated μ ((openSlab d).indicator (grad u)) α Γ
  ne_bot : entropy μ (grad u) ≠ ⊥
  ne_top : entropy μ (grad u) ≠ ⊤

/-- The deficit `I(U) = 𝓕(u) - 𝓕(U)`. -/
noncomputable def deficit (μ : Measure (Fin (d + 1) → ℝ)) (u U : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  (entropy μ (grad u)).toReal - (entropy μ (grad U)).toReal

/-- `∫ log (cosh θ_U) dμ`, with `θ_U` the hyperbolic angle of `dU` and `du`. -/
noncomputable def tilt (μ : Measure (Fin (d + 1) → ℝ)) (u U : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  ∫ x, Real.log (Real.cosh (angle (grad u x) (grad U x))) ∂μ

/-- The derivative of `U` along the trajectories. -/
noncomputable def slope (u U : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) : ℝ :=
  pair ((openSlab d).indicator (grad U) x) (A ((openSlab d).indicator (grad u) x))

lemma continuous_pair : Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) =>
    pair z.1 z.2 := by unfold pair; fun_prop

lemma measurable_comp_A {X : Type*} [MeasurableSpace X] {p : X → ℝ × EuclideanSpace ℝ (Fin d)}
    (hp : Measurable p) : Measurable fun x => A (p x) := by
  have h1 : Continuous (sharp : ℝ × EuclideanSpace ℝ (Fin d) → _) := by unfold sharp; fun_prop
  exact (continuous_q.measurable.comp hp).inv.smul (h1.measurable.comp hp)

lemma measurable_pair {X : Type*} [MeasurableSpace X] {g p : X → ℝ × EuclideanSpace ℝ (Fin d)}
    (hg : Measurable g) (hp : Measurable p) : Measurable fun x => pair (g x) (p x) :=
  continuous_pair.measurable.comp (hg.prodMk hp)

lemma measurable_slope (u U : (Fin (d + 1) → ℝ) → ℝ) : Measurable (slope u U) :=
  measurable_pair (g := (openSlab d).indicator (grad U)) (p := fun x => A ((openSlab d).indicator (grad u) x))
    (measurable_grad_indicator U) (measurable_comp_A (measurable_grad_indicator u))

section
variable [IsProbabilityMeasure α]

lemma IsCalibrated.prob (h : IsCalibrated μ u α Γ) : IsProbabilityMeasure μ := h.foliated.isProbabilityMeasure

lemma IsCalibrated.ae_mem (h : IsCalibrated μ u α Γ) : ∀ᵐ x ∂μ, x ∈ openSlab d := h.foliated.ae_interior

/-- `u` is a maximizer. -/
theorem IsCalibrated.isMax (h : IsCalibrated μ u α Γ) : IsMax μ (fun _ => True) u := by
  have := h.prob
  have he : (openSlab d).indicator (grad u) =ᵐ[μ] grad u := h.ae_mem.mono fun x hx => indicator_of_mem hx _
  obtain ⟨h1, h2⟩ := of_entropy_finite (aesm_grad_ac h.ac u) h.ne_bot h.ne_top
  refine ⟨h.isotone, trivial, fun σ hσ _ => ?_, h.ne_bot, h.ne_top⟩
  have h3 := (h.foliated.calibration (measurable_grad_indicator u) (by
    filter_upwards [he, h1] with x h4 h5; rwa [h4]) (h2.congr (he.mono fun x hx => by simp only [hx])) hσ).1
  rwa [entropy_congr he] at h3

/-- **The deficit identity before the reading along the curves**: `I(U) = -∫ log dU(A) dμ + ∫ log cosh θ`. -/
lemma IsCalibrated.deficit_eq (h : IsCalibrated μ u α Γ) (hU : IsIsotone U) (hne : entropy μ (grad U) ≠ ⊥) :
    (∀ᵐ x ∂μ, 0 < slope u U x ∧ Timelike (grad u x) ∧ Timelike (grad U x)) ∧
    Integrable (fun x => Real.log (slope u U x)) μ ∧
    Integrable (fun x => Real.log (Real.cosh (angle (grad u x) (grad U x)))) μ ∧
    deficit μ u U = -∫ x, Real.log (slope u U x) ∂μ + tilt μ u U := by
  have := h.prob
  have he : (openSlab d).indicator (grad u) =ᵐ[μ] grad u := h.ae_mem.mono fun x hx => indicator_of_mem hx _
  obtain ⟨t1, i1⟩ := of_entropy_finite (aesm_grad_ac h.ac u) h.ne_bot h.ne_top
  have hv : firstVar μ (grad u) (grad U) ≤ 1 := by
    refine le_trans (le_of_eq ?_) (h.foliated.firstVar_le_one (measurable_grad_indicator u) hU)
    exact lintegral_congr_ae (he.mono fun x hx => by simp only [hx])
  obtain ⟨t2, i2, i3, i4, i5, h6⟩ := deficit_identity (aesm_grad_ac h.ac u) (aesm_grad_ac h.ac U) t1 i1
    (h.ae_mem.mono fun x hx => hU.causal_grad hx) (ne_top_of_le_ne_top ENNReal.one_ne_top hv) hne
  have hs : ∀ᵐ x ∂μ, slope u U x = pair (grad U x) (A (grad u x)) := h.ae_mem.mono fun x hx => by
    simp only [slope, indicator_of_mem hx]
  have i6 : Integrable (fun x => Real.log (slope u U x)) μ :=
    ((i3.sub (integrable_const 1)).sub i4).congr (hs.mono fun x hx => by
      simp only [Pi.sub_apply, φ, hx]; ring)
  refine ⟨?_, i6, i5, ?_⟩
  · filter_upwards [hs, t1, t2] with x h7 h8 h9
    exact ⟨h7 ▸ pair_A_pos h8 h9, h8, h9⟩
  · have h7 : ∫ x, φ (pair (grad U x) (A (grad u x))) ∂μ =
        ∫ x, pair (grad U x) (A (grad u x)) ∂μ - 1 - ∫ x, Real.log (slope u U x) ∂μ := by
      have h8 : ∫ x, (pair (grad U x) (A (grad u x)) - 1 - Real.log (slope u U x)) ∂μ =
          ∫ x, pair (grad U x) (A (grad u x)) ∂μ - 1 - ∫ x, Real.log (slope u U x) ∂μ := by
        have h9 : Integrable (fun x => pair (grad U x) (A (grad u x)) - 1) μ := i3.sub (integrable_const 1)
        rw [integral_sub h9 i6, integral_sub i3 (integrable_const 1)]; simp
      rw [← h8]
      exact integral_congr_ae (hs.mono fun x hx => by simp only [φ, hx])
    rw [deficit, entropy_eq_integral t1 i1, entropy_eq_integral t2 i2, EReal.toReal_coe, EReal.toReal_coe,
      h6, h7, tilt]
    ring

/-- The values of `U` along the trajectories: a measurable version. -/
noncomputable def along (h : IsCalibrated μ u α Γ) (hU : IsIsotone U) : Ω × ℝ → ℝ :=
  fun z => (aem_isotone h.ac hU).mk U (Γ z)

omit [IsProbabilityMeasure α] in
lemma along_ae (h : IsCalibrated μ u α Γ) (hU : IsIsotone U) :
    ∀ᵐ z ∂(α.prod unif₀), along h hU z = U (Γ z) := by
  have h1 := (aem_isotone h.ac hU).ae_eq_mk
  have h2 : ∀ᵐ x ∂(Measure.map Γ (α.prod unif₀)), U x = (aem_isotone h.ac hU).mk U x := by
    rw [h.foliated.map_eq]; exact h1
  exact (ae_of_ae_map h.foliated.measurable.aemeasurable h2).mono fun z hz => hz.symm

/-- The curves `h ↦ U (Γ (ω, h))` are strictly increasing, with positive derivative almost everywhere. -/
lemma IsCalibrated.curves (h : IsCalibrated μ u α Γ) (hU : IsIsotone U) (hne : entropy μ (grad U) ≠ ⊥) :
    IsFamily α (along h hU) (fun z => slope u U (Γ z)) ∧
    ∀ᵐ ω ∂α, IsProfile (fun s => U (Γ (ω, s))) (fun s => slope u U (Γ (ω, s))) := by
  obtain ⟨h1, h2, -, -⟩ := h.deficit_eq hU hne
  have hm := h.foliated.measurable
  have hD : Measurable fun z => slope u U (Γ z) := (measurable_slope u U).comp hm
  have hf : Measurable (along h hU) := (aem_isotone h.ac hU).measurable_mk.comp hm
  rw [← h.foliated.map_eq] at h1 h2
  have h3 := Measure.ae_ae_of_ae_prod (ae_of_ae_map hm.aemeasurable h1)
  have h4 := ((integrable_map_measure
    ((Real.measurable_log.comp (measurable_slope u U)).aestronglyMeasurable) hm.aemeasurable).1 h2).prod_right_ae
  have h5 := Measure.ae_ae_of_ae_prod (along_ae h hU)
  have hgood : ∀ᵐ ω ∂α, IsProfile (fun s => U (Γ (ω, s))) (fun s => slope u U (Γ (ω, s))) := by
    filter_upwards [h3, h4, h.foliated.interior, h.foliated.causal, h.foliated.deriv] with ω h3 h4 hi hc hd
    have hin : ∀ s ∈ Ioo (0 : ℝ) 1, Γ (ω, s) ∈ slab d := fun s hs => ⟨(hi s hs).1.le, (hi s hs).2.le⟩
    refine ⟨fun s hs s' hs' hss => hU.isotone _ (hin s hs) _ (hin s' hs') (hc s hs s' hs' hss),
      fun s hs => hU.mem_Icc _ (hin s hs), ?_, h4⟩
    filter_upwards [h3, hd, ae_restrict_mem measurableSet_Ioo] with s h6 h7 hs
    have hx : Γ (ω, s) ∈ openSlab d := hi s hs
    have hdiff : DifferentiableWithinAt ℝ U (slab d) (Γ (ω, s)) := by
      by_contra hn
      have h0 : grad U (Γ (ω, s)) = 0 := by
        ext <;> simp [grad, fderivWithin_zero_of_not_differentiableWithinAt hn]
      have := h6.2.2
      rw [h0] at this
      simp [Timelike] at this
    have h8 := (hdiff.hasFDerivWithinAt.hasFDerivAt (slab_mem_nhds hx)).comp_hasDerivAt s h7
    rw [fderivWithin_eq_pair, split_unsplit] at h8
    refine ⟨?_, h6.1⟩
    have h9 : slope u U (Γ (ω, s)) = pair (grad U (Γ (ω, s))) (A ((openSlab d).indicator (grad u) (Γ (ω, s)))) := by
      rw [slope, indicator_of_mem hx (grad U)]
    rw [h9]; exact h8
  refine ⟨⟨hf, hD, ?_⟩, hgood⟩
  filter_upwards [hgood, h5] with ω hω h5
  set N : Set ℝ := {s | ¬ (along h hU (ω, s) = U (Γ (ω, s)) ∧ (HasDerivAt (fun s => U (Γ (ω, s)))
    (slope u U (Γ (ω, s))) s ∧ 0 < slope u U (Γ (ω, s))))} with hN
  have hN0 : unif₀ N = 0 := h5.and hω.deriv
  set S := Ioo (0 : ℝ) 1 ∩ (toMeasurable unif₀ N)ᶜ with hS
  have hSN : ∀ s ∈ S, along h hU (ω, s) = U (Γ (ω, s)) ∧ (HasDerivAt (fun s => U (Γ (ω, s)))
      (slope u U (Γ (ω, s))) s ∧ 0 < slope u U (Γ (ω, s))) := fun s hs => by
    by_contra hcon
    exact hs.2 (subset_toMeasurable _ _ hcon)
  refine ⟨S, hf.comp measurable_prodMk_left, hD.comp measurable_prodMk_left,
    measurableSet_Ioo.inter (measurableSet_toMeasurable _ _).compl, inter_subset_left,
    fun s hs => ?_, ?_, fun s hs t ht hst => ?_, fun s hs => ?_, fun s hs => (hSN s hs).2.2⟩
  · rw [(hSN s hs).1]; exact hω.mem s hs.1
  · have h6 : ∀ᵐ s ∂unif₀, s ∉ toMeasurable unif₀ N := by
      rw [ae_iff]; simpa [measure_toMeasurable] using hN0
    filter_upwards [h6, ae_restrict_mem measurableSet_Ioo] with s h7 h8 using ⟨h8, h7⟩
  · rw [(hSN s hs).1, (hSN t ht).1]
    obtain ⟨-, h6, h7⟩ := hSN s hs
    have h8 : ∀ᶠ r in 𝓝[>] s, U (Γ (ω, s)) < U (Γ (ω, r)) := by
      have h9 := (hasDerivAt_iff_tendsto_slope.1 h6).mono_left
        (nhdsWithin_mono s (fun r (hr : r ∈ Ioi s) => (ne_of_gt hr : r ≠ s)))
      filter_upwards [h9.eventually (lt_mem_nhds h7), self_mem_nhdsWithin] with r h10 h11
      have h12 : 0 < r - s := sub_pos.2 h11
      rw [slope_def_field] at h10
      have := (div_pos_iff_of_pos_right h12).1 h10
      linarith
    obtain ⟨r, h9, h10⟩ := (h8.and (Ioo_mem_nhdsGT hst)).exists
    exact h9.trans_le (hω.mono ⟨hs.1.1.trans h10.1, h10.2.trans ht.1.2⟩ ht.1 h10.2.le)
  · exact (hSN s hs).2.1.hasDerivWithinAt.congr (fun t ht => (hSN t ht).1) (hSN s hs).1

/-! ### Theorem 7.11 -/

/-- The mutual information `MI (V; Γ)` of the value `V = U (Γ (ω, H))` and of the trajectory `ω`: the
relative entropy of the joint law of `(ω, V)` with respect to the product of its marginals. -/
noncomputable def pathInfo (μ : Measure (Fin (d + 1) → ℝ)) (α : Measure Ω)
    (Γ : Ω × ℝ → (Fin (d + 1) → ℝ)) (U : (Fin (d + 1) → ℝ) → ℝ) : ℝ≥0∞ :=
  klDiv ((α.prod unif₀).map fun z => (z.1, U (Γ z))) (α.prod (μ.map U))

omit [IsProbabilityMeasure α] in
lemma IsCalibrated.lawV_eq (h : IsCalibrated μ u α Γ) (hU : IsIsotone U) : lawV α (along h hU) = μ.map U := by
  rw [lawV, Measure.map_congr (along_ae h hU)]
  have h1 := aem_isotone h.ac hU
  rw [← h.foliated.map_eq] at h1 ⊢
  exact (AEMeasurable.map_map_of_aemeasurable h1 h.foliated.measurable.aemeasurable).symm

omit [IsProbabilityMeasure α] in
lemma IsCalibrated.mutualInfo_eq (h : IsCalibrated μ u α Γ) (hU : IsIsotone U) :
    mutualInfo α (along h hU) = pathInfo μ α Γ U := by
  rw [mutualInfo, pathInfo, h.lawV_eq hU, joint]
  congr 1
  exact Measure.map_congr ((along_ae h hU).mono fun z hz => by simp only [hz])

lemma IsCalibrated.integral_log (h : IsCalibrated μ u α Γ) (hU : IsIsotone U) (hne : entropy μ (grad U) ≠ ⊥) :
    Integrable (fun z => Real.log (slope u U (Γ z))) (α.prod unif₀) ∧
    ∫ z, Real.log (slope u U (Γ z)) ∂(α.prod unif₀) = ∫ x, Real.log (slope u U x) ∂μ := by
  have hm := h.foliated.measurable
  have h2 := (h.deficit_eq hU hne).2.1
  have hl : Measurable fun x => Real.log (slope u U x) := Real.measurable_log.comp (measurable_slope u U)
  constructor
  · rw [← h.foliated.map_eq] at h2
    exact (integrable_map_measure hl.aestronglyMeasurable hm.aemeasurable).1 h2
  · conv_rhs => rw [← h.foliated.map_eq]
    exact (integral_map hm.aemeasurable hl.aestronglyMeasurable).symm

/-- **The deficit identity** (Theorem 7.11). Let `u` be the maximizer, `U` an isotone function with
`𝓕(U) > -∞`, and `V = U (Γ (ω, H))` with `(ω, H) ∼ α ⊗ Leb`. Then
`I(U) = D_KL (Law V ‖ Leb [0, 1]) + MI (V; ω) + ∫ log cosh θ_U dμ`, the three terms are finite and
non-negative, and `Law V = U_# μ`.

Differences with the article: see the head of the file; `I(U)` is the difference of the functionals `𝓕`,
which is the difference of the `𝓢_ρ`. -/
theorem deficit_eq_klDiv_add [StandardBorelSpace Ω] (h : IsCalibrated μ u α Γ) (hU : IsIsotone U)
    (hne : entropy μ (grad U) ≠ ⊥) :
    klDiv (μ.map U) unif ≠ ⊤ ∧ pathInfo μ α Γ U ≠ ⊤ ∧
    Integrable (fun x => Real.log (Real.cosh (angle (grad u x) (grad U x)))) μ ∧ 0 ≤ tilt μ u U ∧
    (α.prod unif₀).map (fun z => U (Γ z)) = μ.map U ∧
    deficit μ u U = (klDiv (μ.map U) unif).toReal + (pathInfo μ α Γ U).toReal + tilt μ u U := by
  obtain ⟨hF, -⟩ := h.curves hU hne
  obtain ⟨i1, e1⟩ := h.integral_log hU hne
  obtain ⟨-, -, i2, e2⟩ := h.deficit_eq hU hne
  obtain ⟨k1, k2⟩ := hF.klDiv_joint i1
  have k3 := klDiv_joint_eq_add (α := α) hF.meas
  rw [h.lawV_eq hU, h.mutualInfo_eq hU] at k3
  rw [k3] at k1 k2
  obtain ⟨k4, k5⟩ := ENNReal.add_ne_top.1 k1
  refine ⟨k4, k5, i2, integral_nonneg fun x => log_cosh_nonneg _, ?_, ?_⟩
  · rw [← h.lawV_eq hU, lawV, Measure.map_congr (along_ae h hU)]
  · rw [e2, ← e1, ← k2, ENNReal.toReal_add k4 k5]

/-! ### Theorem 7.12 -/

/-- `I₁` of the curve `ω`: `-∫ log f'`, with `f (h) = U (Γ (ω, h))`. -/
noncomputable def pathCost (u U : (Fin (d + 1) → ℝ) → ℝ) (Γ : Ω × ℝ → (Fin (d + 1) → ℝ)) (ω : Ω) : ℝ :=
  -∫ s in Ioo (0 : ℝ) 1, Real.log (slope u U (Γ (ω, s)))

/-- **The identity of Theorem 7.12**: `I(U) - ∫ log cosh θ dμ = ∫ I₁(f_ω) dα(ω)`, where `f_ω` is the value
of `U` along the trajectory `ω`; for almost every `ω`, `f_ω' = slope` almost everywhere, and
`I₁(f_ω) = D_KL (f_ω_# Leb ‖ Leb)`. -/
theorem deficit_eq_integral_pathCost (h : IsCalibrated μ u α Γ) (hU : IsIsotone U)
    (hne : entropy μ (grad U) ≠ ⊥) :
    Integrable (pathCost u U Γ) α ∧ deficit μ u U - tilt μ u U = ∫ ω, pathCost u U Γ ω ∂α ∧
    (∀ᵐ ω ∂α, IsProfile (fun s => U (Γ (ω, s))) (fun s => slope u U (Γ (ω, s)))) ∧
    ∀ᵐ ω ∂α, klDiv (unif₀.map fun s => U (Γ (ω, s))) unif ≠ ⊤ ∧
      (klDiv (unif₀.map fun s => U (Γ (ω, s))) unif).toReal = pathCost u U Γ ω := by
  obtain ⟨hF, hP⟩ := h.curves hU hne
  obtain ⟨i1, e1⟩ := h.integral_log hU hne
  obtain ⟨-, -, i2, e2⟩ := h.deficit_eq hU hne
  refine ⟨i1.integral_prod_left.neg, ?_, hP, ?_⟩
  · rw [e2, ← e1, integral_prod _ i1]
    simp only [pathCost]
    rw [integral_neg]; ring
  · filter_upwards [hF.curve, hP, Measure.ae_ae_of_ae_prod (along_ae h hU)] with ω ⟨S, hS⟩ h1 h2
    have h3 := hS.klDiv_eq h1.log
    rw [Measure.map_congr h2] at h3
    exact h3

/-- Along the trajectories, the maximizer is the parameter. -/
lemma IsCalibrated.value (h : IsCalibrated μ u α Γ) : ∀ᵐ ω ∂α, ∀ s ∈ Ioo (0 : ℝ) 1, u (Γ (ω, s)) = s := by
  have he : grad u =ᵐ[μ] (openSlab d).indicator (grad u) :=
    h.ae_mem.mono fun x hx => (indicator_of_mem hx _).symm
  have ht := (of_entropy_finite (aesm_grad_ac h.ac u) h.ne_bot h.ne_top).1
  exact value_eq_parameter h.foliated (by filter_upwards [he, ht] with x h1 h2; rwa [← h1]) h.isotone he

/-- The occupation formula for functions of `U - u`. -/
lemma IsCalibrated.occupation (h : IsCalibrated μ u α Γ) (hU : IsIsotone U) {k : ℝ → ℝ} (hk : Continuous k) :
    Integrable (fun x => k (U x - u x)) μ ∧
    Integrable (fun ω => ∫ s in Ioo (0 : ℝ) 1, k (U (Γ (ω, s)) - s)) α ∧
    ∫ x, k (U x - u x) ∂μ = ∫ ω, (∫ s in Ioo (0 : ℝ) 1, k (U (Γ (ω, s)) - s)) ∂α := by
  have := h.prob
  have hm := h.foliated.measurable
  have hae : AEStronglyMeasurable (fun x => k (U x - u x)) μ :=
    (hk.measurable.comp_aemeasurable ((aem_isotone h.ac hU).sub (aem_isotone h.ac h.isotone))).aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hk.continuousOn
  have hi : Integrable (fun x => k (U x - u x)) μ := by
    refine (integrable_const C).mono' hae ?_
    filter_upwards [h.ae_mem] with x hx
    have h1 := hU.mem_Icc x (openSlab_subset hx)
    have h2 := h.isotone.mem_Icc x (openSlab_subset hx)
    exact hC _ ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hae' := hae
  have hi' := hi
  rw [← h.foliated.map_eq] at hae' hi'
  have hi2 : Integrable (fun z => k (U (Γ z) - u (Γ z))) (α.prod unif₀) :=
    (integrable_map_measure hae' hm.aemeasurable).1 hi'
  have he : (fun ω => ∫ s, k (U (Γ (ω, s)) - u (Γ (ω, s))) ∂unif₀) =ᵐ[α]
      fun ω => ∫ s in Ioo (0 : ℝ) 1, k (U (Γ (ω, s)) - s) :=
    h.value.mono fun ω hω => setIntegral_congr_fun measurableSet_Ioo fun s hs => by simp only [hω s hs]
  refine ⟨hi, hi2.integral_prod_left.congr he, ?_⟩
  conv_lhs => rw [← h.foliated.map_eq]
  rw [integral_map hm.aemeasurable hae', integral_prod _ hi2]
  exact integral_congr_ae he

/-- **Stability along the trajectories, uniform norm** (Theorem 7.12(a)):
`I(U) ≥ 2 ∫ sup_h |f_ω(h) - h|² dα(ω) + ∫ log cosh θ dμ`, and
`I(U) ≥ 2 ‖U - u‖²_{L²(μ)} + ∫ log cosh θ dμ`. -/
theorem deficit_ge_sup_sq (h : IsCalibrated μ u α Γ) (hU : IsIsotone U) (hne : entropy μ (grad U) ≠ ⊥) :
    ∫⁻ ω, ⨆ s ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * |U (Γ (ω, s)) - s| ^ 2) ∂α ≤
      ENNReal.ofReal (deficit μ u U - tilt μ u U) ∧
    2 * ∫ x, |U x - u x| ^ 2 ∂μ + tilt μ u U ≤ deficit μ u U := by
  obtain ⟨i1, e1, hP, -⟩ := deficit_eq_integral_pathCost h hU hne
  have h1 : ∀ᵐ ω ∂α, ∀ s ∈ Ioo (0 : ℝ) 1, 2 * |U (Γ (ω, s)) - s| ^ 2 ≤ pathCost u U Γ ω :=
    hP.mono fun ω hω s hs => two_mul_sq_le hω hs
  have h0 : 0 ≤ᵐ[α] pathCost u U Γ := h1.mono fun ω hω =>
    le_trans (by positivity) (hω (1 / 2) ⟨by norm_num, by norm_num⟩)
  constructor
  · rw [e1, ofReal_integral_eq_lintegral_ofReal i1 h0]
    exact lintegral_mono_ae (h1.mono fun ω hω => iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal (hω s hs))
  · obtain ⟨j1, j2, j3⟩ := h.occupation hU (k := fun t => |t| ^ 2) (by fun_prop)
    have h2 : 2 * ∫ x, |U x - u x| ^ 2 ∂μ ≤ ∫ ω, pathCost u U Γ ω ∂α := by
      rw [j3, ← MeasureTheory.integral_const_mul]
      refine integral_mono_ae (j2.const_mul 2) i1 ?_
      filter_upwards [h1, hP] with ω h3 h4
      have h5 : IntegrableOn (fun s => |U (Γ (ω, s)) - s| ^ 2) (Ioo 0 1) := by
        refine (integrableOn_abs h4.mono h4.mem).mono' ((integrableOn_abs h4.mono h4.mem).1.pow 2) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have h6 := h4.mem s hs
        have h7 : |U (Γ (ω, s)) - s| ≤ 1 := abs_le.2 ⟨by linarith [h6.1, hs.2], by linarith [h6.2, hs.1]⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [abs_nonneg (U (Γ (ω, s)) - s)]
      calc 2 * ∫ s in Ioo (0 : ℝ) 1, |U (Γ (ω, s)) - s| ^ 2
          = ∫ s in Ioo (0 : ℝ) 1, 2 * |U (Γ (ω, s)) - s| ^ 2 := (MeasureTheory.integral_const_mul _ _).symm
        _ ≤ ∫ _ in Ioo (0 : ℝ) 1, pathCost u U Γ ω :=
          setIntegral_mono_on (h5.const_mul 2) (integrableOn_const (by simp)) measurableSet_Ioo h3
        _ = pathCost u U Γ ω := by simp
    linarith

/-- **Stability with the exact profile** (Theorem 7.12(b)):
`I(U) ≥ J₀(‖U - u‖_{L¹(μ)}) + ∫ log cosh θ dμ`, with `J₀(d) ≥ 6 d²`. -/
theorem deficit_ge_J0 (h : IsCalibrated μ u α Γ) (hU : IsIsotone U) (hne : entropy μ (grad U) ≠ ⊥) :
    J0 (∫ x, |U x - u x| ∂μ) + ((tilt μ u U : ℝ) : EReal) ≤ ((deficit μ u U : ℝ) : EReal) ∧
    6 * (∫ x, |U x - u x| ∂μ) ^ 2 + tilt μ u U ≤ deficit μ u U := by
  obtain ⟨i1, e1, hP, -⟩ := deficit_eq_integral_pathCost h hU hne
  obtain ⟨j1, j2, j3⟩ := h.occupation hU (k := fun t => |t|) continuous_abs
  have h1 : J0 (∫ x, |U x - u x| ∂μ) ≤ ((deficit μ u U - tilt μ u U : ℝ) : EReal) := by
    refine iSup_le fun a => EReal.coe_le_coe_iff.2 ?_
    rw [e1, j3, ← MeasureTheory.integral_const_mul]
    have h2 : ∫ ω, (a * (∫ s in Ioo (0 : ℝ) 1, |U (Γ (ω, s)) - s|) - logSinhc a) ∂α ≤
        ∫ ω, pathCost u U Γ ω ∂α :=
      integral_mono_ae ((j2.const_mul a).sub (integrable_const _)) i1 (hP.mono fun ω hω => profile_ineq hω a)
    rw [integral_sub (j2.const_mul a) (integrable_const _)] at h2
    simpa using h2
  constructor
  · refine (add_le_add_left h1 _).trans (le_of_eq ?_)
    rw [← EReal.coe_add, sub_add_cancel]
  · have h2 := (six_mul_sq_le_J0 _).trans h1
    rw [EReal.coe_le_coe_iff] at h2
    linarith

/-- **The law of `U`** (Theorem 7.12(d)): `I(U) ≥ D_KL (U_# μ ‖ Leb) + ∫ log cosh θ dμ`. -/
theorem deficit_ge_klDiv [StandardBorelSpace Ω] (h : IsCalibrated μ u α Γ) (hU : IsIsotone U)
    (hne : entropy μ (grad U) ≠ ⊥) :
    klDiv (μ.map U) unif ≠ ⊤ ∧ (klDiv (μ.map U) unif).toReal + tilt μ u U ≤ deficit μ u U := by
  obtain ⟨h1, -, -, -, -, h2⟩ := deficit_eq_klDiv_add h hU hne
  exact ⟨h1, by rw [h2]; linarith [ENNReal.toReal_nonneg (a := pathInfo μ α Γ U)]⟩

/-! ### Sharpness -/

/-- The composition `g_a ∘ u`, for `a ≠ 0`. For `a < 0` it is `ǧ_{|a|} ∘ u` in the notation of the article. -/
noncomputable def expComp (a : ℝ) (u : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) : ℝ := gExp a (u x)

lemma angle_smul {p : ℝ × EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 < c) (hp : Timelike p) :
    Real.cosh (angle p (c • p)) = 1 := by
  have h1 := (log_q_smul hc hp).1
  have h2 := len_pos hp
  have h3 : len (c • p) = c * len p := by
    rw [len, q_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, len]
  have h4 : q p = len p * len p := (Real.mul_self_sqrt hp.q_pos.le).symm
  rw [cosh_angle hp h1, h3, mink_smul_right, mink_self, h4]
  field_simp

/-- **Equality in (b)** (Theorem 7.12(c)): for `a ≠ 0`, the function `U = g_a ∘ u` is isotone, `dU` is
parallel to `du`, `‖U - u‖_{L¹(μ)} = ∫ |g_a(x) - x| dx` and `I(U) = J₀(‖U - u‖_{L¹(μ)})`. -/
theorem deficit_expComp (h : IsCalibrated μ u α Γ) {a : ℝ} (ha : a ≠ 0) :
    IsIsotone (expComp a u) ∧ entropy μ (grad (expComp a u)) ≠ ⊥ ∧ tilt μ u (expComp a u) = 0 ∧
    ∫ x, |expComp a u x - u x| ∂μ = ∫ s in Ioo (0 : ℝ) 1, |gExp a s - s| ∧
    ((deficit μ u (expComp a u) : ℝ) : EReal) = J0 (∫ x, |expComp a u x - u x| ∂μ) := by
  have := h.prob
  have hU : IsIsotone (expComp a u) := isIsotone_comp h.isotone (gExp_mono ha) (gExp_zero a) (gExp_one ha)
  obtain ⟨t1, i1⟩ := of_entropy_finite (aesm_grad_ac h.ac u) h.ne_bot h.ne_top
  have hin : ∀ᵐ x ∂μ, x ∈ openSlab d ∧ DifferentiableAt ℝ u x :=
    ae_of_volume h.ac (ae_differentiableAt_of_isotone h.isotone)
  have hmem : ∀ᵐ x ∂μ, u x ∈ Icc (0 : ℝ) 1 := hin.mono fun x hx => h.isotone.mem_Icc x (openSlab_subset hx.1)
  have hg : ∀ᵐ x ∂μ, grad (expComp a u) x = gExp' a (u x) • grad u x ∧ 0 < gExp' a (u x) := by
    filter_upwards [hin, hmem] with x h1 h2
    exact ⟨grad_comp h1.1 h1.2 (hasDerivAt_gExp h2), gExp'_pos ha h2⟩
  have hum := aem_isotone h.ac h.isotone
  have hUm := aem_isotone h.ac hU
  have hlog : Integrable (fun x => Real.log (gExp' a (u x))) μ := by
    have h1 : Integrable (fun x => Real.log ((Real.exp a - 1) / a) - a * expComp a u x) μ := by
      refine (integrable_const _).sub (Integrable.const_mul ?_ a)
      refine (integrable_const (1 : ℝ)).mono' hUm.aestronglyMeasurable (hin.mono fun x hx => ?_)
      have := hU.mem_Icc x (openSlab_subset hx.1)
      change |expComp a u x| ≤ 1
      rw [abs_of_nonneg this.1]; exact this.2
    exact h1.congr (hmem.mono fun x hx => (log_gExp' ha hx).symm)
  have t2 : ∀ᵐ x ∂μ, Timelike (grad (expComp a u) x) ∧ 1 / 2 * Real.log (q (grad (expComp a u) x)) =
      Real.log (gExp' a (u x)) + 1 / 2 * Real.log (q (grad u x)) := by
    filter_upwards [hg, t1] with x h1 h2
    rw [h1.1]; exact log_q_smul h1.2 h2
  have i2 : Integrable (fun x => 1 / 2 * Real.log (q (grad (expComp a u) x))) μ :=
    (hlog.add i1).congr (t2.mono fun x hx => hx.2.symm)
  have e2 := entropy_eq_integral (t2.mono fun x hx => hx.1) i2
  have hne : entropy μ (grad (expComp a u)) ≠ ⊥ := by rw [e2]; exact EReal.coe_ne_bot _
  have ht : tilt μ u (expComp a u) = 0 := by
    rw [tilt, integral_eq_zero_of_ae]
    filter_upwards [hg, t1] with x h1 h2
    rw [h1.1, angle_smul h1.2 h2, Real.log_one]; rfl
  obtain ⟨-, e3, hP, -⟩ := deficit_eq_integral_pathCost h hU hne
  obtain ⟨-, -, e4⟩ := h.occupation hU (k := fun t => |t|) continuous_abs
  have e5 : ∫ x, |expComp a u x - u x| ∂μ = ∫ s in Ioo (0 : ℝ) 1, |gExp a s - s| := by
    rw [e4]
    have h1 : ∀ᵐ ω ∂α, ∫ s in Ioo (0 : ℝ) 1, |expComp a u (Γ (ω, s)) - s| =
        ∫ s in Ioo (0 : ℝ) 1, |gExp a s - s| :=
      h.value.mono fun ω hω => setIntegral_congr_fun measurableSet_Ioo fun s hs => by
        simp only [expComp, hω s hs]
    rw [integral_congr_ae h1]; simp
  have e6 : deficit μ u (expComp a u) = -∫ s in Ioo (0 : ℝ) 1, Real.log (gExp' a s) := by
    rw [ht, sub_zero] at e3
    rw [e3]
    have h1 : ∀ᵐ ω ∂α, pathCost u (expComp a u) Γ ω = -∫ s in Ioo (0 : ℝ) 1, Real.log (gExp' a s) := by
      filter_upwards [h.value, hP] with ω hω h2
      rw [pathCost]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [h2.deriv, ae_restrict_mem measurableSet_Ioo] with s h3 hs
      have h4 : (fun s => expComp a u (Γ (ω, s))) =ᶠ[𝓝 s] gExp a := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
        simp only [expComp, hω t ht]
      rw [(h3.1.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_gExp (Ioo_subset_Icc_self hs))]
    rw [integral_congr_ae h1]; simp
  exact ⟨hU, hne, ht, e5, by rw [e5, e6]; exact gExp_eq ha⟩

/-- `J₀` is non-decreasing on `[0, ∞)`. -/
lemma J0_mono {κ l : ℝ} (hκ : 0 ≤ κ) (hl : κ ≤ l) : J0 κ ≤ J0 l := by
  refine iSup_le fun a => ?_
  refine le_trans (EReal.coe_le_coe_iff.2 ?_)
    (le_iSup (fun b : ℝ => ((b * l - logSinhc b : ℝ) : EReal)) |a|)
  rw [logSinhc_abs]
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self a) hκ
  have h2 := mul_le_mul_of_nonneg_left hl (abs_nonneg a)
  linarith

/-- **The exact profile** (Theorem 7.12(c)): for every `κ ∈ (0, 1/2)`,
`inf {I(U) : ‖U - u‖_{L¹(μ)} ≥ κ} = J₀(κ)`, and the infimum is reached. (For `κ = 0` both sides vanish.) -/
theorem isLeast_deficit (h : IsCalibrated μ u α Γ) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) :
    IsLeast {c : EReal | ∃ U, IsIsotone U ∧ entropy μ (grad U) ≠ ⊥ ∧ κ ≤ ∫ x, |U x - u x| ∂μ ∧
      c = ((deficit μ u U : ℝ) : EReal)} (J0 κ) := by
  constructor
  · obtain ⟨a, ha, hκa⟩ := exists_gExp hκ
    obtain ⟨h1, h2, -, h4, h5⟩ := deficit_expComp h ha.ne'
    rw [hκa] at h4
    exact ⟨_, h1, h2, h4.ge, by rw [h5, h4]⟩
  · rintro c ⟨U, hU, hne, hk, rfl⟩
    refine (J0_mono hκ.1.le hk).trans ?_
    have h1 := (deficit_ge_J0 h hU hne).1
    refine le_trans ?_ h1
    have h2 : (0 : EReal) ≤ ((tilt μ u U : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (integral_nonneg fun x => log_cosh_nonneg _)
    exact le_add_of_nonneg_right h2

end

/-! ### Pinsker's inequality for the law -/

/-- Pinsker's inequality for two points, the first one in the closed interval. -/
lemma pinsker_two' {h q : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    2 * (h - q) ^ 2 ≤ h * Real.log (h / q) + (1 - h) * Real.log ((1 - h) / (1 - q)) := by
  have hq2 : 0 < 1 - q := sub_pos.2 hq.2
  have hc : Continuous fun h : ℝ => h * Real.log (h / q) := by
    have : (fun h : ℝ => h * Real.log (h / q)) = fun h => q * ((h / q) * Real.log (h / q)) := by
      ext h; have := hq.1.ne'; field_simp
    rw [this]; exact continuous_const.mul (Real.continuous_mul_log.comp (continuous_id.div_const q))
  have hc' : Continuous fun h : ℝ => (1 - h) * Real.log ((1 - h) / (1 - q)) := by
    have : (fun h : ℝ => (1 - h) * Real.log ((1 - h) / (1 - q))) =
        fun h => (1 - q) * (((1 - h) / (1 - q)) * Real.log ((1 - h) / (1 - q))) := by
      ext h; have := hq2.ne'; field_simp
    rw [this]
    exact continuous_const.mul (Real.continuous_mul_log.comp ((continuous_const.sub continuous_id).div_const _))
  rw [← closure_Ioo (zero_ne_one' ℝ)] at hh
  exact le_on_closure (f := fun h => 2 * (h - q) ^ 2)
    (g := fun h => h * Real.log (h / q) + (1 - h) * Real.log ((1 - h) / (1 - q)))
    (fun h hh => pinsker_two hh hq) (by fun_prop) (hc.add hc').continuousOn hh

/-- **Pinsker's inequality**: `2 |ν(B) - λ(B)|² ≤ D_KL (ν ‖ λ)` for two probabilities. -/
theorem pinsker {X : Type*} [MeasurableSpace X] {ν l : Measure X} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure l] (hk : klDiv ν l ≠ ⊤) {B : Set X} (hB : MeasurableSet B) :
    2 * |ν.real B - l.real B| ^ 2 ≤ (klDiv ν l).toReal := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.1 hk
  have hrB : ∀ B : Set X, MeasurableSet B → l.real Bᶜ = 1 - l.real B := fun B hB => by
    rw [measureReal_compl hB, probReal_univ]
  have hnB : ∀ B : Set X, MeasurableSet B → ν.real Bᶜ = 1 - ν.real B := fun B hB => by
    rw [measureReal_compl hB, probReal_univ]
  have h0 : ∀ B : Set X, l.real B = 0 → ν.real B = 0 := fun B hB => by
    rw [measureReal_eq_zero_iff] at hB ⊢; exact hac hB
  rcases (measureReal_nonneg (μ := l) (s := B)).eq_or_lt with hq | hq
  · rw [← hq, h0 B hq.symm]; simp
  rcases (measureReal_le_one (μ := l) (s := B)).eq_or_lt with hq1 | hq1
  · have h1 := h0 Bᶜ (by rw [hrB B hB, hq1, sub_self])
    rw [hnB B hB] at h1
    rw [hq1, show ν.real B = 1 by linarith]; simp
  set t : X → ℝ := fun x => (ν.rnDeriv l x).toReal with ht
  have hti : Integrable t l := Measure.integrable_toReal_rnDeriv
  have hlt : Integrable (fun x => t x * Real.log (t x)) l := (integrable_rnDeriv_mul_log_iff hac).2 hi
  have hKL : (klDiv ν l).toReal = ∫ x, t x * Real.log (t x) ∂l := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), integral_rnDeriv_mul_log hac]
  have key : ∀ C : Set X, MeasurableSet C → 0 < l.real C →
      ν.real C * Real.log (ν.real C / l.real C) ≤ ∫ x in C, t x * Real.log (t x) ∂l := by
    intro C hC hp
    have h1 : ∫ x in C, t x ∂l = ν.real C := Measure.setIntegral_toReal_rnDeriv hac C
    have h2 := Real.convexOn_mul_log.map_set_average_le Real.continuous_mul_log.continuousOn isClosed_Ici
      (μ := l) (t := C) (f := t) (fun h => by simp [measureReal_def, h] at hp) (measure_ne_top _ _)
      (ae_of_all _ fun x => ENNReal.toReal_nonneg) hti.integrableOn hlt.integrableOn
    rw [setAverage_eq, setAverage_eq, h1, smul_eq_mul, smul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hp.le
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, one_mul] at h3
    rwa [div_eq_inv_mul]
  have k1 := key B hB hq
  have k2 := key Bᶜ hB.compl (by rw [hrB B hB]; linarith)
  rw [hrB B hB, hnB B hB] at k2
  have k3 := pinsker_two' (h := ν.real B) ⟨measureReal_nonneg, measureReal_le_one⟩ ⟨hq, hq1⟩
  rw [hKL, ← integral_add_compl hB hlt, sq_abs]
  linarith

/-- The law of the values of `U` (Theorem 7.12(d), last bound): `|μ(U ∈ B) - Leb(B)| ≤ √(I(U) / 2)` for
every Borel set `B` of `[0, 1]`, that is `‖U_# μ - Leb‖_TV ≤ √(2 I(U))` for the total variation norm. -/
theorem law_sub_le [StandardBorelSpace Ω] [IsProbabilityMeasure α] (h : IsCalibrated μ u α Γ)
    (hU : IsIsotone U) (hne : entropy μ (grad U) ≠ ⊥) {B : Set ℝ} (hB : MeasurableSet B) :
    |(μ.map U).real B - unif.real B| ≤ √(deficit μ u U / 2) := by
  have := h.prob
  have : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff (aem_isotone h.ac hU)).2 inferInstance
  obtain ⟨h1, h2⟩ := deficit_ge_klDiv h hU hne
  have h3 := pinsker h1 hB
  have h4 : 0 ≤ tilt μ u U := integral_nonneg fun x => log_cosh_nonneg _
  exact Real.le_sqrt_of_sq_le (by linarith)

end EntropicTime.Complement
