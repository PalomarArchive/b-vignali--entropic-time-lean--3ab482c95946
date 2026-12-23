module

public import Mathlib
public import EntropicTime.Trajectories

/-!
# Complements: relative entropy of a family of monotone curves

Let `α` be a probability on `Ω` and `f (ω, ·) : (0, 1) → [0, 1]` strictly increasing with derivative
`D (ω, ·) > 0`, almost everywhere. The joint law of `(ω, f (ω, H))`, with `(ω, H) ∼ α ⊗ Leb`, has relative
entropy `-∫∫ log D` with respect to `α ⊗ Leb`, and this relative entropy is the sum of the relative entropy
of the law of `V = f (ω, H)` and of the mutual information of `V` and `ω`. The curves may jump, so the
law of `V` may avoid some intervals.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory InformationTheory
open scoped ENNReal

namespace EntropicTime.Complement

/-- The uniform law on `[0, 1]`. -/
noncomputable abbrev unif : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
/-- The same law, on the open interval. -/
noncomputable abbrev unif₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp⟩
instance : IsProbabilityMeasure unif₀ := ⟨by simp⟩

/-! ### One curve -/

section
variable {g D : ℝ → ℝ} {S : Set ℝ}

/-- A strictly increasing curve with positive derivative, on a set `S` of full measure. The derivative is
taken along `S`; the curve may jump. -/
structure IsCurve (g D : ℝ → ℝ) (S : Set ℝ) : Prop where
  meas : Measurable g
  measD : Measurable D
  measS : MeasurableSet S
  sub : S ⊆ Ioo (0 : ℝ) 1
  mem : ∀ s ∈ S, g s ∈ Icc (0 : ℝ) 1
  full : ∀ᵐ s ∂unif₀, s ∈ S
  strict : ∀ s ∈ S, ∀ t ∈ S, s < t → g s < g t
  deriv : ∀ s ∈ S, HasDerivWithinAt g (D s) S s
  pos : ∀ s ∈ S, 0 < D s

/-- The inverse of the curve, defined by the distribution function. -/
noncomputable def inv (g : ℝ → ℝ) (S : Set ℝ) (v : ℝ) : ℝ := (volume {s : ℝ | s ∈ S ∧ g s ≤ v}).toReal

open Classical in
/-- The density of the law of `g (H)`, `H` uniform. -/
noncomputable def dens (g D : ℝ → ℝ) (S : Set ℝ) (v : ℝ) : ℝ≥0∞ :=
  if inv g S v ∈ S ∧ g (inv g S v) = v then ENNReal.ofReal (D (inv g S v))⁻¹ else 0

lemma IsCurve.measurable_inv (h : IsCurve g D S) : Measurable (inv g S) := by
  have hS : MeasurableSet {y : ℝ × ℝ | y.2 ∈ S ∧ g y.2 ≤ y.1} :=
    (measurable_snd h.measS).inter (measurableSet_le (h.meas.comp measurable_snd) measurable_fst)
  exact (measurable_measure_prodMk_left (ν := volume) hS).ennreal_toReal

lemma IsCurve.measurable_dens (h : IsCurve g D S) : Measurable (dens g D S) := by
  refine Measurable.ite ((h.measurable_inv h.measS).inter
    (measurableSet_eq_fun (h.meas.comp h.measurable_inv) measurable_id)) ?_ measurable_const
  exact ((h.measD.comp h.measurable_inv).inv).ennreal_ofReal

lemma IsCurve.inv_apply (h : IsCurve g D S) {s : ℝ} (hs : s ∈ S) : inv g S (g s) = s := by
  have hs01 := h.sub hs
  have h1 : ({t : ℝ | t ∈ S ∧ g t ≤ g s} : Set ℝ) =ᵐ[volume] Ioc 0 s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h.full] with t ht
    refine Iff.intro (fun h2 => ⟨(h.sub h2.1).1, ?_⟩) fun h2 => ?_
    · by_contra h3
      exact absurd h2.2 (not_le.2 (h.strict s hs t h2.1 (not_le.1 h3)))
    · have h3 := ht ⟨h2.1, h2.2.trans_lt hs01.2⟩
      refine ⟨h3, ?_⟩
      rcases h2.2.eq_or_lt with h4 | h4
      · rw [h4]
      · exact (h.strict t h3 s hs h4).le
  rw [inv, measure_congr h1, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hs01.1.le]

lemma IsCurve.dens_apply (h : IsCurve g D S) {s : ℝ} (hs : s ∈ S) :
    dens g D S (g s) = ENNReal.ofReal (D s)⁻¹ := by
  simp only [dens, h.inv_apply hs, hs, true_and, ite_true]

/-- The change of variables. -/
lemma IsCurve.lintegral_dens (h : IsCurve g D S) (k : ℝ → ℝ≥0∞) :
    ∫⁻ v, dens g D S v * k v ∂unif = ∫⁻ s, k (g s) ∂unif₀ := by
  have hinj : InjOn g S := by
    intro s hs t ht hst
    rcases lt_trichotomy s t with h1 | h1 | h1
    · exact absurd hst (h.strict s hs t ht h1).ne
    · exact h1
    · exact absurd hst (h.strict t ht s hs h1).ne'
  have hIm : MeasurableSet (g '' S) := h.measS.image_of_measurable_injOn h.meas hinj
  have h0 : ∀ v, v ∉ g '' S → dens g D S v = 0 := by
    intro v hv
    simp only [dens]
    rw [ite_eq_right]
    exact fun h1 => hv ⟨_, h1.1, h1.2⟩
  have hsub : g '' S ⊆ Icc 0 1 := by
    rintro _ ⟨s, hs, rfl⟩; exact h.mem _ hs
  have e1 : ∫⁻ v, dens g D S v * k v ∂unif = ∫⁻ v in g '' S, dens g D S v * k v := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator hIm]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ g '' S
    · rw [indicator_of_mem hv, indicator_of_mem (hsub hv)]
    · rw [indicator_of_notMem hv]
      simp only [indicator, h0 v hv, zero_mul, ite_self]
  rw [e1, lintegral_image_eq_lintegral_abs_deriv_mul h.measS h.deriv hinj]
  have e2 : (S : Set ℝ) =ᵐ[volume] Ioo 0 1 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h.full] with t ht
    exact Iff.intro (fun h2 => h.sub h2) ht
  rw [show unif₀ = volume.restrict S from (Measure.restrict_congr_set e2).symm]
  refine setLIntegral_congr_fun h.measS fun s hs => ?_
  have hp := h.pos _ hs
  rw [h.dens_apply hs, abs_of_pos hp, ← mul_assoc, ← ENNReal.ofReal_mul hp.le,
    mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]

lemma IsCurve.map_eq (h : IsCurve g D S) : unif₀.map g = unif.withDensity (dens g D S) := by
  refine Measure.ext_of_lintegral _ fun k hk => ?_
  rw [lintegral_map hk h.meas, lintegral_withDensity_eq_lintegral_mul _ h.measurable_dens hk]
  exact (h.lintegral_dens k).symm

lemma IsCurve.ac (h : IsCurve g D S) : unif₀.map g ≪ unif := by
  rw [h.map_eq]; exact withDensity_absolutelyContinuous _ _

lemma IsCurve.rnDeriv_apply (h : IsCurve g D S) :
    ∀ᵐ s ∂unif₀, (unif₀.map g).rnDeriv unif (g s) = ENNReal.ofReal (D s)⁻¹ := by
  have h1 : (unif₀.map g).rnDeriv unif =ᵐ[unif] dens g D S := by
    rw [h.map_eq]; exact Measure.rnDeriv_withDensity _ h.measurable_dens
  filter_upwards [ae_of_ae_map h.meas.aemeasurable (h.ac.ae_le h1), h.full] with s h2 h3
  rw [h2, h.dens_apply h3]

/-- On one curve, `-∫ log D` is the relative entropy of the law of `g (H)`, `H` uniform. -/
theorem IsCurve.klDiv_eq (h : IsCurve g D S) (hi : Integrable (fun s => Real.log (D s)) unif₀) :
    klDiv (unif₀.map g) unif ≠ ⊤ ∧
      (klDiv (unif₀.map g) unif).toReal = -∫ s, Real.log (D s) ∂unif₀ := by
  have : IsProbabilityMeasure (unif₀.map g) :=
    (Measure.isProbabilityMeasure_map_iff h.meas.aemeasurable).2 inferInstance
  have hl : Measurable (llr (unif₀.map g) unif) := measurable_llr _ _
  have h1 : (fun s => llr (unif₀.map g) unif (g s)) =ᵐ[unif₀] fun s => -Real.log (D s) := by
    filter_upwards [h.rnDeriv_apply, h.full] with s h2 h3
    rw [llr, h2, ENNReal.toReal_ofReal (inv_pos.2 (h.pos s h3)).le, Real.log_inv]
  constructor
  · refine klDiv_ne_top h.ac ?_
    rw [integrable_map_measure (by exact hl.aestronglyMeasurable) h.meas.aemeasurable]
    exact hi.neg.congr h1.symm
  · rw [toReal_klDiv_of_measure_eq h.ac (by simp),
      integral_map h.meas.aemeasurable (by exact hl.aestronglyMeasurable), integral_congr_ae h1, integral_neg]

end

/-! ### A family of curves -/

variable {Ω : Type*} [MeasurableSpace Ω] {α : Measure Ω} {f D : Ω × ℝ → ℝ}

/-- A measurable family of curves. -/
structure IsFamily (α : Measure Ω) (f D : Ω × ℝ → ℝ) : Prop where
  meas : Measurable f
  measD : Measurable D
  curve : ∀ᵐ ω ∂α, ∃ S, IsCurve (fun s => f (ω, s)) (fun s => D (ω, s)) S

section
variable [IsProbabilityMeasure α]

/-- The joint law of `(ω, V)`. -/
noncomputable def joint (α : Measure Ω) (f : Ω × ℝ → ℝ) : Measure (Ω × ℝ) :=
  (α.prod unif₀).map fun z => (z.1, f z)

/-- The law of `V` for a given `ω`. -/
noncomputable def ker (f : Ω × ℝ → ℝ) : Kernel Ω ℝ :=
  (Kernel.id ×ₖ Kernel.const Ω unif₀).map f

lemma ker_apply (hf : Measurable f) (ω : Ω) : ker f ω = unif₀.map fun s => f (ω, s) := by
  rw [ker, Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

instance : IsFiniteKernel (ker f) := by unfold ker; infer_instance

/-- The density of the joint law. -/
noncomputable def jdens (f : Ω × ℝ → ℝ) (z : Ω × ℝ) : ℝ≥0∞ := (ker f).rnDeriv (Kernel.const Ω unif) z.1 z.2

lemma measurable_jdens : Measurable (jdens f) := Kernel.measurable_rnDeriv _ _

lemma jdens_ae (hf : Measurable f) (ω : Ω) :
    (fun v => jdens f (ω, v)) =ᵐ[unif] (unif₀.map fun s => f (ω, s)).rnDeriv unif := by
  have h := Kernel.rnDeriv_eq_rnDeriv_measure (κ := ker f) (η := Kernel.const Ω unif) (a := ω)
  rw [Kernel.const_apply, ker_apply hf] at h
  exact h

omit [IsProbabilityMeasure α] in
lemma IsFamily.joint_eq [SFinite α] (h : IsFamily α f D) :
    joint α f = (α.prod unif).withDensity (jdens f) := by
  have hm : Measurable fun z : Ω × ℝ => (z.1, f z) := measurable_fst.prodMk h.meas
  refine Measure.ext_of_lintegral _ fun k hk => ?_
  rw [joint, lintegral_map hk hm, lintegral_withDensity_eq_lintegral_mul _ measurable_jdens hk,
    lintegral_prod (fun z : Ω × ℝ => k (z.1, f z)) (hk.comp hm).aemeasurable,
    lintegral_prod _ (measurable_jdens.mul hk).aemeasurable]
  refine lintegral_congr_ae (h.curve.mono fun ω hω => ?_)
  obtain ⟨S, hS⟩ := hω
  have hk' : Measurable fun v => k (ω, v) := hk.comp measurable_prodMk_left
  have e1 : ∫⁻ s, k (ω, f (ω, s)) ∂unif₀ = ∫⁻ v, k (ω, v) ∂(unif₀.map fun s => f (ω, s)) :=
    (lintegral_map hk' hS.meas).symm
  have e2 : ∫⁻ v, k (ω, v) ∂(unif₀.map fun s => f (ω, s)) =
      ∫⁻ v, (unif₀.map fun s => f (ω, s)).rnDeriv unif v * k (ω, v) ∂unif := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hS.ac]
    exact lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) hk'
  simp only [Pi.mul_apply]
  rw [e1, e2]
  exact lintegral_congr_ae ((jdens_ae h.meas ω).mono fun v hv => by simp only [hv])

lemma IsFamily.llr_joint (h : IsFamily α f D) :
    (fun z => llr (joint α f) (α.prod unif) (z.1, f z)) =ᵐ[α.prod unif₀] fun z => -Real.log (D z) := by
  have hm : Measurable fun z : Ω × ℝ => (z.1, f z) := measurable_fst.prodMk h.meas
  have h1 : (joint α f).rnDeriv (α.prod unif) =ᵐ[α.prod unif] jdens f := by
    rw [h.joint_eq]; exact Measure.rnDeriv_withDensity _ measurable_jdens
  have h2 : joint α f ≪ α.prod unif := by
    rw [h.joint_eq]; exact withDensity_absolutelyContinuous _ _
  have h3 := ae_of_ae_map hm.aemeasurable (h2.ae_le h1)
  have h4 : ∀ᵐ z ∂(α.prod unif₀), Real.log (jdens f (z.1, f z)).toReal = -Real.log (D z) := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun z => Real.log (jdens f (z.1, f z)).toReal = -Real.log (D z))
      (measurableSet_eq_fun (Real.measurable_log.comp (measurable_jdens.comp hm).ennreal_toReal)
        (Real.measurable_log.comp h.measD).neg)).2 ?_
    filter_upwards [h.curve] with ω ⟨S, hS⟩
    filter_upwards [ae_of_ae_map hS.meas.aemeasurable (hS.ac.ae_le (jdens_ae h.meas ω)), hS.rnDeriv_apply,
      hS.full] with s h5 h6 h7
    rw [h5, h6, ENNReal.toReal_ofReal (inv_pos.2 (hS.pos s h7)).le, Real.log_inv]
  filter_upwards [h3, h4] with z h5 h6
  rw [llr, h5, h6]

/-- **The relative entropy of the joint law** is `-∫∫ log D`. -/
theorem IsFamily.klDiv_joint (h : IsFamily α f D)
    (hi : Integrable (fun z => Real.log (D z)) (α.prod unif₀)) :
    klDiv (joint α f) (α.prod unif) ≠ ⊤ ∧
      (klDiv (joint α f) (α.prod unif)).toReal = -∫ z, Real.log (D z) ∂(α.prod unif₀) := by
  have hm : Measurable fun z : Ω × ℝ => (z.1, f z) := measurable_fst.prodMk h.meas
  have h2 : joint α f ≪ α.prod unif := by
    rw [h.joint_eq]; exact withDensity_absolutelyContinuous _ _
  have : IsProbabilityMeasure (joint α f) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hl : Measurable (llr (joint α f) (α.prod unif)) := measurable_llr _ _
  constructor
  · refine klDiv_ne_top h2 ?_
    rw [joint, integrable_map_measure (by exact hl.aestronglyMeasurable) hm.aemeasurable]
    exact hi.neg.congr h.llr_joint.symm
  · rw [toReal_klDiv_of_measure_eq h2 (by simp)]
    have h3 : ∫ y, llr (joint α f) (α.prod unif) y ∂(joint α f) =
        ∫ z, llr (joint α f) (α.prod unif) (z.1, f z) ∂(α.prod unif₀) :=
      integral_map hm.aemeasurable (by exact hl.aestronglyMeasurable)
    rw [h3, integral_congr_ae h.llr_joint, integral_neg]

/-- The law of `V`. -/
noncomputable def lawV (α : Measure Ω) (f : Ω × ℝ → ℝ) : Measure ℝ := (α.prod unif₀).map f

/-- The mutual information of `V` and `ω`: the relative entropy of the joint law with respect to the
product of its marginals. -/
noncomputable def mutualInfo (α : Measure Ω) (f : Ω × ℝ → ℝ) : ℝ≥0∞ :=
  klDiv (joint α f) (α.prod (lawV α f))

lemma klDiv_map_of_leftInverse {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : X → Y} {k : Y → X} (hg : Measurable g) (hk : Measurable k)
    (hkg : ∀ x, k (g x) = x) : klDiv (μ.map g) (ν.map g) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν hg) ?_
  have h := klDiv_map_le (μ.map g) (ν.map g) hk
  have h1 : k ∘ g = id := funext hkg
  rwa [Measure.map_map hk hg, Measure.map_map hk hg, h1, Measure.map_id, Measure.map_id] at h

/-- **The chain rule**: the relative entropy of the joint law is the relative entropy of the law of `V`
plus the mutual information of `V` and `ω`. The space `Ω` is a standard Borel space. -/
theorem klDiv_joint_eq_add [StandardBorelSpace Ω] (hf : Measurable f) :
    klDiv (joint α f) (α.prod unif) = klDiv (lawV α f) unif + mutualInfo α f := by
  have hm : Measurable fun z : Ω × ℝ => (z.1, f z) := measurable_fst.prodMk hf
  have : IsProbabilityMeasure (joint α f) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (lawV α f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure α
  have hsw : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → klDiv (joint α f) (α.prod ν) =
      klDiv ((joint α f).map Prod.swap) (ν.prod α) := by
    intro ν _
    rw [← klDiv_map_of_leftInverse (joint α f) (α.prod ν) measurable_swap measurable_swap Prod.swap_swap,
      Measure.prod_swap]
  set P := (joint α f).map Prod.swap with hP
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hfst : P.fst = lawV α f := by
    rw [hP, Measure.fst, Measure.map_map measurable_fst measurable_swap, joint,
      Measure.map_map (measurable_fst.comp measurable_swap) hm]
    rfl
  rw [mutualInfo, hsw unif inferInstance, hsw (lawV α f) inferInstance]
  have h1 : P = P.fst ⊗ₘ P.condKernel := (P.disintegrate P.condKernel).symm
  have h2 := klDiv_compProd_eq_add (μ := P.fst) (ν := unif) (κ := P.condKernel) (η := Kernel.const ℝ α)
  rw [← h1, Measure.compProd_const, Measure.compProd_const, hfst] at h2
  exact h2

end

end EntropicTime.Complement
