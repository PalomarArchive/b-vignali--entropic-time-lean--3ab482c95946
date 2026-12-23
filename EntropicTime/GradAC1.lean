module

public import Mathlib
public import EntropicTime.Sobolev10

/-!
# The pointwise differential and the distributional derivative, part 1: measurable families of monotone
functions

A measurable family `F a` of right-continuous monotone functions from `0` to `1` gives a kernel, the
Stieltjes measures `d(F a)`. The kernel is decomposed into its part with density with respect to the Lebesgue
measure, which is the pointwise derivative, and its singular part.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace EntropicTime.GradAC

/-- Integration by parts for a Stieltjes measure. -/
lemma integral_stieltjes (F : StieltjesFunction ℝ) (h0 : Tendsto F atBot (𝓝 0))
    (h1 : Tendsto F atTop (𝓝 1)) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ t, f t ∂F.measure = -∫ s, F s * deriv f s := by
  have : IsProbabilityMeasure F.measure := F.isProbabilityMeasure h0 h1
  have hi : Integrable (deriv f) := (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  set S : Set (ℝ × ℝ) := {z | z.1 ≤ z.2}
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  have h2 : Integrable (Function.uncurry fun t s : ℝ => S.indicator (fun z => deriv f z.2) (t, s))
      (F.measure.prod volume) := (hi.comp_snd F.measure).indicator hS
  have h3 : ∀ t, f t = -∫ s, S.indicator (fun z => deriv f z.2) (t, s) := fun t => by
    have h4 := hc.integral_Ioi_deriv_eq hf t
    rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici] at h4
    rw [eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero.1 h4.symm.symm, add_comm]
    rfl
  rw [integral_congr_ae (ae_of_all _ h3), integral_neg, integral_integral_swap h2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have h5 : ∀ t, S.indicator (fun z : ℝ × ℝ => deriv f z.2) (t, s) =
      (Iic s).indicator (fun _ => deriv f s) t := fun t => rfl
  simp only [h5]
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, Measure.real,
    F.measure_Iic h0, sub_zero, ENNReal.toReal_ofReal]
  exact F.mono.le_of_tendsto h0 s

variable {α : Type*} [MeasurableSpace α]

lemma compProd_withDensity' (m : Measure α) [SFinite m] (η : Kernel α ℝ) [IsSFiniteKernel η]
    {f : α → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) [IsSFiniteKernel (Kernel.withDensity η f)] :
    m ⊗ₘ Kernel.withDensity η f = (m ⊗ₘ η).withDensity fun z => f z.1 z.2 := by
  refine Measure.ext fun B hB => ?_
  have hf' : Measurable fun z : α × ℝ => f z.1 z.2 := hf
  rw [Measure.compProd_apply hB, withDensity_apply _ hB, ← lintegral_indicator hB,
    Measure.lintegral_compProd (hf'.indicator hB)]
  refine lintegral_congr fun a => ?_
  rw [Kernel.withDensity_apply' _ hf, ← lintegral_indicator (measurable_prodMk_left hB)]
  rfl

lemma rnDeriv_restrict_right' (μ : Measure ℝ) [SigmaFinite μ] {S : Set ℝ} (hS : MeasurableSet S) :
    μ.rnDeriv (volume.restrict S) =ᵐ[volume.restrict S] μ.rnDeriv volume := by
  symm
  refine Measure.eq_rnDeriv (s := μ.singularPart volume +
    (volume.restrict Sᶜ).withDensity (μ.rnDeriv volume)) (Measure.measurable_rnDeriv _ _) ?_ ?_
  · refine Measure.MutuallySingular.add_left ?_ ?_
    · exact (Measure.mutuallySingular_singularPart μ volume).mono_ac Measure.AbsolutelyContinuous.rfl
        Measure.restrict_le_self.absolutelyContinuous
    · refine Measure.MutuallySingular.mono_ac ?_ (withDensity_absolutelyContinuous _ _)
        Measure.AbsolutelyContinuous.rfl
      exact ⟨S, hS, by rw [Measure.restrict_apply hS]; simp, by rw [Measure.restrict_apply hS.compl]; simp⟩
  · rw [add_assoc, add_comm ((volume.restrict Sᶜ).withDensity _), ← withDensity_add_measure,
      Measure.restrict_add_restrict_compl hS]
    exact Measure.haveLebesgueDecomposition_add μ volume

/-- The kernel of the Stieltjes measures. -/
noncomputable def stKer (F : α → StieltjesFunction ℝ) (hm : ∀ q, Measurable fun a => F a q)
    (h0 : ∀ a, Tendsto (F a) atBot (𝓝 0)) (h1 : ∀ a, Tendsto (F a) atTop (𝓝 1)) : Kernel α ℝ :=
  ⟨fun a => (F a).measure, StieltjesFunction.measurable_measure hm h0 h1⟩

section
variable {F : α → StieltjesFunction ℝ} (hm : ∀ q, Measurable fun a => F a q)
    (h0 : ∀ a, Tendsto (F a) atBot (𝓝 0)) (h1 : ∀ a, Tendsto (F a) atTop (𝓝 1))

instance : IsMarkovKernel (stKer F hm h0 h1) := ⟨fun a => (F a).isProbabilityMeasure (h0 a) (h1 a)⟩

/-- **Decomposition of the derivative of a measurable family of monotone functions.** `D` is the pointwise
derivative; `s` is singular. -/
theorem exists_singular (m : Measure α) [SFinite m] {D : α × ℝ → ℝ} (hD : Measurable D)
    (hDF : ∀ᵐ a ∂m, ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt (F a) (D (a, t)) t) :
    ∃ s : Measure (α × ℝ), s ⟂ₘ m.prod volume ∧ (∀ᵐ z ∂s, z.2 ∈ Ioo (0 : ℝ) 1) ∧
      s ≤ m ⊗ₘ stKer F hm h0 h1 ∧
      ∀ f : α × ℝ → ℝ, Integrable f (m ⊗ₘ stKer F hm h0 h1) → (∀ a, ContDiff ℝ 1 fun t => f (a, t)) →
        (∀ a, HasCompactSupport fun t => f (a, t)) → (∀ z, z.2 ∉ Ioo (0 : ℝ) 1 → f z = 0) →
        Integrable (fun z => D z * f z) (m.prod volume) ∧
        -∫ a, (∫ t, F a t * deriv (fun t => f (a, t)) t) ∂m =
          ∫ z, D z * f z ∂(m.prod volume) + ∫ z, f z ∂s := by
  set κ := stKer F hm h0 h1
  set I : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  set η : Kernel α ℝ := Kernel.const α I
  set S : Set (α × ℝ) := {z | z.2 ∈ Ioo (0 : ℝ) 1} with hSdef
  have hS : MeasurableSet S := measurable_snd measurableSet_Ioo
  set s0 := m ⊗ₘ Kernel.singularPart κ η with hs0
  have hr := Kernel.measurable_rnDeriv κ η
  have hprod : m ⊗ₘ η = m.prod I := Measure.compProd_const
  have hI : m.prod I = (m.prod volume).restrict S := by
    have : S = univ ×ˢ Ioo (0 : ℝ) 1 := by ext z; simp [hSdef]
    rw [this, ← Measure.prod_restrict, Measure.restrict_univ]
  have hdec : m ⊗ₘ κ = ((m.prod I).withDensity fun z => Kernel.rnDeriv κ η z.1 z.2) + s0 := by
    have e1 : m ⊗ₘ κ = m ⊗ₘ (Kernel.withDensity η (Kernel.rnDeriv κ η) + Kernel.singularPart κ η) := by
      rw [Kernel.rnDeriv_add_singularPart]
    rw [e1, Measure.compProd_add_right, ← hprod, compProd_withDensity' m η (f := Kernel.rnDeriv κ η) hr]
  -- the density is the pointwise derivative
  have hdens : ∀ᵐ z ∂(m.prod I), Kernel.rnDeriv κ η z.1 z.2 ≠ ⊤ ∧
      (Kernel.rnDeriv κ η z.1 z.2).toReal = D z := by
    have hB : MeasurableSet {z : α × ℝ | Kernel.rnDeriv κ η z.1 z.2 ≠ ⊤ ∧
        (Kernel.rnDeriv κ η z.1 z.2).toReal = D z} :=
      (measurableSet_eq_fun hr measurable_const).compl.inter (measurableSet_eq_fun hr.ennreal_toReal hD)
    refine (Measure.ae_prod_iff_ae_ae hB).2 ?_
    filter_upwards [hDF] with a ha
    have e1 := Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)
    have e2 : (F a).measure.rnDeriv I =ᵐ[I] (F a).measure.rnDeriv volume :=
      rnDeriv_restrict_right' _ measurableSet_Ioo
    filter_upwards [e1, e2, ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae ha,
      ae_restrict_of_ae (F a).ae_hasDerivAt,
      ae_restrict_of_ae (Measure.rnDeriv_lt_top (F a).measure volume)] with t h2 h3 h4 h5 h6 h7
    have h8 : Kernel.rnDeriv κ η a t = (F a).measure.rnDeriv volume t := h2.trans h3
    exact ⟨by rw [h8]; exact h7.ne, by rw [h8]; exact h6.unique (h5 h4)⟩
  -- the singular set
  have hM := Kernel.measurableSet_mutuallySingularSet κ η
  have hM1 : (m.prod I) (Kernel.mutuallySingularSet κ η) = 0 := by
    rw [← hprod, Measure.compProd_apply hM]
    exact (lintegral_congr fun a => Kernel.measure_mutuallySingularSetSlice κ η a).trans lintegral_zero
  have hM2 : s0 (Kernel.mutuallySingularSet κ η)ᶜ = 0 := by
    rw [hs0, Measure.compProd_apply hM.compl]
    exact (lintegral_congr fun a => Kernel.singularPart_compl_mutuallySingularSetSlice κ η a).trans
      lintegral_zero
  have hle : s0 ≤ m ⊗ₘ κ := by rw [hdec]; exact Measure.le_add_left le_rfl
  refine ⟨s0.restrict S, ?_, ae_restrict_mem hS, Measure.restrict_le_self.trans hle, fun f hf hd hc hz => ?_⟩
  · refine Measure.MutuallySingular.symm ⟨Kernel.mutuallySingularSet κ η ∩ S, hM.inter hS, ?_, ?_⟩
    · rwa [hI, Measure.restrict_apply hM] at hM1
    · rw [Measure.restrict_apply (hM.inter hS).compl]
      refine measure_mono_null (fun z hz => ?_) hM2
      exact fun h => hz.1 ⟨h, hz.2⟩
  · have hz' : ∀ {ν : Measure (α × ℝ)}, ∫ z in S, f z ∂ν = ∫ z, f z ∂ν := fun {ν} =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz2 => hz z hz2
    have hDz : ∫ z in S, D z * f z ∂(m.prod volume) = ∫ z, D z * f z ∂(m.prod volume) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz2 => by rw [hz z hz2, mul_zero]
    have hf2 := hf
    rw [hdec] at hf2
    have i1 := hf2.left_of_add_measure
    have i2 := hf2.right_of_add_measure
    have hlt : ∀ᵐ z ∂(m.prod I), Kernel.rnDeriv κ η z.1 z.2 < ⊤ := hdens.mono fun z h => h.1.lt_top
    have i3 : IntegrableOn (fun z => D z * f z) S (m.prod volume) := by
      rw [integrable_withDensity_iff_integrable_smul' hr hlt] at i1
      rw [IntegrableOn, ← hI]
      exact i1.congr (hdens.mono fun z h => by simp only [smul_eq_mul, h.2])
    refine ⟨?_, ?_⟩
    · rw [← integrableOn_univ, ← union_compl_self S]
      refine i3.union ?_
      exact integrableOn_zero.congr_fun (fun z hz2 => by rw [hz z hz2, mul_zero]) hS.compl
    · have e1 : ∫ z, f z ∂(m ⊗ₘ κ) = ∫ a, ∫ t, f (a, t) ∂(κ a) ∂m := Measure.integral_compProd hf
      have e2 : ∀ a, ∫ t, f (a, t) ∂(κ a) = -∫ t, F a t * deriv (fun t => f (a, t)) t := fun a =>
        integral_stieltjes (F a) (h0 a) (h1 a) (hd a) (hc a)
      simp only [e2, integral_neg] at e1
      rw [← e1, hdec, integral_add_measure i1 i2, integral_withDensity_eq_integral_toReal_smul hr hlt, hz',
        ← hDz, ← hI]
      congr 1
      exact integral_congr_ae (hdens.mono fun z h => by simp only [smul_eq_mul, h.2])

end

end EntropicTime.GradAC
