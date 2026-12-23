module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.Moments
public import EntropicTime.WeakGrad

/-!
# Two exponential moments give a Sobolev maximizer (Theorem 8.21), on the flat slab

`Moments.two_moments_fibers` proves Theorem 8.21 from the variation inequality and the rising sun
inequality. Here both inequalities are *proved*, on the slab `[0, 1] × ℝ ^ d / ℤ ^ d` of Minkowski
space, for every `d`, so that the final theorem `two_exponential_moments` has no hypothesis besides those
of the article: `ρ > 0` is measurable, has integral one and two exponential moments, and `u` maximizes the
entropy among all isotone functions. Several proofs repeat those of `Sobolev2`, `Sobolev4`, `Sobolev5`,
`Sobolev6`, where the density had two bounds; only `ρ ln ρ ∈ L¹` is used here.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Moments

open Sobolev

variable {d : ℕ}

/-- The density `ρ` is positive almost everywhere, of integral one on the fundamental domain, and
`ρ ln ρ` is integrable. No bound on `ρ` is assumed. -/
structure IsLogDensity (ρ : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  aemeasurable : AEMeasurable ρ (volume.restrict (box d))
  pos : ∀ᵐ x ∂(volume.restrict (box d)), 0 < ρ x
  integral_eq_one : ∫ x in box d, ρ x = 1
  log : Integrable (fun x => ρ x * Real.log (ρ x)) (volume.restrict (box d))

namespace IsLogDensity

variable {ρ ρ' : (Fin (d + 1) → ℝ) → ℝ} (hb : IsLogDensity ρ)
include hb

lemma integrable : Integrable ρ (volume.restrict (box d)) := by
  by_contra hc
  have := hb.integral_eq_one
  rw [integral_undef hc] at this
  exact zero_ne_one this

lemma lintegral : ∫⁻ x in box d, ENNReal.ofReal (ρ x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hb.integrable (hb.pos.mono fun x hx => hx.le),
    hb.integral_eq_one, ENNReal.ofReal_one]

lemma isProbabilityMeasure : IsProbabilityMeasure (mass ρ) := by
  refine ⟨?_⟩
  rw [mass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hb.lintegral]

lemma ae_of_mass {P : (Fin (d + 1) → ℝ) → Prop} (h : ∀ᵐ x ∂(mass ρ), P x) :
    ∀ᵐ x ∂(volume.restrict (box d)), P x := by
  rw [mass, ae_withDensity_iff' hb.aemeasurable.ennreal_ofReal] at h
  filter_upwards [h, hb.pos] with x h1 h2
  exact h1 (ENNReal.ofReal_pos.2 h2).ne'

lemma congr (h : ρ =ᵐ[volume.restrict (box d)] ρ') : IsLogDensity ρ' :=
  ⟨hb.aemeasurable.congr h, by filter_upwards [hb.pos, h] with x h1 h2; rwa [← h2],
    by rw [← hb.integral_eq_one]; exact integral_congr_ae h.symm,
    hb.log.congr (h.mono fun x hx => by simp only [hx])⟩

lemma rev : IsLogDensity (fun x => ρ (refl x)) :=
  ⟨hb.aemeasurable.comp_quasiMeasurePreserving measurePreserving_refl_box.quasiMeasurePreserving,
    ae_refl hb.pos, by
      rw [← hb.integral_eq_one]
      exact measurePreserving_refl_box.integral_comp measurableEmbedding_refl ρ,
    (measurePreserving_refl_box.integrable_comp_emb measurableEmbedding_refl
      (g := fun x => ρ x * Real.log (ρ x))).2 hb.log⟩

end IsLogDensity

/-! ### The variation inequality -/

/-- **The variation inequality** (8.5) for a density without bounds. -/
theorem variation_log {ρ s : (Fin (d + 1) → ℝ) → ℝ} (hb : IsLogDensity ρ)
    (hsm : Measurable s) (hg : IsGlobal s) (hp : PeriodicSpace s) (hcr : IsCritical ρ s)
    (hf : ∀ y : Fin d → ℝ, RisingSun.IsFiber 0 1 fun t => s (pt t y)) :
    Absorption.VariationInequality (volume.restrict (box d)) ρ (wslope s) (quot s) := by
  intro l hl
  rw [superlevel_quot hf hl]
  set E := setE s l
  have hE : MeasurableSet E := measurableSet_setE hsm hf hl
  set μ := volume.restrict (box d)
  have hV := isGlobal_comp hg hl
  have h1 := hcr.firstVar_le _ hV.isIsotone (periodicSpace_comp (l := l) hp).periodic
  rw [firstVar, lintegral_mass hb.aemeasurable, ← hb.lintegral] at h1
  have hρm := hb.aemeasurable.ennreal_ofReal
  -- pointwise bounds
  have h2 : ∀ᵐ x ∂μ, 0 < ρ x ∧ 0 < wslope s x ∧ x ∈ openSlab d ∧
      (x ∈ E → ENNReal.ofReal (ρ x * (l / wslope s x) / 2) ≤
        ENNReal.ofReal (ρ x) * ENNReal.ofReal (pair (grad (comp s l) x) (A (grad s x)))) ∧
      (x ∉ E → ENNReal.ofReal (ρ x) =
        ENNReal.ofReal (ρ x) * ENNReal.ofReal (pair (grad (comp s l) x) (A (grad s x)))) := by
    filter_upwards [hb.pos, hcr.timelike, ae_box (hg.ae_differentiableAt.mono fun x h _ => h),
      ae_box (hV.ae_differentiableAt.mono fun x h _ => h)] with x hx1 hx2 hx3 hx4
    have hρ : 0 < ρ x := hx1
    have hxs := hx3.1
    have hf0 : 0 < fderiv ℝ s x (e₀ d) := by
      have := hx2.fst_pos; rwa [grad_eq s hxs] at this
    have hx0 : 0 < x 0 := hxs.1
    refine ⟨hρ, mul_pos hx0 hf0, hxs, fun hxE => ?_, fun hxE => ?_⟩
    · rw [← ENNReal.ofReal_mul hρ.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := cone_le hx2 (hV.isIsotone.causal_grad hxs)
      have h4 := le_fderiv_comp hg hl hxE hx3.2.continuousAt hx4.2
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h3) hρ.le
      rw [grad_eq s hxs, grad_eq _ hxs]
      dsimp only
      calc l / wslope s x / 2 = l / x 0 / (2 * fderiv ℝ s x (e₀ d)) := by
            unfold wslope; field_simp
        _ ≤ _ := by gcongr
    · have h3 : comp s l x = s x := le_antisymm (comp_eq_of_notMem fun r hr => by
        by_contra hcon; exact hxE ⟨hxs, r, hr, not_le.1 hcon⟩) (le_comp hg hl x)
      have h4 := fderiv_eq_of_le (le_comp hg hl) h3 hx3.2 hx4.2
      rw [grad_congr hxs h4, pair_A_self hx2]; simp
  -- cancellation outside `E`
  have h3 : ∫⁻ x in E, ENNReal.ofReal (ρ x * (l / wslope s x) / 2) ∂μ ≤
      ∫⁻ x in E, ENNReal.ofReal (ρ x) ∂μ := by
    have hfin : ∫⁻ x in Eᶜ, ENNReal.ofReal (ρ x) ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hb.lintegral]; exact ENNReal.one_ne_top)
        (setLIntegral_le_lintegral _ _)
    refine (ENNReal.add_le_add_iff_right hfin).1 ?_
    rw [lintegral_add_compl _ hE]
    refine le_trans ?_ h1
    rw [← lintegral_add_compl (μ := μ) (fun x => ENNReal.ofReal (ρ x) *
      ENNReal.ofReal (pair (grad (comp s l) x) (A (grad s x)))) hE]
    refine add_le_add (lintegral_mono_ae ?_) (lintegral_mono_ae ?_)
    · filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem hE] with x hx hxE using hx.2.2.2.1 hxE
    · filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem hE.compl] with x hx hxE
        using (hx.2.2.2.2 hxE).le
  -- Bochner integrals
  have hρi : Integrable ρ (μ.restrict E) := hb.integrable.restrict
  have hgi : Integrable (fun x => ρ x * (l / wslope s x) / 2) (μ.restrict E) := by
    refine ⟨((hb.aemeasurable.mul ((measurable_wslope s).const_div l).aemeasurable).div_const
      2).aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · refine h3.trans_lt (hρi.lintegral_lt_top)
    · filter_upwards [ae_restrict_of_ae h2] with x hx
      have := hx.1; have := hx.2.1; positivity
  have e : (fun x => (l / wslope s x - 2) * ρ x) =
      fun x => 2 * (ρ x * (l / wslope s x) / 2 - ρ x) := by ext x; ring
  have h4 : ∫ x in E, ρ x * (l / wslope s x) / 2 ∂μ ≤ ∫ x in E, ρ x ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae _ hgi.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae _ hρi.aestronglyMeasurable]
    · exact ENNReal.toReal_mono hρi.lintegral_lt_top.ne h3
    · filter_upwards [ae_restrict_of_ae h2] with x hx using hx.1.le
    · filter_upwards [ae_restrict_of_ae h2] with x hx
      have := hx.1; have := hx.2.1; simp only [Pi.zero_apply]; positivity
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, e]; exact (hgi.sub hρi).const_mul 2
  · rw [e, MeasureTheory.integral_const_mul, integral_sub hgi hρi]; linarith

/-! ### A maximizer is critical -/

/-- The positive part of the entropy is finite, by the inequality of Fenchel and Young
`a ln b ≤ a ln a - a + b`. -/
lemma lintegral_F_pos_log {ρ σ : (Fin (d + 1) → ℝ) → ℝ} (hb : IsLogDensity ρ)
    (hσ : IsIsotone σ) (hσ' : Periodic σ) :
    ∫⁻ x, (F (grad σ x)).toENNReal ∂(mass ρ) ≠ ⊤ := by
  rw [lintegral_mass hb.aemeasurable]
  have key : ∫⁻ x in box d, ENNReal.ofReal (ρ x) * (F (grad σ x)).toENNReal ≤
      ∫⁻ x in box d, (ENNReal.ofReal |ρ x * Real.log (ρ x)| +
        ENNReal.ofReal (fderiv ℝ (reg σ) x (e₀ d))) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hb.pos, ae_box (ae_reg hσ)] with x h1 h2
    have h3 : fderiv ℝ (reg σ) x (e₀ d) = (grad σ x).1 := by
      rw [← h2.2.2.2.2, grad_eq _ h2.1]
    rw [h3]
    by_cases hT : Timelike (grad σ x)
    · have h4 := hT.fst_pos
      rw [F_of_timelike hT, EReal.real_coe_toENNReal, ← ENNReal.ofReal_mul h1.le,
        ← ENNReal.ofReal_add (abs_nonneg _) h4.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : Real.log (q (grad σ x)) ≤ Real.log ((grad σ x).1 ^ 2) := by
        refine Real.log_le_log hT.q_pos ?_
        unfold q; nlinarith [sq_nonneg ‖(grad σ x).2‖]
      rw [Real.log_pow] at h5
      push_cast at h5
      have h6 := Real.log_le_sub_one_of_pos (div_pos h4 h1)
      rw [Real.log_div h4.ne' h1.ne'] at h6
      have h7 : ρ x * (Real.log (grad σ x).1 - Real.log (ρ x)) ≤ (grad σ x).1 - ρ x := by
        calc _ ≤ ρ x * ((grad σ x).1 / ρ x - 1) := mul_le_mul_of_nonneg_left h6 h1.le
          _ = _ := by field_simp
      have h8 : ρ x * (1 / 2 * Real.log (q (grad σ x))) ≤ ρ x * Real.log (grad σ x).1 :=
        mul_le_mul_of_nonneg_left (by linarith) h1.le
      linarith [le_abs_self (ρ x * Real.log (ρ x)), mul_sub (ρ x) (Real.log (grad σ x).1) (Real.log (ρ x))]
    · rw [F_of_not_timelike hT]; simp
  refine ne_top_of_le_ne_top ?_ key
  rw [lintegral_add_right _ (measurable_fderiv_apply_const ℝ _ _).ennreal_ofReal]
  refine ENNReal.add_ne_top.2 ⟨?_, ne_top_of_le_ne_top ENNReal.one_ne_top
    (lintegral_slope_le (isReg_reg hσ hσ'))⟩
  have := hb.log.abs.lintegral_lt_top
  exact this.ne

/-- The entropy of a maximizer is finite. -/
lemma entropy_ne_bot_log {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hb : IsLogDensity ρ)
    (hu : IsMaximizer ρ u) : entropy (mass ρ) (grad u) ≠ ⊥ := by
  have := hb.isProbabilityMeasure
  have h1 : grad (fun x : Fin (d + 1) → ℝ => x 0) =ᵐ[mass ρ] fun _ => (1, 0) := by
    refine mass_ae ?_
    filter_upwards [ae_box_interior] with x hx
    have h2 : HasFDerivAt (fun x : Fin (d + 1) → ℝ => x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).hasFDerivAt
    rw [grad_eq _ (show x ∈ openSlab d from hx.2), h2.fderiv]
    ext i <;> simp
  have h3 := hu.entropy_le _ isIsotone_time periodic_time
  rw [entropy_congr h1, entropy_eq_integral (ae_of_all _ fun _ => by simp [Timelike])
    (integrable_const _)] at h3
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h3

/-- A maximizer has a timelike differential almost everywhere. -/
lemma timelike_log {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hb : IsLogDensity ρ)
    (hu : IsMaximizer ρ u) : (∀ᵐ x ∂(mass ρ), Timelike (grad u x)) ∧
      Integrable (fun x => 1 / 2 * Real.log (q (grad u x))) (mass ρ) :=
  of_entropy_ne_bot (aesm_grad' ρ u) (lintegral_F_pos_log hb hu.isotone hu.periodic) (entropy_ne_bot_log hb hu)

/-- **A maximizer is critical** ((8.3)), for a density without bounds. -/
theorem isCritical_of_maximizer_log {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hb : IsLogDensity ρ)
    (hu : IsMaximizer ρ u) : IsCritical ρ u := by
  have := hb.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := timelike_log hb hu
  refine ⟨hu.isotone, hu.periodic, hb.ae_of_mass h1, fun σ hσ hσ' => ?_⟩
  refine first_variation (aesm_grad' ρ u) (aesm_grad' ρ σ) h1 h2 (causal_grad_ae hσ) fun t ht => ?_
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  let c : (Fin (d + 1) → ℝ) → ℝ := fun x => (1 - t) * u x + t * σ x
  have hc : IsIsotone c := by
    refine ⟨fun x hx => ?_, fun x hx y hy h => ?_⟩
    · have h3 := hu.isotone.mem_Icc x hx; have h4 := hσ.mem_Icc x hx
      constructor
      · exact add_nonneg (mul_nonneg ht1.le h3.1) (mul_nonneg ht.1.le h4.1)
      · have := mul_le_mul_of_nonneg_left h3.2 ht1.le
        have := mul_le_mul_of_nonneg_left h4.2 ht.1.le
        simp only [c]; linarith
    · exact add_le_add (mul_le_mul_of_nonneg_left (hu.isotone.isotone x hx y hy h) ht1.le)
        (mul_le_mul_of_nonneg_left (hσ.isotone x hx y hy h) ht.1.le)
  have hcp : Periodic c := fun x hx k => by simp only [c, hu.periodic x hx k, hσ' x hx k]
  refine le_trans (le_of_eq ?_) (hu.entropy_le c hc hcp)
  refine entropy_congr (mass_ae ?_)
  filter_upwards [ae_box (ae_differentiableAt_of_isotone hu.isotone),
    ae_box (ae_differentiableAt_of_isotone hσ)] with x h3 h4
  have h5 : HasFDerivAt c ((1 - t) • fderiv ℝ u x + t • fderiv ℝ σ x) x :=
    (h3.2.hasFDerivAt.const_mul (1 - t)).add (h4.2.hasFDerivAt.const_mul t)
  rw [grad_eq c h3.1, h5.fderiv, grad_eq u h3.1, grad_eq σ h3.1]
  ext i <;> simp

/-! ### The rising sun inequality with its singular term -/

/-- If `ε ≤ S` on `A`, and `S + a ≤ b` almost everywhere, with `a`, `b` measurable, then
`ε ν(A) + ∫ a ≤ ∫ b`. No measurability of `S` or `A` is needed. -/
lemma cover_le {B : Type*} [MeasurableSpace B] {ν : Measure B} [IsFiniteMeasure ν] {S a b : B → ℝ≥0∞}
    (ham : Measurable a) (hbm : Measurable b) (hsun : ∀ᵐ y ∂ν, S y + a y ≤ b y) (ε : ℝ≥0∞) :
    ε * ν {y | ε < S y} + ∫⁻ y, a y ∂ν ≤ ∫⁻ y, b y ∂ν := by
  set A := {y | ε < S y} with hA
  set T := toMeasurable ν A with hT
  have mT : MeasurableSet T := measurableSet_toMeasurable _ _
  set K := {y | ε + a y ≤ b y} with hK
  have mK : MeasurableSet K := measurableSet_le (measurable_const.add ham) hbm
  have hTK : ∀ᵐ y ∂ν, y ∈ T → y ∈ K := by
    have h1 : ν A ≤ ν (T ∩ K) := by
      refine measure_mono_ae ?_
      filter_upwards [hsun] with y hy hyA
      have hyA' : ε < S y := hyA
      exact ⟨subset_toMeasurable _ _ hyA, (add_le_add hyA'.le le_rfl).trans hy⟩
    have h2 : ν T = ν A := measure_toMeasurable A
    have h3 := measure_inter_add_sdiff (μ := ν) T mK
    have h4 : ν (T \ K) = 0 := by
      have h5 : ν (T ∩ K) + ν (T \ K) ≤ ν (T ∩ K) + 0 := by rw [h3, h2, add_zero]; exact h1
      exact le_antisymm ((ENNReal.add_le_add_iff_left (by finiteness)).1 h5) bot_le
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with y hy hyT
    by_contra hyK
    exact hy ⟨hyT, hyK⟩
  have h1 : ε * ν A = ∫⁻ y, T.indicator (fun _ => ε) y ∂ν := by
    rw [lintegral_indicator mT, setLIntegral_const, measure_toMeasurable]
  rw [h1, ← lintegral_add_right _ ham]
  refine lintegral_mono_ae ?_
  filter_upwards [hsun, hTK] with y h2 h3
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy]; exact h3 hy
  · rw [indicator_of_notMem hy, zero_add]; exact le_add_self.trans h2

/-- The mass of the singular part on the fiber of `y`. -/
noncomputable def singMass {s : (Fin (d + 1) → ℝ) → ℝ} (hs : IsReg s) (y : Fin d → ℝ) : ℝ≥0∞ :=
  (RisingSun.eta (hs.fiber y) id).singularPart volume univ

lemma sun_fiber_two {s : (Fin (d + 1) → ℝ) → ℝ} (hs : IsReg s) {l : ℝ} (hl : 2 ≤ l) :
    ∀ᵐ y ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1)), singMass hs y +
      ∫⁻ t in (fun t => pt t y) ⁻¹' setE s (2 * l), ENNReal.ofReal (wslope s (pt t y)) ≤
        ENNReal.ofReal (4 * l) * volume ((fun t => pt t y) ⁻¹' setE s l) := by
  filter_upwards [ae_restrict_of_ae (sun_fiber hs)] with y hy
  have h1 := hy (1 / 2) (2 * l) (by norm_num) le_rfl (by
    rw [max_lt_iff]; constructor <;> norm_num <;> linarith)
  rw [show (1 - 1 / 2) * (2 * l) = l by ring] at h1
  exact h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith : 2 * l ≤ 4 * l)) _)

lemma measurable_fiber_lintegral {f : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f)
    {E : Set (Fin (d + 1) → ℝ)} (hE : MeasurableSet E) :
    Measurable fun y : Fin d → ℝ => ∫⁻ t in (fun t => pt t y) ⁻¹' E, f (pt t y) := by
  have e : (fun y : Fin d → ℝ => ∫⁻ t in (fun t => pt t y) ⁻¹' E, f (pt t y)) =
      fun y => ∫⁻ t, E.indicator f (pt t y) := by
    ext y
    rw [← lintegral_indicator ((continuous_pt y).measurable hE)]
    rfl
  rw [e]
  have h1 : Measurable fun p : ℝ × (Fin d → ℝ) => E.indicator f (pt p.1 p.2) :=
    (hf.indicator hE).comp measurable_pt
  exact h1.lintegral_prod_left'

/-- The set of the fibers with singular mass larger than `ε` satisfies the integrated rising sun
inequality. -/
lemma sunInequality_box {s : (Fin (d + 1) → ℝ) → ℝ} (hs : IsReg s) (ε : ℝ≥0∞) :
    SunInequality (volume.restrict (box d)) (wslope s) (quot s)
      (ε * volume.restrict (Icc (0 : Fin d → ℝ) 1) {y | ε < singMass hs y}) 2 := by
  intro l hl
  have hl0 : 0 < l := by linarith
  have h2l : 0 < 2 * l := by linarith
  have mE := measurableSet_setE' hs h2l
  have mE' := measurableSet_setE' hs hl0
  have hv : volume.restrict (box d) (setE s l) =
      ∫⁻ y in Icc (0 : Fin d → ℝ) 1, volume ((fun t => pt t y) ⁻¹' setE s l) := by
    have := setLIntegral_box (f := fun _ => 1) measurable_const mE' fun x hx => hx.1
    simpa only [lintegral_one, Measure.restrict_apply_univ] using this
  have hbm : Measurable fun y : Fin d → ℝ => volume ((fun t => pt t y) ⁻¹' setE s l) := by
    simpa only [lintegral_one, Measure.restrict_apply_univ] using
      measurable_fiber_lintegral (f := fun _ => 1) measurable_const mE'
  rw [superlevel_quot hs.fiber hl0, superlevel_quot hs.fiber h2l,
    setLIntegral_box (measurable_wslope s).ennreal_ofReal mE fun x hx => hx.1, hv,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have : IsFiniteMeasure (volume.restrict (Icc (0 : Fin d → ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  exact cover_le (measurable_fiber_lintegral (measurable_wslope s).ennreal_ofReal mE)
    (hbm.const_mul _) (sun_fiber_two hs hl) ε

/-! ### Absolute continuity on the vertical lines -/

/-- Time reversal preserves the hypotheses. -/
lemma isCritical_rev {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hb : IsLogDensity ρ)
    (hc : IsCritical ρ u) : IsCritical (fun x => ρ (refl x)) (Sobolev.rev u) := by
  refine ⟨isIsotone_rev hc.isotone, periodic_rev hc.periodic, ?_, fun σ hσ hσ' => ?_⟩
  · filter_upwards [ae_diff hc.isotone, ae_refl hc.timelike] with x h1 h2
    rw [grad_rev h1.1 h1.2.2]
    simpa [Timelike] using h2
  · refine le_trans (le_of_eq ?_) (hc.firstVar_le _ (isIsotone_rev hσ) (periodic_rev hσ'))
    rw [firstVar, firstVar, lintegral_mass hb.rev.aemeasurable, lintegral_mass hb.aemeasurable,
      ← lintegral_refl]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_diff hc.isotone, ae_refl (ae_diff hc.isotone), ae_diff hσ] with x h1 h2 h3
    have hx' := refl_mem_openSlab h1.1
    rw [refl_refl, grad_rev hx' (by rw [refl_refl]; exact h1.2.1), refl_refl,
      grad_rev h1.1 h3.2.2]
    congr 2
    simp [pair, A, sharp, q]

/-- The formula from the upper face, on the fibers without singular part. -/
theorem one_sided_log {u : (Fin (d + 1) → ℝ) → ℝ} (hiso : IsIsotone u) (hper : Periodic u)
    (h0' : ∀ᵐ y ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1)),
      (RisingSun.eta ((isReg_reg hiso hper).fiber y) id).singularPart volume univ = 0) : ∀ᵐ y ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1)),
      IntegrableOn (fun τ => (grad u (pt τ y)).1) (Icc 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, 1 - u (pt t y) = ∫ τ in t..1, (grad u (pt τ y)).1 := by
  have hs := isReg_reg hiso hper
  set s := reg u
  filter_upwards [h0', ae_restrict_of_ae (ae_fiber_deriv hs),
    ae_restrict_of_ae (fiber_mass_le hs), ae_restrict_of_ae (ae_fiber_of_ae (ae_reg hiso))]
    with y h1 h2 h3 h4
  have h0 : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact ae_restrict_mem measurableSet_Ioo
  have h5 : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      0 ≤ (grad u (pt t y)).1 ∧ fderiv ℝ s (pt t y) (e₀ d) = (grad u (pt t y)).1 ∧
      deriv (fun t => s (pt t y)) t = (grad u (pt t y)).1 := by
    filter_upwards [h0, ae_restrict_of_ae h4, ae_restrict_of_ae h2] with t ht h6 h7
    have ht' : pt t y ∈ openSlab d := ht
    have h8 := (h6 ht').2.2.2
    have h9 : fderiv ℝ s (pt t y) (e₀ d) = (grad u (pt t y)).1 := by
      rw [← h8, grad_eq _ ht']
    exact ⟨(hiso.causal_grad ht').fst_nonneg, h9, by rw [h7.deriv, h9]⟩
  have hint : IntegrableOn (fun τ => (grad u (pt τ y)).1) (Icc 0 1) := by
    refine ⟨?_, ?_⟩
    · refine AEStronglyMeasurable.congr
        (f := fun t => fderiv ℝ s (pt t y) (e₀ d)) ?_ (h5.mono fun t ht => ht.2.1)
      exact ((measurable_fderiv_apply_const ℝ s _).comp (continuous_pt y).measurable
        ).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_ofReal (h5.mono fun t ht => ht.1)]
      refine lt_of_le_of_lt (le_trans (le_of_eq (lintegral_congr_ae ?_)) h3) ENNReal.one_lt_top
      filter_upwards [h5] with t ht
      rw [ht.2.1]
  refine ⟨hint, ?_⟩
  have hs1 : ∀ t, s (pt t y) ≤ 1 := fun t => (hs.global.mem_Icc _).2
  have h6 : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - s (pt t y) = ∫ τ in t..1, (grad u (pt τ y)).1 := by
    intro t ht
    have h7 := fiber_ac (hs.fiber y) h1 ht
    have hsub : Ioc t 1 ⊆ Icc 0 1 := fun a ha => ⟨ht.1.le.trans ha.1.le, ha.2⟩
    have h8 := ae_restrict_of_ae_restrict_of_subset hsub h5
    rw [lintegral_congr_ae (h8.mono fun t ht => by simp only [ht.2.2] :
      (fun τ => ENNReal.ofReal (deriv (fun t => s (pt t y)) τ)) =ᵐ[volume.restrict (Ioc t 1)]
        fun τ => ENNReal.ofReal (grad u (pt τ y)).1), ← ofReal_integral_eq_lintegral_ofReal
        (hint.mono_set hsub) (h8.mono fun t ht => ht.1),
      ENNReal.ofReal_eq_ofReal_iff (by linarith [hs1 t])
        (integral_nonneg_of_ae (h8.mono fun t ht => ht.1))] at h7
    rw [intervalIntegral.integral_of_le ht.2.le]; exact h7
  have hcont : ContinuousOn (fun t => s (pt t y)) (Ioo 0 1) := by
    have h7 := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
      (f := fun τ => (grad u (pt τ y)).1) (a := 0) (b := 1) (by rwa [uIcc_of_le zero_le_one])
    rw [uIcc_of_le zero_le_one] at h7
    refine ((continuousOn_const (c := (1 : ℝ))).sub (h7.mono Ioo_subset_Icc_self)).congr
      fun t ht => ?_
    have := h6 t ht
    simp only [Pi.sub_apply]
    linarith
  intro t ht
  rw [← h6 t ht]
  congr 1
  have hg := isGlobal_ext_of_isotone hiso
  have hsu : ∀ t ∈ Ioo (0 : ℝ) 1, s (pt t y) = rc (ext u) (pt t y) := fun t ht =>
    ext_of_mem _ (show pt t y ∈ openSlab d from ht)
  have huu : ext u (pt t y) = u (pt t y) := ext_of_mem u (show pt t y ∈ openSlab d from ht)
  refine le_antisymm ?_ ?_
  · rw [hsu t ht, ← huu]; exact le_rc hg _
  · have h7 : Tendsto (fun a => s (pt a y)) (𝓝[<] t) (𝓝 (s (pt t y))) :=
      ((hcont t ht).continuousAt (isOpen_Ioo.mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h7 ?_
    filter_upwards [Ioo_mem_nhdsLT ht.1] with a ha
    have h8 := rc_le hg (x := pt a y) (sub_pos.2 ha.2)
    rw [pt_add, add_sub_cancel, huu] at h8
    rw [hsu a ⟨ha.1, ha.2.trans ht.2⟩]; exact h8

/-- The formula on the fibers, with the two boundary values. -/
theorem fiber_formula_log {u : (Fin (d + 1) → ℝ) → ℝ} (hiso : IsIsotone u) (hper : Periodic u)
    (h01 : ∀ᵐ y ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1)),
      (RisingSun.eta ((isReg_reg hiso hper).fiber y) id).singularPart volume univ = 0)
    (h02 : ∀ᵐ y ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1)),
      (RisingSun.eta ((isReg_reg (isIsotone_rev hiso) (periodic_rev hper)).fiber y) id).singularPart
        volume univ = 0) : ∀ᵐ y ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1)),
      IntegrableOn (fun τ => (grad u (pt τ y)).1) (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, u (pt t y) = ∫ τ in (0 : ℝ)..t, (grad u (pt τ y)).1) ∧
      ∫ τ in (0 : ℝ)..1, (grad u (pt τ y)).1 = 1 := by
  filter_upwards [one_sided_log hiso hper h01, one_sided_log (isIsotone_rev hiso) (periodic_rev hper) h02,
    ae_restrict_of_ae (ae_fiber_of_ae (ae_differentiableAt_of_isotone hiso))] with y h1 h2 h3
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, u (pt t y) = ∫ τ in (0 : ℝ)..t, (grad u (pt τ y)).1 := by
    intro t ht
    have h4 := h2.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h5 : 1 - Sobolev.rev u (pt (1 - t) y) = u (pt t y) := by simp [Sobolev.rev, refl_pt]
    rw [h5] at h4
    have h6 := intervalIntegral.integral_comp_sub_left (a := 1 - t) (b := 1)
      (fun τ => (grad u (pt τ y)).1) 1
    rw [sub_self, sub_sub_cancel] at h6
    rw [h4, ← h6]
    refine intervalIntegral.integral_congr_ae ?_
    have h7 : ∀ᵐ τ : ℝ, 1 - τ ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℝ u (pt (1 - τ) y) :=
      (Measure.measurePreserving_sub_left volume (1 : ℝ)).quasiMeasurePreserving.ae h3
    have h8 : ∀ᵐ τ : ℝ, τ ≠ 1 := by simp [ae_iff]
    filter_upwards [h7, h8] with τ h9 h10 hτ
    rw [uIoc_of_le (by linarith [ht.1])] at hτ
    have h11 : τ < 1 := lt_of_le_of_ne hτ.2 h10
    have h12 : 0 < τ := by linarith [hτ.1, ht.2]
    have hm : pt τ y ∈ openSlab d := ⟨h12, h11⟩
    rw [grad_rev hm (by rw [refl_pt]; exact h9 ⟨by linarith, by linarith⟩), refl_pt]
  refine ⟨h1.1, key, ?_⟩
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have e1 := key _ hh
  have e2 := h1.2 _ hh
  have hi : IntervalIntegrable (fun τ => (grad u (pt τ y)).1) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 h1.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (hi.mono_set (by rw [uIcc_of_le hh.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hh.2.le))
    (hi.mono_set (by rw [uIcc_of_le hh.2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hh.1.le)),
    ← e1, ← e2]
  ring

/-- The same formula for almost every vertical line of the universal covering. -/
theorem absCont_log {u : (Fin (d + 1) → ℝ) → ℝ} (hper : Periodic u)
    (h : ∀ᵐ y ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1)),
      IntegrableOn (fun τ => (grad u (pt τ y)).1) (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, u (pt t y) = ∫ τ in (0 : ℝ)..t, (grad u (pt τ y)).1) ∧
      ∫ τ in (0 : ℝ)..1, (grad u (pt τ y)).1 = 1) : ∀ᵐ y : Fin d → ℝ,
      IntegrableOn (fun τ => (grad u (pt τ y)).1) (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, u (pt t y) = ∫ τ in (0 : ℝ)..t, (grad u (pt τ y)).1) ∧
      ∫ τ in (0 : ℝ)..1, (grad u (pt τ y)).1 = 1 := by
  rw [ae_restrict_iff' measurableSet_Icc] at h
  have h1 : ∀ k : Fin d → ℤ, ∀ᵐ y : Fin d → ℝ, _ := fun k =>
    (quasiMeasurePreserving_add_right volume (fun i => (k i : ℝ))).ae h
  filter_upwards [ae_all_iff.2 h1] with y hy
  have h2 := hy (fun i => -⌊y i⌋) (by
    constructor <;> intro i
    · simp [Int.floor_le]
    · have := Int.lt_floor_add_one (y i)
      simp only [Pi.add_apply, Int.cast_neg, Pi.one_apply]; linarith)
  set k : Fin d → ℤ := fun i => -⌊y i⌋
  have hg : ∀ τ ∈ Icc (0 : ℝ) 1, (grad u (pt τ (y + fun i => (k i : ℝ)))).1 =
      (grad u (pt τ y)).1 := fun τ hτ => by
    rw [pt_add_shift, grad_periodic hper (show pt τ y ∈ slab d from hτ)]
  refine ⟨h2.1.congr_fun hg measurableSet_Icc, fun t ht => ?_, ?_⟩
  · have h3 := h2.2.1 t ht
    rw [pt_add_shift, hper _ (show pt t y ∈ slab d from ⟨ht.1.le, ht.2.le⟩)] at h3
    rw [h3]
    refine intervalIntegral.integral_congr fun τ hτ => hg τ ?_
    rw [uIcc_of_le ht.1.le] at hτ
    exact ⟨hτ.1, hτ.2.trans ht.2.le⟩
  · refine Eq.trans (intervalIntegral.integral_congr fun τ hτ => (hg τ ?_).symm) h2.2.2
    rwa [uIcc_of_le zero_le_one] at hτ

/-! ### The two weights together -/

lemma ExpMoment.congr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f f' : Ω → ℝ} {α s M : ℝ}
    (h : ExpMoment μ f α s M) (e : f =ᵐ[μ] f') : ExpMoment μ f' α s M := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
  · exact Or.inl ⟨h0, by filter_upwards [h1, e] with x h3 h4; rwa [← h4]⟩
  · have e' : (fun z => Real.exp (α * f z ^ (1 / s))) =ᵐ[μ] fun z => Real.exp (α * f' z ^ (1 / s)) :=
      e.mono fun x hx => by simp only [hx]
    exact Or.inr ⟨h0, h1.congr e', by rwa [← integral_congr_ae e']⟩

lemma expMoment_refl {f : (Fin (d + 1) → ℝ) → ℝ} {α s M : ℝ}
    (h : ExpMoment (volume.restrict (box d)) f α s M) :
    ExpMoment (volume.restrict (box d)) (fun x => f (refl x)) α s M := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
  · exact Or.inl ⟨h0, ae_refl h1⟩
  · refine Or.inr ⟨h0, (measurePreserving_refl_box.integrable_comp_emb measurableEmbedding_refl
      (g := fun z => Real.exp (α * f z ^ (1 / s)))).2 h1, ?_⟩
    exact (measurePreserving_refl_box.integral_comp measurableEmbedding_refl
      (fun z => Real.exp (α * f z ^ (1 / s)))).trans_le h2

/-- An exponential moment implies that `ρ ln ρ` is integrable. -/
lemma integrable_log_of_expMoment {ρ : (Fin (d + 1) → ℝ) → ℝ} {α s M : ℝ} (hα : 0 < α)
    (hm : AEMeasurable ρ (volume.restrict (box d))) (hpos : ∀ᵐ x ∂(volume.restrict (box d)), 0 < ρ x)
    (hi : Integrable ρ (volume.restrict (box d))) (h : ExpMoment (volume.restrict (box d)) ρ α s M) :
    Integrable (fun x => ρ x * Real.log (ρ x)) (volume.restrict (box d)) := by
  have hmm : AEStronglyMeasurable (fun x => ρ x * Real.log (ρ x)) (volume.restrict (box d)) :=
    (hm.mul hm.log).aestronglyMeasurable
  -- `|y ln y| ≤ 1 + y ln⁺ y`
  have hlow : ∀ y : ℝ, 0 < y → y ≤ 1 → |y * Real.log y| ≤ 1 := fun y hy h1 => by
    have h2 := Real.log_nonpos hy.le h1
    have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 hy)
    rw [Real.log_inv] at h3
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hy.le h2)]
    have h4 : y * (-Real.log y) ≤ y * (y⁻¹ - 1) := mul_le_mul_of_nonneg_left h3 hy.le
    rw [mul_sub, mul_inv_cancel₀ hy.ne'] at h4
    linarith
  rcases h with ⟨-, h1⟩ | ⟨h0, h1, -⟩
  · refine ((integrable_const (1 : ℝ)).add (hi.mul_const |Real.log (max M 1)|)).mono' hmm ?_
    filter_upwards [hpos, h1] with x hx hx1
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_total (ρ x) 1 with h2 | h2
    · linarith [hlow _ hx h2, mul_nonneg hx.le (abs_nonneg (Real.log (max M 1)))]
    · have h3 := Real.log_nonneg h2
      have h4 : Real.log (ρ x) ≤ Real.log (max M 1) := Real.log_le_log hx (hx1.trans (le_max_left _ _))
      rw [abs_of_nonneg (mul_nonneg hx.le h3)]
      have := mul_le_mul_of_nonneg_left (h4.trans (le_abs_self _)) hx.le
      linarith
  · -- `y ln y ≤ C exp (α y ^ (1 / s))`
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * s)
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h] at hn; push_cast at hn; linarith
      · exact h
    refine ((integrable_const (1 : ℝ)).add (h1.const_mul ((n.factorial : ℝ) / α ^ n))).mono' hmm ?_
    filter_upwards [hpos] with x hx
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have hE := Real.exp_pos (α * ρ x ^ (1 / s))
    have hC : (0 : ℝ) < (n.factorial : ℝ) / α ^ n := by positivity
    rcases le_total (ρ x) 1 with h2 | h2
    · linarith [hlow _ hx h2, mul_pos hC hE]
    · have h3 := Real.log_nonneg h2
      rw [abs_of_nonneg (mul_nonneg hx.le h3)]
      have h4 := Real.log_le_sub_one_of_pos hx
      have h5 : ρ x * Real.log (ρ x) ≤ ρ x ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith
      have h6 : ρ x ^ (2 : ℝ) ≤ (ρ x ^ (1 / s)) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
        refine Real.rpow_le_rpow_of_exponent_le h2 ?_
        rw [one_div, inv_mul_eq_div, le_div_iff₀ h0]; exact hn.le
      have h7 := Real.pow_div_factorial_le_exp (α * ρ x ^ (1 / s)) (by positivity) n
      have h8 : (ρ x ^ (1 / s)) ^ n ≤ n.factorial / α ^ n * Real.exp (α * ρ x ^ (1 / s)) := by
        calc _ = n.factorial / α ^ n * ((α * ρ x ^ (1 / s)) ^ n / n.factorial) := by
              rw [mul_pow]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h7 hC.le
      linarith

lemma omega_nonneg {χ c y : ℝ} (hy : 0 ≤ y) : 0 ≤ omega χ c y := by
  unfold omega
  split_ifs
  · exact Real.rpow_nonneg (Real.log_nonneg (by linarith [Real.one_le_exp (zero_le_one' ℝ)])) _
  · exact (Real.exp_pos _).le

/-- The constant of the change of scale of `omega`. -/
noncomputable def omegaConst (χ c : ℝ) : ℝ := max (3 ^ c) (Real.exp (c * 2 ^ (1 - χ)))

/-- `ω_c (3 y) ≤ C ω_c (y)`. -/
lemma omega_three {χ c y : ℝ} (hc : 0 ≤ c) (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1) (hy : 0 ≤ y) :
    omega χ c (3 * y) ≤ omegaConst χ c * omega χ c y := by
  have h0 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : 1 ≤ Real.log (Real.exp 1 + y) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  have h2 : Real.log (Real.exp 1 + 3 * y) ≤ Real.log (Real.exp 1 + y) + 2 := by
    have h3 : Real.exp 1 + 3 * y ≤ (Real.exp 1 + y) * Real.exp 2 := by
      have : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      nlinarith
    calc _ ≤ Real.log ((Real.exp 1 + y) * Real.exp 2) := Real.log_le_log (by linarith) h3
      _ = _ := by rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have h4 : 0 ≤ Real.log (Real.exp 1 + 3 * y) := Real.log_nonneg (by linarith)
  unfold omega
  split_ifs with h
  · calc _ ≤ (3 * Real.log (Real.exp 1 + y)) ^ c := Real.rpow_le_rpow h4 (by linarith) hc
      _ = 3 ^ c * Real.log (Real.exp 1 + y) ^ c := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  · have h5 : Real.log (Real.exp 1 + 3 * y) ^ (1 - χ) ≤
        Real.log (Real.exp 1 + y) ^ (1 - χ) + 2 ^ (1 - χ) :=
      (Real.rpow_le_rpow h4 h2 (by linarith)).trans
        (Real.rpow_add_le_add_rpow (by linarith) (by norm_num) (by linarith) (by linarith))
    calc _ ≤ Real.exp (c * 2 ^ (1 - χ)) * Real.exp (c * Real.log (Real.exp 1 + y) ^ (1 - χ)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_left h5 hc; linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- `n ω(n) ≤ 3 C (a ω(a) + b ω(b))` if `n ≤ √2 (a + b)`. -/
lemma omega_split {χ c n a b : ℝ} (hc : 0 ≤ c) (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1) (hn : 0 ≤ n) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : n ≤ √2 * (a + b)) :
    n * omega χ c n ≤ 3 * omegaConst χ c * (a * omega χ c a + b * omega χ c b) := by
  have hs : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b ≤ a → n ≤ √2 * (a + b) →
      n * omega χ c n ≤ 3 * omegaConst χ c * (a * omega χ c a + b * omega χ c b) := by
    intro a b ha hb hba h
    have h1 : n ≤ 3 * a := h.trans (by nlinarith [Real.sqrt_nonneg 2])
    have hC : 0 ≤ omegaConst χ c := (Real.exp_pos _).le.trans (le_max_right _ _)
    calc n * omega χ c n ≤ 3 * a * omega χ c (3 * a) :=
          mul_le_mul h1 (omega_mono hc hχ hn (hn.trans h1) h1) (omega_nonneg hn) (by positivity)
      _ ≤ 3 * a * (omegaConst χ c * omega χ c a) :=
          mul_le_mul_of_nonneg_left (omega_three hc hχ0 hχ ha) (by positivity)
      _ = 3 * omegaConst χ c * (a * omega χ c a + 0) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [mul_nonneg hb (omega_nonneg (χ := χ) (c := c) hb)]
  rcases le_total b a with hba | hab
  · exact key a b ha hb hba h
  · have := key b a hb ha hab (by rwa [add_comm b a]); rwa [add_comm (a * _)]

lemma HasExpMoments.isLogDensity {ρ : (Fin (d + 1) → ℝ) → ℝ} {α s₁ s₂ M₁ M₂ : ℝ} (hα : 0 < α)
    (h : HasExpMoments ρ α s₁ s₂ M₁ M₂) : IsLogDensity ρ := by
  have hi : Integrable ρ (volume.restrict (box d)) := by
    by_contra hc
    have := h.integral_eq_one
    rw [integral_undef hc] at this
    exact zero_ne_one this
  exact ⟨h.aemeasurable, h.pos, h.integral_eq_one,
    integrable_log_of_expMoment hα h.aemeasurable h.pos hi h.moment⟩

/-- The estimates with the weight `t`, with a constant that depends on the moments only. -/
theorem one_weight {α s₁ s₂ : ℝ} (M₁ M₂ : ℝ) (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs : s₁ + s₂ ≤ 2) : ∃ C : ℝ, ∀ (d : ℕ) (ρ u : (Fin (d + 1) → ℝ) → ℝ),
      HasExpMoments ρ α s₁ s₂ M₁ M₂ → IsCritical ρ u → ∀ hr : IsReg (reg u),
      (∀ᵐ y ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1)),
        (RisingSun.eta (hr.fiber y) id).singularPart volume univ = 0) ∧
      ∫⁻ x in box d, ENNReal.ofReal (wslope (reg u) x * omega ((s₁ + s₂) / 2)
        (gainConst ((s₁ + s₂) / 2) (scaleConst α s₁ s₂ M₁ M₂)) (wslope (reg u) x)) ≤
          ENNReal.ofReal C := by
  obtain ⟨-, A, B, H⟩ := two_moments.{0} M₁ M₂ 2 hα hs₁ hs₂ hs
  refine ⟨max A 0 + max B 0, fun d ρ u hρ hcr hr => ?_⟩
  obtain ⟨ρ', hρ', hae⟩ := id hρ.aemeasurable
  have hL := (hρ.isLogDensity hα).congr hae
  have hcr' : IsCritical ρ' (reg u) := (hcr.congr hae).reg
  have key := fun ε : ℝ≥0∞ => H hρ' hL.integrable (measurable_wslope (reg u)) (integrable_wslope hr hcr')
    (measurable_quot hr.measurable) hL.pos ((wslope_pos hcr').mono fun x hx => hx.2.2)
    (wslope_le_quot hr) (hρ.moment.congr hae)
    (hρ.moment_inv.congr (hae.mono fun x hx => by simp only [hx]))
    (variation_log hL hr.measurable hr.global hr.periodic hcr' hr.fiber) (sunInequality_box hr ε)
  constructor
  · have h1 : ∀ n : ℕ, ∀ᵐ y ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1)),
        ¬ ((n : ℝ≥0∞) + 1)⁻¹ < singMass hr y := fun n => by
      have h2 := (key ((n : ℝ≥0∞) + 1)⁻¹).1
      refine measure_eq_zero_iff_ae_notMem.1 ((mul_eq_zero.1 h2).resolve_left ?_)
      exact ENNReal.inv_ne_zero.2 (by finiteness)
    filter_upwards [ae_all_iff.2 h1] with y hy
    by_contra h0
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h0
    refine hy n (lt_of_le_of_lt ?_ hn)
    exact ENNReal.inv_le_inv.2 le_self_add
  · refine (key 0).2.trans ?_
    rw [ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    refine add_le_add ?_ (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    calc _ ≤ ENNReal.ofReal A * 1 := by gcongr; exact lintegral_wslope_le hr hcr'
      _ ≤ _ := by rw [mul_one]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

lemma HasExpMoments.rev {ρ : (Fin (d + 1) → ℝ) → ℝ} {α s₁ s₂ M₁ M₂ : ℝ}
    (h : HasExpMoments ρ α s₁ s₂ M₁ M₂) : HasExpMoments (fun x => ρ (refl x)) α s₁ s₂ M₁ M₂ :=
  ⟨h.aemeasurable.comp_quasiMeasurePreserving measurePreserving_refl_box.quasiMeasurePreserving,
    ae_refl h.pos, by
      rw [← h.integral_eq_one]
      exact measurePreserving_refl_box.integral_comp measurableEmbedding_refl ρ,
    expMoment_refl h.moment, expMoment_refl h.moment_inv⟩

/-- `|du| ≤ √2 (t f + (1 - t) f)`, with the weighted slopes of the representatives. -/
lemma normGrad_le_weights {u : (Fin (d + 1) → ℝ) → ℝ} (hiso : IsIsotone u)
    (ht : ∀ᵐ x ∂(volume.restrict (box d)), Timelike (grad u x)) :
    ∀ᵐ x ∂(volume.restrict (box d)), normGrad u x ≤ √2 * (grad u x).1 ∧ 0 < (grad u x).1 ∧
      (grad u x).1 = wslope (reg u) x + wslope (reg (Sobolev.rev u)) (refl x) ∧
      0 ≤ wslope (reg u) x ∧ 0 ≤ wslope (reg (Sobolev.rev u)) (refl x) := by
  filter_upwards [ae_box (ae_reg hiso), ht, ae_refl (ae_box (ae_reg (isIsotone_rev hiso))),
    ae_diff hiso] with x hx h3 hx' h3'
  have e1 : wslope (reg u) x = x 0 * (grad u x).1 := by
    rw [← hx.2.2.2.2, grad_eq _ hx.1]; rfl
  have e2 : wslope (reg (Sobolev.rev u)) (refl x) = (1 - x 0) * (grad u x).1 := by
    have h4 : wslope (reg (Sobolev.rev u)) (refl x) =
        refl x 0 * (grad (Sobolev.rev u) (refl x)).1 := by
      rw [← hx'.2.2.2.2, grad_eq _ hx'.1]; rfl
    rw [h4, grad_rev hx'.1 (by rw [refl_refl]; exact h3'.2.1), refl_refl]; rfl
  have h2 := h3.fst_pos
  have h5 : ‖(grad u x).2‖ < (grad u x).1 := h3
  have h6 := hx.1.1; have h7 := hx.1.2
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩, h2, by rw [e1, e2]; ring, by rw [e1]; positivity,
    by rw [e2]; exact mul_nonneg (by linarith) h2.le⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [norm_nonneg (grad u x).2]

/-- **Two exponential moments** (Theorem 8.21), on the flat slab `[0, 1] × ℝ ^ d / ℤ ^ d`, for every
`d`: complete statement for the maximizers. Let `α > 0`, `s₁ = 1 / β`, `s₂ = 1 / γ` in `[0, ∞)`, with
`1 / β + 1 / γ ≤ 2`, and let `χ = (1 / β + 1 / γ) / 2`. Let `c = gainConst χ b₀ > 0` be the explicit constant
of `two_moments`. There is a constant `C`, that depends only on `α`, `β`, `γ`, on the bounds `M₁`, `M₂` of
the moments, but not on the dimension, such that for every density `ρ > 0`, measurable, of integral one, with
`∫ exp (α ρ ^ β) ≤ M₁`, `∫ exp (α ρ ^ (-γ)) ≤ M₂` (`ρ ≤ M₁` if `β = ∞`, `1 / ρ ≤ M₂` if `γ = ∞`), and every
maximizer `u` of the entropy among all isotone functions:

* `du` is timelike almost everywhere;
* `u ∈ W^{1,1}` and `D^s u = 0`: the pointwise differential is the weak one, and `∫ |du| ≤ √2`;
* `u` is absolutely continuous on almost every vertical line, with boundary values `0` and `1`;
* `∫ |du| ω_c(|du|) ≤ C`, with `ω_c(y) = exp (c (ln (e + y)) ^ (1 - χ))` if `χ < 1` and `(ln (e + y)) ^ c` if
  `χ = 1`.

Nothing is assumed besides the hypotheses of the article; the geometry is the flat slab instead of the
general setting (G). -/
theorem two_exponential_moments {α s₁ s₂ : ℝ} (M₁ M₂ : ℝ) (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs : s₁ + s₂ ≤ 2) :
    0 < gainConst ((s₁ + s₂) / 2) (scaleConst α s₁ s₂ M₁ M₂) ∧
    ∃ C : ℝ, ∀ (d : ℕ) (ρ u : (Fin (d + 1) → ℝ) → ℝ), HasExpMoments ρ α s₁ s₂ M₁ M₂ →
      IsMaximizer ρ u →
      (∀ᵐ x ∂(volume.restrict (box d)), DifferentiableAt ℝ u x ∧ ‖(grad u x).2‖ < (grad u x).1) ∧
      HasWeakGrad u ∧ IsAbsContOnLines u ∧
      ∫⁻ x in box d, ENNReal.ofReal (normGrad u x) ≤ ENNReal.ofReal √2 ∧
      ∫⁻ x in box d, ENNReal.ofReal (normGrad u x * omega ((s₁ + s₂) / 2)
        (gainConst ((s₁ + s₂) / 2) (scaleConst α s₁ s₂ M₁ M₂)) (normGrad u x)) ≤ ENNReal.ofReal C := by
  have hc := (two_moments.{0} M₁ M₂ 2 hα hs₁ hs₂ hs).1
  obtain ⟨C, H⟩ := one_weight M₁ M₂ hα hs₁ hs₂ hs
  set χ := (s₁ + s₂) / 2 with hχd
  set c := gainConst χ (scaleConst α s₁ s₂ M₁ M₂) with hcd
  have hχ0 : 0 ≤ χ := by positivity
  have hχ : χ ≤ 1 := by rw [hχd]; linarith
  refine ⟨hc, 3 * omegaConst χ c * (2 * max C 0), fun d ρ u hρ hu => ?_⟩
  have hL := hρ.isLogDensity hα
  have hcr := isCritical_of_maximizer_log hL hu
  have hcr' := isCritical_rev hL hcr
  obtain ⟨h1, h2⟩ := H d ρ u hρ hcr (isReg_reg hu.isotone hu.periodic)
  obtain ⟨h1', h2'⟩ := H d _ _ hρ.rev hcr' (isReg_reg (isIsotone_rev hu.isotone) (periodic_rev hu.periodic))
  have hac : IsAbsContOnLines u :=
    absCont_log hu.periodic (fiber_formula_log hu.isotone hu.periodic h1 h1')
  have hw := normGrad_le_weights hu.isotone hcr.timelike
  refine ⟨?_, hasWeakGrad_of_absCont hu.isotone hac, hac, ?_, ?_⟩
  · filter_upwards [ae_diff hu.isotone, hcr.timelike] with x h3 h4 using ⟨h3.2.1, h4⟩
  · calc _ ≤ ∫⁻ x in box d, ENNReal.ofReal √2 * ENNReal.ofReal (fderiv ℝ (reg u) x (e₀ d)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hw, ae_box (ae_reg hu.isotone)] with x h3 h4
          have h5 : fderiv ℝ (reg u) x (e₀ d) = (grad u x).1 := by
            rw [← h4.2.2.2.2, grad_eq _ h4.1]
          rw [h5, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          exact ENNReal.ofReal_le_ofReal h3.1
      _ ≤ ENNReal.ofReal √2 * 1 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact lintegral_slope_le (isReg_reg hu.isotone hu.periodic)
      _ = _ := mul_one _
  · have hC : 0 ≤ omegaConst χ c := (Real.exp_pos _).le.trans (le_max_right _ _)
    rw [← lintegral_refl] at h2'
    have hom : Measurable (omega χ c) := by
      unfold omega; split_ifs <;> fun_prop
    have hm : Measurable fun x => ENNReal.ofReal (wslope (reg u) x * omega χ c (wslope (reg u) x)) :=
      ((measurable_wslope _).mul (hom.comp (measurable_wslope _))).ennreal_ofReal
    calc _ ≤ ∫⁻ x in box d, ENNReal.ofReal (3 * omegaConst χ c) *
          (ENNReal.ofReal (wslope (reg u) x * omega χ c (wslope (reg u) x)) +
            ENNReal.ofReal (wslope (reg (Sobolev.rev u)) (refl x) *
              omega χ c (wslope (reg (Sobolev.rev u)) (refl x)))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hw] with x ⟨h3, h4, h5, h6, h7⟩
          rw [← ENNReal.ofReal_add (mul_nonneg h6 (omega_nonneg h6)) (mul_nonneg h7 (omega_nonneg h7)),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (omega_split hc.le hχ0 hχ (Real.sqrt_nonneg _) h6 h7 ?_)
          rw [← h5]; exact h3
      _ ≤ ENNReal.ofReal (3 * omegaConst χ c) * (ENNReal.ofReal C + ENNReal.ofReal C) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm]
          gcongr
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * omegaConst χ c), two_mul,
            ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
          gcongr <;> exact le_max_left _ _

end EntropicTime.Moments
