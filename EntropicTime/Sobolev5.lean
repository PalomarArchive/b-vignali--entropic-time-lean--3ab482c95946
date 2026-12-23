module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.Sobolev4

/-!
# Critical functions: maximizers, and temporal solutions of the weak equation

A maximizer of the entropy among isotone functions, and a temporal solution of the weak
Euler-Lagrange equation, both satisfy the first variation inequality against *all* isotone
functions. For temporal solutions the competitor is regularized by a convolution.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Convolution

namespace EntropicTime.Sobolev

variable {d : ℕ}

/-! ### Regularization by convolution -/

/-- A smooth non-negative function with compact support and integral one. -/
noncomputable def bump (d : ℕ) : (Fin (d + 1) → ℝ) → ℝ :=
  ((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : Fin (d + 1) → ℝ))).normed volume

lemma contDiff_bump : ContDiff ℝ 1 (bump d) := ContDiffBump.contDiff_normed _ (n := 1)
lemma bump_nonneg (y : Fin (d + 1) → ℝ) : 0 ≤ bump d y := ContDiffBump.nonneg_normed _ y
lemma integral_bump : ∫ y, bump d y = 1 := ContDiffBump.integral_normed _
lemma tsupport_bump : tsupport (bump d) = Metric.closedBall 0 2 := ContDiffBump.tsupport_normed_eq _
lemma hasCompactSupport_bump : HasCompactSupport (bump d) := ContDiffBump.hasCompactSupport_normed _

/-- The rescaled kernel `ε ^ (-(d+1)) φ (y / ε)`. -/
noncomputable def ker (ε : ℝ) (y : Fin (d + 1) → ℝ) : ℝ := (ε ^ (d + 1))⁻¹ * bump d (ε⁻¹ • y)

section ker
variable {ε : ℝ} (hε : 0 < ε)

lemma contDiff_ker : ContDiff ℝ 1 (ker (d := d) ε) :=
  contDiff_const.mul (contDiff_bump.comp (contDiff_const_smul _))

include hε

lemma ker_nonneg (y : Fin (d + 1) → ℝ) : 0 ≤ ker ε y :=
  mul_nonneg (by positivity) (bump_nonneg _)

lemma integral_ker : ∫ y : Fin (d + 1) → ℝ, ker ε y = 1 := by
  unfold ker
  rw [MeasureTheory.integral_const_mul, Measure.integral_comp_smul volume (bump d) ε⁻¹,
    integral_bump, Module.finrank_fin_fun, inv_pow, inv_inv, abs_of_pos (by positivity),
    smul_eq_mul, mul_one, inv_mul_cancel₀ (by positivity)]

lemma ker_eq_zero {y : Fin (d + 1) → ℝ} (hy : y ∉ Metric.closedBall (0 : Fin (d + 1) → ℝ) (2 * ε)) :
    ker ε =ᶠ[𝓝 y] 0 := by
  have h1 : (Metric.closedBall (0 : Fin (d + 1) → ℝ) (2 * ε))ᶜ ∈ 𝓝 y :=
    Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy
  filter_upwards [h1] with z hz
  have h2 : bump d (ε⁻¹ • z) = 0 := by
    refine image_eq_zero_of_notMem_tsupport ?_
    rw [tsupport_bump, mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le,
      inv_mul_le_iff₀ hε, mul_comm]
    rwa [mem_compl_iff, mem_closedBall_zero_iff] at hz
  simp [ker, h2]

lemma hasCompactSupport_ker : HasCompactSupport (ker (d := d) ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * ε)) fun y hy => ?_
  by_contra hcon
  exact hy (ker_eq_zero hε hcon).self_of_nhds

lemma fderiv_ker (y v : Fin (d + 1) → ℝ) :
    fderiv ℝ (ker ε) y v = (ε ^ (d + 1))⁻¹ * (ε⁻¹ * fderiv ℝ (bump d) (ε⁻¹ • y) v) := by
  have h1 : HasFDerivAt (fun y : Fin (d + 1) → ℝ => ε⁻¹ • y)
      (ε⁻¹ • ContinuousLinearMap.id ℝ (Fin (d + 1) → ℝ)) y :=
    (ε⁻¹ • ContinuousLinearMap.id ℝ (Fin (d + 1) → ℝ)).hasFDerivAt
  have h2 := ((contDiff_bump (d := d)).differentiable one_ne_zero (ε⁻¹ • y)).hasFDerivAt
  have h3 := (h2.comp y h1).const_mul ((ε ^ (d + 1))⁻¹)
  have h4 : ker ε = fun y => (ε ^ (d + 1))⁻¹ * (bump d ∘ fun y => ε⁻¹ • y) y := rfl
  rw [h4, h3.fderiv]
  simp

omit hε in
lemma exists_bound_fderiv_bump :
    ∃ C, 0 ≤ C ∧ ∀ y : Fin (d + 1) → ℝ, ‖fderiv ℝ (bump d) y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hasCompactSupport_bump (d := d)).fderiv (𝕜 := ℝ)
    |>.exists_bound_of_continuous (contDiff_bump.continuous_fderiv one_ne_zero)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

end ker

/-- The regularization `x ↦ ∫ ker ε y w(x - y) dy`. -/
noncomputable def mol (w : (Fin (d + 1) → ℝ) → ℝ) (ε : ℝ) : (Fin (d + 1) → ℝ) → ℝ :=
  ker ε ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] w

lemma IsGlobal.locallyIntegrable {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) :
    LocallyIntegrable w := by
  refine (locallyIntegrable_const (1 : ℝ)).mono hw.aemeasurable.aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (hw.mem_Icc x).1]; simpa using (hw.mem_Icc x).2

section mol
variable {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) {ε : ℝ} (hε : 0 < ε)
include hw hε

lemma integrable_mol (x : Fin (d + 1) → ℝ) : Integrable fun y => ker ε y * w (x - y) :=
  (hasCompactSupport_ker hε).convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
    contDiff_ker.continuous hw.locallyIntegrable x

lemma isGlobal_mol : IsGlobal (mol w ε) := by
  refine ⟨fun x => ⟨integral_nonneg fun y => mul_nonneg (ker_nonneg hε y) (hw.mem_Icc _).1, ?_⟩,
    fun x x' h => ?_⟩
  · rw [← integral_ker hε]
    refine integral_mono (integrable_mol hw hε x) (contDiff_ker.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_ker hε)) fun y => ?_
    exact mul_le_of_le_one_right (ker_nonneg hε y) (hw.mem_Icc _).2
  · refine integral_mono (integrable_mol hw hε x) (integrable_mol hw hε x') fun y => ?_
    refine mul_le_mul_of_nonneg_left (hw.isotone _ _ ?_) (ker_nonneg hε y)
    unfold CausalLE at h ⊢
    rwa [sub_sub_sub_cancel_right]

lemma isCompetitor_mol (hp : PeriodicSpace w) : IsCompetitor (mol w ε) := by
  have h := isGlobal_mol hw hε
  refine ⟨((hasCompactSupport_ker hε).contDiff_convolution_left (n := 1) _ contDiff_ker
    hw.locallyIntegrable).contDiffOn, fun x _ k => ?_, fun x _ => h.mem_Icc x,
    fun x _ y _ => h.isotone x y⟩
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [add_sub_right_comm, hp]

/-- The derivative of the regularization at a point where `w` is differentiable. -/
lemma fderiv_mol_sub {x : Fin (d + 1) → ℝ} (v : Fin (d + 1) → ℝ) :
    fderiv ℝ (mol w ε) x v - fderiv ℝ w x v =
      ∫ y, fderiv ℝ (ker ε) y v * (w (x - y) - w x + fderiv ℝ w x y) := by
  have hc := hasCompactSupport_ker (d := d) hε
  have hk : ContDiff ℝ 1 (ker (d := d) ε) := contDiff_ker
  have hkd : Continuous fun y => fderiv ℝ (ker ε) y v :=
    (hk.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcd : HasCompactSupport fun y => fderiv ℝ (ker ε) y v := hc.fderiv_apply (𝕜 := ℝ) v
  have h1 := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hk
    hw.locallyIntegrable x
  have hi := (hc.fderiv (𝕜 := ℝ)).convolutionExists_left
    ((ContinuousLinearMap.mul ℝ ℝ).precompL (Fin (d + 1) → ℝ))
    (hk.continuous_fderiv one_ne_zero) hw.locallyIntegrable x
  have h2 : fderiv ℝ (mol w ε) x v = ∫ y, fderiv ℝ (ker ε) y v * w (x - y) := by
    rw [mol, h1.fderiv, convolution, ContinuousLinearMap.integral_apply hi]
    rfl
  have i1 : Integrable fun y => fderiv ℝ (ker ε) y v * w (x - y) :=
    hcd.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hkd hw.locallyIntegrable x
  have i2 : Integrable fun y => fderiv ℝ (ker ε) y v * w x :=
    (hkd.integrable_of_hasCompactSupport hcd).mul_const _
  have i3 : Integrable fun y => fderiv ℝ (ker ε) y v * fderiv ℝ w x y :=
    (hkd.mul (fderiv ℝ w x).continuous).integrable_of_hasCompactSupport hcd.mul_right
  have i0 : Integrable (ker (d := d) ε) := hk.continuous.integrable_of_hasCompactSupport hc
  have h3 : ∫ y, fderiv ℝ (ker ε) y v * w x = 0 := by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
      (f := fun _ : Fin (d + 1) → ℝ => (1 : ℝ)) (g := ker ε) (by simp)
      (by simpa using hkd.integrable_of_hasCompactSupport hcd) (by simpa using i0)
      (fun _ _ => by fun_prop) fun y _ => hk.differentiable one_ne_zero y
    rw [MeasureTheory.integral_mul_const]
    simp at this
    rw [this, zero_mul]
  have h4 : ∫ y, fderiv ℝ (ker ε) y v * fderiv ℝ w x y = -fderiv ℝ w x v := by
    have i4 : Integrable fun y => ker ε y * fderiv ℝ w x y :=
      (hk.continuous.mul (fderiv ℝ w x).continuous).integrable_of_hasCompactSupport hc.mul_right
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
      (f := ker ε) (g := fun y => fderiv ℝ w x y) i3
      (by simpa using i0.mul_const _) i4
      (fun y _ => hk.differentiable one_ne_zero y) fun y _ => by fun_prop
    simp only [ContinuousLinearMap.fderiv, MeasureTheory.integral_mul_const, integral_ker hε,
      one_mul] at this
    linarith
  have e : (fun y => fderiv ℝ (ker ε) y v * (w (x - y) - w x + fderiv ℝ w x y)) =
      fun y => fderiv ℝ (ker ε) y v * w (x - y) - fderiv ℝ (ker ε) y v * w x +
        fderiv ℝ (ker ε) y v * fderiv ℝ w x y := by ext y; ring
  have i12 : Integrable fun y => fderiv ℝ (ker ε) y v * w (x - y) - fderiv ℝ (ker ε) y v * w x :=
    i1.sub i2
  rw [e, integral_add i12 i3, integral_sub i1 i2, h3, h4, h2]
  ring

end mol

/-- At a point where `w` is differentiable, the derivatives of the regularizations converge. -/
lemma tendsto_fderiv_mol {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) {x : Fin (d + 1) → ℝ}
    (hx : DifferentiableAt ℝ w x) (v : Fin (d + 1) → ℝ) :
    Tendsto (fun ε => fderiv ℝ (mol w ε) x v) (𝓝[>] 0) (𝓝 (fderiv ℝ w x v)) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_fderiv_bump (d := d)
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  set B := C * ‖v‖ * 2 * 4 ^ (d + 1) + 1
  have hB : 0 < B := by positivity
  have h1 := hx.hasFDerivAt.isLittleO.def (show 0 < η / B by positivity)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨r / 2, by positivity, fun {ε} hε hεr => ?_⟩
  have hε : 0 < ε := hε
  rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hεr
  rw [Real.dist_eq, sub_zero, abs_norm, fderiv_mol_sub hw hε]
  have h2 : ∀ y ∈ Metric.closedBall (0 : Fin (d + 1) → ℝ) (2 * ε),
      ‖fderiv ℝ (ker ε) y v * (w (x - y) - w x + fderiv ℝ w x y)‖ ≤
        (ε ^ (d + 1))⁻¹ * (ε⁻¹ * (C * ‖v‖)) * (η / B * (2 * ε)) := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy
    rw [norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [fderiv_ker hε, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hC _)
    · have h3 := hball (y := x - y) (by rw [dist_eq_norm]; simp; linarith)
      have h4 : x - y - x = -y := by abel
      rw [h4, map_neg, sub_neg_eq_add, norm_neg] at h3
      exact h3.trans (by gcongr)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Metric.closedBall (0 : Fin (d + 1) → ℝ) (2 * ε)) fun y hy => by
      rw [(ker_eq_zero hε hy).fderiv_eq]; simp]
  have h5 := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (isCompact_closedBall (0 : Fin (d + 1) → ℝ) (2 * ε)).measure_lt_top h2
  refine h5.trans_lt ?_
  rw [measureReal_def, Real.volume_pi_closedBall _ (by positivity),
    ENNReal.toReal_ofReal (by positivity), Fintype.card_fin]
  have e : (ε ^ (d + 1))⁻¹ * (ε⁻¹ * (C * ‖v‖)) * (η / B * (2 * ε)) * (2 * (2 * ε)) ^ (d + 1) =
      (B - 1) / B * η := by
    have : (2 * (2 * ε)) ^ (d + 1) = 4 ^ (d + 1) * ε ^ (d + 1) := by rw [← mul_pow]; ring_nf
    rw [this]; simp only [B]; field_simp; ring
  rw [e]
  exact mul_lt_of_lt_one_left hη ((div_lt_one hB).2 (by linarith))

/-! ### Temporal solutions -/

lemma _root_.EntropicTime.IsCompetitor.isIsotone {σ : (Fin (d + 1) → ℝ) → ℝ} (h : IsCompetitor σ) : IsIsotone σ :=
  ⟨h.mem_Icc, h.isotone⟩

/-- **The first variation inequality of a temporal solution, for all isotone functions.** Theorem
`firstVar_le_one` of `Duality.lean` is for competitors of class `C¹`. -/
theorem firstVar_le_one_of_isotone {ρ u σ : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hu : IsTemporalSolution ρ u) (hσ : IsIsotone σ) (hσ' : Periodic σ) :
    firstVar (mass ρ) (grad u) (grad σ) ≤ 1 := by
  set w := ext σ
  have hw : IsGlobal w := isGlobal_ext_of_isotone hσ
  have hwp : PeriodicSpace w := periodicSpace_ext hσ'
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεl : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε⟩
  have hcomp : ∀ n, IsCompetitor (mol w (ε n)) := fun n => isCompetitor_mol hw (hε n) hwp
  have hlim : ∀ᵐ x ∂(mass ρ), Tendsto (fun n => ENNReal.ofReal
      (pair (grad (mol w (ε n)) x) (A (grad u x)))) atTop
      (𝓝 (ENNReal.ofReal (pair (grad σ x) (A (grad u x))))) := by
    refine mass_ae ?_
    filter_upwards [ae_box (ae_differentiableAt_of_isotone hσ)] with x hx
    refine ENNReal.tendsto_ofReal ?_
    have hwx : DifferentiableAt ℝ w x := hx.2.congr_of_eventuallyEq (ext_eventuallyEq σ hx.1)
    have h1 := (tendsto_fderiv_mol hw hwx (unsplit (A (grad u x)))).comp hεl
    have h2 : ∀ f : (Fin (d + 1) → ℝ) → ℝ, pair (grad f x) (A (grad u x)) =
        fderiv ℝ f x (unsplit (A (grad u x))) := fun f => by
      rw [← fderivWithin_of_mem_nhds (slab_mem_nhds hx.1), fderivWithin_eq_pair, split_unsplit]
    rw [← grad_ext σ hx.1]
    simp_rw [h2]
    exact h1
  calc firstVar (mass ρ) (grad u) (grad σ)
      = ∫⁻ x, liminf (fun n => ENNReal.ofReal
          (pair (grad (mol w (ε n)) x) (A (grad u x)))) atTop ∂(mass ρ) :=
        lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal
          (pair (grad (mol w (ε n)) x) (A (grad u x))) ∂(mass ρ)) atTop :=
        lintegral_liminf_le' fun n =>
          (aem_pair_A (aesm_grad ρ hu.smooth) (aesm_grad ρ (hcomp n).smooth)).ennreal_ofReal
    _ ≤ 1 := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (firstVar_le_one hρ hu (hcomp n))

/-- A temporal solution is critical. -/
theorem isCritical_of_temporalSolution {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hu : IsTemporalSolution ρ u) : IsCritical ρ u :=
  ⟨hu.isCompetitor.isIsotone, hu.periodic,
    (ae_restrict_mem measurableSet_box).mono fun x hx => hu.timelike x (box_subset_slab hx),
    fun _ hσ hσ' => firstVar_le_one_of_isotone hρ hu hσ hσ'⟩

/-! ### Maximizers -/

/-- The differential of every function is measurable up to the faces, which are negligible. -/
lemma aesm_grad' (ρ σ : (Fin (d + 1) → ℝ) → ℝ) : AEStronglyMeasurable (grad σ) (mass ρ) := by
  refine ((measurable_grad_indicator σ).aestronglyMeasurable (μ := mass ρ)).congr ?_
  refine mass_ae ?_
  filter_upwards [ae_box_interior] with x hx
  exact indicator_of_mem (show x ∈ openSlab d from hx.2) _

lemma HasBounds.isProbabilityMeasure {ρ : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M) :
    IsProbabilityMeasure (mass ρ) := by
  refine ⟨?_⟩
  rw [mass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hb.lintegral]

/-- The positive part of the entropy is at most `M`. -/
lemma lintegral_F_pos_le {ρ σ : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hσ : IsIsotone σ) (hσ' : Periodic σ) :
    ∫⁻ x, (F (grad σ x)).toENNReal ∂(mass ρ) ≤ ENNReal.ofReal M := by
  rw [lintegral_mass hb.aemeasurable]
  calc _ ≤ ∫⁻ x in box d, ENNReal.ofReal M * ENNReal.ofReal (fderiv ℝ (reg σ) x (e₀ d)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hb.bounds, ae_box (ae_reg hσ)] with x h1 h2
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal h1.2) ?_
        have h3 : fderiv ℝ (reg σ) x (e₀ d) = (grad σ x).1 := by
          rw [← h2.2.2.2.2, grad_eq _ h2.1]
        rw [h3]
        by_cases hT : Timelike (grad σ x)
        · rw [F_of_timelike hT, EReal.real_coe_toENNReal]
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 := hT.fst_pos
          have h5 : Real.log (q (grad σ x)) ≤ Real.log ((grad σ x).1 ^ 2) := by
            refine Real.log_le_log hT.q_pos ?_
            unfold q; nlinarith [sq_nonneg ‖(grad σ x).2‖]
          rw [Real.log_pow] at h5
          have h6 := Real.log_le_sub_one_of_pos h4
          push_cast at h5
          linarith
        · rw [F_of_not_timelike hT]; simp
    _ ≤ ENNReal.ofReal M * 1 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact lintegral_slope_le (isReg_reg hσ hσ')
    _ = _ := mul_one _

lemma isIsotone_time : IsIsotone (fun x : Fin (d + 1) → ℝ => x 0) :=
  ⟨fun _ hx => hx, fun _ _ _ _ h => time_le h⟩

lemma periodic_time : Periodic (fun x : Fin (d + 1) → ℝ => x 0) := fun x _ k => by simp

/-- The entropy of a maximizer is finite. -/
lemma IsMaximizer.entropy_ne_bot {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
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

/-- A maximizer has a timelike differential almost everywhere, and `F(du)` is integrable. -/
lemma IsMaximizer.timelike {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hu : IsMaximizer ρ u) : (∀ᵐ x ∂(mass ρ), Timelike (grad u x)) ∧
      Integrable (fun x => 1 / 2 * Real.log (q (grad u x))) (mass ρ) :=
  of_entropy_ne_bot (aesm_grad' ρ u) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_F_pos_le hb hu.isotone hu.periodic)) (hu.entropy_ne_bot hb)

lemma HasBounds.ae_of_mass {ρ : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    {P : (Fin (d + 1) → ℝ) → Prop} (h : ∀ᵐ x ∂(mass ρ), P x) :
    ∀ᵐ x ∂(volume.restrict (box d)), P x := by
  rw [mass, ae_withDensity_iff' hb.aemeasurable.ennreal_ofReal] at h
  filter_upwards [h, hb.bounds] with x h1 h2
  exact h1 (ENNReal.ofReal_pos.2 (hb.pos.trans_le h2.1)).ne'

lemma causal_grad_ae {ρ σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) :
    ∀ᵐ x ∂(mass ρ), Causal (grad σ x) :=
  mass_ae (ae_box_interior.mono fun _ hx => hσ.causal_grad hx.2)

/-- **A maximizer is critical** ((8.3)): the first variation, on the convex class of all isotone
functions. -/
theorem isCritical_of_maximizer {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hu : IsMaximizer ρ u) : IsCritical ρ u := by
  have := hb.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := hu.timelike hb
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

/-- A critical function with `F(du)` integrable is a maximizer, and every other maximizer has the
same differential almost everywhere. -/
theorem IsCritical.isMaximizer {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hu : IsCritical ρ u)
    (hi : Integrable (fun x => 1 / 2 * Real.log (q (grad u x))) (mass ρ)) : IsMaximizer ρ u := by
  have := hb.isProbabilityMeasure
  exact ⟨hu.isotone, hu.periodic, fun σ hσ hσ' =>
    (calibration (aesm_grad' ρ u) (aesm_grad' ρ σ) (mass_ae hu.timelike) hi (causal_grad_ae hσ)
      (hu.firstVar_le σ hσ hσ')).1⟩

lemma hasBounds_of_isDensity {ρ : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ) {m M : ℝ} (hm : 0 < m)
    (h : ∀ x ∈ slab d, m ≤ ρ x ∧ ρ x ≤ M) : HasBounds ρ m M :=
  ⟨hm, (hρ.continuousOn.mono box_subset_slab).aemeasurable measurableSet_box,
    (ae_restrict_mem measurableSet_box).mono fun x hx => h x (box_subset_slab hx),
    hρ.integral_eq_one⟩

/-- **A temporal solution maximizes the entropy among all isotone functions**, continuous or not
(`slab_calibration` in `Duality.lean` is for competitors of class `C¹`). -/
theorem isMaximizer_of_temporalSolution {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hu : IsTemporalSolution ρ u) : IsMaximizer ρ u := by
  have := isProbabilityMeasure_mass hρ
  have hc := isCritical_of_temporalSolution hρ hu
  exact ⟨hc.isotone, hc.periodic, fun σ hσ hσ' =>
    (calibration (aesm_grad' ρ u) (aesm_grad' ρ σ) (mass_ae hc.timelike)
      (integrable_logq_grad hρ hu.smooth hu.timelike) (causal_grad_ae hσ)
      (hc.firstVar_le σ hσ hσ')).1⟩

end EntropicTime.Sobolev
