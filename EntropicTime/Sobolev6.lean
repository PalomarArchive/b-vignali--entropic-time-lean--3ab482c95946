module

public import Mathlib
public import EntropicTime.Sobolev5

/-!
# Weak derivatives: a critical function has no singular part in any direction
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Sobolev

variable {d : ℕ}

/-! ### All the vertical lines of the universal covering -/

lemma pt_add_shift (t : ℝ) (y : Fin d → ℝ) (k : Fin d → ℤ) :
    pt t (y + fun i => (k i : ℝ)) = pt t y + shift k := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [shift]

/-- `fiber_formula` for almost every vertical line of the universal covering. -/
theorem fiber_formula_ae {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hcr : IsCritical ρ u) : ∀ᵐ y : Fin d → ℝ,
      IntegrableOn (fun τ => (grad u (pt τ y)).1) (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, u (pt t y) = ∫ τ in (0 : ℝ)..t, (grad u (pt τ y)).1) ∧
      ∫ τ in (0 : ℝ)..1, (grad u (pt τ y)).1 = 1 := by
  have h := fiber_formula hb hcr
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
    rw [pt_add_shift, grad_periodic hcr.periodic (show pt τ y ∈ slab d from hτ)]
  refine ⟨h2.1.congr_fun hg measurableSet_Icc, fun t ht => ?_, ?_⟩
  · have h3 := h2.2.1 t ht
    rw [pt_add_shift, hcr.periodic _ (show pt t y ∈ slab d from ⟨ht.1.le, ht.2.le⟩)] at h3
    rw [h3]
    refine intervalIntegral.integral_congr fun τ hτ => hg τ ?_
    rw [uIcc_of_le ht.1.le] at hτ
    exact ⟨hτ.1, hτ.2.trans ht.2.le⟩
  · refine Eq.trans (intervalIntegral.integral_congr fun τ hτ => (hg τ ?_).symm) h2.2.2
    rwa [uIcc_of_le zero_le_one] at hτ

/-! ### The inequality between the distributional and the pointwise derivative -/

section test
variable {χ : (Fin (d + 1) → ℝ) → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
include hχ hc

omit hc in
lemma continuous_fderiv_test (v : Fin (d + 1) → ℝ) : Continuous fun x => fderiv ℝ χ x v :=
  (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const

omit hχ hc in
lemma integrable_mul_test {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w)
    {η : (Fin (d + 1) → ℝ) → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η) :
    Integrable fun x => w x * η x := by
  refine (hη.integrable_of_hasCompactSupport hηc).bdd_mul (c := 1)
    hw.aemeasurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (hw.mem_Icc x).1]; exact (hw.mem_Icc x).2

/-- For an isotone function and a future causal direction `v`, the pointwise derivative (that is, the
absolutely continuous part) is at most the distributional derivative. -/
lemma pointwise_le_weak {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) (h0 : ∀ x, 0 ≤ χ x)
    {v : Fin (d + 1) → ℝ} (hv : Causal (split v)) :
    Integrable (fun x => fderiv ℝ w x v * χ x) ∧
      ∫ x, fderiv ℝ w x v * χ x ≤ -∫ x, w x * fderiv ℝ χ x v := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hout : ∀ x, R < ‖x‖ → χ x = 0 := fun x hx => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hR h; rw [mem_closedBall_zero_iff] at this; linarith
  set K := Metric.closedBall (0 : Fin (d + 1) → ℝ) (R + ‖v‖)
  have hK : MeasurableSet K := measurableSet_closedBall
  have hgi : Integrable (K.indicator w) := by
    refine (integrable_indicator_iff hK).2 ?_
    exact hw.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hχ.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have hlim := (LipschitzWith.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul (μ := volume) hC hgi (-v))
  have hlimv : ∫ x, lineDeriv ℝ χ x (-v) * K.indicator w x = -∫ x, w x * fderiv ℝ χ x v := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [(hχ.differentiable one_ne_zero x).lineDeriv_eq_fderiv, map_neg]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; ring
    · have h1 : fderiv ℝ χ x = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
        have := hR (tsupport_fderiv_subset ℝ h)
        rw [mem_closedBall_zero_iff] at this ⊢
        linarith [norm_nonneg v]
      simp [h1]
  rw [hlimv] at hlim
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht0 : ∀ n, 0 < t n := fun n => by positivity
  have ht1 : ∀ n, t n ≤ 1 := fun n => by
    simp only [t]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htl : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ht0⟩
  let Q : ℕ → (Fin (d + 1) → ℝ) → ℝ := fun n x => ((t n)⁻¹ * (w (x + t n • v) - w x)) * χ x
  have hwt : ∀ s : ℝ, 0 ≤ s → ∀ x, w x ≤ w (x + s • v) := fun s hs x => by
    refine hw.isotone _ _ ?_
    rw [CausalLE, add_sub_cancel_left, split_smul]
    simp only [Causal, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs,
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hv hs
  have hQ0 : ∀ n x, 0 ≤ Q n x := fun n x =>
    mul_nonneg (mul_nonneg (inv_pos.2 (ht0 n)).le (sub_nonneg.2 (hwt _ (ht0 n).le x))) (h0 x)
  have i1 : Integrable fun x => w x * χ x := integrable_mul_test hw hχ.continuous hc
  have hwg : ∀ a : Fin (d + 1) → ℝ, IsGlobal fun x => w (x + a) := fun a =>
    ⟨fun x => hw.mem_Icc _, fun x y h => hw.isotone _ _ (by
      unfold CausalLE at h ⊢; rwa [add_sub_add_right_eq_sub])⟩
  have i2 : ∀ a : Fin (d + 1) → ℝ, Integrable fun x => w (x + a) * χ x := fun a =>
    integrable_mul_test (hwg a) hχ.continuous hc
  have hQe : ∀ n, Q n = fun x => (t n)⁻¹ * (w (x + t n • v) * χ x - w x * χ x) := fun n => by
    ext x; simp only [Q]; ring
  have hQi : ∀ n, Integrable (Q n) := fun n => by
    rw [hQe]; exact ((i2 _).sub i1).const_mul _
  have hQint : ∀ n, ∫ x, Q n x =
      ∫ x, ((t n)⁻¹ • (χ (x + t n • -v) - χ x)) * K.indicator w x := fun n => by
    have e1 : ∫ x, w (x + t n • v) * χ x = ∫ x, w x * χ (x + t n • -v) := by
      rw [← integral_add_right_eq_self (fun x => w x * χ (x + t n • -v)) (t n • v)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only; congr 2; simp
    have i3 : Integrable fun x => w x * χ (x + t n • -v) := by
      have := (i2 (t n • v)).comp_add_right (t n • -v)
      refine this.congr (ae_of_all _ fun x => ?_)
      dsimp only; congr 2; simp
    have hxw : ∀ x, ((t n)⁻¹ • (χ (x + t n • -v) - χ x)) * K.indicator w x =
        (t n)⁻¹ * (w x * χ (x + t n • -v) - w x * χ x) := fun x => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, smul_eq_mul]; ring
      · rw [mem_closedBall_zero_iff, not_le] at hx
        have h1 : χ x = 0 := hout x (by linarith [norm_nonneg v])
        have h2 : χ (x + t n • -v) = 0 := by
          refine hout _ ?_
          have h3 : ‖t n • v‖ ≤ ‖v‖ := by
            rw [norm_smul, Real.norm_of_nonneg (ht0 n).le]
            exact mul_le_of_le_one_left (norm_nonneg _) (ht1 n)
          have h4 := norm_sub_norm_le x (t n • v)
          rw [smul_neg, ← sub_eq_add_neg]; linarith
        rw [h1, h2]; simp
    simp_rw [hxw]
    rw [hQe, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_sub (i2 _) i1, integral_sub i3 i1, e1]
  have hlim2 : Tendsto (fun n => ∫ x, Q n x) atTop (𝓝 (-∫ x, w x * fderiv ℝ χ x v)) := by
    simp_rw [hQint]; exact hlim.comp htl
  have hpt : ∀ᵐ x, Tendsto (fun n => Q n x) atTop (𝓝 (fderiv ℝ w x v * χ x)) := by
    filter_upwards [hw.ae_differentiableAt] with x hx
    have h1 := (hx.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.comp htl
    exact h1.mul_const _
  have hf0 : 0 ≤ᵐ[volume] fun x => fderiv ℝ w x v * χ x :=
    hpt.mono fun x hx => ge_of_tendsto' hx fun n => hQ0 n x
  have hfm : AEStronglyMeasurable (fun x => fderiv ℝ w x v * χ x) volume :=
    ((measurable_fderiv_apply_const ℝ w v).mul hχ.continuous.measurable).aestronglyMeasurable
  have hL0 : 0 ≤ -∫ x, w x * fderiv ℝ χ x v :=
    ge_of_tendsto' hlim2 fun n => integral_nonneg (hQ0 n)
  have hfat : ∫⁻ x, ENNReal.ofReal (fderiv ℝ w x v * χ x) ≤
      ENNReal.ofReal (-∫ x, w x * fderiv ℝ χ x v) := by
    calc _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (Q n x)) atTop :=
          lintegral_congr_ae (hpt.mono fun x hx => ((ENNReal.tendsto_ofReal hx).liminf_eq).symm)
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (Q n x)) atTop :=
          lintegral_liminf_le' fun n => (hQi n).aemeasurable.ennreal_ofReal
      _ = liminf (fun n => ENNReal.ofReal (∫ x, Q n x)) atTop := by
          congr 1; ext n
          rw [ofReal_integral_eq_lintegral_ofReal (hQi n) (ae_of_all _ (hQ0 n))]
      _ = _ := (ENNReal.tendsto_ofReal hlim2).liminf_eq
  refine ⟨⟨hfm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hf0]; exact hfat.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hf0 hfm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfat).trans_eq (ENNReal.toReal_ofReal hL0)

end test

/-! ### The weak derivatives of a critical function -/

/-- Fubini on the vertical lines. -/
lemma integral_fibers {f : (Fin (d + 1) → ℝ) → ℝ} (hf : Integrable f) :
    ∫ x, f x = ∫ y : Fin d → ℝ, ∫ t : ℝ, f (pt t y) := by
  have h1 := measurePreserving_pt (d := d)
  rw [← h1.map_eq] at hf
  have h2 := (integrable_map_measure hf.aestronglyMeasurable measurable_pt.aemeasurable).1 hf
  rw [← h1.map_eq, integral_map measurable_pt.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod_symm _ h2

/-- In the vertical direction, the weak derivative is the pointwise one, by the absolute continuity
on the vertical lines. -/
lemma vertical_weak {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hcr : IsCritical ρ u) {χ : (Fin (d + 1) → ℝ) → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ openSlab d) (h0 : ∀ x, 0 ≤ χ x) :
    ∫ x, ext u x * fderiv ℝ χ x (e₀ d) = -∫ x, fderiv ℝ (ext u) x (e₀ d) * χ x := by
  have hw := isGlobal_ext_of_isotone hcr.isotone
  have hcd : HasCompactSupport fun x => fderiv ℝ χ x (e₀ d) := hc.fderiv_apply (𝕜 := ℝ) _
  have hcausal : Causal (split (e₀ d)) := by
    have h := causalLE_add_e₀ (0 : Fin (d + 1) → ℝ) zero_le_one
    simpa [CausalLE] using h
  have i1 := integrable_mul_test hw (continuous_fderiv_test hχ (e₀ d)) hcd
  have i2 := (pointwise_le_weak hχ hc hw h0 hcausal).1
  rw [integral_fibers i1, integral_fibers i2, ← integral_neg]
  refine integral_congr_ae ?_
  have hd := ae_fiber_of_ae hw.ae_differentiableAt
  filter_upwards [fiber_formula_ae hb hcr, hd] with y hy hdy
  set f : ℝ → ℝ := fun τ => (grad u (pt τ y)).1
  set X : ℝ → ℝ := fun t => χ (pt t y)
  have hXd : ∀ t, HasDerivAt X (fderiv ℝ χ (pt t y) (e₀ d)) t := fun t =>
    (hχ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pt t y)
  have hX0 : ∀ t, t ∉ Ioo (0 : ℝ) 1 → X t = 0 ∧ fderiv ℝ χ (pt t y) = 0 := fun t ht => by
    have h1 : pt t y ∉ tsupport χ := fun h => ht (hs h)
    exact ⟨image_eq_zero_of_notMem_tsupport (f := χ) h1,
      image_eq_zero_of_notMem_tsupport fun h => h1 (tsupport_fderiv_subset ℝ h)⟩
  have hint : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hy.1
  set W : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, f τ
  have hWac : AbsolutelyContinuousOnInterval W 0 1 :=
    hint.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hXac : AbsolutelyContinuousOnInterval X 0 1 := by
    have h1 : ContDiff ℝ 1 X := by
      refine hχ.comp ?_
      refine contDiff_pi.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact contDiff_id
      · exact contDiff_const
    exact h1.contDiffOn.absolutelyContinuousOnInterval
  have hwW : ∀ t ∈ Ioo (0 : ℝ) 1, ext u (pt t y) = W t := fun t ht => by
    rw [ext_of_mem u (show pt t y ∈ openSlab d from ht)]; exact hy.2.1 t ht
  have key := hWac.integral_mul_deriv_eq_deriv_mul hXac
  rw [(hX0 0 (by simp)).1, (hX0 1 (by simp)).1, mul_zero, mul_zero, sub_zero, zero_sub] at key
  have h01 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
  have e1 : ∫ t, ext u (pt t y) * fderiv ℝ χ (pt t y) (e₀ d) = ∫ t in (0 : ℝ)..1, W t * deriv X t := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (0 : ℝ) 1) fun t ht => by
        rw [(hX0 t fun h => ht ⟨h.1, h.2.le⟩).2]; simp]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h01] with t ht ht1
    rw [hwW t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩, (hXd t).deriv]
  have e2 : ∫ t, fderiv ℝ (ext u) (pt t y) (e₀ d) * χ (pt t y) =
      ∫ t in (0 : ℝ)..1, deriv W t * X t := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (0 : ℝ) 1) fun t ht => by
        rw [(show χ (pt t y) = 0 from (hX0 t fun h => ht ⟨h.1, h.2.le⟩).1)]; simp]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h01,
      ae_restrict_of_ae hdy] with t ht ht1 hdt
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have h2 : HasDerivAt W (fderiv ℝ (ext u) (pt t y) (e₀ d)) t := by
      refine (hdt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pt t y)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht'] with s hs using (hwW s hs).symm
    rw [h2.deriv]
  rw [e1, e2, key]

/-- **No singular part in any direction.** For every test function `φ` of class `C¹` with compact
support in the open slab, and every direction `v`,
`∫ u ∂_v φ dx = - ∫ (∂_v u) φ dx`: the distributional differential of `u` is `grad u`. -/
theorem weak_grad {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hcr : IsCritical ρ u) {φ : (Fin (d + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ openSlab d) (v : Fin (d + 1) → ℝ) :
    Integrable (fun x => pair (grad u x) (split v) * φ x) ∧
      ∫ x, u x * fderiv ℝ φ x v = -∫ x, pair (grad u x) (split v) * φ x := by
  have hw := isGlobal_ext_of_isotone hcr.isotone
  set w := ext u
  -- non-negative test functions
  have pos : ∀ χ : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ →
      tsupport χ ⊆ openSlab d → (∀ x, 0 ≤ χ x) → Integrable (fun x => fderiv ℝ w x v * χ x) ∧
        ∫ x, w x * fderiv ℝ χ x v = -∫ x, fderiv ℝ w x v * χ x := by
    intro χ hχ hc hs h0
    set κ := ‖(split v).2‖ + |(split v).1|
    have hc1 : Causal (split (κ • e₀ d + v)) := by
      have e2 : (split (κ • e₀ d + v)).2 = (split v).2 := by ext i; simp [split]
      have e1 : (split (κ • e₀ d + v)).1 = κ + (split v).1 := by simp [split]
      rw [Causal, e1, e2]; simp only [κ]; linarith [neg_abs_le (split v).1]
    have hc2 : Causal (split (κ • e₀ d - v)) := by
      have e2 : (split (κ • e₀ d - v)).2 = -(split v).2 := by ext i; simp [split]
      have e1 : (split (κ • e₀ d - v)).1 = κ - (split v).1 := by simp [split]
      rw [Causal, e1, e2, norm_neg]; simp only [κ]; linarith [le_abs_self (split v).1]
    have hce : Causal (split (e₀ d)) := by
      have h := causalLE_add_e₀ (0 : Fin (d + 1) → ℝ) zero_le_one
      simpa [CausalLE] using h
    have h1 := pointwise_le_weak hχ hc hw h0 hc1
    have h2 := pointwise_le_weak hχ hc hw h0 hc2
    have h3 := (pointwise_le_weak hχ hc hw h0 hce).1
    have h4 := vertical_weak hb hcr hχ hc hs h0
    have iv : Integrable (fun x => fderiv ℝ w x v * χ x) := by
      refine (h1.1.sub (h3.const_mul κ)).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply, map_add, map_smul, smul_eq_mul]; ring
    have hI : ∀ v, Integrable fun x => w x * fderiv ℝ χ x v := fun v =>
      integrable_mul_test hw (continuous_fderiv_test hχ v) (hc.fderiv_apply (𝕜 := ℝ) _)
    refine ⟨iv, ?_⟩
    have a1 : ∫ x, fderiv ℝ w x (κ • e₀ d + v) * χ x =
        κ * (∫ x, fderiv ℝ w x (e₀ d) * χ x) + ∫ x, fderiv ℝ w x v * χ x := by
      rw [← MeasureTheory.integral_const_mul, ← integral_add (h3.const_mul κ) iv]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [map_add, map_smul, smul_eq_mul]; ring
    have a2 : ∫ x, fderiv ℝ w x (κ • e₀ d - v) * χ x =
        κ * (∫ x, fderiv ℝ w x (e₀ d) * χ x) - ∫ x, fderiv ℝ w x v * χ x := by
      rw [← MeasureTheory.integral_const_mul, ← integral_sub (h3.const_mul κ) iv]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [map_sub, map_smul, smul_eq_mul]; ring
    have a3 : ∫ x, w x * fderiv ℝ χ x (κ • e₀ d + v) =
        κ * (∫ x, w x * fderiv ℝ χ x (e₀ d)) + ∫ x, w x * fderiv ℝ χ x v := by
      rw [← MeasureTheory.integral_const_mul, ← integral_add ((hI _).const_mul κ) (hI _)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [map_add, map_smul, smul_eq_mul]; ring
    have a4 : ∫ x, w x * fderiv ℝ χ x (κ • e₀ d - v) =
        κ * (∫ x, w x * fderiv ℝ χ x (e₀ d)) - ∫ x, w x * fderiv ℝ χ x v := by
      rw [← MeasureTheory.integral_const_mul, ← integral_sub ((hI _).const_mul κ) (hI _)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [map_sub, map_smul, smul_eq_mul]; ring
    have b1 := h1.2; have b2 := h2.2
    rw [a1, a3, h4] at b1
    rw [a2, a4, h4] at b2
    linarith
  -- a non-negative majorant of `φ`
  obtain ⟨K, hK, hK1, hK2⟩ := exists_compact_between hc.isCompact isOpen_openSlab hs
  obtain ⟨f, hf, hf01, hfs, hft⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 1)
    (isOpen_interior (s := K)).isClosed_compl (isClosed_tsupport φ)
    (disjoint_left.2 fun x hx hx' => hx (hK1 hx'))
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hf0 : ∀ x, 0 ≤ f x := fun x => (hf01 (mem_range_self x)).1
  have hfK : Function.support f ⊆ K := fun x hx => by
    by_contra h
    exact hx ((hfs x).1 fun h' => h (interior_subset h'))
  have hsuppf : tsupport f ⊆ K := closure_minimal hfK hK.isClosed
  set χ : (Fin (d + 1) → ℝ) → ℝ := fun x => C * f x
  have hχ : ContDiff ℝ 1 χ := contDiff_const.mul hf
  have hχs : tsupport χ ⊆ K := (tsupport_mul_subset_right (f := fun _ => C) (g := f)).trans hsuppf
  have hχc : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact hK
    ((subset_tsupport _).trans hχs)
  have hφχ : ∀ x, 0 ≤ χ x + φ x := fun x => by
    by_cases hx : x ∈ tsupport φ
    · have := hC x; rw [Real.norm_eq_abs, abs_le] at this
      simp only [χ, (hft x).1 hx]; linarith
    · rw [image_eq_zero_of_notMem_tsupport hx, add_zero]; exact mul_nonneg hC0 (hf0 x)
  have p1 := pos χ hχ hχc (hχs.trans hK2) fun x => mul_nonneg hC0 (hf0 x)
  have hsum : tsupport (fun x => χ x + φ x) ⊆ tsupport χ ∪ tsupport φ := tsupport_add χ φ
  have p2 := pos (fun x => χ x + φ x) (hχ.add hφ) (hχc.add hc)
    (hsum.trans (union_subset (hχs.trans hK2) hs)) hφχ
  have iφ : Integrable fun x => fderiv ℝ w x v * φ x := by
    refine (p2.1.sub p1.1).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hI : ∀ χ : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ →
      Integrable fun x => w x * fderiv ℝ χ x v := fun χ hχ hc =>
    integrable_mul_test hw (continuous_fderiv_test hχ v) (hc.fderiv_apply (𝕜 := ℝ) _)
  have hw' : ∫ x, w x * fderiv ℝ φ x v = -∫ x, fderiv ℝ w x v * φ x := by
    have q1 : ∫ x, w x * fderiv ℝ (fun x => χ x + φ x) x v =
        (∫ x, w x * fderiv ℝ χ x v) + ∫ x, w x * fderiv ℝ φ x v := by
      rw [← integral_add (hI χ hχ hχc) (hI φ hφ hc)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [fderiv_fun_add (hχ.differentiable one_ne_zero x) (hφ.differentiable one_ne_zero x)]
      simp only [_root_.add_apply]; ring
    have q2 : ∫ x, fderiv ℝ w x v * (χ x + φ x) =
        (∫ x, fderiv ℝ w x v * χ x) + ∫ x, fderiv ℝ w x v * φ x := by
      rw [← integral_add p1.1 iφ]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only; ring
    have r1 := p1.2; have r2 := p2.2
    rw [q1, q2] at r2
    linarith
  have eg : (fun x => fderiv ℝ w x v * φ x) = fun x => pair (grad u x) (split v) * φ x := by
    ext x
    by_cases hx : x ∈ openSlab d
    · rw [← grad_ext u hx, ← fderivWithin_eq_pair, fderivWithin_of_mem_nhds (slab_mem_nhds hx)]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h)]; simp
  have eu : (fun x => w x * fderiv ℝ φ x v) = fun x => u x * fderiv ℝ φ x v := by
    ext x
    by_cases hx : x ∈ openSlab d
    · rw [show w x = u x from ext_of_mem u hx]
    · rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
        fun h => hx (hs (tsupport_fderiv_subset ℝ h))]; simp
  rw [eg] at iφ hw'
  rw [eu] at hw'
  exact ⟨iφ, hw'⟩

end EntropicTime.Sobolev
