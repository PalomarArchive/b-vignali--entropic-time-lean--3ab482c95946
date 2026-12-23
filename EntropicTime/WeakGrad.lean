module

public import Mathlib
public import EntropicTime.Sharp

/-!
# The weak differential of an isotone function which is absolutely continuous on lines

The proof of `Sobolev.weak_grad` (`Sobolev6.lean`) uses the density bounds only to know that `u` is
absolutely continuous on almost every vertical line. The two statements below are the same, with this
property as the hypothesis; the proofs are those of `Sobolev6.lean`. They are then applied to the maximizers
of `Cylinder.lean`, whose density may be unbounded.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Sobolev

variable {d : ℕ}

/-- In the vertical direction, the weak derivative is the pointwise one, by the absolute continuity
on the vertical lines. -/
lemma vertical_weak' {u : (Fin (d + 1) → ℝ) → ℝ} (hiso : IsIsotone u)
    (hac : IsAbsContOnLines u) {χ : (Fin (d + 1) → ℝ) → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ openSlab d) (h0 : ∀ x, 0 ≤ χ x) :
    ∫ x, ext u x * fderiv ℝ χ x (e₀ d) = -∫ x, fderiv ℝ (ext u) x (e₀ d) * χ x := by
  have hw := isGlobal_ext_of_isotone hiso
  have hcd : HasCompactSupport fun x => fderiv ℝ χ x (e₀ d) := hc.fderiv_apply (𝕜 := ℝ) _
  have hcausal : Causal (split (e₀ d)) := by
    have h := causalLE_add_e₀ (0 : Fin (d + 1) → ℝ) zero_le_one
    simpa [CausalLE] using h
  have i1 := integrable_mul_test hw (continuous_fderiv_test hχ (e₀ d)) hcd
  have i2 := (pointwise_le_weak hχ hc hw h0 hcausal).1
  rw [integral_fibers i1, integral_fibers i2, ← integral_neg]
  refine integral_congr_ae ?_
  have hd := ae_fiber_of_ae hw.ae_differentiableAt
  filter_upwards [hac, hd] with y hy hdy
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
theorem weak_grad' {u : (Fin (d + 1) → ℝ) → ℝ} (hiso : IsIsotone u)
    (hac : IsAbsContOnLines u) {φ : (Fin (d + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ openSlab d) (v : Fin (d + 1) → ℝ) :
    Integrable (fun x => pair (grad u x) (split v) * φ x) ∧
      ∫ x, u x * fderiv ℝ φ x v = -∫ x, pair (grad u x) (split v) * φ x := by
  have hw := isGlobal_ext_of_isotone hiso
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
    have h4 := vertical_weak' hiso hac hχ hc hs h0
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

/-- An isotone function which is absolutely continuous on almost every vertical line has no singular part:
its pointwise differential is its weak differential. -/
lemma hasWeakGrad_of_absCont {u : (Fin (d + 1) → ℝ) → ℝ} (hiso : IsIsotone u)
    (hac : IsAbsContOnLines u) : HasWeakGrad u :=
  fun _ hφ hc hs v => weak_grad' hiso hac hφ hc hs v

end EntropicTime.Sobolev

namespace EntropicTime.Laminate.Patches

open Sobolev

variable {I : Set ℝ} {c : ℕ → Plane} {r : ℕ → ℝ} {z₀ : Plane} {C : ℕ → Set Mat}
  {h : ℕ → Plane → Plane} (H : Patches I c r z₀ C h)

include H

/-- On the vertical lines that avoid the limit point and the sides of the fundamental domain, the glued
time is Lipschitz between the two faces. -/
lemma absCont_line {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (haz : a ≠ (bg z₀).2) :
    AbsolutelyContinuousOnInterval (fun t => timeFn h (vec (t, a))) 0 1 := by
  have h1 : LocallyLipschitzOn (uIcc (0 : ℝ) 1) fun t => timeFn h (vec (t, a)) := by
    intro t _
    obtain ⟨L, U, hU, hL⟩ := H.timeFn_locally_lipschitz (x := vec (t, a)) ha fun e =>
      haz (congrFun e 1)
    have hv : LipschitzWith 1 fun t : ℝ => vec (t, a) := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
      intro i; fin_cases i
      · exact le_rfl
      · show dist a a ≤ _; rw [dist_self]; exact dist_nonneg
    have hc : ContinuousAt (fun t : ℝ => vec (t, a)) t := hv.continuous.continuousAt
    exact ⟨L * 1, _, mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds hU),
      hL.comp (hv.lipschitzOnWith) fun s hs => hs⟩
  obtain ⟨K, hK⟩ := h1.exists_lipschitzOnWith_of_compact isCompact_uIcc
  exact hK.absolutelyContinuousOnInterval

/-- The glued time is absolutely continuous on almost every vertical line, from `0` to `1`. -/
theorem isAbsContOnLines : IsAbsContOnLines (d := 1) (timeFn h) := by
  have h1 : ∀ᵐ y : Fin 1 → ℝ, y 0 ∉ ⋃ k : ℤ, ({(k : ℝ), k + (bg z₀).2} : Set ℝ) := by
    have h2 : ∀ᵐ t : ℝ, t ∉ ⋃ k : ℤ, ({(k : ℝ), k + (bg z₀).2} : Set ℝ) := by
      refine compl_mem_ae_iff.2 (Set.Countable.measure_zero ?_ _)
      exact countable_iUnion fun k => (toFinite _).countable
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 1 => (volume : Measure ℝ)) 0).ae h2
  filter_upwards [h1, ae_fiber_of_ae (ae_differentiableAt_of_isotone H.isIsotone_timeFn)] with y hy hyd
  set a := Int.fract (y 0) with ha
  have hy1 : a ≠ 0 := fun e => hy (mem_iUnion.2 ⟨⌊y 0⌋, Or.inl (by
    have := Int.floor_add_fract (y 0); rw [← ha, e, add_zero] at this; exact this.symm)⟩)
  have hy2 : a ≠ (bg z₀).2 := fun e => hy (mem_iUnion.2 ⟨⌊y 0⌋, Or.inr (by
    have := Int.floor_add_fract (y 0); rw [← ha, e] at this; exact this.symm)⟩)
  have ha01 : a ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hy1), Int.fract_lt_one _⟩
  set g : ℝ → ℝ := fun t => timeFn h (vec (t, a)) with hg
  have e : ∀ t, timeFn h (pt t y) = g t := fun t => by
    have : wrap (pt t y) = wrap (vec (t, a)) := by
      show (t, Int.fract (y 0)) = (t, Int.fract a)
      rw [ha, Int.fract_fract]
    rw [H.timeFn_eq, this]; rfl
  have hac := H.absCont_line ha01 hy2
  have hg0 : g 0 = 0 := H.timeFn_face (Or.inl rfl)
  have hg1 : g 1 = 1 := H.timeFn_face (Or.inr rfl)
  have hd : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), deriv g t = (grad (timeFn h) (pt t y)).1 := by
    have h01 : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [h01, ae_restrict_of_ae hyd] with t ht htd
    have h3 := (htd ht).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pt t y)
    have h4 : (fun t => timeFn h (pt t y)) = g := funext e
    have h5 : HasDerivAt g (fderiv ℝ (timeFn h) (pt t y) (e₀ 1)) t := by rw [← h4]; exact h3
    rw [h5.deriv]
    show _ = fderivWithin ℝ (timeFn h) (slab 1) (pt t y) (Pi.single 0 1)
    rw [fderivWithin_of_mem_nhds (slab_mem_nhds ht)]; rfl
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
    hac.intervalIntegrable_deriv
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..t, (grad (timeFn h) (pt s y)).1 = g t := by
    intro t ht
    have h3 := (hac.mono (c := 0) (d := t) (by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2)).integral_deriv_eq_sub
    have h3 : ∫ s in (0 : ℝ)..t, deriv g s = g t - g 0 := h3
    rw [hg0, sub_zero] at h3
    rw [← h3]
    refine intervalIntegral.integral_congr_ae ?_
    have h4 := (ae_restrict_iff' measurableSet_Icc).1 hd
    filter_upwards [h4] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    exact (hs ⟨hst.1.le, hst.2.trans ht.2⟩).symm
  refine ⟨hint.congr hd, fun t ht => ?_, ?_⟩
  · rw [hsub t ⟨ht.1.le, ht.2.le⟩]; exact e t
  · rw [hsub 1 (by simp), hg1]

/-- The pointwise differential of the glued time is its weak differential. -/
theorem hasWeakGrad : HasWeakGrad (d := 1) (timeFn h) :=
  hasWeakGrad_of_absCont H.isIsotone_timeFn H.isAbsContOnLines

end EntropicTime.Laminate.Patches
