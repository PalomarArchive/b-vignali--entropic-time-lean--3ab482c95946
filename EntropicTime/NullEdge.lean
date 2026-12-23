module

public import Mathlib
public import EntropicTime.Barrier

/-!
# Comparison with the barriers on the null square

The region is the diamond `0 < u, v < 1`, `u = t - x`, `v = t + x`, of the plane, with a density `ρ > 0`
of class `C¹` up to the boundary and of integral `1`. The entropic time `τ` is *any* maximizer of
`∫ F(dσ) ρ` among all isotone functions, continuous or not, without boundary condition
(`IsEntropicTimeOn`); its existence (Theorem 2.13) is not proved here.

* `le_of_isUpperBarrier`: a strict upper barrier (`IsUpperBarrier`) is above `τ` everywhere. This is
  the comparison of Lemma 14.9 on the whole region. The proof uses the first variation inequality at
  `τ` with the competitor `min (τ, W)`, Fubini in null coordinates, and an integration by parts for
  monotone functions of one variable (`slice_ineq`) in which jumps and singular parts have a sign.
* `two_sided_bound`: if `|∂_u ln ρ|, |∂_v ln ρ| ≤ K`, then
  `G (𝖺₋ (u), 𝖺₋ (v)) ≤ τ ≤ G (𝖺₊ (u), 𝖺₊ (v))` on the whole diamond, `𝖺₊ = expo K`,
  `𝖺₋ = expo (-K)`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Real
open scoped ENNReal

namespace EntropicTime.NullEdge

open EntropicTime.Tilt EntropicTime.Barrier

/-! ## Integration by parts for monotone functions, in one variable -/

/-- Let `f` be monotone on `(0, 1)` with values in `[0, 1]`, `w` a function of class `C¹` with `w ≥ 0`
and `w 1 ≥ 1`, and `g ≥ 0` of class `C¹`. With `φ = (f - w)⁺`, `∫ g φ' ≤ - ∫ φ g'`: the jumps and the
singular part of `f` and the value of `φ` at `0` have the good sign. -/
lemma slice_ineq {f f' w w' g g' : ℝ → ℝ} (hf : MonotoneOn f (Ioo 0 1))
    (h01 : ∀ u ∈ Ioo (0 : ℝ) 1, f u ∈ Icc (0 : ℝ) 1)
    (hw : ContinuousOn w (Icc 0 1)) (hw' : ContinuousOn w' (Icc 0 1))
    (hwd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt w (w' u) u) (hw0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ w u)
    (hw1 : 1 ≤ w 1)
    (hg : ContinuousOn g (Icc 0 1)) (hg' : ContinuousOn g' (Icc 0 1))
    (hgd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' u) u) (hg0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ g u)
    (hne : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), f u ≠ w u)
    (hf' : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), HasDerivAt f (f' u) u) :
    ∫ u in Ioo (0 : ℝ) 1, {u | w u < f u}.indicator (fun u => g u * (f' u - w' u)) u ≤
      -∫ u in Ioo (0 : ℝ) 1, max (f u - w u) 0 * g' u := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hw'
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨C₃, hC₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'
  simp only [Real.norm_eq_abs] at hC₁ hC₂ hC₃
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have p1 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0 h0)
  have p2 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0 h0)
  have p3 : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0 h0)
  set φ : ℝ → ℝ := fun u => max (f u - w u) 0 with hφ
  set C := C₂ * C₁ + C₃ with hC
  have hC0 : 0 ≤ C := by positivity
  -- Lipschitz bounds
  have lip : ∀ (a a' : ℝ → ℝ) (c : ℝ), (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt a (a' u) u) →
      (∀ u ∈ Icc (0 : ℝ) 1, |a' u| ≤ c) → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, s ≤ t →
      |a t - a s| ≤ c * (t - s) := fun a a' c ha hc s hs t ht hst => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := a) (f' := a') (s := Ioo 0 1)
      (C := c) (fun x hx => (ha x hx).hasDerivWithinAt) (fun x hx => hc x (hsub hx))
      (convex_Ioo 0 1) hs ht
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at this
  have hφ0 : ∀ u, 0 ≤ φ u := fun u => le_max_right _ _
  have hφ1 : ∀ u ∈ Ioo (0 : ℝ) 1, φ u ≤ 1 := fun u hu =>
    max_le (by linarith [(h01 u hu).2, hw0 u hu]) zero_le_one
  set ψ : ℝ → ℝ := fun u => g u * φ u + C * u with hψ
  have hψm : MonotoneOn ψ (Ioo 0 1) := by
    intro s hs t ht hst
    have h1 := (abs_le.1 (lip w w' C₁ hwd hC₁ s hs t ht hst)).2
    have h2 := (abs_le.1 (lip g g' C₃ hgd hC₃ s hs t ht hst)).1
    have h3 := hf hs ht hst
    have h4 : φ s - C₁ * (t - s) ≤ φ t := by
      simp only [hφ]
      rcases le_total (f s - w s) 0 with h | h
      · rw [max_eq_right h]
        have := mul_nonneg p1 (sub_nonneg.2 hst)
        exact le_trans (by linarith) (le_max_right _ _)
      · rw [max_eq_left h]
        exact le_trans (by linarith) (le_max_left _ _)
    have h5 : g t ≤ C₂ := (le_abs_self _).trans (hC₂ t (hsub ht))
    have h6 := mul_le_mul_of_nonneg_left h4 (hg0 t ht)
    have h7 := mul_le_mul_of_nonneg_left h2 (hφ0 s)
    have h8 := mul_le_mul_of_nonneg_right h5 (mul_nonneg p1 (sub_nonneg.2 hst))
    have h9 := mul_le_mul_of_nonneg_right (hφ1 s hs) (mul_nonneg p3 (sub_nonneg.2 hst))
    simp only [hψ, hC]
    nlinarith
  have hψb : ∀ u ∈ Ioo (0 : ℝ) 1, ψ u ∈ Icc 0 C := by
    intro u hu
    refine ⟨add_nonneg (mul_nonneg (hg0 u hu) (hφ0 u)) (mul_nonneg hC0 hu.1.le), ?_⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hcw : ContinuousWithinAt w (Icc 0 1) 1 := hw 1 ⟨zero_le_one, le_rfl⟩
    have h1 : ∀ᶠ y in 𝓝[<] (1 : ℝ), 1 - ε / (C₂ + 1) < w y := by
      have h2 : Tendsto w (𝓝[Ioo 0 1] 1) (𝓝 (w 1)) := hcw.mono hsub
      rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one] at h2
      exact h2.eventually (lt_mem_nhds (by
        have : 0 < ε / (C₂ + 1) := by positivity
        linarith))
    have h2 : ∀ᶠ y in 𝓝[<] (1 : ℝ), y ∈ Ioo u 1 := Ioo_mem_nhdsLT hu.2
    obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
    have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hy2.1, hy2.2⟩
    have h3 := hψm hu hy hy2.1.le
    have h4 : φ y ≤ ε / (C₂ + 1) := max_le (by linarith [(h01 y hy).2]) (by positivity)
    have h5 : g y * φ y ≤ ε := by
      calc g y * φ y ≤ C₂ * (ε / (C₂ + 1)) :=
            mul_le_mul ((le_abs_self _).trans (hC₂ y (hsub hy))) h4 (hφ0 y) p2
        _ ≤ (C₂ + 1) * (ε / (C₂ + 1)) := by gcongr; linarith
        _ = ε := by field_simp
    have h6 : C * y ≤ C := mul_le_of_le_one_right hC0 hy.2.le
    simp only [hψ] at h3 ⊢
    linarith
  have hmass := lintegral_deriv_le hψm hψb
  -- the derivative of `ψ`
  set k : ℝ → ℝ := {u | w u < f u}.indicator (fun u => g u * (f' u - w' u)) with hk
  have hdψ : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), HasDerivAt ψ (φ u * g' u + k u + C) u := by
    filter_upwards [hne, hf', ae_restrict_mem measurableSet_Ioo] with u h1 h2 hu
    have h3 : HasDerivAt φ ({u | w u < f u}.indicator (fun u => f' u - w' u) u) u := by
      have h4 := h2.fun_sub (hwd u hu)
      rcases lt_or_gt_of_ne h1 with h | h
      · rw [indicator_of_notMem (by simpa using h.le)]
        refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [h4.continuousAt.eventually (gt_mem_nhds (show f u - w u < 0 by linarith))]
          with y hy using max_eq_right hy.le
      · rw [indicator_of_mem (by simpa using h)]
        refine h4.congr_of_eventuallyEq ?_
        filter_upwards [h4.continuousAt.eventually (lt_mem_nhds (show 0 < f u - w u by linarith))]
          with y hy using max_eq_left hy.le
    refine (((hgd u hu).fun_mul h3).fun_add ((hasDerivAt_id u).const_mul C)).congr_deriv ?_
    by_cases h : w u < f u
    · simp only [hk]
      rw [indicator_of_mem (by simpa using h), indicator_of_mem (by simpa using h)]; ring
    · simp only [hk]
      rw [indicator_of_notMem (by simpa using h), indicator_of_notMem (by simpa using h)]; ring
  have hnn : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 ≤ deriv ψ u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have := hψm.derivWithin_nonneg (x := u)
    rwa [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hu)] at this
  have hfin : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (deriv ψ u) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass
  have hiψ : IntegrableOn (deriv ψ) (Ioo 0 1) :=
    ⟨(measurable_deriv ψ).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal hnn]; exact hfin.lt_top⟩
  have hint : ∫ u in Ioo (0 : ℝ) 1, deriv ψ u ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn (measurable_deriv ψ).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hC0 ?_
    simpa using hmass
  -- integrability of `φ g'`
  have hφm : AEMeasurable φ (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hf).sub
      ((hw.mono hsub).aemeasurable measurableSet_Ioo)).max aemeasurable_const
  have hi1 : IntegrableOn (fun u => φ u * g' u) (Ioo 0 1) := by
    refine Integrable.of_bound
      (hφm.mul ((hg'.mono hsub).aemeasurable measurableSet_Ioo)).aestronglyMeasurable C₃ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 u)]
    calc φ u * |g' u| ≤ 1 * C₃ := mul_le_mul (hφ1 u hu) (hC₃ u (hsub hu)) (abs_nonneg _) zero_le_one
      _ = C₃ := one_mul _
  have hic : IntegrableOn (fun _ : ℝ => C) (Ioo 0 1) := by simp
  have hka : k =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun u => deriv ψ u - φ u * g' u - C := by
    filter_upwards [hdψ] with u hu
    rw [hu.deriv]; ring
  have e1 : ∫ u in Ioo (0 : ℝ) 1, (deriv ψ u - φ u * g' u - C) =
      (∫ u in Ioo (0 : ℝ) 1, deriv ψ u) - (∫ u in Ioo (0 : ℝ) 1, φ u * g' u) - C := by
    rw [integral_sub (f := fun u => deriv ψ u - φ u * g' u) (hiψ.sub hi1) hic, integral_sub hiψ hi1]
    simp
  rw [integral_congr_ae hka, e1]
  linarith

/-- The open unit square. -/
def Q : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

/-- The closed unit square. -/
def Qc : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

lemma Q_subset : Q ⊆ Qc := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

lemma measurableSet_Q : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo

lemma volume_Q : (volume.restrict Q : Measure (ℝ × ℝ)) =
    (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [Measure.prod_restrict]; rfl

instance : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
instance : IsProbabilityMeasure (volume.restrict Q : Measure (ℝ × ℝ)) := by
  rw [volume_Q]; infer_instance

lemma ae_Q {P : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂(volume.restrict Q), P z) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)), P (u, v) := by
  rw [volume_Q] at h; exact Measure.ae_ae_of_ae_prod h

/-- The integral of a partial derivative of a function that is monotone in the second variable. -/
lemma lintegral_partial_le {t T : ℝ × ℝ → ℝ}
    (ht : ∀ u ∈ Ioo (0 : ℝ) 1, MonotoneOn (fun v => t (u, v)) (Ioo 0 1))
    (h01 : ∀ z ∈ Q, t z ∈ Icc (0 : ℝ) 1) (hTm : Measurable T)
    (hT : ∀ᵐ z ∂(volume.restrict Q), HasDerivAt (fun v => t (z.1, v)) (T z) z.2 ∨ T z = 0) :
    ∫⁻ z in Q, ENNReal.ofReal (T z) ≤ 1 := by
  rw [volume_Q, lintegral_prod _ hTm.ennreal_ofReal.aemeasurable]
  calc _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, 1 := ?_
    _ = 1 := by simp
  refine lintegral_mono_ae ?_
  filter_upwards [ae_Q hT, ae_restrict_mem measurableSet_Ioo] with u h1 hu
  refine le_trans (lintegral_mono_ae ?_) (lintegral_deriv_le_one (ht u hu)
    fun v hv => h01 (u, v) ⟨hu, hv⟩)
  filter_upwards [h1] with v hv
  rcases hv with hv | hv
  · exact (congrArg ENNReal.ofReal hv.deriv.symm).le
  · simp only [hv, ENNReal.ofReal_zero, zero_le]

/-- The inequality `slice_ineq`, integrated over the square. -/
lemma square_ineq {t T w w' g g' : ℝ × ℝ → ℝ}
    (ht : ∀ u ∈ Ioo (0 : ℝ) 1, MonotoneOn (fun v => t (u, v)) (Ioo 0 1))
    (h01 : ∀ z ∈ Q, t z ∈ Icc (0 : ℝ) 1) (htm : AEMeasurable t (volume.restrict Q))
    (hTm : Measurable T) (hT : ∀ᵐ z ∂(volume.restrict Q), HasDerivAt (fun v => t (z.1, v)) (T z) z.2)
    (hT0 : ∀ᵐ z ∂(volume.restrict Q), 0 ≤ T z)
    (hw : ContinuousOn w Qc) (hw' : ContinuousOn w' Qc)
    (hwd : ∀ z ∈ Q, HasDerivAt (fun v => w (z.1, v)) (w' z) z.2) (hw0 : ∀ z ∈ Q, 0 ≤ w z)
    (hw1 : ∀ u ∈ Ioo (0 : ℝ) 1, 1 ≤ w (u, 1))
    (hg : ContinuousOn g Qc) (hg' : ContinuousOn g' Qc)
    (hgd : ∀ z ∈ Q, HasDerivAt (fun v => g (z.1, v)) (g' z) z.2) (hg0 : ∀ z ∈ Q, 0 ≤ g z)
    (hne : ∀ᵐ z ∂(volume.restrict Q), t z ≠ w z) :
    IntegrableOn ({z | w z < t z}.indicator fun z => g z * (T z - w' z)) Q ∧
    IntegrableOn (fun z => max (t z - w z) 0 * g' z) Q ∧
    ∫ z in Q, {z | w z < t z}.indicator (fun z => g z * (T z - w' z)) z ≤
      -∫ z in Q, max (t z - w z) 0 * g' z := by
  have hQc : IsCompact Qc := isCompact_Icc.prod isCompact_Icc
  have am : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f Qc → AEStronglyMeasurable f (volume.restrict Q) :=
    fun hf => (hf.mono Q_subset).aestronglyMeasurable measurableSet_Q
  have bd : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f Qc → ∃ C, ∀ᵐ z ∂(volume.restrict Q), ‖f z‖ ≤ C :=
    fun hf => by
      obtain ⟨C, hC⟩ := hQc.exists_bound_of_continuousOn hf
      exact ⟨C, (ae_restrict_mem measurableSet_Q).mono fun z hz => hC z (Q_subset hz)⟩
  have hTi : IntegrableOn T Q := ⟨hTm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal hT0]
    exact (lintegral_partial_le ht h01 hTm (hT.mono fun _ => Or.inl)).trans_lt ENNReal.one_lt_top⟩
  have hw'i : IntegrableOn w' Q := by
    obtain ⟨C, hC⟩ := bd hw'
    exact Integrable.of_bound (am hw') C hC
  have hE : NullMeasurableSet {z | w z < t z} (volume.restrict Q) :=
    nullMeasurableSet_lt (am hw).aemeasurable htm
  have hi1 : IntegrableOn ({z | w z < t z}.indicator fun z => g z * (T z - w' z)) Q := by
    obtain ⟨C, hC⟩ := bd hg
    exact ((hTi.sub hw'i).bdd_mul (am hg) hC).indicator₀ hE
  have hi2 : IntegrableOn (fun z => max (t z - w z) 0 * g' z) Q := by
    obtain ⟨C, hC⟩ := bd hg'
    refine Integrable.mul_bdd (c := C) ?_ (am hg') hC
    refine Integrable.of_bound ((htm.sub (am hw).aemeasurable).max
      aemeasurable_const).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Q] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [(h01 z hz).2, hw0 z hz]) zero_le_one
  refine ⟨hi1, hi2, ?_⟩
  rw [IntegrableOn, volume_Q] at hi1 hi2
  rw [volume_Q, integral_prod _ hi1, integral_prod _ hi2, ← integral_neg]
  refine integral_mono_ae hi1.integral_prod_left hi2.integral_prod_left.neg ?_
  filter_upwards [ae_Q hne, ae_Q hT, ae_restrict_mem measurableSet_Ioo] with u h1 h2 hu
  have hm : MapsTo (fun v : ℝ => (u, v)) (Icc 0 1) Qc := fun v hv => ⟨Ioo_subset_Icc_self hu, hv⟩
  have hc : ContinuousOn (fun v : ℝ => (u, v)) (Icc 0 1) := by fun_prop
  exact slice_ineq (f := fun v => t (u, v)) (f' := fun v => T (u, v)) (w := fun v => w (u, v))
    (w' := fun v => w' (u, v)) (g := fun v => g (u, v)) (g' := fun v => g' (u, v))
    (ht u hu) (fun v hv => h01 _ ⟨hu, hv⟩) (hw.comp hc hm) (hw'.comp hc hm)
    (fun v hv => hwd (u, v) ⟨hu, hv⟩) (fun v hv => hw0 (u, v) ⟨hu, hv⟩) (hw1 u hu)
    (hg.comp hc hm) (hg'.comp hc hm) (fun v hv => hgd (u, v) ⟨hu, hv⟩)
    (fun v hv => hg0 (u, v) ⟨hu, hv⟩) h1 h2

/-! ## The diamond in null coordinates -/

/-- The closed diamond `0 ≤ u, v ≤ 1`. -/
def closedDiamond : Set (Fin 2 → ℝ) := {x | x 0 - x 1 ∈ Icc (0 : ℝ) 1 ∧ x 0 + x 1 ∈ Icc (0 : ℝ) 1}

/-- The measure `ρ dx` on the diamond. -/
noncomputable def dmass (ρ : (Fin 2 → ℝ) → ℝ) : Measure (Fin 2 → ℝ) :=
  (volume.restrict diamond).withDensity fun x => ENNReal.ofReal (ρ x)

/-- `τ` is an *entropic time* of the region `R` for the measure `μ`: it maximizes `∫ F(dσ) dμ` among
all isotone functions `σ` on `R` with values in `[0, 1]`, continuous or not. No boundary value is
prescribed. -/
structure IsEntropicTimeOn {d : ℕ} (R : Set (Fin (d + 1) → ℝ)) (μ : Measure (Fin (d + 1) → ℝ))
    (τ : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  isotone : IsIsotoneOn R τ
  maximal : ∀ σ, IsIsotoneOn R σ → entropy μ (dGrad σ) ≤ entropy μ (dGrad τ)

lemma diamond_subset : diamond ⊆ closedDiamond := fun _ hx =>
  ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩

lemma pt_mem_closed {z : ℝ × ℝ} : pt z ∈ closedDiamond ↔ z ∈ Qc := by
  rw [closedDiamond, mem_ofPred_eq, pt_sub, pt_add]; rfl

lemma pt_mem' {z : ℝ × ℝ} : pt z ∈ diamond ↔ z ∈ Q := pt_mem

lemma isCompact_closedDiamond : IsCompact closedDiamond := by
  have : closedDiamond = pt '' Qc := by
    ext x
    refine ⟨fun hx => ⟨(x 0 - x 1, x 0 + x 1), hx, pt_null x⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact pt_mem_closed.2 hz
  rw [this]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_pt

lemma measurableEmbedding_pt : MeasurableEmbedding pt :=
  continuous_pt.measurableEmbedding fun z z' h => by
    have h1 := pt_sub z
    have h2 := pt_add z
    rw [h, pt_sub] at h1
    rw [h, pt_add] at h2
    exact Prod.ext h1.symm h2.symm

lemma ae_diamond_iff {P : (Fin 2 → ℝ) → Prop} :
    (∀ᵐ x ∂(volume.restrict diamond), P x) ↔ ∀ᵐ z ∂(volume.restrict Q), P (pt z) := by
  have h1 : (∀ᵐ x ∂(volume.restrict diamond), P x) ↔ ∀ᵐ x ∂unif, P x := by
    rw [unif, ae_iff, ae_iff, smul_apply]; simp
  rw [h1, ← map_pt_restrict, measurableEmbedding_pt.ae_map_iff]; rfl

lemma integral_diamond (f : (Fin 2 → ℝ) → ℝ) :
    ∫ x in diamond, f x = 1 / 2 * ∫ z in Q, f (pt z) := by
  have h := measurableEmbedding_pt.integral_map (μ := volume.restrict Q) f
  have h2 : (volume.restrict Q : Measure (ℝ × ℝ)).map pt = unif := map_pt_restrict
  rw [h2, unif, integral_smul_measure] at h
  rw [← h]; simp

lemma integrableOn_diamond {f : (Fin 2 → ℝ) → ℝ} :
    IntegrableOn f diamond ↔ IntegrableOn (fun z => f (pt z)) Q := by
  have h : Integrable f ((volume.restrict Q : Measure (ℝ × ℝ)).map pt) ↔
      Integrable (f ∘ pt) (volume.restrict Q) := measurableEmbedding_pt.integrable_map_iff
  have h2 : (volume.restrict Q : Measure (ℝ × ℝ)).map pt = unif := map_pt_restrict
  rw [h2, unif, integrable_smul_measure (by simp) (by simp)] at h
  exact h

lemma lintegral_diamond (f : (Fin 2 → ℝ) → ℝ≥0∞) :
    ∫⁻ x in diamond, f x ≤ ∫⁻ z in Q, f (pt z) := by
  have h := measurableEmbedding_pt.lintegral_map (μ := volume.restrict Q) f
  have h2 : (volume.restrict Q : Measure (ℝ × ℝ)).map pt = unif := map_pt_restrict
  rw [h2, unif, lintegral_smul_measure] at h
  rw [← h, two_smul]; exact le_self_add

lemma hasDerivAt_pt_u {f : (Fin 2 → ℝ) → ℝ} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f (pt z)) :
    HasDerivAt (fun u => f (pt (u, z.2))) (D nullU f (pt z)) z.1 := by
  have h : HasDerivAt (fun u => pt (u, z.2)) nullU z.1 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (((hasDerivAt_id z.1).add_const z.2).div_const 2).congr_deriv (by simp [nullU])
    · exact (((hasDerivAt_id z.1).const_sub z.2).div_const 2).congr_deriv (by simp [nullU]; ring)
  exact hf.hasFDerivAt.comp_hasDerivAt z.1 h

lemma hasDerivAt_pt_v {f : (Fin 2 → ℝ) → ℝ} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f (pt z)) :
    HasDerivAt (fun v => f (pt (z.1, v))) (D nullV f (pt z)) z.2 := by
  have h : HasDerivAt (fun v => pt (z.1, v)) nullV z.2 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (((hasDerivAt_id z.2).const_add z.1).div_const 2).congr_deriv (by simp [nullV])
    · exact (((hasDerivAt_id z.2).sub_const z.1).div_const 2).congr_deriv (by simp [nullV])
  exact hf.hasFDerivAt.comp_hasDerivAt z.2 h

lemma measurable_D (e : Fin 2 → ℝ) (f : (Fin 2 → ℝ) → ℝ) : Measurable (D e f) :=
  measurable_fderiv_apply_const ℝ f e

lemma D_of_not_differentiableAt {e : Fin 2 → ℝ} {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (h : ¬ DifferentiableAt ℝ f x) : D e f x = 0 := by
  rw [D, fderiv_zero_of_not_differentiableAt h]; rfl

lemma mono_u {τ : (Fin 2 → ℝ) → ℝ} (hτ : IsIsotoneOn (d := 1) diamond τ) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) : MonotoneOn (fun u => τ (pt (u, v))) (Ioo 0 1) :=
  fun u hu u' hu' h => hτ.isotone _ (pt_mem.2 ⟨hu, hv⟩) _ (pt_mem.2 ⟨hu', hv⟩)
    (causalLE_iff.2 (by simpa only [pt_sub, pt_add] using ⟨h, le_rfl⟩))

lemma mono_v {τ : (Fin 2 → ℝ) → ℝ} (hτ : IsIsotoneOn (d := 1) diamond τ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : MonotoneOn (fun v => τ (pt (u, v))) (Ioo 0 1) :=
  fun v hv v' hv' h => hτ.isotone _ (pt_mem.2 ⟨hu, hv⟩) _ (pt_mem.2 ⟨hu, hv'⟩)
    (causalLE_iff.2 (by simpa only [pt_sub, pt_add] using ⟨le_rfl, h⟩))

lemma swap_Q : MeasurePreserving Prod.swap (volume.restrict Q : Measure (ℝ × ℝ))
    (volume.restrict Q) := by
  rw [volume_Q]; exact Measure.measurePreserving_swap

lemma integral_swap_Q (f : ℝ × ℝ → ℝ) : ∫ z in Q, f z.swap = ∫ z in Q, f z :=
  swap_Q.integral_comp MeasurableEquiv.prodComm.measurableEmbedding f

/-- The two null derivatives of an isotone function have integrals at most `1` over the square. -/
lemma lintegral_D_le {τ : (Fin 2 → ℝ) → ℝ} (hτ : IsIsotoneOn (d := 1) diamond τ) :
    ∫⁻ z in Q, ENNReal.ofReal (D nullU τ (pt z)) ≤ 1 ∧
    ∫⁻ z in Q, ENNReal.ofReal (D nullV τ (pt z)) ≤ 1 := by
  have h01 : ∀ z ∈ Q, τ (pt z) ∈ Icc (0 : ℝ) 1 := fun z hz => hτ.mem_Icc _ (pt_mem.2 hz)
  constructor
  · have h1 := lintegral_partial_le (t := fun z => τ (pt z.swap)) (T := fun z => D nullU τ (pt z.swap))
      (fun u hu => mono_u hτ hu) (fun z hz => h01 _ ⟨hz.2, hz.1⟩)
      ((measurable_D _ _).comp (continuous_pt.measurable.comp measurable_swap))
      (Eventually.of_forall fun z => by
        by_cases hd : DifferentiableAt ℝ τ (pt z.swap)
        · exact Or.inl (hasDerivAt_pt_u hd)
        · exact Or.inr (D_of_not_differentiableAt hd))
    refine le_trans (le_of_eq ?_) h1
    exact (swap_Q.lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding
      fun z => ENNReal.ofReal (D nullU τ (pt z))).symm
  · exact lintegral_partial_le (t := fun z => τ (pt z)) (T := fun z => D nullV τ (pt z))
      (fun u hu => mono_v hτ hu) h01 ((measurable_D _ _).comp continuous_pt.measurable)
      (Eventually.of_forall fun z => by
        by_cases hd : DifferentiableAt ℝ τ (pt z)
        · exact Or.inl (hasDerivAt_pt_v hd)
        · exact Or.inr (D_of_not_differentiableAt hd))

/-! ## The entropic time of a density on the diamond -/

section Density
variable {ρ : (Fin 2 → ℝ) → ℝ}

lemma aem_density (hρ : ContinuousOn ρ closedDiamond) :
    AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (volume.restrict diamond) :=
  ((hρ.mono diamond_subset).aemeasurable isOpen_diamond.measurableSet).ennreal_ofReal

lemma dmass_ac (ρ : (Fin 2 → ℝ) → ℝ) : dmass ρ ≪ volume.restrict diamond :=
  withDensity_absolutelyContinuous _ _

lemma isProbabilityMeasure_dmass (hρ : ContinuousOn ρ closedDiamond)
    (hρ0 : ∀ x ∈ closedDiamond, 0 < ρ x) (hρ1 : ∫ x in diamond, ρ x = 1) :
    IsProbabilityMeasure (dmass ρ) := by
  refine ⟨?_⟩
  have hi : IntegrableOn ρ diamond :=
    (hρ.integrableOn_compact isCompact_closedDiamond).mono_set diamond_subset
  rw [dmass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi ?_, hρ1, ENNReal.ofReal_one]
  exact (ae_restrict_mem isOpen_diamond.measurableSet).mono fun x hx => (hρ0 x (diamond_subset hx)).le

lemma integral_dmass (hρ : ContinuousOn ρ closedDiamond) (hρ0 : ∀ x ∈ closedDiamond, 0 < ρ x)
    (f : (Fin 2 → ℝ) → ℝ) :
    ∫ x, f x ∂(dmass ρ) = 1 / 2 * ∫ z in Q, ρ (pt z) * f (pt z) := by
  rw [dmass, integral_withDensity_eq_integral_toReal_smul₀ (aem_density hρ)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top), ← integral_diamond fun x => ρ x * f x]
  refine integral_congr_ae ((ae_restrict_mem isOpen_diamond.measurableSet).mono fun x hx => ?_)
  simp only [ENNReal.toReal_ofReal (hρ0 x (diamond_subset hx)).le, smul_eq_mul]

lemma integrable_dmass (hρ : ContinuousOn ρ closedDiamond) (hρ0 : ∀ x ∈ closedDiamond, 0 < ρ x)
    {f : (Fin 2 → ℝ) → ℝ} (hf : Integrable f (dmass ρ)) :
    IntegrableOn (fun z => ρ (pt z) * f (pt z)) Q := by
  rw [dmass, integrable_withDensity_iff_integrable_smul₀' (aem_density hρ)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at hf
  have h : IntegrableOn (fun x => ρ x * f x) diamond → _ := integrableOn_diamond.1
  refine h (hf.congr ?_)
  refine (ae_restrict_mem isOpen_diamond.measurableSet).mono fun x hx => ?_
  simp only [ENNReal.toReal_ofReal (hρ0 x (diamond_subset hx)).le, smul_eq_mul]

/-- The entropic time has a timelike differential almost everywhere, and finite entropy. -/
lemma IsEntropicTimeOn.regular (hρ : ContinuousOn ρ closedDiamond)
    (hρ0 : ∀ x ∈ closedDiamond, 0 < ρ x) (hρ1 : ∫ x in diamond, ρ x = 1)
    {τ : (Fin 2 → ℝ) → ℝ} (hτ : IsEntropicTimeOn (d := 1) diamond (dmass ρ) τ) :
    (∀ᵐ x ∂(dmass ρ), Timelike (dGrad (d := 1) τ x)) ∧
      Integrable (fun x => 1 / 2 * log (q (dGrad (d := 1) τ x))) (dmass ρ) := by
  have := isProbabilityMeasure_dmass hρ hρ0 hρ1
  have hm := measurable_dGrad (d := 1) τ
  refine of_entropy_ne_bot hm.aestronglyMeasurable ?_ ?_
  · -- `F p ≤ p₀`, and the integral of `∂_t τ` is finite
    have h1 : ∀ x, (F (dGrad (d := 1) τ x)).toENNReal ≤ ENNReal.ofReal (dGrad (d := 1) τ x).1 := by
      intro x
      by_cases hT : Timelike (dGrad (d := 1) τ x)
      · rw [F_of_timelike hT, EReal.real_coe_toENNReal]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 := hT.fst_pos
        have h3 : log (q (dGrad (d := 1) τ x)) ≤ log ((dGrad (d := 1) τ x).1 ^ 2) :=
          Real.log_le_log hT.q_pos (by unfold q; nlinarith [sq_nonneg ‖(dGrad (d := 1) τ x).2‖])
        rw [Real.log_pow] at h3
        push_cast at h3
        have h4 := Real.log_le_sub_one_of_pos h2
        linarith
      · simp [F_of_not_timelike hT]
    obtain ⟨M, hM⟩ := isCompact_closedDiamond.exists_bound_of_continuousOn hρ
    refine ne_top_of_le_ne_top ?_ (lintegral_mono h1)
    have hm1 : AEMeasurable (fun x => ENNReal.ofReal (dGrad (d := 1) τ x).1)
      (volume.restrict diamond) := hm.fst.ennreal_ofReal.aemeasurable
    rw [dmass, lintegral_withDensity_eq_lintegral_mul₀ (aem_density hρ) hm1]
    have h2 : ∫⁻ x in diamond, ENNReal.ofReal (dGrad (d := 1) τ x).1 ≤ 2 := by
      refine (lintegral_diamond _).trans ?_
      calc _ ≤ ∫⁻ z in Q, (ENNReal.ofReal (D nullU τ (pt z)) + ENNReal.ofReal (D nullV τ (pt z))) :=
            lintegral_mono fun z => by rw [dGrad_eq_D]; exact ENNReal.ofReal_add_le
        _ = (∫⁻ z in Q, ENNReal.ofReal (D nullU τ (pt z))) +
            ∫⁻ z in Q, ENNReal.ofReal (D nullV τ (pt z)) :=
            lintegral_add_left ((measurable_D _ _).comp continuous_pt.measurable).ennreal_ofReal _
        _ ≤ 1 + 1 := add_le_add (lintegral_D_le hτ.isotone).1 (lintegral_D_le hτ.isotone).2
        _ = 2 := by norm_num
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal M * 2) (by finiteness) ?_
    calc _ ≤ ∫⁻ x in diamond, ENNReal.ofReal M * ENNReal.ofReal (dGrad (d := 1) τ x).1 := by
          refine lintegral_mono_ae ((ae_restrict_mem isOpen_diamond.measurableSet).mono fun x hx => ?_)
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
            ((le_abs_self _).trans (hM x (diamond_subset hx)))) _
      _ = ENNReal.ofReal M * ∫⁻ x in diamond, ENNReal.ofReal (dGrad (d := 1) τ x).1 :=
          lintegral_const_mul _ hm.fst.ennreal_ofReal
      _ ≤ _ := by gcongr
  · -- comparison with the time coordinate, whose entropy is zero
    have h1 : IsIsotoneOn (d := 1) diamond fun x => x 0 := by
      refine ⟨fun x hx => ⟨by linarith [hx.1.1, hx.2.1], by linarith [hx.1.2, hx.2.2]⟩, ?_⟩
      intro x _ y _ h
      have := causalLE_iff.1 h
      show x 0 ≤ y 0
      linarith [this.1, this.2]
    have h2 : ∀ x, dGrad (d := 1) (fun x => x 0) x = (1, 0) := fun x => by
      have : HasFDerivAt (fun x : Fin 2 → ℝ => x 0) ((1 / 2 : ℝ) • duL + (1 / 2 : ℝ) • dvL) x := by
        have h3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt (x := x)
        refine h3.congr_fderiv ?_
        ext y; simp; ring
      rw [dGrad_of_null this]
      refine Prod.ext (by norm_num) ?_
      ext i; simp
    have h3 := hτ.maximal _ h1
    have h4 : entropy (dmass ρ) (dGrad (d := 1) fun x => x 0) = 0 := by
      have e : (dGrad (d := 1) fun x => x 0) = fun _ => (1, 0) := funext h2
      rw [e, entropy_eq_integral (Eventually.of_forall fun _ => by simp [Timelike])] <;>
        simp [q]
    rw [h4] at h3
    exact ne_of_gt ((EReal.bot_lt_zero).trans_le h3)

end Density

/-! ## Comparison with a barrier -/

section Comparison
variable {ρ : (Fin 2 → ℝ) → ℝ}

/-- `W` is a *strict upper barrier* for the density `ρ`: it is of class `C²` near the closed diamond with
`∂_u W, ∂_v W > 0`, `div (ρ A(dW)) > 0` in the diamond, `W ≥ 0`, and `W ≥ 1` on the two future edges
`u = 1`, `v = 1`. -/
structure IsUpperBarrier (ρ W : (Fin 2 → ℝ) → ℝ) (N : Set (Fin 2 → ℝ)) : Prop where
  isOpen : IsOpen N
  subset : closedDiamond ⊆ N
  smooth : ContDiffOn ℝ 2 W N
  pos_u : ∀ x ∈ N, 0 < D nullU W x
  pos_v : ∀ x ∈ N, 0 < D nullV W x
  div_pos : ∀ x ∈ diamond, 0 < divCurrent ρ W x
  nonneg : ∀ x ∈ diamond, 0 ≤ W x
  future : ∀ x ∈ closedDiamond, x 0 - x 1 = 1 ∨ x 0 + x 1 = 1 → 1 ≤ W x

/-- A function with positive null derivatives is isotone on the diamond. -/
lemma isotone_of_D_pos {W : (Fin 2 → ℝ) → ℝ} (hd : ∀ x ∈ diamond, DifferentiableAt ℝ W x)
    (h₁ : ∀ x ∈ diamond, 0 < D nullU W x) (h₂ : ∀ x ∈ diamond, 0 < D nullV W x)
    {x y : Fin 2 → ℝ} (hx : x ∈ diamond) (hy : y ∈ diamond) (h : CausalLE (d := 1) x y) :
    W x ≤ W y := by
  have h' := causalLE_iff.1 h
  have hu : ∀ v ∈ Ioo (0 : ℝ) 1, MonotoneOn (fun u => W (pt (u, v))) (Ioo 0 1) := fun v hv => by
    have hder : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun u => W (pt (u, v))) _ u := fun u hu =>
      hasDerivAt_pt_u (z := (u, v)) (hd _ (pt_mem.2 ⟨hu, hv⟩))
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun u hu => (hder u hu).continuousAt.continuousWithinAt)
      (fun u hu => ?_) fun u hu => ?_
    · rw [interior_Ioo] at hu
      exact (hder u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hu
      rw [(hder u hu).deriv]; exact (h₁ _ (pt_mem.2 ⟨hu, hv⟩)).le
  have hv : ∀ u ∈ Ioo (0 : ℝ) 1, MonotoneOn (fun v => W (pt (u, v))) (Ioo 0 1) := fun u hu => by
    have hder : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun v => W (pt (u, v))) _ v := fun v hv =>
      hasDerivAt_pt_v (z := (u, v)) (hd _ (pt_mem.2 ⟨hu, hv⟩))
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun u hu => (hder u hu).continuousAt.continuousWithinAt)
      (fun u hu => ?_) fun v hv => ?_
    · rw [interior_Ioo] at hu
      exact (hder u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hv
      rw [(hder v hv).deriv]; exact (h₂ _ (pt_mem.2 ⟨hu, hv⟩)).le
  calc W x = W (pt (x 0 - x 1, x 0 + x 1)) := by rw [pt_null]
    _ ≤ W (pt (y 0 - y 1, x 0 + x 1)) := hu _ hx.2 hx.1 hy.1 h'.1
    _ ≤ W (pt (y 0 - y 1, y 0 + y 1)) := hv _ hy.1 hx.2 hy.2 h'.2
    _ = W y := by rw [pt_null]

/-- The value of `dσ` on `A(dτ)`, in null derivatives. -/
lemma pair_null {σ τ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (h₁ : D nullU τ x ≠ 0)
    (h₂ : D nullV τ x ≠ 0) :
    pair (dGrad (d := 1) σ x) (A (dGrad (d := 1) τ x)) =
      1 / 2 * (D nullU σ x / D nullU τ x + D nullV σ x / D nullV τ x) := by
  have hq : q (dGrad (d := 1) τ x) = 4 * (D nullU τ x * D nullV τ x) := by
    rw [dGrad_eq_D, q, Tilt.norm_space, sq_abs]; simp; ring
  rw [A, hq, dGrad_eq_D σ, dGrad_eq_D τ]
  simp [pair, sharp, PiLp.inner_apply]
  field_simp
  ring

/-- For an isotone function that is timelike at `x`, the null derivatives are positive. -/
lemma D_pos_of_timelike {τ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (h : Timelike (dGrad (d := 1) τ x)) :
    0 < D nullU τ x ∧ 0 < D nullV τ x ∧ DifferentiableAt ℝ τ x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(D_null_eq τ x).1]
    have := abs_lt.1 (by simpa [Timelike, Tilt.norm_space] using h)
    linarith [this.2]
  · rw [(D_null_eq τ x).2]
    have := abs_lt.1 (by simpa [Timelike, Tilt.norm_space] using h)
    linarith [this.1]
  · by_contra hn
    rw [dGrad_of_not_differentiableAt hn] at h
    exact lt_irrefl _ h.fst_pos

/-- The comparison, when the entropic time and the barrier coincide on a null set only. -/
lemma comparison_aux {W τ : (Fin 2 → ℝ) → ℝ} {N : Set (Fin 2 → ℝ)} (hB : IsUpperBarrier ρ W N)
    (hρ : ContDiffOn ℝ 1 ρ N) (hρ0 : ∀ x ∈ closedDiamond, 0 < ρ x)
    (hρ1 : ∫ x in diamond, ρ x = 1)
    (hτ : IsEntropicTimeOn (d := 1) diamond (dmass ρ) τ)
    (hne : ∀ᵐ x ∂(volume.restrict diamond), τ x ≠ W x) :
    ∀ᵐ x ∂(volume.restrict diamond), τ x ≤ W x := by
  have hN := hB.isOpen
  have hDN := diamond_subset.trans hB.subset
  have hρc : ContinuousOn ρ closedDiamond := hρ.continuousOn.mono hB.subset
  have hprob := isProbabilityMeasure_dmass hρc hρ0 hρ1
  obtain ⟨hT, hTi⟩ := hτ.regular hρc hρ0 hρ1
  have hdm : ∀ᵐ x ∂(dmass ρ), x ∈ diamond :=
    (dmass_ac ρ).ae_le (ae_restrict_mem isOpen_diamond.measurableSet)
  -- almost everywhere statements for Lebesgue measure
  have hTv : ∀ᵐ x ∂(volume.restrict diamond), Timelike (dGrad (d := 1) τ x) := by
    have h1 := (ae_withDensity_iff' (aem_density hρc)).1 hT
    filter_upwards [h1, ae_restrict_mem isOpen_diamond.measurableSet] with x hx hxd
    exact hx (by simpa using hρ0 x (diamond_subset hxd))
  have hdW : ∀ x ∈ diamond, DifferentiableAt ℝ W x := fun x hx =>
    (hB.smooth.contDiffAt (hN.mem_nhds (hDN hx))).differentiableAt (by norm_num)
  -- the competitor
  let σ : (Fin 2 → ℝ) → ℝ := fun x => min (τ x) (W x)
  have hσ : IsIsotoneOn (d := 1) diamond σ := by
    refine ⟨fun x hx => ⟨le_min (hτ.isotone.mem_Icc x hx).1 (hB.nonneg x hx),
      (min_le_left _ _).trans (hτ.isotone.mem_Icc x hx).2⟩, fun x hx y hy h => ?_⟩
    exact min_le_min (hτ.isotone.isotone x hx y hy h)
      (isotone_of_D_pos hdW (fun x hx => hB.pos_u x (hDN hx)) (fun x hx => hB.pos_v x (hDN hx)) hx hy h)
  have hσd : ∀ x ∈ diamond, DifferentiableAt ℝ τ x → τ x ≠ W x → DifferentiableAt ℝ σ x ∧
      ∀ e, D e σ x = if W x < τ x then D e W x else D e τ x := by
    intro x hx hd hn
    rcases lt_or_gt_of_ne hn with h | h
    · have h1 : σ =ᶠ[𝓝 x] τ := by
        filter_upwards [(hd.continuousAt.sub (hdW x hx).continuousAt).eventually
          (gt_mem_nhds (show τ x - W x < 0 by linarith))] with y hy
        exact min_eq_left (by simp only [Pi.sub_apply] at hy; linarith)
      refine ⟨hd.congr_of_eventuallyEq h1, fun e => ?_⟩
      rw [ite_eq_right_iff.2 fun h' => absurd h' (not_lt.2 h.le), D, h1.fderiv_eq, D]
    · have h1 : σ =ᶠ[𝓝 x] W := by
        filter_upwards [(hd.continuousAt.sub (hdW x hx).continuousAt).eventually
          (lt_mem_nhds (show 0 < τ x - W x by linarith))] with y hy
        exact min_eq_right (by simp only [Pi.sub_apply] at hy; linarith)
      refine ⟨(hdW x hx).congr_of_eventuallyEq h1, fun e => ?_⟩
      rw [ite_eq_left_iff.2 fun h' => absurd h h', D, h1.fderiv_eq, D]
  have hnem : ∀ᵐ x ∂(dmass ρ), τ x ≠ W x := (dmass_ac ρ).ae_le hne
  -- the first variation inequality
  have hv : firstVar (dmass ρ) (dGrad (d := 1) τ) (dGrad (d := 1) σ) ≤ 1 := by
    refine first_variation (measurable_dGrad (d := 1) τ).aestronglyMeasurable
      (measurable_dGrad (d := 1) σ).aestronglyMeasurable hT hTi
      (hdm.mono fun x hx => hσ.causal_dGrad isOpen_diamond hx) fun s hs => ?_
    have h1 : IsIsotoneOn (d := 1) diamond fun x => (1 - s) * τ x + s * σ x := by
      have hs0 := hs.1.le
      have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
      refine ⟨fun x hx => ?_, fun x hx y hy h => ?_⟩
      · have h2 := hτ.isotone.mem_Icc x hx
        have h3 := hσ.mem_Icc x hx
        constructor
        · exact add_nonneg (mul_nonneg hs1 h2.1) (mul_nonneg hs0 h3.1)
        · nlinarith [mul_le_mul_of_nonneg_left h2.2 hs1, mul_le_mul_of_nonneg_left h3.2 hs0]
      · exact add_le_add (mul_le_mul_of_nonneg_left (hτ.isotone.isotone x hx y hy h) hs1)
          (mul_le_mul_of_nonneg_left (hσ.isotone x hx y hy h) hs0)
    refine le_of_eq_of_le (entropy_congr ?_) (hτ.maximal _ h1)
    filter_upwards [hT, hdm, hnem] with x h2 h3 h4
    have h5 := (D_pos_of_timelike h2).2.2
    have h6 := (hσd x h3 h5 h4).1
    have h7 : ∀ e, D e (fun x => (1 - s) * τ x + s * σ x) x = (1 - s) * D e τ x + s * D e σ x :=
      fun e => by
        have h8 : HasFDerivAt (fun x => (1 - s) * τ x + s * σ x) _ x :=
          (h5.hasFDerivAt.const_mul (1 - s)).add (h6.hasFDerivAt.const_mul s)
        rw [D, h8.fderiv]; rfl
    rw [dGrad_eq_D (fun x => (1 - s) * τ x + s * σ x), dGrad_eq_D τ, dGrad_eq_D σ, h7, h7]
    refine Prod.ext ?_ ?_
    · simp; ring
    · ext i; simp; ring
  have hc : ∀ᵐ x ∂(dmass ρ), Causal (dGrad (d := 1) σ x) :=
    hdm.mono fun x hx => hσ.causal_dGrad isOpen_diamond hx
  have hvt := ne_top_of_le_ne_top ENNReal.one_ne_top hv
  have hpi := integrable_pair (measurable_dGrad (d := 1) τ).aestronglyMeasurable
    (measurable_dGrad (d := 1) σ).aestronglyMeasurable hT hc hvt
  have hv1 : ∫ x, pair (dGrad (d := 1) σ x) (A (dGrad (d := 1) τ x)) ∂(dmass ρ) ≤ 1 := by
    rw [← ofReal_integral_pair (measurable_dGrad (d := 1) τ).aestronglyMeasurable
      (measurable_dGrad (d := 1) σ).aestronglyMeasurable hT hc hvt] at hv
    exact ENNReal.ofReal_le_one.1 hv
  rw [integral_dmass hρc hρ0] at hv1
  have hpiQ := integrable_dmass hρc hρ0 hpi
  -- functions on the square
  have hTQ := ae_diamond_iff.1 hTv
  have hneQ := ae_diamond_iff.1 hne
  have hcomp : ∀ {f : (Fin 2 → ℝ) → ℝ}, ContinuousOn f N → ContinuousOn (fun z => f (pt z)) Qc :=
    fun hf => hf.comp continuous_pt.continuousOn fun z hz => hB.subset (pt_mem_closed.2 hz)
  have cW := hB.smooth
  have cU := contDiffOn_D (n := 1) hN cW nullU
  have cV := contDiffOn_D (n := 1) hN cW nullV
  have cg : ContDiffOn ℝ 1 (fun x => ρ x / D nullU W x) N := hρ.div cU fun x hx => (hB.pos_u x hx).ne'
  have ch : ContDiffOn ℝ 1 (fun x => ρ x / D nullV W x) N := hρ.div cV fun x hx => (hB.pos_v x hx).ne'
  have cg' := (contDiffOn_D (n := 0) hN cg nullU).continuousOn
  have ch' := (contDiffOn_D (n := 0) hN ch nullV).continuousOn
  have hdN : ∀ {f : (Fin 2 → ℝ) → ℝ}, ContDiffOn ℝ 1 f N → ∀ z ∈ Q, DifferentiableAt ℝ f (pt z) :=
    fun hf z hz => (hf.contDiffAt (hN.mem_nhds (hDN (pt_mem.2 hz)))).differentiableAt (by norm_num)
  have cW1 : ContDiffOn ℝ 1 W N := cW.of_le (by norm_num)
  have hτm : AEMeasurable (fun z => τ (pt z)) (volume.restrict Q) := by
    -- `τ` is continuous on the measurable set of its points of differentiability
    set S := {x | DifferentiableAt ℝ τ x} with hS
    have hSm : MeasurableSet S := measurableSet_of_differentiableAt ℝ τ
    have h1 : Measurable (S.indicator τ) := by
      classical
      have h2 : ContinuousOn τ S := fun x hx => hx.continuousAt.continuousWithinAt
      rw [← piecewise_eq_indicator]
      exact h2.measurable_piecewise continuousOn_const hSm
    refine ⟨fun z => S.indicator τ (pt z), h1.comp continuous_pt.measurable, ?_⟩
    filter_upwards [hTQ] with z hz
    exact (indicator_of_mem (D_pos_of_timelike hz).2.2 τ).symm
  have h01 : ∀ z ∈ Q, τ (pt z) ∈ Icc (0 : ℝ) 1 := fun z hz => hτ.isotone.mem_Icc _ (pt_mem.2 hz)
  have hmemQ : ∀ᵐ z ∂(volume.restrict Q), z ∈ Q := ae_restrict_mem measurableSet_Q
  -- the two integrations by parts
  obtain ⟨iv1, iv2, iv3⟩ := square_ineq (t := fun z => τ (pt z)) (T := fun z => D nullV τ (pt z))
    (w := fun z => W (pt z)) (w' := fun z => D nullV W (pt z))
    (g := fun z => ρ (pt z) / D nullV W (pt z))
    (g' := fun z => D nullV (fun x => ρ x / D nullV W x) (pt z))
    (fun u hu => mono_v hτ.isotone hu) h01 hτm ((measurable_D _ _).comp continuous_pt.measurable)
    (hTQ.mono fun z hz => hasDerivAt_pt_v (D_pos_of_timelike hz).2.2)
    (hTQ.mono fun z hz => (D_pos_of_timelike hz).2.1.le)
    (hcomp cW.continuousOn) (hcomp cV.continuousOn) (fun z hz => hasDerivAt_pt_v (hdN cW1 z hz))
    (fun z hz => hB.nonneg _ (pt_mem.2 hz))
    (fun u hu => hB.future _ (pt_mem_closed.2 ⟨Ioo_subset_Icc_self hu, by simp⟩) (Or.inr (by simp)))
    (hcomp ch.continuousOn) (hcomp ch') (fun z hz => hasDerivAt_pt_v (hdN ch z hz))
    (fun z hz => (div_pos (hρ0 _ (pt_mem_closed.2 (Q_subset hz)))
      (hB.pos_v _ (hDN (pt_mem.2 hz)))).le) hneQ
  have hsw : ∀ {P : ℝ × ℝ → Prop}, (∀ᵐ z ∂(volume.restrict Q), P z) →
      ∀ᵐ z ∂(volume.restrict Q), P z.swap := fun h => swap_Q.quasiMeasurePreserving.ae h
  have hcs : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f Qc → ContinuousOn (fun z => f z.swap) Qc :=
    fun hf => hf.comp continuous_swap.continuousOn fun z hz => ⟨hz.2, hz.1⟩
  have hsQ : ∀ {z : ℝ × ℝ}, z ∈ Q → z.swap ∈ Q := fun hz => ⟨hz.2, hz.1⟩
  obtain ⟨iu1, iu2, iu3⟩ := square_ineq (t := fun z => τ (pt z.swap))
    (T := fun z => D nullU τ (pt z.swap))
    (w := fun z => W (pt z.swap)) (w' := fun z => D nullU W (pt z.swap))
    (g := fun z => ρ (pt z.swap) / D nullU W (pt z.swap))
    (g' := fun z => D nullU (fun x => ρ x / D nullU W x) (pt z.swap))
    (fun u hu => mono_u hτ.isotone hu) (fun z hz => h01 _ (hsQ hz))
    (hτm.comp_quasiMeasurePreserving swap_Q.quasiMeasurePreserving)
    ((measurable_D _ _).comp (continuous_pt.measurable.comp measurable_swap))
    ((hsw hTQ).mono fun z hz => hasDerivAt_pt_u (z := z.swap) (D_pos_of_timelike hz).2.2)
    ((hsw hTQ).mono fun z hz => (D_pos_of_timelike hz).1.le)
    (hcs (hcomp cW.continuousOn)) (hcs (hcomp cU.continuousOn))
    (fun z hz => hasDerivAt_pt_u (z := z.swap) (hdN cW1 _ (hsQ hz)))
    (fun z hz => hB.nonneg _ (pt_mem.2 (hsQ hz)))
    (fun u hu => hB.future _ (pt_mem_closed.2 ⟨by simp, Ioo_subset_Icc_self hu⟩) (Or.inl (by simp)))
    (hcs (hcomp cg.continuousOn)) (hcs (hcomp cg'))
    (fun z hz => hasDerivAt_pt_u (z := z.swap) (hdN cg _ (hsQ hz)))
    (fun z hz => (div_pos (hρ0 _ (pt_mem_closed.2 (Q_subset (hsQ hz))))
      (hB.pos_u _ (hDN (pt_mem.2 (hsQ hz))))).le) (hsw hneQ)
  -- back to the unswapped variables
  set kv : ℝ × ℝ → ℝ := {z | W (pt z) < τ (pt z)}.indicator
    fun z => ρ (pt z) / D nullV W (pt z) * (D nullV τ (pt z) - D nullV W (pt z)) with hkv
  set ku : ℝ × ℝ → ℝ := {z | W (pt z) < τ (pt z)}.indicator
    fun z => ρ (pt z) / D nullU W (pt z) * (D nullU τ (pt z) - D nullU W (pt z)) with hku
  set φ : ℝ × ℝ → ℝ := fun z => max (τ (pt z) - W (pt z)) 0 with hφ
  set mu : ℝ × ℝ → ℝ := fun z => φ z * D nullU (fun x => ρ x / D nullU W x) (pt z) with hmu
  set mv : ℝ × ℝ → ℝ := fun z => φ z * D nullV (fun x => ρ x / D nullV W x) (pt z) with hmv
  have hswi : ∀ {f : ℝ × ℝ → ℝ}, IntegrableOn (fun z => f z.swap) Q → IntegrableOn f Q := fun {f} hf =>
    (swap_Q.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding (g := f)).1 hf
  have ju1 : IntegrableOn ku Q := hswi iu1
  have ju2 : IntegrableOn mu Q := hswi iu2
  have ju3 : ∫ z in Q, ku z ≤ -∫ z in Q, mu z := by
    rw [← integral_swap_Q ku, ← integral_swap_Q mu]; exact iu3
  -- the pointwise inequality
  have hpt : ∀ᵐ z ∂(volume.restrict Q), ρ (pt z) - 1 / 2 * (ku z + kv z) ≤
      ρ (pt z) * pair (dGrad (d := 1) σ (pt z)) (A (dGrad (d := 1) τ (pt z))) := by
    filter_upwards [hTQ, hneQ, hmemQ] with z h1 h2 h3
    obtain ⟨p1, p2, hd⟩ := D_pos_of_timelike h1
    have hzd : pt z ∈ diamond := pt_mem.2 h3
    have r0 := hρ0 _ (diamond_subset hzd)
    have w1 := hB.pos_u _ (hDN hzd)
    have w2 := hB.pos_v _ (hDN hzd)
    rw [pair_null p1.ne' p2.ne', (hσd _ hzd hd h2).2, (hσd _ hzd hd h2).2]
    by_cases h : W (pt z) < τ (pt z)
    · rw [ite_eq_left_iff.2 fun h' => absurd h h', ite_eq_left_iff.2 fun h' => absurd h h', hku, hkv,
        indicator_of_mem (by simpa using h), indicator_of_mem (by simpa using h)]
      have key : ∀ a b : ℝ, 0 < a → 0 < b → 2 ≤ a / b + b / a := fun a b ha hb => by
        rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (mul_pos hb ha)]
        nlinarith [sq_nonneg (a - b)]
      have k1 := key _ _ w1 p1
      have k2 := key _ _ w2 p2
      have e1 : ρ (pt z) / D nullU W (pt z) * (D nullU τ (pt z) - D nullU W (pt z)) =
          ρ (pt z) * (D nullU τ (pt z) / D nullU W (pt z) - 1) := by field_simp
      have e2 : ρ (pt z) / D nullV W (pt z) * (D nullV τ (pt z) - D nullV W (pt z)) =
          ρ (pt z) * (D nullV τ (pt z) / D nullV W (pt z) - 1) := by field_simp
      rw [e1, e2]
      nlinarith [mul_le_mul_of_nonneg_left k1 r0.le, mul_le_mul_of_nonneg_left k2 r0.le]
    · rw [ite_eq_right_iff.2 fun h' => absurd h' h, ite_eq_right_iff.2 fun h' => absurd h' h, hku, hkv,
        indicator_of_notMem (by simpa using h), indicator_of_notMem (by simpa using h),
        div_self p1.ne', div_self p2.ne']
      linarith
  have hrQ : IntegrableOn (fun z => ρ (pt z)) Q := by
    refine integrableOn_diamond.1 ?_
    exact (hρc.integrableOn_compact isCompact_closedDiamond).mono_set diamond_subset
  have hkQ : IntegrableOn (fun z => 1 / 2 * (ku z + kv z)) Q := (ju1.add iv1).const_mul _
  have hI := integral_mono_ae (hrQ.sub hkQ) hpiQ hpt
  have e1 : ∫ z in Q, ((fun z => ρ (pt z)) - fun z => 1 / 2 * (ku z + kv z)) z =
      (∫ z in Q, ρ (pt z)) - 1 / 2 * ((∫ z in Q, ku z) + ∫ z in Q, kv z) := by
    rw [integral_sub' hrQ hkQ, integral_const_mul, integral_add ju1 iv1]
  rw [e1] at hI
  have e2 : 1 / 2 * ∫ z in Q, ρ (pt z) = 1 := by rw [← integral_diamond, hρ1]
  -- the sum of the two divergence terms
  have hdivQ : ∀ z ∈ Q, mu z + mv z = φ z * (2 * divCurrent ρ W (pt z)) := fun z hz => by
    rw [divCurrent_null hN hρ cW hB.pos_u hB.pos_v _ (hDN (pt_mem.2 hz))]
    simp only [hmu, hmv]; ring
  have hmn : ∀ᵐ z ∂(volume.restrict Q), 0 ≤ mu z + mv z := by
    filter_upwards [hmemQ] with z hz
    rw [hdivQ z hz]
    exact mul_nonneg (le_max_right _ _)
      (mul_nonneg two_pos.le (hB.div_pos _ (pt_mem.2 hz)).le)
  have hsum : ∫ z in Q, (mu z + mv z) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hmn)
    rw [integral_add ju2 iv2]
    linarith
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hmn (ju2.add iv2)).1 hsum
  refine ae_diamond_iff.2 ?_
  filter_upwards [hzero, hmemQ] with z h1 h2
  simp only [Pi.zero_apply] at h1
  rw [hdivQ z h2] at h1
  have h3 := hB.div_pos _ (pt_mem.2 h2)
  have h4 : φ z = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · linarith
  have h5 := le_max_left (τ (pt z) - W (pt z)) 0
  simp only [hφ] at h4
  linarith

/-- An almost everywhere inequality between an isotone function and a continuous one holds
everywhere. -/
lemma le_of_ae_le {W τ : (Fin 2 → ℝ) → ℝ} (hτ : IsIsotoneOn (d := 1) diamond τ)
    (hW : ∀ x ∈ diamond, ContinuousAt W x)
    (h : ∀ᵐ x ∂(volume.restrict diamond), τ x ≤ W x) : ∀ x ∈ diamond, τ x ≤ W x := by
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set z : ℝ × ℝ := (x 0 - x 1, x 0 + x 1) with hz
  have hxz : pt z = x := pt_null x
  have hzQ : z ∈ Q := pt_mem.1 (by rw [hxz]; exact hx)
  have h1 : ∀ᶠ y in 𝓝 z, W (pt y) < W x + ε := by
    have h2 : ContinuousAt (fun y => W (pt y)) z :=
      ContinuousAt.comp (by rw [hxz]; exact hW x hx) continuous_pt.continuousAt
    exact h2.eventually (gt_mem_nhds (by simp only [hxz]; linarith))
  have h3 : Q ∈ 𝓝 z := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hzQ
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.1 (inter_mem h1 h3)
  have h4 : IsOpen (V ∩ Ioi z.1 ×ˢ Ioi z.2) := hVo.inter (isOpen_Ioi.prod isOpen_Ioi)
  have h5 : (V ∩ Ioi z.1 ×ˢ Ioi z.2).Nonempty := by
    have h6 : ContinuousAt (fun s : ℝ => (z.1 + s, z.2 + s)) 0 := by fun_prop
    have h7 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (z.1 + s, z.2 + s) ∈ V :=
      mem_nhdsWithin_of_mem_nhds (h6.preimage_mem_nhds (by simpa using hVo.mem_nhds hzV))
    obtain ⟨s, hs, hs0⟩ := (h7.and self_mem_nhdsWithin).exists
    have hs0' : (0 : ℝ) < s := hs0
    exact ⟨_, hs, by simp [hs0'], by simp [hs0']⟩
  have h8 := ae_diamond_iff.1 h
  rw [ae_restrict_iff' measurableSet_Q] at h8
  obtain ⟨y, hy, hy2⟩ : ∃ y ∈ V ∩ Ioi z.1 ×ˢ Ioi z.2, τ (pt y) ≤ W (pt y) := by
    by_contra! hcon
    refine (h4.measure_pos volume h5).ne' (measure_mono_null (fun y hy => ?_) (ae_iff.1 h8))
    intro h9
    exact absurd (h9 (hV hy.1).2) (not_le.2 (hcon y hy))
  have h9 := hτ.isotone x hx (pt y) (pt_mem.2 (hV hy.1).2)
    (causalLE_iff.2 (by simpa only [pt_sub, pt_add] using ⟨le_of_lt hy.2.1, le_of_lt hy.2.2⟩))
  have h10 : W (pt y) < W x + ε := (hV hy.1).1
  linarith

lemma D_add_const (e : Fin 2 → ℝ) (W : (Fin 2 → ℝ) → ℝ) (η : ℝ) :
    D e (fun x => W x + η) = D e W := funext fun x => by
  rw [D, D, fderiv_add_const]

lemma divCurrent_add_const (ρ W : (Fin 2 → ℝ) → ℝ) (η : ℝ) (x : Fin 2 → ℝ) :
    divCurrent ρ (fun x => W x + η) x = divCurrent ρ W x := by
  have : dGrad (d := 1) (fun x => W x + η) = dGrad (d := 1) W := funext fun y => by
    rw [dGrad_eq_D, dGrad_eq_D, D_add_const, D_add_const]
  simp only [divCurrent, this]

lemma IsUpperBarrier.add_const {W : (Fin 2 → ℝ) → ℝ} {N : Set (Fin 2 → ℝ)}
    (hB : IsUpperBarrier ρ W N) {η : ℝ} (hη : 0 ≤ η) : IsUpperBarrier ρ (fun x => W x + η) N where
  isOpen := hB.isOpen
  subset := hB.subset
  smooth := hB.smooth.add contDiffOn_const
  pos_u := by rw [D_add_const]; exact hB.pos_u
  pos_v := by rw [D_add_const]; exact hB.pos_v
  div_pos := fun x hx => by rw [divCurrent_add_const]; exact hB.div_pos x hx
  nonneg := fun x hx => add_nonneg (hB.nonneg x hx) hη
  future := fun x hx h => by linarith [hB.future x hx h]

/-- **Comparison with an upper barrier** (Lemma 14.9 on the whole diamond, for strict barriers). Let `ρ`
be positive on the closed diamond, of class `C¹` near it and of integral `1`, and let `W` be a strict upper
barrier. Every entropic time `τ` of `ρ dx` satisfies `τ ≤ W` at every point of the diamond. No regularity
and no boundary value of `τ` is assumed. The lower barriers are obtained by the time reversal
`IsEntropicTimeOn.rev`. -/
theorem le_of_isUpperBarrier {W τ : (Fin 2 → ℝ) → ℝ} {N : Set (Fin 2 → ℝ)}
    (hB : IsUpperBarrier ρ W N) (hρ : ContDiffOn ℝ 1 ρ N) (hρ0 : ∀ x ∈ closedDiamond, 0 < ρ x)
    (hρ1 : ∫ x in diamond, ρ x = 1) (hτ : IsEntropicTimeOn (d := 1) diamond (dmass ρ) τ) :
    ∀ x ∈ diamond, τ x ≤ W x := by
  have hρc : ContinuousOn ρ closedDiamond := hρ.continuousOn.mono hB.subset
  have hWc : ∀ x ∈ diamond, ContinuousAt W x := fun x hx =>
    (hB.smooth.contDiffAt (hB.isOpen.mem_nhds (hB.subset (diamond_subset hx)))).continuousAt
  -- `τ` is measurable almost everywhere
  have hTv : ∀ᵐ x ∂(volume.restrict diamond), DifferentiableAt ℝ τ x := by
    have h1 := (ae_withDensity_iff' (aem_density hρc)).1 (hτ.regular hρc hρ0 hρ1).1
    filter_upwards [h1, ae_restrict_mem isOpen_diamond.measurableSet] with x hx hxd
    exact (D_pos_of_timelike (hx (by simpa using hρ0 x (diamond_subset hxd)))).2.2
  have hτm : AEMeasurable τ (volume.restrict diamond) := by
    classical
    set S := {x | DifferentiableAt ℝ τ x} with hS
    have hSm : MeasurableSet S := measurableSet_of_differentiableAt ℝ τ
    refine ⟨S.indicator τ, ?_, ?_⟩
    · have h2 : ContinuousOn τ S := fun x hx => hx.continuousAt.continuousWithinAt
      rw [← piecewise_eq_indicator]
      exact h2.measurable_piecewise continuousOn_const hSm
    · filter_upwards [hTv] with x hx
      exact (indicator_of_mem hx τ).symm
  have hWm : AEMeasurable W (volume.restrict diamond) :=
    (hB.smooth.continuousOn.mono (diamond_subset.trans hB.subset)).aemeasurable
      isOpen_diamond.measurableSet
  -- for all but countably many `η` the contact set of `τ` and `W + η` is null
  have hcount := Measure.countable_meas_level_set_pos₀ (μ := volume.restrict diamond)
    (hτm.sub hWm).nullMeasurable
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη1, hη2⟩ := (hcount.dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 hε)
  have h0 : volume.restrict diamond {a | (τ - W) a = η} = 0 := by
    by_contra h
    exact hη1 (pos_iff_ne_zero.2 h)
  have hne : ∀ᵐ x ∂(volume.restrict diamond), τ x ≠ W x + η := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy h
    exact hy (by simp [h])
  have h1 := le_of_ae_le hτ.isotone (W := fun x => W x + η)
    (fun x hx => (hWc x hx).add continuousAt_const)
    (comparison_aux (hB.add_const hη2.1.le) hρ hρ0 hρ1 hτ hne) x hx
  linarith [hη2.2]

/-! ### Time reversal -/

/-- The time reversal `(u, v) ↦ (1 - u, 1 - v)` of the diamond. -/
def rev (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![1, 0] - x

@[simp] lemma rev_rev (x : Fin 2 → ℝ) : rev (rev x) = x := by
  rw [rev, rev, sub_sub_cancel]
lemma rev_sub (x : Fin 2 → ℝ) : rev x 0 - rev x 1 = 1 - (x 0 - x 1) := by simp [rev]; ring
lemma rev_add (x : Fin 2 → ℝ) : rev x 0 + rev x 1 = 1 - (x 0 + x 1) := by simp [rev]; ring

lemma rev_mem {x : Fin 2 → ℝ} : rev x ∈ diamond ↔ x ∈ diamond := by
  rw [diamond, mem_ofPred_eq, mem_ofPred_eq, rev_sub, rev_add]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith,
    by linarith⟩

lemma rev_mem_closed {x : Fin 2 → ℝ} : rev x ∈ closedDiamond ↔ x ∈ closedDiamond := by
  rw [closedDiamond, mem_ofPred_eq, mem_ofPred_eq, rev_sub, rev_add]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith,
    by linarith⟩

lemma continuous_rev : Continuous rev := by unfold rev; fun_prop

lemma measurableEmbedding_rev : MeasurableEmbedding rev :=
  continuous_rev.measurableEmbedding fun x y h => by rw [← rev_rev x, h, rev_rev]

lemma preserving_rev : MeasurePreserving rev (volume.restrict diamond) (volume.restrict diamond) := by
  have h1 : MeasurePreserving rev (volume : Measure (Fin 2 → ℝ)) volume :=
    Measure.measurePreserving_sub_left volume _
  have h2 := h1.restrict_preimage isOpen_diamond.measurableSet
  have h3 : rev ⁻¹' diamond = diamond := by ext x; exact rev_mem
  rwa [h3] at h2

lemma dmass_rev (ρ : (Fin 2 → ℝ) → ℝ) :
    (dmass ρ).map rev = dmass fun x => ρ (rev x) := by
  ext s hs
  rw [measurableEmbedding_rev.map_apply, dmass, dmass,
    withDensity_apply _ (continuous_rev.measurable hs), withDensity_apply _ hs]
  have h := preserving_rev.setLIntegral_comp_preimage_emb measurableEmbedding_rev
    (fun x => ENNReal.ofReal (ρ (rev x))) s
  simpa only [rev_rev] using h

lemma hasFDerivAt_rev (x : Fin 2 → ℝ) :
    HasFDerivAt rev (-ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) x := by
  exact (hasFDerivAt_id (𝕜 := ℝ) x).const_sub (![1, 0] : Fin 2 → ℝ)

lemma D_rev (e : Fin 2 → ℝ) (σ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    D e (fun x => 1 - σ (rev x)) x = D e σ (rev x) := by
  by_cases hd : DifferentiableAt ℝ σ (rev x)
  · have h := (hd.hasFDerivAt.comp x (hasFDerivAt_rev x)).const_sub 1
    have h' : HasFDerivAt (fun x => 1 - σ (rev x)) _ x := h
    rw [D, h'.fderiv]; simp [D]
  · rw [D_of_not_differentiableAt hd, D_of_not_differentiableAt]
    intro h
    apply hd
    have h2 : σ = fun y => 1 - (fun x => 1 - σ (rev x)) (rev y) := funext fun y => by simp
    rw [h2]
    have h3 : DifferentiableAt ℝ (fun x => 1 - σ (rev x)) (rev (rev x)) := by simpa using h
    exact (h3.comp (rev x) (hasFDerivAt_rev _).differentiableAt).const_sub 1

lemma dGrad_rev (σ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    dGrad (d := 1) (fun x => 1 - σ (rev x)) x = dGrad (d := 1) σ (rev x) := by
  rw [dGrad_eq_D, dGrad_eq_D, D_rev, D_rev]

lemma isIsotoneOn_rev {σ : (Fin 2 → ℝ) → ℝ} (hσ : IsIsotoneOn (d := 1) diamond σ) :
    IsIsotoneOn (d := 1) diamond fun x => 1 - σ (rev x) := by
  refine ⟨fun x hx => ?_, fun x hx y hy h => ?_⟩
  · have := hσ.mem_Icc _ (rev_mem.2 hx)
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · have h1 := causalLE_iff.1 h
    have := hσ.isotone _ (rev_mem.2 hy) _ (rev_mem.2 hx) (causalLE_iff.2 (by
      rw [rev_sub, rev_sub, rev_add, rev_add]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩))
    show 1 - σ (rev x) ≤ 1 - σ (rev y)
    linarith

lemma entropy_rev (ρ σ : (Fin 2 → ℝ) → ℝ) :
    entropy (dmass fun x => ρ (rev x)) (dGrad (d := 1) fun x => 1 - σ (rev x)) =
      entropy (dmass ρ) (dGrad (d := 1) σ) := by
  rw [← dmass_rev, entropy, entropy, eintegral, eintegral, measurableEmbedding_rev.lintegral_map,
    measurableEmbedding_rev.lintegral_map]
  simp only [dGrad_rev, rev_rev]

/-- Time reversal exchanges the entropic times of `ρ` and of the reversed density. -/
lemma IsEntropicTimeOn.rev {τ : (Fin 2 → ℝ) → ℝ}
    (hτ : IsEntropicTimeOn (d := 1) diamond (dmass ρ) τ) :
    IsEntropicTimeOn (d := 1) diamond (dmass fun x => ρ (NullEdge.rev x))
      fun x => 1 - τ (NullEdge.rev x) := by
  refine ⟨isIsotoneOn_rev hτ.isotone, fun σ hσ => ?_⟩
  have h1 := hτ.maximal _ (isIsotoneOn_rev hσ)
  rw [← entropy_rev ρ, ← entropy_rev ρ τ] at h1
  simpa using h1

end Comparison

/-! ## The two-sided bound -/

section Profile
variable {ρ : (Fin 2 → ℝ) → ℝ}

/-- The reparametrization `𝖺_K (u) = (1 - e ^ (-K u)) / (1 - e ^ (-K))` of `[0, 1]`, for `K ≠ 0`. It
satisfies `𝖺'' / 𝖺' = -K`. For `-K` it is `(e ^ (K u) - 1) / (e ^ K - 1)`. -/
noncomputable def expo (K u : ℝ) : ℝ := (1 - exp (-(K * u))) / (1 - exp (-K))

lemma exp_lt_one_of_neg {x : ℝ} (hx : x < 0) : exp x < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 hx

lemma expo_den {K : ℝ} (hK : 0 < K) : 0 < 1 - exp (-K) :=
  sub_pos.2 (exp_lt_one_of_neg (by linarith))

lemma expo_mem {K u : ℝ} (hK : 0 < K) (hu : u ∈ Ioo (0 : ℝ) 1) : expo K u ∈ Ioo (0 : ℝ) 1 := by
  have h := expo_den hK
  have h1 : exp (-(K * u)) < 1 := exp_lt_one_of_neg (by have := mul_pos hK hu.1; linarith)
  have h2 : exp (-K) < exp (-(K * u)) := Real.exp_lt_exp.2 (by nlinarith [hu.2])
  exact ⟨div_pos (by linarith) h, (div_lt_one h).2 (by linarith)⟩

lemma expo_neg (K u : ℝ) : expo (-K) u = (exp (K * u) - 1) / (exp K - 1) := by
  rw [expo, ← neg_div_neg_eq]; congr 1 <;> simp

/-- The two reparametrizations are exchanged by `u ↦ 1 - u`. -/
lemma expo_one_sub {K u : ℝ} (hK : 0 < K) : 1 - expo K (1 - u) = expo (-K) u := by
  have h := (expo_den hK).ne'
  have h1 : exp K - 1 ≠ 0 := (sub_pos.2 (Real.one_lt_exp_iff.2 hK)).ne'
  have e1 : exp (-(K * (1 - u))) = exp (-K) * exp (K * u) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : exp (-K) * exp K = 1 := by rw [← Real.exp_add]; simp
  rw [expo_neg, expo, e1]
  field_simp
  linear_combination (exp (K * u) - 1) * e2

lemma expo_mem' {K u : ℝ} (hK : 0 < K) (hu : u ∈ Ioo (0 : ℝ) 1) : expo (-K) u ∈ Ioo (0 : ℝ) 1 := by
  rw [← expo_one_sub hK]
  have := expo_mem hK (u := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

/-- The regularized reparametrization, with values in `[δ, 1 - ε]`. -/
noncomputable def reg (K δ ε u : ℝ) : ℝ := δ + (1 - δ - ε) * expo K u

lemma contDiff_reg (K δ ε : ℝ) : ContDiff ℝ 2 (reg K δ ε) := by
  unfold reg expo; fun_prop

lemma deriv_reg (K δ ε : ℝ) : deriv (reg K δ ε) =
    fun u => (1 - δ - ε) * K / (1 - exp (-K)) * exp (-(K * u)) := funext fun u => by
  have h1 : HasDerivAt (fun u : ℝ => exp (-(K * u))) (exp (-(K * u)) * -(K * 1)) u :=
    (((hasDerivAt_id u).const_mul K).fun_neg).exp
  have h2 := (((h1.const_sub 1).div_const (1 - exp (-K))).const_mul (1 - δ - ε)).const_add δ
  refine (HasDerivAt.congr_deriv h2 ?_).deriv
  ring

lemma deriv_deriv_reg (K δ ε u : ℝ) : deriv (deriv (reg K δ ε)) u = -K * deriv (reg K δ ε) u := by
  rw [deriv_reg]
  have h1 : HasDerivAt (fun u : ℝ => exp (-(K * u))) (exp (-(K * u)) * -(K * 1)) u :=
    (((hasDerivAt_id u).const_mul K).fun_neg).exp
  rw [(h1.const_mul _).deriv]; ring

lemma reg_mem {K δ ε u : ℝ} (hK : 0 < K) (hs : 0 ≤ 1 - δ - ε) (hu : u ∈ Icc (0 : ℝ) 1) :
    reg K δ ε u ∈ Icc δ (1 - ε) := by
  have h := expo_den hK
  have h1 : exp (-(K * u)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hK.le hu.1; linarith)
  have h2 : exp (-K) ≤ exp (-(K * u)) := Real.exp_le_exp.2 (by nlinarith [hu.2])
  have h3 : 0 ≤ expo K u := div_nonneg (by linarith) h.le
  have h4 : expo K u ≤ 1 := (div_le_one h).2 (by linarith)
  constructor <;> unfold reg <;> nlinarith

/-- The regularized barriers are strict upper barriers. -/
lemma isUpperBarrier_reg {N : Set (Fin 2 → ℝ)} (hN : IsOpen N) (hDN : closedDiamond ⊆ N)
    (hρ : ContDiffOn ℝ 1 ρ N) (hρ0 : ∀ x ∈ closedDiamond, 0 < ρ x) {K δ ε η : ℝ} (hK0 : 0 < K)
    (hK : ∀ x ∈ closedDiamond, -K < D nullU ρ x / ρ x ∧ -K < D nullV ρ x / ρ x)
    (hδ : 0 < δ) (hε : 0 < ε) (hδε : δ + ε < 1) (hη : 0 ≤ η) (hG : 1 - η ≤ G (1 - ε) δ) :
    ∃ N' ⊆ N, IsUpperBarrier ρ (fun x => barrier (reg K δ ε) (reg K δ ε) x + η) N' := by
  set a := reg K δ ε with ha
  have hac := contDiff_reg K δ ε
  set N' := (N ∩ ρ ⁻¹' Ioi 0) ∩ barrierSet a a with hN'
  have hN'o : IsOpen N' := (hρ.continuousOn.isOpen_inter_preimage hN isOpen_Ioi).inter
    (isOpen_barrierSet hac.continuous hac.continuous)
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, a u ∈ Ioo (0 : ℝ) 1 := fun u hu => by
    have := reg_mem hK0 (δ := δ) (ε := ε) (by linarith) hu
    exact ⟨hδ.trans_le this.1, this.2.trans_lt (by linarith)⟩
  have hsub : closedDiamond ⊆ N' := fun x hx => ⟨⟨hDN hx, hρ0 x hx⟩, hmem _ hx.1, hmem _ hx.2⟩
  have ha' : ∀ u, 0 < deriv a u := fun u => by
    rw [ha, deriv_reg]
    have := expo_den hK0
    have h1 : 0 < 1 - δ - ε := by linarith
    positivity
  have hd : ∀ u, deriv (deriv (reg K δ ε)) u / deriv (reg K δ ε) u ≤ -K := fun u => by
    have h0 : deriv (reg K δ ε) u ≠ 0 := (ha' u).ne'
    rw [deriv_deriv_reg, mul_div_assoc, div_self h0, mul_one]
  have hsm := (contDiffOn_barrier hac hac).mono (inter_subset_right (s := N ∩ ρ ⁻¹' Ioi 0))
  have hex := exact_barrier hN'o (hρ.mono (inter_subset_left.trans inter_subset_left)) hac hac
    inter_subset_right (fun x _ => ha' _) (fun x _ => ha' _)
  have hB : IsUpperBarrier ρ (fun x => barrier a a x + η) N' := by
    refine ⟨hN'o, hsub, hsm.add contDiffOn_const, ?_, ?_, ?_, ?_, ?_⟩
    · rw [D_add_const]; exact fun x hx => (hex x hx).1
    · rw [D_add_const]; exact fun x hx => (hex x hx).2.1
    · intro x hx
      rw [divCurrent_add_const]
      have hxc := diamond_subset hx
      refine (barrier_sign hN'o (hρ.mono (inter_subset_left.trans inter_subset_left))
        (fun x hx => hx.1.2) hac hac inter_subset_right (fun x _ => ha' _) (fun x _ => ha' _)
        (hsub hxc)).1 ⟨(hK x hxc).1, (hK x hxc).2, ?_, ?_⟩ <;>
      · exact hd _
    · exact fun x _ => add_nonneg (G_mem _ _).1.le hη
    · intro x hx h
      have h1 : a 1 = 1 - ε := by
        rw [ha, reg, expo, mul_one, div_self (expo_den hK0).ne']; ring
      have hδ' : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ, by linarith⟩
      have hε' : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have h2 := reg_mem hK0 (δ := δ) (ε := ε) (by linarith) hx.1
      have h3 := reg_mem hK0 (δ := δ) (ε := ε) (by linarith) hx.2
      have h4 : G (1 - ε) δ ≤ barrier a a x := by
        rcases h with h | h
        · rw [barrier, h, h1]
          exact G_mono hε' hε' hδ' (hmem _ hx.2) le_rfl h3.1
        · rw [barrier, h, h1, G_comm]
          exact G_mono hδ' (hmem _ hx.1) hε' hε' h2.1 le_rfl
      linarith
  exact ⟨N', inter_subset_left.trans inter_subset_left, hB⟩

lemma continuousAt_G {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun z : ℝ × ℝ => G z.1 z.2) (x, y) :=
  contDiffOn_G.continuousOn.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, hy⟩)

/-- The upper bound, for a constant `K` with strict inequality. -/
lemma upper_bound_strict {N : Set (Fin 2 → ℝ)} (hN : IsOpen N) (hDN : closedDiamond ⊆ N)
    (hρ : ContDiffOn ℝ 1 ρ N) (hρ0 : ∀ x ∈ closedDiamond, 0 < ρ x)
    (hρ1 : ∫ x in diamond, ρ x = 1) {K : ℝ} (hK0 : 0 < K)
    (hK : ∀ x ∈ closedDiamond, -K < D nullU ρ x / ρ x ∧ -K < D nullV ρ x / ρ x)
    {τ : (Fin 2 → ℝ) → ℝ} (hτ : IsEntropicTimeOn (d := 1) diamond (dmass ρ) τ) :
    ∀ x ∈ diamond, τ x ≤ G (expo K (x 0 - x 1)) (expo K (x 0 + x 1)) := by
  intro x hx
  set p := expo K (x 0 - x 1) with hp
  set r := expo K (x 0 + x 1) with hr
  have hpm : p ∈ Ioo (0 : ℝ) 1 := expo_mem hK0 hx.1
  have hrm : r ∈ Ioo (0 : ℝ) 1 := expo_mem hK0 hx.2
  -- first `ε → 0`
  have h1 : ∀ δ ∈ Ioo (0 : ℝ) 1, τ x ≤ G (δ + (1 - δ) * p) (δ + (1 - δ) * r) + δ := by
    intro δ hδ
    have hm : ∀ y ∈ Ioo (0 : ℝ) 1, δ + (1 - δ) * y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
      ⟨by nlinarith [mul_pos (sub_pos.2 hδ.2) hy.1, hδ.1],
        by nlinarith [mul_lt_mul_of_pos_left hy.2 (sub_pos.2 hδ.2)]⟩
    have hlim : Tendsto (fun ε : ℝ => G (δ + (1 - δ - ε) * p) (δ + (1 - δ - ε) * r) + δ)
        (𝓝[>] 0) (𝓝 (G (δ + (1 - δ) * p) (δ + (1 - δ) * r) + δ)) := by
      have h2 := continuousAt_G (hm p hpm) (hm r hrm)
      have h3 : Tendsto (fun ε : ℝ => (δ + (1 - δ - ε) * p, δ + (1 - δ - ε) * r)) (𝓝 0)
          (𝓝 (δ + (1 - δ) * p, δ + (1 - δ) * r)) := by
        have : Continuous fun ε : ℝ => (δ + (1 - δ - ε) * p, δ + (1 - δ - ε) * r) := by fun_prop
        simpa using this.tendsto 0
      exact ((h2.tendsto.comp h3).mono_left nhdsWithin_le_nhds).add_const δ
    refine ge_of_tendsto hlim ?_
    have h4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 - δ ≤ G (1 - ε) δ := by
      have h5 : Tendsto (fun ε : ℝ => (1 - ε, δ)) (𝓝[>] 0) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (1, δ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous fun ε : ℝ => ((1 - ε, δ) : ℝ × ℝ) := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
          exact ⟨⟨by linarith [hε.2], by linarith [hε.1]⟩, hδ⟩
      have h6 := ((G_boundary.2.1 δ ⟨hδ.1, hδ.2.le⟩).1.comp h5).eventually
        (lt_mem_nhds (show 1 - δ < 1 by linarith [hδ.1]))
      exact h6.mono fun ε hε => le_of_lt hε
    filter_upwards [h4, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 - δ by linarith [hδ.2])] with ε h5 h6
    obtain ⟨N', hN', hB⟩ := isUpperBarrier_reg hN hDN hρ hρ0 hK0 hK hδ.1 h6.1 (by linarith [h6.2])
      hδ.1.le h5
    exact le_of_isUpperBarrier hB (hρ.mono hN') hρ0 hρ1 hτ x hx
  -- then `δ → 0`
  have hlim : Tendsto (fun δ : ℝ => G (δ + (1 - δ) * p) (δ + (1 - δ) * r) + δ) (𝓝[>] 0)
      (𝓝 (G p r + 0)) := by
    have h3 : Tendsto (fun δ : ℝ => (δ + (1 - δ) * p, δ + (1 - δ) * r)) (𝓝 0) (𝓝 (p, r)) := by
      have : Continuous fun δ : ℝ => (δ + (1 - δ) * p, δ + (1 - δ) * r) := by fun_prop
      simpa using this.tendsto 0
    exact (((continuousAt_G hpm hrm).tendsto.comp h3).add tendsto_id).mono_left nhdsWithin_le_nhds
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ using h1 δ hδ

/-- The hypotheses on the density: `ρ` is positive on the closed diamond, of class `C¹` in a
neighbourhood `N`, of integral one, and `|∂_u ln ρ|, |∂_v ln ρ| ≤ K` on the closed diamond. -/
structure IsLipDensity (ρ : (Fin 2 → ℝ) → ℝ) (N : Set (Fin 2 → ℝ)) (K : ℝ) : Prop where
  isOpen : IsOpen N
  subset : closedDiamond ⊆ N
  smooth : ContDiffOn ℝ 1 ρ N
  pos : ∀ x ∈ closedDiamond, 0 < ρ x
  integral_eq_one : ∫ x in diamond, ρ x = 1
  bound : ∀ x ∈ closedDiamond, |D nullU ρ x| ≤ K * ρ x ∧ |D nullV ρ x| ≤ K * ρ x

lemma upper_bound {N : Set (Fin 2 → ℝ)} {K : ℝ} (hK0 : 0 < K) (hρ : IsLipDensity ρ N K)
    {τ : (Fin 2 → ℝ) → ℝ} (hτ : IsEntropicTimeOn (d := 1) diamond (dmass ρ) τ) :
    ∀ x ∈ diamond, τ x ≤ G (expo K (x 0 - x 1)) (expo K (x 0 + x 1)) := by
  intro x hx
  have hc : ∀ u, ContinuousAt (fun K => expo K u) K := fun u => by
    have c1 : Continuous fun K : ℝ => 1 - exp (-(K * u)) := by fun_prop
    have c2 : Continuous fun K : ℝ => 1 - exp (-K) := by fun_prop
    exact c1.continuousAt.div c2.continuousAt (expo_den hK0).ne'
  have hlim : Tendsto (fun K' => G (expo K' (x 0 - x 1)) (expo K' (x 0 + x 1))) (𝓝[>] K)
      (𝓝 (G (expo K (x 0 - x 1)) (expo K (x 0 + x 1)))) :=
    ((continuousAt_G (expo_mem hK0 hx.1) (expo_mem hK0 hx.2)).tendsto.comp
      ((hc _).tendsto.prodMk_nhds (hc _).tendsto)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with K' hK'
  have hK'' : K < K' := hK'
  refine upper_bound_strict hρ.isOpen hρ.subset hρ.smooth hρ.pos hρ.integral_eq_one
    (hK0.trans hK'') (fun y hy => ?_) hτ x hx
  have h0 := hρ.pos y hy
  obtain ⟨h1, h2⟩ := hρ.bound y hy
  have h3 := mul_lt_mul_of_pos_right hK'' h0
  constructor <;> rw [lt_div_iff₀ h0]
  · linarith [(abs_le.1 h1).1]
  · linarith [(abs_le.1 h2).1]

lemma IsLipDensity.rev {N : Set (Fin 2 → ℝ)} {K : ℝ} (hρ : IsLipDensity ρ N K) :
    IsLipDensity (fun x => ρ (NullEdge.rev x)) (NullEdge.rev ⁻¹' N) K := by
  have hD : ∀ e, ∀ x ∈ closedDiamond, D e (fun x => ρ (NullEdge.rev x)) x = -D e ρ (NullEdge.rev x) :=
    fun e x hx => by
      have hd : DifferentiableAt ℝ ρ (NullEdge.rev x) := (hρ.smooth.contDiffAt
        (hρ.isOpen.mem_nhds (hρ.subset (rev_mem_closed.2 hx)))).differentiableAt (by norm_num)
      have h : HasFDerivAt (fun x => ρ (NullEdge.rev x)) _ x :=
        hd.hasFDerivAt.comp x (hasFDerivAt_rev x)
      rw [D, h.fderiv]; simp [D]
  refine ⟨hρ.isOpen.preimage continuous_rev, fun x hx => hρ.subset (rev_mem_closed.2 hx), ?_,
    fun x hx => hρ.pos _ (rev_mem_closed.2 hx), ?_, fun x hx => ?_⟩
  · refine hρ.smooth.comp ?_ fun x hx => hx
    unfold NullEdge.rev; fun_prop
  · rw [← hρ.integral_eq_one]
    exact preserving_rev.integral_comp measurableEmbedding_rev ρ
  · rw [hD _ x hx, hD _ x hx, abs_neg, abs_neg]
    exact hρ.bound _ (rev_mem_closed.2 hx)

/-- **The two-sided bound.** Let `ρ` be a density of class `C¹` near the closed diamond, positive, of
integral `1`, with `|∂_u ln ρ|, |∂_v ln ρ| ≤ K`, `K > 0`. Every entropic time `τ` of `ρ dx` satisfies, at
every point of the diamond, with `𝖺₊ (s) = (1 - e ^ (-K s)) / (1 - e ^ (-K))` and
`𝖺₋ (s) = (e ^ (K s) - 1) / (e ^ K - 1)`,
`G (𝖺₋ (u), 𝖺₋ (v)) ≤ τ ≤ G (𝖺₊ (u), 𝖺₊ (v))`.
As `K → 0` both sides tend to the exact solution `G (u, v)`. This is a global and explicit form of the
bounds behind Theorem 14.1, for the null square of the plane. -/
theorem two_sided_bound {N : Set (Fin 2 → ℝ)} {K : ℝ} (hK0 : 0 < K) (hρ : IsLipDensity ρ N K)
    {τ : (Fin 2 → ℝ) → ℝ} (hτ : IsEntropicTimeOn (d := 1) diamond (dmass ρ) τ) :
    ∀ x ∈ diamond, G (expo (-K) (x 0 - x 1)) (expo (-K) (x 0 + x 1)) ≤ τ x ∧
      τ x ≤ G (expo K (x 0 - x 1)) (expo K (x 0 + x 1)) := by
  intro x hx
  refine ⟨?_, upper_bound hK0 hρ hτ x hx⟩
  have h := upper_bound hK0 hρ.rev hτ.rev (NullEdge.rev x) (rev_mem.2 hx)
  rw [rev_rev, rev_sub, rev_add] at h
  have h1 : 1 - (x 0 - x 1) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩
  have h2 : 1 - (x 0 + x 1) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩
  rw [← expo_one_sub hK0, ← expo_one_sub hK0, G_one_sub (expo_mem hK0 h1) (expo_mem hK0 h2)]
  linarith

end Profile

end EntropicTime.NullEdge
