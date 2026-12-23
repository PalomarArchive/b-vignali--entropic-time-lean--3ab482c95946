module

public import Mathlib
public import EntropicTime.WeakFail6

/-!
# The weak Euler-Lagrange equation can fail (Theorem 10.1)

In dimension `1 + 1` there is a bounded density, positive almost everywhere, whose entropic time `u` is
Lipschitz and does not solve the weak equation: `div (ρ A(du)) = (1/3) (δ_Q - δ_P)`, for two points `P` and `Q`
joined by a null segment. The mass `1/3` runs from `P` to `Q` along light rays, on which `u` is constant.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.WeakFail

/-- The first component of `A (du)` is integrable: apply the first variation inequality to the time
coordinate. -/
lemma integrable_A_fst : Integrable (fun x => (A (du x)).1) (mass (d := 1) ρ) := by
  have hσ : IsIsotone (d := 1) fun x : Fin 2 → ℝ => x 0 := by
    refine ⟨fun x hx => hx, fun x _ y _ h => ?_⟩
    have := (abs_nonneg _).trans (causalLE_iff.1 h)
    exact sub_nonneg.1 this
  have h1 := isFoliated.firstVar_le_one measurable_du hσ
  have hm : Measurable fun x => (A (du x)).1 := by
    have : (fun x => (A (du x)).1) = fun x => (q (du x))⁻¹ * (du x).1 := rfl
    rw [this]
    exact (continuous_q.measurable.comp measurable_du).inv.mul measurable_du.fst
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt ?_ (h1.trans_lt ENNReal.one_lt_top)
  refine lintegral_mono_ae ?_
  filter_upwards [timelike_du, isFoliated.ae_interior] with x hx hx'
  refine ENNReal.ofReal_le_ofReal ?_
  have hg : grad (d := 1) (fun x : Fin 2 → ℝ => x 0) x = (1, 0) := by
    have h2 : HasFDerivAt (fun x : Fin 2 → ℝ => x 0) (ContinuousLinearMap.proj (R := ℝ) 0) x :=
      hasFDerivAt_apply (𝕜 := ℝ) 0 x
    unfold grad
    rw [fderivWithin_of_mem_nhds (slab_mem_nhds (d := 1) hx'), h2.fderiv]
    ext i
    · simp
    · have hi : i.succ = (1 : Fin 2) := by fin_cases i; rfl
      simp only [hi]; simp
  rw [hg, pair]
  have := (timelike_A hx).fst_pos
  simp [abs_of_pos this]

/-- The derivative of a test function along `A (du)`. -/
noncomputable def D (φ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  pair ((openSlab 1).indicator (grad (d := 1) φ) x) (A (du x))

lemma measurable_A_du : Measurable fun x => A (du x) := by
  have h1 : Measurable (A : ℝ × EuclideanSpace ℝ (Fin 1) → _) := by
    have h2 : Continuous (sharp : ℝ × EuclideanSpace ℝ (Fin 1) → _) := by unfold sharp; fun_prop
    exact continuous_q.measurable.inv.smul h2.measurable
  exact h1.comp measurable_du

lemma measurable_D (φ : (Fin 2 → ℝ) → ℝ) : Measurable (D φ) := by
  have h1 : Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin 1)) × (ℝ × EuclideanSpace ℝ (Fin 1)) =>
      pair z.1 z.2 := by unfold pair; fun_prop
  have h2 := h1.measurable.comp ((measurable_grad_indicator (d := 1) φ).prodMk measurable_A_du)
  have h3 : D φ = (fun z : (ℝ × EuclideanSpace ℝ (Fin 1)) × (ℝ × EuclideanSpace ℝ (Fin 1)) =>
      pair z.1 z.2) ∘ fun x => ((openSlab 1).indicator (grad (d := 1) φ) x, A (du x)) := by
    funext x; simp only [D, Function.comp]
  rw [h3]; exact h2

lemma integrable_D {φ : (Fin 2 → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab 1)) :
    Integrable (D φ) (mass (d := 1) ρ) := by
  obtain ⟨B, hB⟩ := (isCompact_box (d := 1)).exists_bound_of_continuousOn
    ((continuousOn_grad hφ).mono box_subset_slab)
  refine (integrable_A_fst.const_mul (2 * B)).mono' (measurable_D φ).aestronglyMeasurable ?_
  have hbox : ∀ᵐ x ∂(mass (d := 1) ρ), x ∈ box 1 := (mass_ac ρ).ae_le
    (ae_restrict_mem measurableSet_box)
  filter_upwards [timelike_du, isFoliated.ae_interior, hbox] with x hx hx' hxb
  have h1 := hB x hxb
  have h2 := (timelike_A hx).causal
  have h3 := (timelike_A hx).fst_pos
  have a1 := (norm_fst_le (grad (d := 1) φ x)).trans h1
  have a2 := (norm_snd_le (grad (d := 1) φ x)).trans h1
  have hB0 := (norm_nonneg _).trans h1
  rw [D, indicator_of_mem hx', pair, Real.norm_eq_abs]
  have a3 := abs_real_inner_le_norm (grad (d := 1) φ x).2 (A (du x)).2
  have a4 : ‖(grad (d := 1) φ x).2‖ * ‖(A (du x)).2‖ ≤ B * (A (du x)).1 :=
    mul_le_mul a2 h2 (norm_nonneg _) hB0
  have a5 : |(grad (d := 1) φ x).1 * (A (du x)).1| ≤ B * (A (du x)).1 := by
    rw [abs_mul, abs_of_pos h3]
    exact mul_le_mul_of_nonneg_right a1 h3.le
  refine (abs_add_le _ _).trans ?_
  linarith

lemma continuous_arc (j h : Bool) (ω : ℝ) : Continuous (arc j h ω) := by
  unfold arc
  exact (cell j h).continuous_pt.comp ((continuous_traj _).comp (by fun_prop))

/-- **The balance along one trajectory**: the derivative of the test function has the integral
`φ E - φ F`, where `E` and `F` are the points where the trajectory reaches and leaves the front. -/
lemma integral_D_curve {φ : (Fin 2 → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab 1))
    (hφ0 : ∀ x : Fin 2 → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1)
    (n1 : ω ≠ 1 / 3) (n2 : ω ≠ 2 / 3) (h : Bool)
    (hi : IntegrableOn (fun s => D φ (Γ ((ω, h), s))) (Ioo (0 : ℝ) 1)) :
    ∫ s in Ioo (0 : ℝ) 1, D φ (Γ ((ω, h), s)) =
      φ (arc false h ω (1 / 2)) - φ (arc true h ω (1 / 2)) := by
  have hii : IntervalIntegrable (fun s => D φ (Γ ((ω, h), s))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]; exact hi
  have hi1 : IntervalIntegrable (fun s => D φ (Γ ((ω, h), s))) volume 0 (1 / 2) :=
    hii.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl (by norm_num))
  have hi2 : IntervalIntegrable (fun s => D φ (Γ ((ω, h), s))) volume (1 / 2) 1 :=
    hii.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  have hder : ∀ s ∈ Ioo (0 : ℝ) 1, s ∉ bad ω →
      HasDerivAt (fun s => φ (Γ ((ω, h), s))) (D φ (Γ ((ω, h), s))) s := by
    intro s hs hb
    have hin := Γ_interior hω h hs
    have h1 := (hφ.differentiableOn one_ne_zero _ (Ioo_subset_Icc_self hin)).hasFDerivWithinAt.hasFDerivAt
      (slab_mem_nhds (d := 1) hin)
    have h2 := h1.comp_hasDerivAt s (Γ_ode hω n1 n2 h hs hb).1
    rw [fderivWithin_eq_pair (d := 1), split_unsplit] at h2
    rw [D, indicator_of_mem (show Γ ((ω, h), s) ∈ openSlab 1 from hin), du_Γ hω h hs]
    exact h2
  have e1 : ∫ s in (0 : ℝ)..(1 / 2), D φ (Γ ((ω, h), s)) = φ (arc false h ω (1 / 2)) := by
    have key := integral_eq_of_hasDerivAt_off_countable_of_le (fun s => φ (arc false h ω s))
      (fun s => D φ (Γ ((ω, h), s))) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (countable_bad ω)
      (hφ.continuousOn.comp (continuous_arc false h ω).continuousOn fun s hs => ?_)
      (fun s hs => ?_) hi1
    · rw [key, hφ0 _ (Or.inl (arc_face h hω).1), sub_zero]
    · rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0]; exact ⟨(arc_face h hω).1.ge, (arc_face h hω).1.le.trans zero_le_one⟩
      · rw [arc_false]; exact Ioo_subset_Icc_self (pt_interior false h hω h0 hs.2)
    · refine (hder s ⟨hs.1.1, by linarith [hs.1.2]⟩ hs.2).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs.1.2] with r hr
      simp only [Γ, ite_eq_left (show r ≤ 1 / 2 from le_of_lt hr)]
  have e2 : ∫ s in (1 / 2 : ℝ)..1, D φ (Γ ((ω, h), s)) = - φ (arc true h ω (1 / 2)) := by
    have key := integral_eq_of_hasDerivAt_off_countable_of_le (fun s => φ (arc true h ω s))
      (fun s => D φ (Γ ((ω, h), s))) (show (1 / 2 : ℝ) ≤ 1 by norm_num) (countable_bad ω)
      (hφ.continuousOn.comp (continuous_arc true h ω).continuousOn fun s hs => ?_)
      (fun s hs => ?_) hi2
    · rw [key, hφ0 _ (Or.inr (arc_face h hω).2), zero_sub]
    · rcases hs.2.eq_or_lt with h0 | h0
      · rw [h0]; exact ⟨zero_le_one.trans (arc_face h hω).2.ge, (arc_face h hω).2.le⟩
      · rw [arc_true]
        exact Ioo_subset_Icc_self (pt_interior true h (one_sub_mem hω) (by linarith)
          (by linarith [hs.1]))
    · refine (hder s ⟨by linarith [hs.1.1], hs.1.2⟩ hs.2).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs.1.1] with r hr
      simp only [Γ, ite_eq_right (not_le.2 (show 1 / 2 < r from hr))]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, e1, e2]
  ring

/-- The point where the null segments start. -/
noncomputable def P : Fin 2 → ℝ := ![1 / 4, 0]
/-- The point where the null segments end. -/
noncomputable def Q : Fin 2 → ℝ := ![3 / 4, 1 / 2]

/-- The trajectories with label in `[1/3, 2/3]` reach the front at `P` and leave it at `Q`; the others cross
it at one point. -/
lemma jump {φ : (Fin 2 → ℝ) → ℝ} (hφp : Periodic (d := 1) φ) (ω : ℝ) (h : Bool) :
    φ (arc false h ω (1 / 2)) - φ (arc true h ω (1 / 2)) =
      (Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => φ P - φ Q) ω := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := pt_values
  have hP : φ ![1 / 4, 1] = φ P := by
    have hs : ![1 / 4, 0] + shift (d := 1) (fun _ => 1) = (![1 / 4, 1] : Fin 2 → ℝ) := by
      funext i; fin_cases i
      · simp [shift]
      · change (0 : ℝ) + ((1 : ℤ) : ℝ) = 1; norm_num
    rw [← hs]
    exact hφp ![1 / 4, 0] ⟨by simp, by simp; norm_num⟩ _
  have hP0 : φ ![1 / 4, 0] = φ P := rfl
  have hQ : φ ![3 / 4, 1 / 2] = φ Q := rfl
  rw [arc_false, arc_true, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, traj_half, traj_half]
  by_cases c1 : ω ≤ 2 / 3 <;> by_cases c2 : 1 - ω ≤ 2 / 3
  · rw [indicator_of_mem (show ω ∈ Icc (1 / 3 : ℝ) (2 / 3) from ⟨by linarith, c1⟩)]
    cases h <;> simp only [c1, c2, ite_true, h1, h3, h5, h7, hP, hP0, hQ]
  · rw [indicator_of_notMem (show ω ∉ Icc (1 / 3 : ℝ) (2 / 3) from fun h => c2 (by linarith [h.1]))]
    cases h <;> simp only [c1, c2, ite_true, ite_false, h1, h3, h6, h8, hP, hP0, sub_self]
  · rw [indicator_of_notMem (show ω ∉ Icc (1 / 3 : ℝ) (2 / 3) from fun h => c1 h.2)]
    cases h <;> simp only [c1, c2, ite_true, ite_false, h2, h4, h5, h7, hQ, sub_self]
  · linarith

/-- **The defect.** For every periodic test function `φ` of class `C¹` that vanishes on the faces,
`∫ dφ (ρ A(du)) dt dx = (1/3) (φ P - φ Q)`. -/
theorem defect {φ : (Fin 2 → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab 1)) (hφp : Periodic (d := 1) φ)
    (hφ0 : ∀ x : Fin 2 → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) :
    IntegrableOn (fun x => fderivWithin ℝ φ (slab 1) x (current (d := 1) ρ u x)) (box 1) ∧
    ∫ x in box 1, fderivWithin ℝ φ (slab 1) x (current (d := 1) ρ u x) = 1 / 3 * (φ P - φ Q) := by
  have hD := integrable_D hφ
  have hae : (fun x => fderivWithin ℝ φ (slab 1) x (current (d := 1) ρ u x)) =ᵐ[volume.restrict (box 1)]
      fun x => (ENNReal.ofReal (ρ x)).toReal • D φ x := by
    filter_upwards [ae_box_interior (d := 1)] with x hx
    have hx' : x ∈ openSlab 1 := hx.2
    rw [fderivWithin_current (d := 1), ENNReal.toReal_ofReal (ρ_nonneg x), smul_eq_mul, D, du,
      indicator_of_mem hx', indicator_of_mem hx']
  have hρm := measurable_ρ.ennreal_ofReal
  have hfin : ∀ᵐ x ∂(volume.restrict (box 1)), ENNReal.ofReal (ρ x) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · refine Integrable.congr ?_ hae.symm
    exact (integrable_withDensity_iff_integrable_smul' hρm hfin).1 hD
  rw [integral_congr_ae hae, ← integral_withDensity_eq_integral_toReal_smul hρm hfin]
  change ∫ x, D φ x ∂(mass (d := 1) ρ) = _
  rw [← map_Γ] at hD ⊢
  have hDm := (measurable_D φ).aestronglyMeasurable (μ := Measure.map Γ
    (α.prod (volume.restrict (Ioo (0 : ℝ) 1))))
  have hD2 : Integrable (fun z => D φ (Γ z)) (α.prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    (integrable_map_measure hDm measurable_Γ.aemeasurable).1 hD
  rw [integral_map measurable_Γ.aemeasurable hDm, integral_prod _ hD2]
  have hin : ∀ᵐ w ∂α, ∫ s in Ioo (0 : ℝ) 1, D φ (Γ (w, s)) =
      (Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => φ P - φ Q) w.1 := by
    have h4 : ∀ᵐ w ∂α, w.1 ∈ Ioo (0 : ℝ) 1 ∧ w.1 ≠ 1 / 3 ∧ w.1 ≠ 2 / 3 :=
      ae_α fun ω a b c _ => ⟨a, b, c⟩
    filter_upwards [hD2.prod_right_ae, h4] with w hw hw'
    rw [← jump hφp w.1 w.2]
    exact integral_D_curve hφ hφ0 hw'.1 hw'.2.1 hw'.2.2 w.2 hw
  rw [integral_congr_ae hin, α, integral_fun_fst (fun ω : ℝ =>
    (Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => φ P - φ Q) ω)]
  rw [probReal_univ, one_smul, setIntegral_indicator measurableSet_Icc,
    show Ioo (0 : ℝ) 1 ∩ Icc (1 / 3) (2 / 3) = Icc (1 / 3) (2 / 3) from
      inter_eq_right.2 fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
  norm_num

/-- `ρ` has integral one. -/
lemma integral_ρ : ∫ x in box 1, ρ x = 1 := by
  have h1 : mass (d := 1) ρ univ = 1 := measure_univ
  rw [mass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall ρ_nonneg)
    measurable_ρ.aestronglyMeasurable, h1, ENNReal.toReal_one]

/-- `u` is the unique maximizer of the entropy among all isotone functions. -/
theorem maximizer {σ : (Fin 2 → ℝ) → ℝ} (hσ : IsIsotone (d := 1) σ) :
    entropy (mass (d := 1) ρ) (grad (d := 1) σ) ≤ entropy (mass (d := 1) ρ) (grad (d := 1) u) ∧
      (entropy (mass (d := 1) ρ) (grad (d := 1) σ) = entropy (mass (d := 1) ρ) (grad (d := 1) u) ↔
        EqOn σ u (box 1)) := by
  have h := isFoliated.calibration measurable_du timelike_du integrable_log_q hσ
  rw [entropy_congr du_ae.symm]
  refine ⟨h.1, fun h1 => eqOn_of_grad hσ (h.2.1 h1), fun h1 => h.2.2 ?_⟩
  refine Filter.EventuallyEq.trans ?_ du_ae.symm
  refine (mass_ac ρ).ae_le ?_
  have hint : ∀ᵐ x ∂(volume.restrict (box 1)), x ∈ interior (box 1) := by
    have h2 : (interior (box 1) : Set (Fin 2 → ℝ)) =ᵐ[volume] box 1 := by
      refine interior_ae_eq_of_null_frontier ?_
      exact (convex_Icc (0 : Fin 2 → ℝ) 1).addHaar_frontier volume
    filter_upwards [ae_restrict_mem measurableSet_box, ae_restrict_of_ae h2] with x hx hx'
    exact hx'.mpr hx
  filter_upwards [hint] with x hx
  have h3 : σ =ᶠ[𝓝 x] u := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy using h1 (interior_subset hy)
  have h4 : fderivWithin ℝ σ (slab 1) x = fderivWithin ℝ u (slab 1) x :=
    (h3.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h3.eq_of_nhds
  simp only [grad, h4]

/-- **The weak Euler-Lagrange equation can fail** (Theorem 10.1, the density bounded above).

On the flat slab `[0, 1] × ℝ / ℤ` of dimension `1 + 1` (functions on the covering `Fin 2 → ℝ`, time first), let
`P = (1/4, 0)` and `Q = (3/4, 1/2)`: they are joined by two null segments. There are a density `ρ` and a
function `u` such that:

* `ρ` is a probability density, periodic, bounded, and positive almost everywhere;
* `u` is Lipschitz, periodic, isotone, equal to `0` on the lower face and to `1` on the upper face;
* `u` has finite entropy and is the unique maximizer of the entropy among **all** isotone functions with
  values in `[0, 1]` (no continuity, no periodicity and no boundary value is assumed for the competitors;
  since the mass is on the fundamental domain `box 1`, uniqueness is there);
* for every periodic test function `φ` of class `C¹` that vanishes on the faces,
  `∫ dφ (ρ A(du)) dt dx = (1/3) (φ P - φ Q)`, that is `div (ρ A(du)) = (1/3) (δ_Q - δ_P)`;
* in particular the weak equation is false: the integral is not zero for some `φ` of class `C^∞` on the plane,
  periodic, with support in the open slab.

Differences with the article: the slab has height `1` instead of `3` (with circles of length `1` in both cases),
and the density is another one, given by simpler sectors; it is defined up to the faces without a collar.
This is the second density of Theorem 10.1; for the first one see `weak_equation_can_fail_low`. That the essential
infimum of `ρ` is `0`, and the products with a flat torus, are not stated. Nothing is assumed. The uniqueness is proved here directly. -/
theorem weak_equation_can_fail :
    ∃ (ρ u : (Fin 2 → ℝ) → ℝ) (C : ℝ),
      (Measurable ρ ∧ Periodic (d := 1) ρ ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ C) ∧
        (∀ᵐ x ∂(volume.restrict (slab 1)), 0 < ρ x) ∧ ∫ x in box 1, ρ x = 1) ∧
      (LipschitzWith 32 u ∧ Periodic (d := 1) u ∧ IsIsotone (d := 1) u ∧
        (∀ x, x 0 = 0 → u x = 0) ∧ (∀ x, x 0 = 1 → u x = 1)) ∧
      (entropy (mass (d := 1) ρ) (grad (d := 1) u) ≠ ⊥ ∧
        entropy (mass (d := 1) ρ) (grad (d := 1) u) ≠ ⊤ ∧
        ∀ σ, IsIsotone (d := 1) σ →
          entropy (mass (d := 1) ρ) (grad (d := 1) σ) ≤ entropy (mass (d := 1) ρ) (grad (d := 1) u) ∧
          (entropy (mass (d := 1) ρ) (grad (d := 1) σ) = entropy (mass (d := 1) ρ) (grad (d := 1) u) ↔
            EqOn σ u (box 1))) ∧
      (∀ φ : (Fin 2 → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → Periodic (d := 1) φ →
        (∀ x, x 0 = 0 ∨ x 0 = 1 → φ x = 0) →
        IntegrableOn (fun x => fderivWithin ℝ φ (slab 1) x (current (d := 1) ρ u x)) (box 1) ∧
        ∫ x in box 1, fderivWithin ℝ φ (slab 1) x (current (d := 1) ρ u x) =
          1 / 3 * (φ ![1 / 4, 0] - φ ![3 / 4, 1 / 2])) ∧
      (∃ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x (k : ℤ), φ (x + ![0, (k : ℝ)]) = φ x) ∧
        (∀ x, φ x ≠ 0 → x 0 ∈ Icc (1 / 8 : ℝ) (3 / 8)) ∧
        ∫ x in box 1, fderivWithin ℝ φ (slab 1) x (current (d := 1) ρ u x) ≠ 0) := by
  refine ⟨ρ, u, 128 * Real.exp 14, ⟨measurable_ρ, ρ_periodic, fun x => ⟨ρ_nonneg x, ρ_le x⟩, ?_,
    integral_ρ⟩, ⟨u_lipschitz, u_periodic, u_isIsotone, fun x => u_bottom, fun x => u_top⟩, ⟨?_, ?_,
    fun σ hσ => maximizer hσ⟩, fun φ h1 h2 h3 => defect h1 h2 h3, ?_⟩
  · have h1 : ∀ᵐ x ∂(volume.restrict (slab 1)), x 0 ∈ Ioo (0 : ℝ) 1 := by
      have h2 : ∀ᵐ x : Fin 2 → ℝ, x 0 ≠ 0 ∧ x 0 ≠ 1 := by
        have h3 := (volume_preserving_finTwoArrow ℝ).quasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_fst.ae ((Measure.ae_ne volume (0 : ℝ)).and
            (Measure.ae_ne volume (1 : ℝ))))
        exact h3
      filter_upwards [ae_restrict_mem (measurable_pi_apply 0 measurableSet_Icc), ae_restrict_of_ae h2]
        with x hx hx'
      exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx'.1), lt_of_le_of_ne hx.2 hx'.2⟩
    filter_upwards [h1, ae_restrict_of_ae ρ_pos_ae] with x a b using b a
  · rw [← entropy_congr du_ae, entropy_eq_integral timelike_du integrable_log_q]
    exact EReal.coe_ne_bot _
  · rw [← entropy_congr du_ae, entropy_eq_integral timelike_du integrable_log_q]
    exact EReal.coe_ne_top _
  · let b : ContDiffBump (1 / 4 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
    have hb : ∀ t, b t ≠ 0 → |t - 1 / 4| < 1 / 8 := fun t ht => by
      have : t ∈ Function.support b := ht
      rw [b.support_eq] at this
      exact this
    have hsm : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin 2 → ℝ => b (x 0) := b.contDiff.comp (by fun_prop)
    have h0 : ∀ t : ℝ, 1 / 8 ≤ |t - 1 / 4| → b t = 0 := fun t ht => by
      by_contra h; exact absurd (hb t h) (not_lt.2 ht)
    refine ⟨fun x => b (x 0), hsm, fun x k => by simp, fun x hx => ?_, ?_⟩
    · have := abs_lt.1 (hb _ hx)
      constructor <;> linarith [this.1, this.2]
    · rw [(defect (φ := fun x => b (x 0)) (hsm.of_le (by simp)).contDiffOn (fun x _ k => by simp [shift]) ?_).2]
      · have h1 : b (P 0) = 1 := b.one_of_mem_closedBall (by simp [P]; exact b.rIn_pos.le)
        have h2 : b (Q 0) = 0 := h0 _ (by simp [Q]; norm_num [abs_of_pos])
        simp only [h1, h2]; norm_num
      · rintro x (h | h) <;> refine h0 _ ?_ <;> rw [h] <;> norm_num [abs_of_pos, abs_of_neg]

end EntropicTime.WeakFail
