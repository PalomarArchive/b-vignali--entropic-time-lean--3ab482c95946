module

public import Mathlib
public import EntropicTime.Trajectories
public import EntropicTime.Tilt

/-!
# The exact solution of the uniform square, and barriers

* `G_equation`, `G_boundary`: the explicit function `G (x, y) = Φ ((Φ⁻¹ x + Φ⁻¹ y) / √2)` solves
  `∂_x (1 / G_x) + ∂_y (1 / G_y) = 0` on `(0, 1)²` with `G_x, G_y > 0`; its boundary behaviour.
* `IsFoliatedIn.calibration`, `IsFoliatedIn.unique`: the calibration by trajectories on an arbitrary
  open region of `ℝ^{1+d}`, among all isotone functions, continuous or not.
* `uniform_square`: `G (u, v)` is the entropic time of the uniform probability of the diamond
  `0 < u, v < 1`, `u = t - x`, `v = t + x`, and the only one.
* `double_null_identity` (Lemma 14.7, in the plane, arbitrary density), `exact_barrier` and
  `barrier_sign` (Corollary 14.8).

The metric is `dt² - dx² = du dv`. With the metric `2 du dv` of the article the entropies differ by
the additive constant `½ ln 2`, and the maximizers are the same. The comparison with the barriers is in
`NullEdge.lean`, its consequences near an edge in `NullProfile.lean`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Real ProbabilityTheory
open scoped ENNReal

namespace EntropicTime.Barrier

/-! ## The Gaussian distribution function and its inverse -/

section Gaussian

/-- The standard Gaussian density. -/
noncomputable def dens (a : ℝ) : ℝ := gaussianPDFReal 0 1 a

/-- The standard Gaussian distribution function `Φ`. -/
noncomputable def Φ (a : ℝ) : ℝ := cdf (gaussianReal 0 1) a

/-- The inverse `Φ⁻¹ : (0, 1) → ℝ` (extended by `0` outside `(0, 1)`). -/
noncomputable def Φinv : ℝ → ℝ := Function.extend Φ id fun _ => 0

lemma dens_eq (a : ℝ) : dens a = (√(2 * π))⁻¹ * exp (-a ^ 2 / 2) := by
  simp [dens, gaussianPDFReal]

lemma dens_pos (a : ℝ) : 0 < dens a := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma hasDerivAt_dens (a : ℝ) : HasDerivAt dens (-a * dens a) a := by
  have h : dens = fun a => (√(2 * π))⁻¹ * exp (-a ^ 2 / 2) := funext dens_eq
  rw [h]
  have h1 : HasDerivAt (fun a : ℝ => -a ^ 2 / 2) (-a) a :=
    (((hasDerivAt_pow 2 a).fun_neg).div_const 2).congr_deriv (by simp; ring)
  exact (h1.exp.const_mul _).congr_deriv (by ring)

lemma continuous_dens : Continuous dens :=
  continuous_iff_continuousAt.2 fun a => (hasDerivAt_dens a).continuousAt

lemma dens_le (a : ℝ) : dens a ≤ (√(2 * π))⁻¹ := by
  rw [dens_eq]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg a]))

lemma Φ_eq (a : ℝ) : Φ a = ∫ t in Iic a, dens t := by
  rw [Φ, cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal]
  · rfl
  · exact integral_nonneg fun t => gaussianPDFReal_nonneg _ _ _

lemma integrable_dens : Integrable dens := integrable_gaussianPDFReal 0 1

lemma hasDerivAt_Φ (a : ℝ) : HasDerivAt Φ (dens a) a := by
  have h : Φ = fun a => Φ 0 + ∫ t in (0 : ℝ)..a, dens t := funext fun a => by
    rw [← intervalIntegral.integral_Iic_sub_Iic integrable_dens.integrableOn
      integrable_dens.integrableOn, Φ_eq, Φ_eq]; ring
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (continuous_dens.intervalIntegrable _ _)
    (continuous_dens.stronglyMeasurableAtFilter _ _) continuous_dens.continuousAt).const_add _

lemma continuous_Φ : Continuous Φ :=
  continuous_iff_continuousAt.2 fun a => (hasDerivAt_Φ a).continuousAt

lemma strictMono_Φ : StrictMono Φ :=
  strictMono_of_deriv_pos fun a => by rw [(hasDerivAt_Φ a).deriv]; exact dens_pos a

lemma tendsto_Φ_atBot : Tendsto Φ atBot (𝓝 0) := tendsto_cdf_atBot _

lemma tendsto_Φ_atTop : Tendsto Φ atTop (𝓝 1) := tendsto_cdf_atTop _

lemma Φ_mem (a : ℝ) : Φ a ∈ Ioo (0 : ℝ) 1 :=
  ⟨(cdf_nonneg _ (a - 1)).trans_lt (strictMono_Φ (by linarith)),
    (strictMono_Φ (show a < a + 1 by linarith)).trans_le (cdf_le_one _ _)⟩

lemma Φ_neg (a : ℝ) : Φ (-a) = 1 - Φ a := by
  have h : ∀ x, HasDerivAt (fun x => Φ (-x) + Φ x) 0 x := fun x => by
    have h1 : HasDerivAt (fun x => Φ (-x)) (dens (-x) * -1) x :=
      (hasDerivAt_Φ (-x)).comp x (hasDerivAt_neg x)
    refine (h1.add (hasDerivAt_Φ x)).congr_deriv ?_
    simp [dens_eq]
  have h2 := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) fun x => (h x).deriv
  have h3 : Tendsto (fun x => Φ (-x) + Φ x) atTop (𝓝 (0 + 1)) :=
    (tendsto_Φ_atBot.comp tendsto_neg_atTop_atBot).add tendsto_Φ_atTop
  have h4 : Φ (-a) + Φ a = 0 + 1 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun x => ?_) h3
    exact h2 a x
  linarith

lemma Φinv_Φ (a : ℝ) : Φinv (Φ a) = a := strictMono_Φ.injective.extend_apply _ _ _

lemma range_Φ : range Φ = Ioo 0 1 := by
  refine Subset.antisymm (by rintro _ ⟨a, rfl⟩; exact Φ_mem a) fun y hy => ?_
  obtain ⟨a, ha⟩ := (tendsto_Φ_atBot.eventually (gt_mem_nhds hy.1)).exists
  obtain ⟨b, hb⟩ := (tendsto_Φ_atTop.eventually (lt_mem_nhds hy.2)).exists
  exact mem_range_of_exists_le_of_exists_ge continuous_Φ ⟨a, ha.le⟩ ⟨b, hb.le⟩

lemma Φ_Φinv {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : Φ (Φinv y) = y := by
  rw [← range_Φ] at hy
  obtain ⟨a, rfl⟩ := hy
  rw [Φinv_Φ]

lemma strictMonoOn_Φinv : StrictMonoOn Φinv (Ioo 0 1) := fun x hx y hy h => by
  rw [← strictMono_Φ.lt_iff_lt, Φ_Φinv hx, Φ_Φinv hy]; exact h

lemma measurable_Φinv : Measurable Φinv :=
  (continuous_Φ.measurableEmbedding strictMono_Φ.injective).measurable_extend measurable_id
    measurable_const

lemma continuousAt_Φinv {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : ContinuousAt Φinv y := by
  refine strictMonoOn_Φinv.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hy) ?_
  have : Φinv '' Ioo 0 1 = univ := eq_univ_of_forall fun a => ⟨Φ a, Φ_mem a, Φinv_Φ a⟩
  rw [this]; exact univ_mem

lemma hasDerivAt_Φinv {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt Φinv (dens (Φinv y))⁻¹ y :=
  (hasDerivAt_Φ _).of_local_left_inverse (continuousAt_Φinv hy) (dens_pos _).ne'
    (mem_of_superset (isOpen_Ioo.mem_nhds hy) fun _ => Φ_Φinv)

lemma Φinv_one_sub {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : Φinv (1 - y) = -Φinv y := by
  rw [← Φinv_Φ (-Φinv y), Φ_neg, Φ_Φinv hy]

lemma tendsto_Φinv_zero : Tendsto Φinv (𝓝[Ioo 0 1] 0) atBot := by
  refine tendsto_atBot.2 fun a => ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Φ_mem a).1)]
    with y hy hya
  rw [← strictMono_Φ.le_iff_le, Φ_Φinv hy]
  exact le_of_lt hya

lemma tendsto_Φinv_one : Tendsto Φinv (𝓝[Ioo 0 1] 1) atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (Φ_mem a).2)]
    with y hy hya
  rw [← strictMono_Φ.le_iff_le, Φ_Φinv hy]
  exact le_of_lt hya

/-- The image of the Gaussian law by `Φ` is the uniform law. -/
lemma map_Φ : (gaussianReal 0 1).map Φ = volume.restrict (Ioo (0 : ℝ) 1) := by
  have h1 : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have h2 : IsProbabilityMeasure ((gaussianReal 0 1).map Φ) :=
    (Measure.isProbabilityMeasure_map_iff continuous_Φ.measurable.aemeasurable).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply continuous_Φ.measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  by_cases h0 : a ≤ 0
  · have e1 : Φ ⁻¹' Iic a = ∅ := by
      ext x; simpa using h0.trans_lt (Φ_mem x).1
    have e2 : Iic a ∩ Ioo (0 : ℝ) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨h, h', -⟩; linarith
    rw [e1, e2]; simp
  by_cases h3 : 1 ≤ a
  · have e1 : Φ ⁻¹' Iic a = univ := eq_univ_of_forall fun x => (Φ_mem x).2.le.trans h3
    have e2 : Iic a ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 :=
      inter_eq_right.2 fun x hx => hx.2.le.trans h3
    rw [e1, e2]; simp
  push Not at h0 h3
  have e1 : Φ ⁻¹' Iic a = Iic (Φinv a) := by
    ext x
    rw [mem_preimage, mem_Iic, mem_Iic, ← strictMono_Φ.le_iff_le (b := Φinv a), Φ_Φinv ⟨h0, h3⟩]
  have e2 : Iic a ∩ Ioo (0 : ℝ) 1 = Ioc 0 a := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨h', h, h'.trans_lt h3⟩
  rw [e1, e2, ← ofReal_cdf]
  change ENNReal.ofReal (Φ (Φinv a)) = _
  rw [Φ_Φinv ⟨h0, h3⟩]; simp

/-- The image of the uniform law by `Φ⁻¹` is the Gaussian law. -/
lemma map_Φinv : (volume.restrict (Ioo (0 : ℝ) 1)).map Φinv = gaussianReal 0 1 := by
  rw [← map_Φ, Measure.map_map measurable_Φinv continuous_Φ.measurable]
  have : Φinv ∘ Φ = id := funext Φinv_Φ
  rw [this, Measure.map_id]

end Gaussian

/-! ## The explicit solution `G` -/

section Explicit

/-- The model solution `G (x, y) = Φ ((Φ⁻¹ x + Φ⁻¹ y) / √2)`, on the square `(0, 1)²` in null
coordinates. -/
noncomputable def G (x y : ℝ) : ℝ := Φ ((Φinv x + Φinv y) / √2)

lemma G_mem (x y : ℝ) : G x y ∈ Ioo (0 : ℝ) 1 := Φ_mem _

lemma G_comm (x y : ℝ) : G x y = G y x := by rw [G, G, add_comm]

/-- The derivative of `G` in the first variable. -/
noncomputable def Gx (x y : ℝ) : ℝ := dens ((Φinv x + Φinv y) / √2) / (√2 * dens (Φinv x))

lemma Gx_pos (x y : ℝ) : 0 < Gx x y :=
  div_pos (dens_pos _) (mul_pos (by positivity) (dens_pos _))

lemma hasDerivAt_G {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun x => G x y) (Gx x y) x := by
  have h1 := ((hasDerivAt_Φinv hx).add_const (Φinv y)).div_const (√2)
  refine ((hasDerivAt_Φ _).comp x h1).congr_deriv ?_
  have := (dens_pos (Φinv x)).ne'
  rw [Gx]; field_simp

lemma hasDerivAt_G' (x : ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => G x y) (Gx y x) y := by
  simpa only [G_comm] using hasDerivAt_G hy x

/-- The derivative of `1 / G_x` in the first variable. -/
lemma hasDerivAt_inv_Gx {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun x => 1 / Gx x y) ((-√2 * Φinv x + (Φinv x + Φinv y) / √2) /
      dens ((Φinv x + Φinv y) / √2)) x := by
  have hi := hasDerivAt_Φinv hx
  have h1 := (hi.add_const (Φinv y)).div_const (√2)
  have h2 := ((hasDerivAt_dens _).comp x h1)
  have h3 := ((hasDerivAt_dens _).comp x hi).const_mul (√2)
  have h4 := h3.fun_div h2 (dens_pos _).ne'
  have h5 : (fun x => 1 / Gx x y) = fun x => √2 * (dens ∘ Φinv) x /
      (dens ∘ fun x => (Φinv x + Φinv y) / √2) x := funext fun x => by
    simp [Gx]
  rw [h5]
  refine h4.congr_deriv ?_
  have e1 := (dens_pos (Φinv x)).ne'
  have e2 := (dens_pos ((Φinv x + Φinv y) / √2)).ne'
  have e3 : √2 ≠ 0 := by positivity
  have e4 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  simp only [Function.comp]
  field_simp
  ring

/-- **The equation of the model solution**: `∂_x (1 / G_x) + ∂_y (1 / G_y) = 0` at every point of
`(0, 1)²`, where `G_x (x, y) = Gx x y` and `G_y (x, y) = Gx y x` by the symmetry of `G`; both are positive
(`Gx_pos`). -/
theorem G_equation {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    deriv (fun x => 1 / Gx x y) x + deriv (fun y => 1 / Gx y x) y = 0 := by
  rw [(hasDerivAt_inv_Gx hx y).deriv, (hasDerivAt_inv_Gx hy x).deriv, add_comm (Φinv y), ← add_div]
  have e4 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have : -√2 * Φinv x + (Φinv x + Φinv y) / √2 + (-√2 * Φinv y + (Φinv x + Φinv y) / √2) = 0 := by
    field_simp
    linear_combination (-Φinv x - Φinv y) * e4
  rw [this, zero_div]

lemma contDiff_dens {n : WithTop ℕ∞} : ContDiff ℝ n dens := by
  have h : dens = fun a => (√(2 * π))⁻¹ * exp (-a ^ 2 / 2) := funext dens_eq
  rw [h]; fun_prop

lemma contDiff_Φ : ContDiff ℝ 2 Φ := by
  have h : deriv Φ = dens := funext fun a => (hasDerivAt_Φ a).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun a => (hasDerivAt_Φ a).differentiableAt, by simp, h ▸ contDiff_dens⟩

lemma contDiffOn_Φinv : ContDiffOn ℝ 2 Φinv (Ioo 0 1) := by
  have h : EqOn (deriv Φinv) (fun y => (dens (Φinv y))⁻¹) (Ioo 0 1) := fun y hy =>
    (hasDerivAt_Φinv hy).deriv
  have hd : DifferentiableOn ℝ Φinv (Ioo 0 1) := fun y hy =>
    (hasDerivAt_Φinv hy).differentiableAt.differentiableWithinAt
  have h1 : ContDiffOn ℝ 1 Φinv (Ioo 0 1) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hd, by simp, (contDiffOn_zero.2 ?_).congr h⟩
    exact (continuous_dens.comp_continuousOn hd.continuousOn).inv₀ fun y _ => (dens_pos _).ne'
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨hd, by simp, ((contDiff_dens.comp_contDiffOn h1).inv fun y _ => (dens_pos _).ne').congr h⟩

lemma contDiffOn_G : ContDiffOn ℝ 2 (fun z : ℝ × ℝ => G z.1 z.2) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  refine contDiff_Φ.comp_contDiffOn (ContDiffOn.div_const (ContDiffOn.add ?_ ?_) _)
  · exact contDiffOn_Φinv.comp contDiffOn_fst fun z hz => hz.1
  · exact contDiffOn_Φinv.comp contDiffOn_snd fun z hz => hz.2

lemma G_mono {x x' y y' : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx' : x' ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hy' : y' ∈ Ioo (0 : ℝ) 1) (h : x ≤ x') (h' : y ≤ y') :
    G x y ≤ G x' y' := by
  have h1 := strictMonoOn_Φinv.monotoneOn hx hx' h
  have h2 := strictMonoOn_Φinv.monotoneOn hy hy' h'
  refine strictMono_Φ.monotone ?_
  gcongr

/-- The time reversal `G (1 - x, 1 - y) = 1 - G (x, y)`. -/
lemma G_one_sub {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    G (1 - x) (1 - y) = 1 - G x y := by
  rw [G, Φinv_one_sub hx, Φinv_one_sub hy, ← neg_add, neg_div, Φ_neg, G]

/-- **Boundary behaviour of the model solution** on the square `Q = (0, 1)²`. It tends to `0` at the
points of the past edges `{0} × [0, 1)` and `[0, 1) × {0}`, to `1` at the points of the future edges
`{1} × (0, 1]` and `(0, 1] × {1}`. At the two remaining corners `(0, 1)` and `(1, 0)` it has no limit:
every value `h ∈ (0, 1)` is taken in every neighbourhood of the corner. -/
theorem G_boundary :
    (∀ y ∈ Ico (0 : ℝ) 1,
      Tendsto (fun z : ℝ × ℝ => G z.1 z.2) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (0, y)) (𝓝 0) ∧
      Tendsto (fun z : ℝ × ℝ => G z.1 z.2) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (y, 0)) (𝓝 0)) ∧
    (∀ y ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun z : ℝ × ℝ => G z.1 z.2) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (1, y)) (𝓝 1) ∧
      Tendsto (fun z : ℝ × ℝ => G z.1 z.2) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (y, 1)) (𝓝 1)) ∧
    ∀ h ∈ Ioo (0 : ℝ) 1,
      (∃ᶠ z in 𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 1), G z.1 z.2 = h) ∧
      (∃ᶠ z in 𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (1, 0), G z.1 z.2 = h) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hfst : ∀ a b : ℝ, Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (a, b))
      (𝓝[Ioo 0 1] a) := fun a b =>
    tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto (a, b)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz => hz.1⟩
  have hswap : ∀ a b : ℝ, Tendsto (Prod.swap : ℝ × ℝ → ℝ × ℝ) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (a, b))
      (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (b, a)) := fun a b =>
    tendsto_nhdsWithin_iff.2 ⟨(continuous_swap.tendsto (a, b)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz => ⟨hz.2, hz.1⟩⟩
  have past : ∀ y ∈ Ico (0 : ℝ) 1,
      Tendsto (fun z : ℝ × ℝ => G z.1 z.2) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (0, y)) (𝓝 0) := by
    intro y hy
    obtain ⟨y₁, h1, h1'⟩ := exists_between hy.2
    have hlim : Tendsto (fun z : ℝ × ℝ => G z.1 y₁) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (0, y)) (𝓝 0) :=
      tendsto_Φ_atBot.comp (Tendsto.atBot_div_const h2 (tendsto_atBot_add_const_right _ _
        (tendsto_Φinv_zero.comp (hfst 0 y))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun z => (G_mem _ _).1.le) ?_
    have h3 : ∀ᶠ z : ℝ × ℝ in 𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (0, y), z.2 < y₁ :=
      mem_nhdsWithin_of_mem_nhds ((continuous_snd.tendsto ((0 : ℝ), y)).eventually (gt_mem_nhds h1))
    filter_upwards [h3, self_mem_nhdsWithin] with z hz hzQ
    exact G_mono hzQ.1 hzQ.1 hzQ.2 ⟨hy.1.trans_lt h1, h1'⟩ le_rfl hz.le
  have future : ∀ y ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun z : ℝ × ℝ => G z.1 z.2) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (1, y)) (𝓝 1) := by
    intro y hy
    obtain ⟨y₁, h1, h1'⟩ := exists_between hy.1
    have hlim : Tendsto (fun z : ℝ × ℝ => G z.1 y₁) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (1, y)) (𝓝 1) :=
      tendsto_Φ_atTop.comp (Tendsto.atTop_div_const h2 (tendsto_atTop_add_const_right _ _
        (tendsto_Φinv_one.comp (hfst 1 y))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
      (Eventually.of_forall fun z => (G_mem _ _).2.le)
    have h3 : ∀ᶠ z : ℝ × ℝ in 𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (1, y), y₁ < z.2 :=
      mem_nhdsWithin_of_mem_nhds ((continuous_snd.tendsto ((1 : ℝ), y)).eventually (lt_mem_nhds h1'))
    filter_upwards [h3, self_mem_nhdsWithin] with z hz hzQ
    exact G_mono hzQ.1 hzQ.1 ⟨h1, h1'.trans_le hy.2⟩ hzQ.2 le_rfl hz.le
  have corner : ∀ h ∈ Ioo (0 : ℝ) 1,
      ∃ᶠ z in 𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 1), G z.1 z.2 = h := by
    intro h hh
    let c : ℝ → ℝ × ℝ := fun a => (Φ (-a), Φ (√2 * Φinv h + a))
    have hc : Tendsto c atTop (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 1)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun a => ⟨Φ_mem _, Φ_mem _⟩⟩
      exact (tendsto_Φ_atBot.comp tendsto_neg_atTop_atBot).prodMk_nhds
        (tendsto_Φ_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id))
    refine hc.frequently (Eventually.of_forall fun a => ?_).frequently
    simp only [c, G, Φinv_Φ]
    rw [show (-a + (√2 * Φinv h + a)) / √2 = Φinv h by field_simp; ring, Φ_Φinv hh]
  refine ⟨fun y hy => ⟨past y hy, ?_⟩, fun y hy => ⟨future y hy, ?_⟩, fun h hh => ⟨corner h hh, ?_⟩⟩
  · exact ((past y hy).comp (hswap y 0)).congr fun z => G_comm _ _
  · exact ((future y hy).comp (hswap y 1)).congr fun z => G_comm _ _
  · refine (hswap 0 1).frequently ((corner h hh).mono fun z hz => ?_)
    rw [← hz]; exact G_comm _ _

end Explicit

/-! ## Calibration by trajectories in an arbitrary region -/

section Region
variable {d : ℕ}

/-- The differential of `σ`, given by its components in the coordinates `(t, x₁, …, x_d)`. In the
interior of the slab it is `EntropicTime.grad`. -/
noncomputable def dGrad (σ : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) :=
  (fderiv ℝ σ x (Pi.single 0 1), WithLp.toLp 2 fun i => fderiv ℝ σ x (Pi.single i.succ 1))

/-- The isotone functions on the region `R` with values in `[0, 1]`, continuous or not. -/
structure IsIsotoneOn (R : Set (Fin (d + 1) → ℝ)) (σ : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  mem_Icc : ∀ x ∈ R, σ x ∈ Icc (0 : ℝ) 1
  isotone : ∀ x ∈ R, ∀ y ∈ R, CausalLE x y → σ x ≤ σ y

/-- The measure `μ` is foliated, in the region `R`, by the trajectories of the field `A p`, with labels
in the probability space `(Ω, α)`. This is `IsFoliated` with the slab replaced by `R`. -/
structure IsFoliatedIn {Ω : Type*} [MeasurableSpace Ω] (R : Set (Fin (d + 1) → ℝ))
    (μ : Measure (Fin (d + 1) → ℝ)) (p : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d))
    (α : Measure Ω) (Γ : Ω × ℝ → (Fin (d + 1) → ℝ)) : Prop where
  measurable : Measurable Γ
  map_eq : Measure.map Γ (α.prod (volume.restrict (Ioo (0 : ℝ) 1))) = μ
  mem : ∀ᵐ ω ∂α, ∀ s ∈ Ioo (0 : ℝ) 1, Γ (ω, s) ∈ R
  causal : ∀ᵐ ω ∂α, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo (0 : ℝ) 1, s ≤ s' →
    CausalLE (Γ (ω, s)) (Γ (ω, s'))
  deriv : ∀ᵐ ω ∂α, ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)),
    HasDerivAt (fun s => Γ (ω, s)) (unsplit (A (p (Γ (ω, s))))) s

lemma fderiv_eq_pair (f : (Fin (d + 1) → ℝ) → ℝ) (x v : Fin (d + 1) → ℝ) :
    fderiv ℝ f x v = pair (dGrad f x) (split v) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  have h : ∀ i, (Pi.single i (v i) : Fin (d + 1) → ℝ) = v i • Pi.single i (1 : ℝ) := fun i => by
    rw [← Pi.single_smul]; simp
  simp only [h, map_sum, map_smul]
  simp [Fin.sum_univ_succ, pair, dGrad, split, PiLp.inner_apply, mul_comm]

lemma dGrad_of_not_differentiableAt {σ : (Fin (d + 1) → ℝ) → ℝ} {x : Fin (d + 1) → ℝ}
    (h : ¬ DifferentiableAt ℝ σ x) : dGrad σ x = 0 := by
  ext <;> simp [dGrad, fderiv_zero_of_not_differentiableAt h]

lemma measurable_dGrad (σ : (Fin (d + 1) → ℝ) → ℝ) : Measurable (dGrad σ) := by
  refine (measurable_fderiv_apply_const ℝ σ _).prodMk ?_
  have h2 : Measurable fun x => fun i : Fin d => fderiv ℝ σ x (Pi.single i.succ 1) :=
    Measurable.of_eval fun i => measurable_fderiv_apply_const ℝ σ _
  exact (PiLp.continuous_toLp 2 _).measurable.comp h2

/-- The differential of an isotone function on an open region lies in the closed future cone. -/
lemma IsIsotoneOn.causal_dGrad {R : Set (Fin (d + 1) → ℝ)} (hR : IsOpen R)
    {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotoneOn R σ) {x : Fin (d + 1) → ℝ} (hx : x ∈ R) :
    Causal (dGrad σ x) := by
  by_cases hdiff : DifferentiableAt ℝ σ x
  swap
  · simp [dGrad_of_not_differentiableAt hdiff, Causal]
  have key : ∀ Y : ℝ × EuclideanSpace ℝ (Fin d), Causal Y → 0 ≤ pair (dGrad σ x) Y := by
    intro Y hY
    have hl : HasDerivAt (fun s : ℝ => x + s • unsplit Y) (unsplit Y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unsplit Y)).const_add x
    have h1 : HasDerivAt (fun s : ℝ => σ (x + s • unsplit Y)) (pair (dGrad σ x) Y) 0 := by
      have hd' : HasFDerivAt σ (fderiv ℝ σ x) (x + (0 : ℝ) • unsplit Y) := by
        simpa using hdiff.hasFDerivAt
      have := hd'.comp_hasDerivAt (0 : ℝ) hl
      rwa [fderiv_eq_pair, split_unsplit] at this
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ s⁻¹ • (σ (x + (0 + s) • unsplit Y) -
        σ (x + (0 : ℝ) • unsplit Y)) := by
      have hc : ContinuousAt (fun s : ℝ => x + s • unsplit Y) 0 := hl.continuousAt
      have h2 := hc.preimage_mem_nhds (by simpa using hR.mem_nhds hx)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with s hs hs'
      have hs0 : (0 : ℝ) < s := hs
      refine smul_nonneg (inv_pos.2 hs0).le (sub_nonneg.2 ?_)
      rw [zero_add, zero_smul, add_zero]
      refine hσ.isotone x hx _ hs' ?_
      rw [CausalLE, add_sub_cancel_left, split_smul, split_unsplit]
      simp only [Causal, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hs0,
        smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hY hs0.le
    exact ge_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left
      (nhdsWithin_mono _ fun s hs => ne_of_gt hs)) hev
  by_cases h0 : (dGrad σ x).2 = 0
  · have := key (1, 0) (by simp [Causal])
    simpa [Causal, h0, pair] using this
  · have hn : 0 < ‖(dGrad σ x).2‖ := norm_pos_iff.2 h0
    have := key (1, -(‖(dGrad σ x).2‖⁻¹ • (dGrad σ x).2)) (by
      simp [Causal, norm_smul, hn.ne'])
    simp only [pair, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at this
    have h2 : ‖(dGrad σ x).2‖⁻¹ * ‖(dGrad σ x).2‖ ^ 2 = ‖(dGrad σ x).2‖ := by field_simp
    rw [h2] at this
    unfold Causal; linarith

/-- A monotone function on `(a, b)` with values in `[m, M]` has `∫ f' ≤ M - m`. -/
lemma lintegral_deriv_le {f : ℝ → ℝ} {a b m M : ℝ} (hf : MonotoneOn f (Ioo a b))
    (h01 : ∀ s ∈ Ioo a b, f s ∈ Icc m M) :
    ∫⁻ s in Ioo a b, ENNReal.ofReal (deriv f s) ≤ ENNReal.ofReal (M - m) := by
  set S := Ioo a b ∩ {s | DifferentiableAt ℝ f s} with hS
  have hSm : MeasurableSet S := measurableSet_Ioo.inter (measurableSet_of_differentiableAt ℝ f)
  have h1 : ∫⁻ s in Ioo a b, ENNReal.ofReal (deriv f s) = ∫⁻ s in S, ENNReal.ofReal (deriv f s) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hSm]
    congr 1; ext s
    by_cases hs : s ∈ Ioo a b
    · by_cases hd : DifferentiableAt ℝ f s
      · rw [indicator_of_mem hs, indicator_of_mem (show s ∈ S from ⟨hs, hd⟩)]
      · rw [indicator_of_mem hs, indicator_of_notMem (fun h : s ∈ S => hd h.2),
          deriv_zero_of_not_differentiableAt hd, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hs, indicator_of_notMem (fun h : s ∈ S => hs h.1)]
  rw [h1, lintegral_deriv_eq_volume_image_of_monotoneOn hSm
    (fun s hs => hs.2.hasDerivAt.hasDerivWithinAt) (hf.mono inter_subset_left)]
  calc volume (f '' S) ≤ volume (Icc m M) := measure_mono (by
        rintro _ ⟨s, hs, rfl⟩; exact h01 s hs.1)
    _ = _ := by simp

/-- A monotone function on `(0, 1)` with values in `[0, 1]` and derivative `1` almost everywhere is
the identity. -/
lemma eq_id_of_deriv_eq_one {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo 0 1))
    (h01 : ∀ s ∈ Ioo (0 : ℝ) 1, f s ∈ Icc (0 : ℝ) 1)
    (hd : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), deriv f s = 1) : ∀ s ∈ Ioo (0 : ℝ) 1, f s = s := by
  have key : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, s < t → t - s ≤ f t - f s := by
    intro s hs t ht hst
    have hsub : Ioo s t ⊆ Ioo 0 1 := fun x hx => ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
    have h1 := lintegral_deriv_le (hf.mono hsub) (m := f s) (M := f t) fun x hx =>
      ⟨hf hs (hsub hx) hx.1.le, hf (hsub hx) ht hx.2.le⟩
    have h2 : ∫⁻ x in Ioo s t, ENNReal.ofReal (deriv f x) = ∫⁻ _ in Ioo s t, 1 :=
      lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub hd).mono fun x hx => by
        simp only [hx, ENNReal.ofReal_one])
    rw [h2, setLIntegral_const, one_mul, Real.volume_Ioo] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hf hs ht hst.le))).1 h1
  intro s hs
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
  · by_cases h : 1 - s ≤ ε
    · linarith [(h01 s hs).2]
    · push Not at h
      have ht : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
      linarith [key s hs _ ht (by linarith), (h01 _ ht).2]
  · by_cases h : s ≤ ε
    · linarith [(h01 s hs).1]
    · push Not at h
      linarith [key ε ⟨hε, h.trans hs.2⟩ s hs h, (h01 ε ⟨hε, h.trans hs.2⟩).1]

variable {Ω : Type*} [MeasurableSpace Ω] {R : Set (Fin (d + 1) → ℝ)}
  {μ : Measure (Fin (d + 1) → ℝ)}
  {p : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)} {α : Measure Ω}
  {Γ : Ω × ℝ → (Fin (d + 1) → ℝ)}

lemma IsFoliatedIn.ae_mem [SFinite α] (hR : IsOpen R) (h : IsFoliatedIn R μ p α Γ) :
    ∀ᵐ x ∂μ, x ∈ R := by
  rw [← h.map_eq]
  refine (ae_map_iff (p := fun x => x ∈ R) h.measurable.aemeasurable hR.measurableSet).2 ?_
  refine (Measure.ae_prod_iff_ae_ae (p := fun z => Γ z ∈ R) (h.measurable hR.measurableSet)).2 ?_
  filter_upwards [h.mem] with ω hω
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hω)

lemma IsFoliatedIn.isProbabilityMeasure [IsProbabilityMeasure α] (h : IsFoliatedIn R μ p α Γ) :
    IsProbabilityMeasure μ := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  rw [← h.map_eq]
  refine ⟨?_⟩
  rw [Measure.map_apply h.measurable MeasurableSet.univ, preimage_univ]
  exact measure_univ

/-- The derivative of a function along a trajectory. -/
lemma hasDerivAt_along {σ : (Fin (d + 1) → ℝ) → ℝ} {γ : ℝ → Fin (d + 1) → ℝ} {s : ℝ}
    {Y : ℝ × EuclideanSpace ℝ (Fin d)} (hγ : HasDerivAt γ (unsplit Y) s)
    (hd : DifferentiableAt ℝ σ (γ s)) :
    HasDerivAt (fun s => σ (γ s)) (pair (dGrad σ (γ s)) Y) s := by
  have h2 := hd.hasFDerivAt.comp_hasDerivAt s hγ
  rwa [fderiv_eq_pair, split_unsplit] at h2

/-- The first variation inequality for all isotone functions on the region. -/
theorem IsFoliatedIn.firstVar_le_one [IsProbabilityMeasure α] (h : IsFoliatedIn R μ p α Γ)
    (hp : Measurable p) {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotoneOn R σ) :
    firstVar μ p (dGrad σ) ≤ 1 := by
  set P : (Fin (d + 1) → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (pair (dGrad σ x) (A (p x))) with hP
  have hA : Measurable fun x => A (p x) := by
    have h1 : Continuous (sharp : ℝ × EuclideanSpace ℝ (Fin d) → _) := by unfold sharp; fun_prop
    exact (continuous_q.measurable.comp hp).inv.smul (h1.measurable.comp hp)
  have hPm : Measurable P := by
    have : Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) =>
      pair z.1 z.2 := by unfold pair; fun_prop
    exact (this.measurable.comp ((measurable_dGrad σ).prodMk hA)).ennreal_ofReal
  change ∫⁻ x, P x ∂μ ≤ 1
  rw [← h.map_eq, lintegral_map hPm h.measurable,
    lintegral_prod (fun z => P (Γ z)) (hPm.comp h.measurable).aemeasurable]
  calc _ ≤ ∫⁻ _, 1 ∂α := ?_
    _ = 1 := by simp
  refine lintegral_mono_ae ?_
  filter_upwards [h.mem, h.causal, h.deriv] with ω hi hc hd
  refine le_trans (lintegral_mono_ae ?_) (lintegral_deriv_le_one (f := fun s => σ (Γ (ω, s)))
    (fun s hs s' hs' hss => hσ.isotone _ (hi s hs) _ (hi s' hs') (hc s hs s' hs' hss))
    (fun s hs => hσ.mem_Icc _ (hi s hs)))
  filter_upwards [hd] with s hs
  by_cases hdiff : DifferentiableAt ℝ σ (Γ (ω, s))
  · exact (congrArg ENNReal.ofReal (hasDerivAt_along hs hdiff).deriv.symm).le
  · simp [hP, dGrad_of_not_differentiableAt hdiff, pair]

/-- **Calibration by trajectories in a region.** Let `R` be an open set and `μ` a measure foliated in
`R` by the trajectories of `A p`, with `p` timelike and `F p` integrable. Every isotone function `σ`
on `R` with values in `[0, 1]` satisfies `∫ F(dσ) dμ ≤ ∫ F(p) dμ`, with equality if and only if
`dσ = p` almost everywhere. -/
theorem IsFoliatedIn.calibration [IsProbabilityMeasure α] (hR : IsOpen R)
    (h : IsFoliatedIn R μ p α Γ) (hp : Measurable p) (ht : ∀ᵐ x ∂μ, Timelike (p x))
    (hpi : Integrable (fun x => 1 / 2 * Real.log (q (p x))) μ)
    {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotoneOn R σ) :
    entropy μ (dGrad σ) ≤ entropy μ p ∧
      (entropy μ (dGrad σ) = entropy μ p ↔ dGrad σ =ᵐ[μ] p) := by
  have := h.isProbabilityMeasure
  refine EntropicTime.calibration hp.aestronglyMeasurable
    (measurable_dGrad σ).aestronglyMeasurable ht hpi ?_ (h.firstVar_le_one hp hσ)
  filter_upwards [h.ae_mem hR] with x hx
  exact hσ.causal_dGrad hR hx

/-- **Uniqueness.** In the situation of `IsFoliatedIn.calibration`, let `u` be continuous on `R` and
equal to `s` at the parameter `s` of the trajectories, and let `μ` charge the non-empty open subsets
of `R`. An isotone function `σ` on `R`, continuous or not, with the same entropy as `p` is equal to `u`
on `R`. -/
theorem IsFoliatedIn.unique [IsProbabilityMeasure α] (hR : IsOpen R)
    (h : IsFoliatedIn R μ p α Γ) (hp : Measurable p) (ht : ∀ᵐ x ∂μ, Timelike (p x))
    (hpi : Integrable (fun x => 1 / 2 * Real.log (q (p x))) μ)
    {u : (Fin (d + 1) → ℝ) → ℝ} (hu : ContinuousOn u R)
    (huΓ : ∀ᵐ ω ∂α, ∀ s ∈ Ioo (0 : ℝ) 1, u (Γ (ω, s)) = s)
    (hμ : ∀ O ⊆ R, IsOpen O → O.Nonempty → μ O ≠ 0)
    {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotoneOn R σ)
    (he : entropy μ (dGrad σ) = entropy μ p) : EqOn σ u R := by
  have hae := ((h.calibration hR hp ht hpi hσ).2.1 he).and ht
  rw [← h.map_eq] at hae
  have h1 := Measure.ae_ae_of_ae_prod (ae_of_ae_map h.measurable.aemeasurable hae)
  -- the values of `σ` along almost every trajectory
  have h2 : ∀ᵐ ω ∂α, ∀ s ∈ Ioo (0 : ℝ) 1, σ (Γ (ω, s)) = s := by
    filter_upwards [h.mem, h.causal, h.deriv, h1] with ω hi hc hd h3
    refine eq_id_of_deriv_eq_one
      (fun s hs s' hs' hss => hσ.isotone _ (hi s hs) _ (hi s' hs') (hc s hs s' hs' hss))
      (fun s hs => hσ.mem_Icc _ (hi s hs)) ?_
    filter_upwards [hd, h3] with s hs h4
    obtain ⟨h5, h6⟩ := h4
    have hdiff : DifferentiableAt ℝ σ (Γ (ω, s)) := by
      by_contra hn
      rw [dGrad_of_not_differentiableAt hn] at h5
      have := h6.fst_pos
      rw [← h5] at this
      exact lt_irrefl _ this
    rw [(hasDerivAt_along hs hdiff).deriv, h5, pair_A_self h6]
  -- so `σ = u` on a dense subset
  have hdense : ∀ O ⊆ R, IsOpen O → O.Nonempty → ∃ y ∈ O, σ y = u y := by
    intro O hOR hO hne
    by_contra! hcon
    refine hμ O hOR hO hne ?_
    rw [← h.map_eq, Measure.map_apply h.measurable hO.measurableSet]
    refine measure_mono_null (t := {z | ¬ ((∀ s ∈ Ioo (0 : ℝ) 1, σ (Γ (z.1, s)) = s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, u (Γ (z.1, s)) = s)  ∧ z.2 ∈ Ioo (0 : ℝ) 1)}) ?_ ?_
    · intro z hz ⟨h3, h4, h5⟩
      exact hcon _ hz ((h3 _ h5).trans (h4 _ h5).symm)
    · refine ae_iff.1 ?_
      have e1 := (Measure.quasiMeasurePreserving_fst (μ := α)
        (ν := volume.restrict (Ioo (0 : ℝ) 1))).ae h2
      have e2 := (Measure.quasiMeasurePreserving_fst (μ := α)
        (ν := volume.restrict (Ioo (0 : ℝ) 1))).ae huΓ
      have e3 := (Measure.quasiMeasurePreserving_snd (μ := α)
        (ν := volume.restrict (Ioo (0 : ℝ) 1))).ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [e1, e2, e3] with z a b c using ⟨a, b, c⟩
  -- and everywhere by monotonicity
  intro x hx
  have hcone : ∀ ε : ℝ, ε ≠ 0 → ∀ V ∈ 𝓝 x, ∃ y ∈ V ∩ R, σ y = u y ∧
      (0 < ε → CausalLE x y) ∧ (ε < 0 → CausalLE y x) := by
    intro ε hε V hV
    obtain ⟨V', hV', hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem hV (hR.mem_nhds hx))
    let C : Set (Fin (d + 1) → ℝ) := {y | Timelike (split (ε • (y - x)))}
    have hsp : Continuous (split : (Fin (d + 1) → ℝ) → _) := by
      unfold split
      exact (continuous_apply 0).prodMk ((PiLp.continuous_toLp 2 _).comp (by fun_prop))
    have hCo : IsOpen C := by
      have h3 : Continuous fun y : Fin (d + 1) → ℝ => split (ε • (y - x)) :=
        hsp.comp (by fun_prop)
      exact isOpen_lt (continuous_snd.norm.comp h3) (continuous_fst.comp h3)
    have hne : (V' ∩ C).Nonempty := by
      have h3 : ContinuousAt (fun s : ℝ => x + s • (ε • Pi.single 0 1 : Fin (d + 1) → ℝ)) 0 := by
        fun_prop
      have h4 := h3.preimage_mem_nhds (by simpa using hVo.mem_nhds hxV)
      have h4' : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • (ε • Pi.single 0 1 : Fin (d + 1) → ℝ) ∈ V' :=
        mem_nhdsWithin_of_mem_nhds h4
      obtain ⟨s, hs, hs0⟩ := (h4'.and self_mem_nhdsWithin).exists
      refine ⟨_, hs, ?_⟩
      have h5 : split (ε • (x + s • (ε • Pi.single 0 1 : Fin (d + 1) → ℝ) - x)) =
          (ε * (s * ε), 0) := by
        ext <;> simp [split]
      simp only [C, mem_ofPred_eq, h5, Timelike, norm_zero]
      have h6 : (0 : ℝ) < s := hs0
      have h7 : 0 < ε ^ 2 := by positivity
      nlinarith [mul_pos h6 h7]
    obtain ⟨y, hy, hyu⟩ := hdense _ (inter_subset_left.trans (hV'.trans inter_subset_right))
      (hVo.inter hCo) hne
    refine ⟨y, hV' hy.1, hyu, fun h0 => ?_, fun h0 => ?_⟩
    · have h3 : Causal (split (ε • (y - x))) := hy.2.causal
      rw [split_smul] at h3
      simp only [Causal, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos h0,
        smul_eq_mul] at h3
      exact le_of_mul_le_mul_left h3 h0
    · have h3 : Causal (split (ε • (y - x))) := hy.2.causal
      have h4 : split (ε • (y - x)) = (-ε) • split (x - y) := by
        rw [← split_smul]; congr 1; rw [neg_smul, ← smul_neg, neg_sub]
      rw [h4] at h3
      simp only [Causal, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
        abs_of_pos (neg_pos.2 h0), smul_eq_mul] at h3
      exact le_of_mul_le_mul_left h3 (neg_pos.2 h0)
  have hux : ContinuousAt u x := hu.continuousAt (hR.mem_nhds hx)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_pos_le_add fun ε hε => ?_)
  · obtain ⟨y, hy, h3, h4, -⟩ := hcone 1 one_ne_zero _
      (hux.preimage_mem_nhds (Iio_mem_nhds (show u x < u x + ε by linarith)))
    have h5 := hσ.isotone x hx y hy.2 (h4 one_pos)
    have h6 : u y < u x + ε := hy.1
    linarith
  · obtain ⟨y, hy, h3, -, h4⟩ := hcone (-1) (by norm_num) _
      (hux.preimage_mem_nhds (Ioi_mem_nhds (show u x - ε < u x by linarith)))
    have h5 := hσ.isotone y hy.2 x hx (h4 (by norm_num))
    have h6 : u x - ε < u y := hy.1
    linarith

end Region

/-! ## The uniform square -/

section Square

/-- The square `0 < u < 1`, `0 < v < 1` in the null coordinates `u = t - x`, `v = t + x` of the plane:
the diamond of vertices `(0, 0)` and `(1, 0)`. Points are `![t, x]`. -/
def diamond : Set (Fin 2 → ℝ) := {x | x 0 - x 1 ∈ Ioo (0 : ℝ) 1 ∧ x 0 + x 1 ∈ Ioo (0 : ℝ) 1}

/-- The point of null coordinates `(u, v)`. -/
noncomputable def pt (z : ℝ × ℝ) : Fin 2 → ℝ := ![(z.1 + z.2) / 2, (z.2 - z.1) / 2]

/-- The function `G (u, v)` on the diamond. -/
noncomputable def model (x : Fin 2 → ℝ) : ℝ := G (x 0 - x 1) (x 0 + x 1)

/-- The uniform probability on the diamond, whose area is `1 / 2`. -/
noncomputable def unif : Measure (Fin 2 → ℝ) := (2 : ℝ≥0∞) • volume.restrict diamond

@[simp] lemma pt_sub (z : ℝ × ℝ) : pt z 0 - pt z 1 = z.1 := by simp [pt]; ring
@[simp] lemma pt_add (z : ℝ × ℝ) : pt z 0 + pt z 1 = z.2 := by simp [pt]; ring

lemma pt_null (x : Fin 2 → ℝ) : pt (x 0 - x 1, x 0 + x 1) = x := by
  ext i; fin_cases i <;> simp [pt]

lemma pt_mem {z : ℝ × ℝ} : pt z ∈ diamond ↔ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rw [diamond, mem_ofPred_eq, pt_sub, pt_add]; rfl

lemma continuous_pt : Continuous pt := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (continuous_fst.add continuous_snd).div_const 2
  · exact (continuous_snd.sub continuous_fst).div_const 2

lemma isOpen_diamond : IsOpen diamond :=
  (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : Fin 2 → ℝ => x 0 - x 1)).inter
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : Fin 2 → ℝ => x 0 + x 1))

/-- The causal order in null coordinates. -/
lemma causalLE_iff {x y : Fin 2 → ℝ} :
    CausalLE (d := 1) x y ↔ x 0 - x 1 ≤ y 0 - y 1 ∧ x 0 + x 1 ≤ y 0 + y 1 := by
  rw [CausalLE, Causal, Tilt.norm_space]
  simp only [split, Pi.sub_apply, Fin.succ_zero_eq_one]
  rw [abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Lebesgue measure in null coordinates. -/
lemma map_pt_volume : (volume : Measure (ℝ × ℝ)).map pt = (2 : ℝ≥0∞) • volume := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; -(1 / 2), 1 / 2]
  have hM : M.det = 1 / 2 := by simp [M, Matrix.det_fin_two]; norm_num
  have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := M) (by rw [hM]; norm_num)
  have h2 : pt = Matrix.toLin' M ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm := by
    ext z i
    fin_cases i <;>
      (simp [pt, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, MeasurableEquiv.finTwoArrow]; ring)
  have h3 := ((volume_preserving_finTwoArrow ℝ).symm).map_eq
  rw [h2, ← Measure.map_map (LinearMap.continuous_of_finiteDimensional _).measurable
    (MeasurableEquiv.measurable _), h3, h1, hM]
  norm_num

lemma map_pt_restrict :
    (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)).map pt = unif := by
  have h : pt ⁻¹' diamond = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by ext z; exact pt_mem
  rw [← h, ← Measure.restrict_map continuous_pt.measurable isOpen_diamond.measurableSet,
    map_pt_volume, Measure.restrict_smul, unif]

/-- The uniform law of the diamond is the image of the Gaussian law of the plane. -/
lemma unif_eq : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    (fun z : ℝ × ℝ => pt (Φ z.1, Φ z.2)) = unif := by
  have h1 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map Φ Φ) =
      volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    rw [← Measure.map_prod_map _ _ continuous_Φ.measurable continuous_Φ.measurable, map_Φ,
      Measure.prod_restrict]
    rfl
  rw [← map_pt_restrict, ← h1, Measure.map_map continuous_pt.measurable
    (continuous_Φ.measurable.prodMap continuous_Φ.measurable)]
  rfl

/-- The trajectory of label `c`: in Gaussian coordinates `a = Φ⁻¹ u`, `b = Φ⁻¹ v` it is the line
`a - b = √2 c`, and the parameter is `s = Φ ((a + b) / √2)`, the value of `G`. -/
noncomputable def traj (z : ℝ × ℝ) : Fin 2 → ℝ :=
  pt (Φ ((z.1 + Φinv z.2) / √2), Φ ((-z.1 + Φinv z.2) / √2))

lemma measurable_traj : Measurable traj := by
  refine continuous_pt.measurable.comp ?_
  have h : Measurable fun z : ℝ × ℝ => Φinv z.2 := measurable_Φinv.comp measurable_snd
  exact (continuous_Φ.measurable.comp ((measurable_fst.add h).div_const _)).prodMk
    (continuous_Φ.measurable.comp ((measurable_fst.neg.add h).div_const _))

/-- The trajectories carry the uniform law. -/
lemma map_traj :
    ((gaussianReal 0 1).prod (volume.restrict (Ioo (0 : ℝ) 1))).map traj = unif := by
  have h0 : ((gaussianReal 0 1).prod (volume.restrict (Ioo (0 : ℝ) 1))).map (Prod.map id Φinv) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_Φinv, map_Φinv, Measure.map_id]
  have h1 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (ContinuousLinearMap.rotation (π / 4)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    refine IsGaussian.map_rotation_eq_self ?_ _
    simp
  have h2 : traj = (fun z : ℝ × ℝ => pt (Φ z.1, Φ z.2)) ∘
      (ContinuousLinearMap.rotation (π / 4) : ℝ × ℝ →L[ℝ] ℝ × ℝ) ∘ Prod.map id Φinv := by
    funext z
    have e : √2 / 2 = 1 / √2 := by
      rw [div_eq_div_iff two_ne_zero (by positivity)]; simp
    simp only [traj, Function.comp, ContinuousLinearMap.rotation_apply, Real.cos_pi_div_four,
      Real.sin_pi_div_four, Prod.map, id, smul_eq_mul, e]
    congr 3 <;> ring
  rw [h2, ← Measure.map_map ?_ ?_, ← Measure.map_map ?_ ?_, h0, h1, unif_eq]
  · fun_prop
  · exact measurable_id.prodMap measurable_Φinv
  · exact continuous_pt.measurable.comp ((continuous_Φ.measurable.comp measurable_fst).prodMk
      (continuous_Φ.measurable.comp measurable_snd))
  · exact (ContinuousLinearMap.continuous _).measurable.comp (measurable_id.prodMap measurable_Φinv)

/-- The differentials of the null coordinates `u = t - x` and `v = t + x`. -/
noncomputable def duL : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

@[inherit_doc duL]
noncomputable def dvL : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

@[simp] lemma duL_apply (y : Fin 2 → ℝ) : duL y = y 0 - y 1 := rfl
@[simp] lemma dvL_apply (y : Fin 2 → ℝ) : dvL y = y 0 + y 1 := rfl

/-- The differential of `x ↦ g (u, v)`, in components, from the null derivatives of `g`. -/
lemma dGrad_of_null {σ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} {a b : ℝ}
    (h : HasFDerivAt σ (a • duL + b • dvL) x) :
    dGrad (d := 1) σ x = (a + b, WithLp.toLp 2 fun _ => b - a) := by
  rw [dGrad, h.fderiv]
  refine Prod.ext ?_ ?_
  · simp
  · ext i; fin_cases i; simp; ring

lemma hasFDerivAt_model {x : Fin 2 → ℝ} (hx : x ∈ diamond) :
    HasFDerivAt model (Gx (x 0 - x 1) (x 0 + x 1) • duL + Gx (x 0 + x 1) (x 0 - x 1) • dvL) x := by
  have hu : HasFDerivAt (fun x : Fin 2 → ℝ => x 0 - x 1) duL x := duL.hasFDerivAt
  have hv : HasFDerivAt (fun x : Fin 2 → ℝ => x 0 + x 1) dvL x := dvL.hasFDerivAt
  have h1 := HasDerivAt.comp_hasFDerivAt x (hasDerivAt_Φinv hx.1) hu
  have h2 := HasDerivAt.comp_hasFDerivAt x (hasDerivAt_Φinv hx.2) hv
  have h3 := HasDerivAt.comp_hasFDerivAt x (hasDerivAt_Φ _) ((h1.add h2).mul_const (√2)⁻¹)
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · simp [model, G, div_eq_mul_inv]
  · ext v
    simp [Gx, add_comm (Φinv (x 0 + x 1)), div_eq_mul_inv]
    ring

/-- The differential of the model solution, its quadratic form and the field `A(dG)`. -/
lemma dGrad_model {x : Fin 2 → ℝ} (hx : x ∈ diamond) {a b : ℝ} (ha : a = Φinv (x 0 - x 1))
    (hb : b = Φinv (x 0 + x 1)) :
    Timelike (dGrad (d := 1) model x) ∧
    1 / 2 * log (q (dGrad (d := 1) model x)) = 1 / 2 * log 2 - a * b / 2 ∧
    unsplit (A (dGrad (d := 1) model x)) =
      pt (dens a / (√2 * dens ((a + b) / √2)), dens b / (√2 * dens ((a + b) / √2))) := by
  have h := dGrad_of_null (hasFDerivAt_model hx)
  set g₁ := Gx (x 0 - x 1) (x 0 + x 1) with hg₁
  set g₂ := Gx (x 0 + x 1) (x 0 - x 1) with hg₂
  have p1 : 0 < g₁ := Gx_pos _ _
  have p2 : 0 < g₂ := Gx_pos _ _
  have hq : q (dGrad (d := 1) model x) = 4 * (g₁ * g₂) := by
    rw [h, q, Tilt.norm_space, sq_abs]; simp; ring
  have e1 := (dens_pos a).ne'
  have e2 := (dens_pos b).ne'
  have e3 := (dens_pos ((a + b) / √2)).ne'
  have e4 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have e5 : √2 ≠ 0 := by positivity
  have h1 : g₁ = dens ((a + b) / √2) / (√2 * dens a) := by rw [hg₁, Gx, ha, hb]
  have h2 : g₂ = dens ((a + b) / √2) / (√2 * dens b) := by rw [hg₂, Gx, ha, hb, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [Timelike, h, Tilt.norm_space]
    exact abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩
  · rw [hq]
    have h3 : 4 * (g₁ * g₂) = 2 * exp (-(a * b)) := by
      have h4 : dens ((a + b) / √2) ^ 2 = exp (-(a * b)) * (dens a * dens b) := by
        rw [dens_eq, dens_eq, dens_eq, mul_pow, ← Real.exp_nat_mul]
        rw [show (√(2 * π))⁻¹ ^ 2 * exp ((2 : ℕ) * (-((a + b) / √2) ^ 2 / 2)) =
          (√(2 * π))⁻¹ ^ 2 * (exp (-(a * b)) * (exp (-a ^ 2 / 2) * exp (-b ^ 2 / 2))) by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2
            rw [div_pow, e4]; push_cast; ring]
        ring
      rw [h1, h2]
      field_simp
      rw [h4, e4]; ring
    rw [h3, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
  · have h3 : dens a / (√2 * dens ((a + b) / √2)) = 1 / (2 * g₁) := by
      rw [h1]; field_simp; rw [e4]
    have h4 : dens b / (√2 * dens ((a + b) / √2)) = 1 / (2 * g₂) := by
      rw [h2]; field_simp; rw [e4]
    rw [h3, h4, A, hq, h]
    ext i
    fin_cases i
    · simp [unsplit, sharp, pt]; field_simp; ring
    · simp [unsplit, sharp, pt]; field_simp; ring

/-- The uniform law of the diamond is foliated by the trajectories of `A(dG)`: they are the curves
`traj (c, ·)`, the labels `c` are distributed according to the standard Gaussian law, and the time spent
on each of them is uniform in the parameter `G`. -/
theorem isFoliatedIn_model :
    IsFoliatedIn (d := 1) diamond unif (dGrad (d := 1) model) (gaussianReal 0 1) traj := by
  have hmem : ∀ z, traj z ∈ diamond := fun z => pt_mem.2 ⟨Φ_mem _, Φ_mem _⟩
  refine ⟨measurable_traj, map_traj, Eventually.of_forall fun c s _ => hmem _, ?_, ?_⟩
  · refine Eventually.of_forall fun c s hs s' hs' h => ?_
    rw [causalLE_iff]
    have h1 := strictMonoOn_Φinv.monotoneOn hs hs' h
    simp only [traj, pt_sub, pt_add]
    constructor <;> refine strictMono_Φ.monotone ?_ <;> gcongr
  · refine Eventually.of_forall fun c => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have ha : (c + Φinv s) / √2 = Φinv (traj (c, s) 0 - traj (c, s) 1) := by
      rw [traj, pt_sub, Φinv_Φ]
    have hb : (-c + Φinv s) / √2 = Φinv (traj (c, s) 0 + traj (c, s) 1) := by
      rw [traj, pt_add, Φinv_Φ]
    rw [(dGrad_model (hmem (c, s)) ha hb).2.2]
    have e4 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have e5 : √2 ≠ 0 := by positivity
    have e : ((c + Φinv s) / √2 + (-c + Φinv s) / √2) / √2 = Φinv s := by
      field_simp; rw [e4]; ring
    rw [e]
    have key : ∀ k : ℝ, HasDerivAt (fun s => Φ ((k + Φinv s) / √2))
        (dens ((k + Φinv s) / √2) / (√2 * dens (Φinv s))) s := fun k => by
      refine ((hasDerivAt_Φ _).comp s (((hasDerivAt_Φinv hs).const_add k).div_const _)).congr_deriv ?_
      have := (dens_pos (Φinv s)).ne'
      field_simp
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact ((key c).add (key (-c))).div_const 2
    · exact ((key (-c)).sub (key c)).div_const 2

lemma isIsotoneOn_model : IsIsotoneOn (d := 1) diamond model := by
  refine ⟨fun x _ => Ioo_subset_Icc_self (G_mem _ _), fun x hx y hy h => ?_⟩
  rw [causalLE_iff] at h
  have h1 := strictMonoOn_Φinv.monotoneOn hx.1 hy.1 h.1
  have h2 := strictMonoOn_Φinv.monotoneOn hx.2 hy.2 h.2
  refine strictMono_Φ.monotone ?_
  gcongr

/-- `log (q (dG))` is integrable and the entropy of `G` is `½ log 2`. -/
lemma integrable_model : Integrable (fun x => 1 / 2 * log (q (dGrad (d := 1) model x))) unif ∧
    ∫ x, 1 / 2 * log (q (dGrad (d := 1) model x)) ∂unif = 1 / 2 * log 2 := by
  have hm : Measurable fun z : ℝ × ℝ => pt (Φ z.1, Φ z.2) :=
    continuous_pt.measurable.comp ((continuous_Φ.measurable.comp measurable_fst).prodMk
      (continuous_Φ.measurable.comp measurable_snd))
  have hf : Measurable fun x => 1 / 2 * log (q (dGrad (d := 1) model x)) :=
    (Real.measurable_log.comp (continuous_q.measurable.comp (measurable_dGrad (d := 1) _))).const_mul _
  have he : (fun x => 1 / 2 * log (q (dGrad (d := 1) model x))) ∘
      (fun z : ℝ × ℝ => pt (Φ z.1, Φ z.2)) = fun z => 1 / 2 * log 2 - z.1 * z.2 / 2 := funext fun z =>
    (dGrad_model (pt_mem.2 ⟨Φ_mem z.1, Φ_mem z.2⟩) (a := z.1) (b := z.2)
      (by rw [pt_sub, Φinv_Φ]) (by rw [pt_add, Φinv_Φ])).2.1
  have hid : Integrable (fun a : ℝ => a) (gaussianReal 0 1) := by
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
  have hi : Integrable (fun z : ℝ × ℝ => z.1 * z.2 / 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := (hid.mul_prod hid).div_const 2
  constructor
  · rw [← unif_eq, integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable, he]
    exact (integrable_const _).sub hi
  · rw [← unif_eq, integral_map hm.aemeasurable hf.aestronglyMeasurable]
    change ∫ z, ((fun x => 1 / 2 * log (q (dGrad (d := 1) model x))) ∘
      (fun z : ℝ × ℝ => pt (Φ z.1, Φ z.2))) z ∂_ = _
    rw [he, integral_sub (integrable_const _) hi, integral_div,
      integral_prod_mul (fun a : ℝ => a) (fun a : ℝ => a)]
    simp

/-- **The entropic time of the uniform square.** The function `G (u, v)` is isotone on the diamond, its
entropy for the uniform probability is `½ ln 2`, every isotone function on the diamond with values in
`[0, 1]`, continuous or not and without any condition at the boundary, has at most this entropy, and
`G (u, v)` is the only one that attains it. The constant is for the metric `dt² - dx² = du dv`; for
`2 du dv` it is `0`. -/
theorem uniform_square :
    IsIsotoneOn (d := 1) diamond model ∧
    entropy unif (dGrad (d := 1) model) = ((1 / 2 * log 2 : ℝ) : EReal) ∧
    ∀ σ, IsIsotoneOn (d := 1) diamond σ →
      entropy unif (dGrad (d := 1) σ) ≤ ((1 / 2 * log 2 : ℝ) : EReal) ∧
      (entropy unif (dGrad (d := 1) σ) = ((1 / 2 * log 2 : ℝ) : EReal) ↔ EqOn σ model diamond) := by
  have hF := isFoliatedIn_model
  have hmem := hF.ae_mem isOpen_diamond
  have ht : ∀ᵐ x ∂unif, Timelike (dGrad (d := 1) model x) :=
    hmem.mono fun x hx => (dGrad_model hx rfl rfl).1
  have hp := measurable_dGrad (d := 1) model
  have he : entropy unif (dGrad (d := 1) model) = ((1 / 2 * log 2 : ℝ) : EReal) := by
    rw [entropy_eq_integral ht integrable_model.1, integrable_model.2]
  refine ⟨isIsotoneOn_model, he, fun σ hσ => ⟨?_, fun h => ?_, fun h => ?_⟩⟩
  · rw [← he]; exact (hF.calibration isOpen_diamond hp ht integrable_model.1 hσ).1
  · refine hF.unique isOpen_diamond hp ht integrable_model.1
      (fun x hx => (hasFDerivAt_model hx).continuousAt.continuousWithinAt) ?_ ?_ hσ (h.trans he.symm)
    · refine Eventually.of_forall fun c s hs => ?_
      have e4 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      have e5 : √2 ≠ 0 := by positivity
      have e : ((c + Φinv s) / √2 + (-c + Φinv s) / √2) / √2 = Φinv s := by
        field_simp; rw [e4]; ring
      rw [model, traj, pt_sub, pt_add, G, Φinv_Φ, Φinv_Φ, e, Φ_Φinv hs]
    · intro O hOR hO hne
      rw [unif, smul_apply, Measure.restrict_apply hO.measurableSet,
        inter_eq_left.2 hOR]
      simpa using (hO.measure_pos volume hne).ne'
  · rw [← he]
    refine entropy_congr (hmem.mono fun x hx => ?_)
    simp only [dGrad, (h.eventuallyEq_of_mem (isOpen_diamond.mem_nhds hx)).fderiv_eq]

end Square

/-! ## Barriers for an arbitrary density -/

section Barriers
open EntropicTime.Tilt

/-- The operator `𝓔[W] = div (ρ A(dW))` of the article, in the plane. -/
noncomputable def divCurrent (ρ W : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∑ i, fderiv ℝ (fun y => ρ y • unsplit (A (dGrad (d := 1) W y))) x (Pi.single i 1) i

lemma D_null_eq (W : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    D nullU W x = ((dGrad (d := 1) W x).1 - (dGrad (d := 1) W x).2 0) / 2 ∧
    D nullV W x = ((dGrad (d := 1) W x).1 + (dGrad (d := 1) W x).2 0) / 2 := by
  constructor <;> rw [D, fderiv_eq_pair (d := 1)] <;>
    simp [pair, split, nullU, nullV, PiLp.inner_apply] <;> ring

lemma dGrad_eq_D (W : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    dGrad (d := 1) W x = (D nullU W x + D nullV W x,
      WithLp.toLp 2 fun _ => D nullV W x - D nullU W x) := by
  rw [(D_null_eq W x).1, (D_null_eq W x).2]
  refine Prod.ext ?_ ?_
  · simp; ring
  · ext i; fin_cases i; simp; ring

/-- **The operator in null coordinates**: `div (ρ A(dW)) = ½ (∂_u (ρ / W_u) + ∂_v (ρ / W_v))`. -/
theorem divCurrent_null {O : Set (Fin 2 → ℝ)} (hO : IsOpen O) {ρ W : (Fin 2 → ℝ) → ℝ}
    (hρ : ContDiffOn ℝ 1 ρ O) (hW : ContDiffOn ℝ 2 W O) (h₁ : ∀ x ∈ O, 0 < D nullU W x)
    (h₂ : ∀ x ∈ O, 0 < D nullV W x) : ∀ x ∈ O, divCurrent ρ W x =
      1 / 2 * (D nullU (fun y => ρ y / D nullU W y) x + D nullV (fun y => ρ y / D nullV W y) x) := by
  intro x hx
  set G₁ : (Fin 2 → ℝ) → ℝ := fun y => ρ y / D nullU W y with hG₁
  set G₂ : (Fin 2 → ℝ) → ℝ := fun y => ρ y / D nullV W y with hG₂
  have c1 : ContDiffOn ℝ 1 G₁ O :=
    hρ.div (contDiffOn_D (n := 1) hO hW nullU) fun x hx => (h₁ x hx).ne'
  have c2 : ContDiffOn ℝ 1 G₂ O :=
    hρ.div (contDiffOn_D (n := 1) hO hW nullV) fun x hx => (h₂ x hx).ne'
  let Z : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![(G₁ x + G₂ x) / 4, (G₂ x - G₁ x) / 4]
  have hXZ : EqOn (fun y => ρ y • unsplit (A (dGrad (d := 1) W y))) Z O := by
    intro x hx
    have p1 := h₁ x hx
    have p2 := h₂ x hx
    have h5 : q (dGrad (d := 1) W x) = 4 * (D nullU W x * D nullV W x) := by
      rw [dGrad_eq_D, q, Tilt.norm_space, sq_abs]; simp; ring
    ext i
    fin_cases i
    · simp only [A, sharp, unsplit, h5, Z, hG₁, hG₂, Pi.smul_apply, smul_eq_mul, Prod.smul_mk]
      rw [dGrad_eq_D]
      simp
      field_simp
      ring
    · simp only [A, sharp, unsplit, h5, Z, hG₁, hG₂, Pi.smul_apply, smul_eq_mul, Prod.smul_mk]
      rw [dGrad_eq_D]
      simp
      field_simp
      ring
  have hxO := hO.mem_nhds hx
  rw [divCurrent, (hXZ.eventuallyEq_of_mem hxO).fderiv_eq]
  have d1 : HasFDerivAt G₁ _ x :=
    ((c1.contDiffAt hxO).differentiableAt (by norm_num)).hasFDerivAt
  have d2 : HasFDerivAt G₂ _ x :=
    ((c2.contDiffAt hxO).differentiableAt (by norm_num)).hasFDerivAt
  have hZ : HasFDerivAt Z (ContinuousLinearMap.pi ![(4 : ℝ)⁻¹ • (fderiv ℝ G₁ x + fderiv ℝ G₂ x),
      (4 : ℝ)⁻¹ • (fderiv ℝ G₂ x - fderiv ℝ G₁ x)]) x := by
    refine hasFDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact ((d1.add d2).const_smul (4 : ℝ)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp; ring)
    · exact ((d2.sub d1).const_smul (4 : ℝ)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp; ring)
  rw [hZ.fderiv, Fin.sum_univ_two]
  have eU : nullU = (1 / 2 : ℝ) • Pi.single 0 1 - (1 / 2 : ℝ) • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [nullU]
  have eV : nullV = (1 / 2 : ℝ) • Pi.single 0 1 + (1 / 2 : ℝ) • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [nullV]
  rw [D, D, eU, eV]
  simp only [map_sub, map_add, map_smul, smul_eq_mul]
  simp
  ring

/-- **Double-null identity** (Lemma 14.7) in the plane, for an arbitrary density `ρ`:
`div (ρ A(dW)) = (ρ / 2) (∂_u (1 / W_u) + ∂_v (1 / W_v)) + β / W_u + α / W_v` with `β = ½ ∂_u ρ`,
`α = ½ ∂_v ρ`. -/
theorem double_null_identity {O : Set (Fin 2 → ℝ)} (hO : IsOpen O) {ρ W : (Fin 2 → ℝ) → ℝ}
    (hρ : ContDiffOn ℝ 1 ρ O) (hW : ContDiffOn ℝ 2 W O) (h₁ : ∀ x ∈ O, 0 < D nullU W x)
    (h₂ : ∀ x ∈ O, 0 < D nullV W x) : ∀ x ∈ O, divCurrent ρ W x =
      ρ x / 2 * (D nullU (fun y => 1 / D nullU W y) x + D nullV (fun y => 1 / D nullV W y) x) +
        (1 / 2 * D nullU ρ x) / D nullU W x + (1 / 2 * D nullV ρ x) / D nullV W x := by
  intro x hx
  have hxO := hO.mem_nhds hx
  have dρ : DifferentiableAt ℝ ρ x := (hρ.contDiffAt hxO).differentiableAt (by norm_num)
  have d1 : DifferentiableAt ℝ (fun y => 1 / D nullU W y) x :=
    (((contDiffOn_const (c := (1 : ℝ))).div (contDiffOn_D (n := 1) hO hW nullU)
      fun x hx => (h₁ x hx).ne').contDiffAt hxO).differentiableAt (by norm_num)
  have d2 : DifferentiableAt ℝ (fun y => 1 / D nullV W y) x :=
    (((contDiffOn_const (c := (1 : ℝ))).div (contDiffOn_D (n := 1) hO hW nullV)
      fun x hx => (h₂ x hx).ne').contDiffAt hxO).differentiableAt (by norm_num)
  have e1 : (fun y => ρ y / D nullU W y) = fun y => ρ y * (1 / D nullU W y) :=
    funext fun y => by ring
  have e2 : (fun y => ρ y / D nullV W y) = fun y => ρ y * (1 / D nullV W y) :=
    funext fun y => by ring
  rw [divCurrent_null hO hρ hW h₁ h₂ x hx, e1, e2, D_mul dρ d1, D_mul dρ d2]
  ring

/-- The barrier `W = G (𝖠 (u), 𝖡 (v))`. -/
noncomputable def barrier (a b : ℝ → ℝ) (x : Fin 2 → ℝ) : ℝ := G (a (x 0 - x 1)) (b (x 0 + x 1))

variable {a b : ℝ → ℝ}

/-- The set on which the barrier `G (𝖠 (u), 𝖡 (v))` is regular. -/
def barrierSet (a b : ℝ → ℝ) : Set (Fin 2 → ℝ) :=
  {x | a (x 0 - x 1) ∈ Ioo (0 : ℝ) 1 ∧ b (x 0 + x 1) ∈ Ioo (0 : ℝ) 1}

lemma isOpen_barrierSet (ha : Continuous a) (hb : Continuous b) : IsOpen (barrierSet a b) :=
  (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : Fin 2 → ℝ => a (x 0 - x 1))).inter
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : Fin 2 → ℝ => b (x 0 + x 1)))

lemma contDiffOn_barrier (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    ContDiffOn ℝ 2 (barrier a b) (barrierSet a b) := by
  refine contDiffOn_G.comp (f := fun x : Fin 2 → ℝ => (a (x 0 - x 1), b (x 0 + x 1))) ?_
    fun x hx => ⟨hx.1, hx.2⟩
  exact ((ha.comp (by fun_prop : ContDiff ℝ 2 fun x : Fin 2 → ℝ => x 0 - x 1)).prodMk
    (hb.comp (by fun_prop : ContDiff ℝ 2 fun x : Fin 2 → ℝ => x 0 + x 1))).contDiffOn

/-- The null derivatives of the barrier. -/
lemma D_barrier (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) {x : Fin 2 → ℝ}
    (hx : x ∈ barrierSet a b) :
    D nullU (barrier a b) x =
      deriv a (x 0 - x 1) * Gx (a (x 0 - x 1)) (b (x 0 + x 1)) ∧
    D nullV (barrier a b) x =
      deriv b (x 0 + x 1) * Gx (b (x 0 + x 1)) (a (x 0 - x 1)) := by
  have hW : DifferentiableAt ℝ (barrier a b) x := ((contDiffOn_barrier ha hb).contDiffAt
    ((isOpen_barrierSet ha.continuous hb.continuous).mem_nhds hx)).differentiableAt (by norm_num)
  have e1 : ∀ s : ℝ, (x + s • nullU) 0 - (x + s • nullU) 1 = x 0 - x 1 + s := fun s => by
    simp [nullU]; ring
  have e2 : ∀ s : ℝ, (x + s • nullU) 0 + (x + s • nullU) 1 = x 0 + x 1 := fun s => by
    simp [nullU]; ring
  have e3 : ∀ s : ℝ, (x + s • nullV) 0 - (x + s • nullV) 1 = x 0 - x 1 := fun s => by
    simp [nullV]
  have e4 : ∀ s : ℝ, (x + s • nullV) 0 + (x + s • nullV) 1 = x 0 + x 1 + s := fun s => by
    simp [nullV]; ring
  constructor
  · refine D_eq_of_line hW ?_
    simp only [barrier, e1, e2]
    have h1 : HasDerivAt (fun s : ℝ => a (x 0 - x 1 + s)) (deriv a (x 0 - x 1)) 0 := by
      have := (ha.differentiable (by norm_num) (x 0 - x 1 + 0)).hasDerivAt.comp_const_add
        (x 0 - x 1) 0
      simpa using this
    have h2 := hasDerivAt_G (x := a (x 0 - x 1 + 0)) (by simpa using hx.1) (b (x 0 + x 1))
    have h3 := h2.comp (0 : ℝ) h1
    refine h3.congr_deriv ?_
    rw [add_zero, mul_comm]
  · refine D_eq_of_line hW ?_
    simp only [barrier, e3, e4]
    have h1 : HasDerivAt (fun s : ℝ => b (x 0 + x 1 + s)) (deriv b (x 0 + x 1)) 0 := by
      have := (hb.differentiable (by norm_num) (x 0 + x 1 + 0)).hasDerivAt.comp_const_add
        (x 0 + x 1) 0
      simpa using this
    have h2 := hasDerivAt_G' (a (x 0 - x 1)) (y := b (x 0 + x 1 + 0)) (by simpa using hx.2)
    have h3 := h2.comp (0 : ℝ) h1
    refine h3.congr_deriv ?_
    rw [add_zero, mul_comm]

/-- The derivative of `1 / W_u` along a null line, in terms of one real variable. -/
lemma hasDerivAt_inv_barrier (ha : ContDiff ℝ 2 a) {u : ℝ} (y : ℝ) (hu : a u ∈ Ioo (0 : ℝ) 1)
    (h0 : deriv a u ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 / (deriv a (u + s) * Gx (a (u + s)) y))
      (-(deriv (deriv a) u / deriv a u) / (deriv a u * Gx (a u) y) +
        deriv (fun x => 1 / Gx x y) (a u)) 0 := by
  have hda : HasDerivAt (deriv a) (deriv (deriv a) (u + 0)) (u + 0) :=
    ((ha.iterate_deriv' 1 1).differentiable (by norm_num) _).hasDerivAt
  have g1 : HasDerivAt (fun s : ℝ => a (u + s)) (deriv a u) 0 := by
    simpa using (ha.differentiable (by norm_num) (u + 0)).hasDerivAt.comp_const_add u 0
  have g2 : HasDerivAt (fun s : ℝ => deriv a (u + s)) (deriv (deriv a) u) 0 := by
    simpa using hda.comp_const_add u 0
  have g3 : HasDerivAt (fun x => 1 / Gx x y) (deriv (fun x => 1 / Gx x y) (a u)) (a (u + 0)) := by
    rw [add_zero]; exact (hasDerivAt_inv_Gx hu y).differentiableAt.hasDerivAt
  generalize deriv (fun x => 1 / Gx x y) (a u) = c at *
  have g4 := (g2.fun_inv (by simpa using h0)).fun_mul (g3.comp (0 : ℝ) g1)
  refine (g4.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp [mul_comm]
  · have h5 := (Gx_pos (a u) y).ne'
    simp only [add_zero, Function.comp]
    field_simp

/-- **Exact barriers** (Corollary 14.8), in the plane and for an arbitrary positive or signed density `ρ` of
class `C¹`: for `𝖠, 𝖡` of class `C²` with values in `(0, 1)` and positive derivatives on `O`, the function
`W = G (𝖠 (u), 𝖡 (v))` has `W_u, W_v > 0` and
`div (ρ A(dW)) = (½ ∂_u ρ - (ρ / 2) 𝖠'' / 𝖠') / W_u + (½ ∂_v ρ - (ρ / 2) 𝖡'' / 𝖡') / W_v`. -/
theorem exact_barrier {O : Set (Fin 2 → ℝ)} (hO : IsOpen O) {ρ : (Fin 2 → ℝ) → ℝ}
    (hρ : ContDiffOn ℝ 1 ρ O) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hab : O ⊆ barrierSet a b) (ha' : ∀ x ∈ O, 0 < deriv a (x 0 - x 1))
    (hb' : ∀ x ∈ O, 0 < deriv b (x 0 + x 1)) : ∀ x ∈ O,
      0 < D nullU (barrier a b) x ∧ 0 < D nullV (barrier a b) x ∧
      divCurrent ρ (barrier a b) x =
        1 / D nullU (barrier a b) x *
          (1 / 2 * D nullU ρ x - ρ x / 2 * (deriv (deriv a) (x 0 - x 1) / deriv a (x 0 - x 1))) +
        1 / D nullV (barrier a b) x *
          (1 / 2 * D nullV ρ x - ρ x / 2 * (deriv (deriv b) (x 0 + x 1) / deriv b (x 0 + x 1))) := by
  have p1 : ∀ x ∈ O, 0 < D nullU (barrier a b) x := fun x hx => by
    rw [(D_barrier ha hb (hab hx)).1]; exact mul_pos (ha' x hx) (Gx_pos _ _)
  have p2 : ∀ x ∈ O, 0 < D nullV (barrier a b) x := fun x hx => by
    rw [(D_barrier ha hb (hab hx)).2]; exact mul_pos (hb' x hx) (Gx_pos _ _)
  intro x hx
  refine ⟨p1 x hx, p2 x hx, ?_⟩
  have hxO := hO.mem_nhds hx
  have hW := (contDiffOn_barrier ha hb).mono hab
  have d1 : DifferentiableAt ℝ (fun y => 1 / D nullU (barrier a b) y) x :=
    (((contDiffOn_const (c := (1 : ℝ))).div (contDiffOn_D (n := 1) hO hW nullU)
      fun x hx => (p1 x hx).ne').contDiffAt hxO).differentiableAt (by norm_num)
  have d2 : DifferentiableAt ℝ (fun y => 1 / D nullV (barrier a b) y) x :=
    (((contDiffOn_const (c := (1 : ℝ))).div (contDiffOn_D (n := 1) hO hW nullV)
      fun x hx => (p2 x hx).ne').contDiffAt hxO).differentiableAt (by norm_num)
  have e1 : ∀ s : ℝ, (x + s • nullU) 0 - (x + s • nullU) 1 = x 0 - x 1 + s := fun s => by
    simp [nullU]; ring
  have e2 : ∀ s : ℝ, (x + s • nullU) 0 + (x + s • nullU) 1 = x 0 + x 1 := fun s => by
    simp [nullU]; ring
  have e3 : ∀ s : ℝ, (x + s • nullV) 0 - (x + s • nullV) 1 = x 0 - x 1 := fun s => by
    simp [nullV]
  have e4 : ∀ s : ℝ, (x + s • nullV) 0 + (x + s • nullV) 1 = x 0 + x 1 + s := fun s => by
    simp [nullV]; ring
  have hxW := hab hx
  have hline : ∀ e : Fin 2 → ℝ, ∀ᶠ s : ℝ in 𝓝 0, x + s • e ∈ O := fun e => by
    have hc : ContinuousAt (fun s : ℝ => x + s • e) 0 := by fun_prop
    exact hc.preimage_mem_nhds (by simpa using hxO)
  -- the two second derivatives
  have f1 : D nullU (fun y => 1 / D nullU (barrier a b) y) x =
      -(deriv (deriv a) (x 0 - x 1) / deriv a (x 0 - x 1)) / D nullU (barrier a b) x +
        deriv (fun t => 1 / Gx t (b (x 0 + x 1))) (a (x 0 - x 1)) := by
    refine D_eq_of_line d1 ?_
    rw [(D_barrier ha hb hxW).1]
    refine (hasDerivAt_inv_barrier ha _ hxW.1 (ha' x hx).ne').congr_of_eventuallyEq ?_
    filter_upwards [hline nullU] with s hs
    rw [(D_barrier ha hb (hab hs)).1, e1, e2]
  have f2 : D nullV (fun y => 1 / D nullV (barrier a b) y) x =
      -(deriv (deriv b) (x 0 + x 1) / deriv b (x 0 + x 1)) / D nullV (barrier a b) x +
        deriv (fun t => 1 / Gx t (a (x 0 - x 1))) (b (x 0 + x 1)) := by
    refine D_eq_of_line d2 ?_
    rw [(D_barrier ha hb hxW).2]
    refine (hasDerivAt_inv_barrier hb _ hxW.2 (hb' x hx).ne').congr_of_eventuallyEq ?_
    filter_upwards [hline nullV] with s hs
    rw [(D_barrier ha hb (hab hs)).2, e3, e4]
  rw [double_null_identity hO hρ hW p1 p2 x hx, f1, f2]
  linear_combination ρ x / 2 * G_equation hxW.1 hxW.2

/-- **Signs of the barriers** (Corollary 14.8). If `-K < ∂_u ln ρ, ∂_v ln ρ` and `𝖠'' / 𝖠' ≤ -K`,
`𝖡'' / 𝖡' ≤ -K`, then `div (ρ A(dW)) > 0` for `W = G (𝖠 (u), 𝖡 (v))`; if `∂_u ln ρ, ∂_v ln ρ < K`
and `𝖠'' / 𝖠' ≥ K`, `𝖡'' / 𝖡' ≥ K`, then `div (ρ A(dW)) < 0`. -/
theorem barrier_sign {O : Set (Fin 2 → ℝ)} (hO : IsOpen O) {ρ : (Fin 2 → ℝ) → ℝ}
    (hρ : ContDiffOn ℝ 1 ρ O) (hρ0 : ∀ x ∈ O, 0 < ρ x) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hab : O ⊆ barrierSet a b) (ha' : ∀ x ∈ O, 0 < deriv a (x 0 - x 1))
    (hb' : ∀ x ∈ O, 0 < deriv b (x 0 + x 1)) {K : ℝ} {x : Fin 2 → ℝ} (hx : x ∈ O) :
    ((-K < D nullU ρ x / ρ x ∧ -K < D nullV ρ x / ρ x ∧
        deriv (deriv a) (x 0 - x 1) / deriv a (x 0 - x 1) ≤ -K ∧
        deriv (deriv b) (x 0 + x 1) / deriv b (x 0 + x 1) ≤ -K) →
      0 < divCurrent ρ (barrier a b) x) ∧
    ((D nullU ρ x / ρ x < K ∧ D nullV ρ x / ρ x < K ∧
        K ≤ deriv (deriv a) (x 0 - x 1) / deriv a (x 0 - x 1) ∧
        K ≤ deriv (deriv b) (x 0 + x 1) / deriv b (x 0 + x 1)) →
      divCurrent ρ (barrier a b) x < 0) := by
  obtain ⟨p1, p2, h⟩ := exact_barrier hO hρ ha hb hab ha' hb' x hx
  have h0 := hρ0 x hx
  have q1 := one_div_pos.2 p1
  have q2 := one_div_pos.2 p2
  rw [h]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [lt_div_iff₀ h0] at h1 h2
    have h5 := mul_le_mul_of_nonneg_left h3 h0.le
    have h6 := mul_le_mul_of_nonneg_left h4 h0.le
    refine add_pos (mul_pos q1 ?_) (mul_pos q2 ?_) <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    rw [div_lt_iff₀ h0] at h1 h2
    have h5 := mul_le_mul_of_nonneg_left h3 h0.le
    have h6 := mul_le_mul_of_nonneg_left h4 h0.le
    refine add_neg (mul_neg_of_pos_of_neg q1 ?_) (mul_neg_of_pos_of_neg q2 ?_) <;> linarith

end Barriers
end EntropicTime.Barrier
