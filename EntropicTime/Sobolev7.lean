module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.Sobolev6

/-!
# Two density bounds give a Sobolev maximizer (Theorem 8.2), on the flat slab

The region is the slab `[0, 1] × ℝ ^ d / ℤ ^ d` of Minkowski space, for every `d`. The density `ρ`
is only measurable, with `0 < m ≤ ρ ≤ M` and integral one, and `u` maximizes the entropy
`∫ F(dσ) ρ dx` among *all* isotone functions `σ` with values in `[0, 1]`. Then `u` belongs to the
Sobolev space `W^{1, 1 + e}` for `0 < e ≤ 1 / (3 √(M / m))`, with a bound that depends on `e` only.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Sobolev

variable {d : ℕ}

/-! ### The two forms of the regularity -/

/-! ### The one-sided estimates -/

section
variable {ρ s : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ}

/-- Lemma 8.7 for the weight `ζ(t) = t`, with explicit constants. -/
lemma one_sided_explicit {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / (3 * √(M / m))) (hρ : Measurable ρ)
    (hb : HasBounds ρ m M) (hcr : IsCritical ρ s) (hs : IsReg s) :
    ∫⁻ x in box d, ENNReal.ofReal (wslope s x ^ (1 + e)) ≤
      11 * ENNReal.ofReal (50 ^ e) * ∫⁻ x in box d, ENNReal.ofReal (wslope s x) := by
  refine Absorption.absorption_const_explicit hρ (measurable_wslope s) (measurable_quot hs.measurable)
    (integrable_wslope hs hcr) ((wslope_pos hcr).mono fun x hx => hx.2.2) (wslope_le_quot hs)
    hb.pos hb.le hb.bounds (variation hb hs.measurable hs.global hs.periodic hcr hs.fiber)
    (L := 50) (by norm_num) (fun l hl => ?_) he0 he
  have hl0 : 0 < l := by linarith
  rw [superlevel_quot hs.fiber hl0, superlevel_quot hs.fiber (by linarith)]
  refine (sun_box hs (δ := 1 / 50) (by norm_num) (by norm_num) (by
    rw [max_lt_iff]; constructor <;> norm_num <;> linarith)).2.trans ?_
  gcongr
  exact le_mul_of_one_le_left hl0.le (Real.one_le_exp (by norm_num))

/-- Lemma 8.7 for the weight `ζ(t) = t`, with a general exponent. -/
lemma one_sided_general {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hpq : 1 * (1 - δ) ^ (-p) * (p ^ 2 - 1) * Absorption.contrastFactor (M / m) < p ^ 2)
    (hρ : Measurable ρ) (hb : HasBounds ρ m M) (hcr : IsCritical ρ s) (hs : IsReg s) :
    ∫⁻ x in box d, ENNReal.ofReal (wslope s x ^ p) ≤
      ENNReal.ofReal (p ^ 2 / (p ^ 2 - 1 * (1 - δ) ^ (-p) * (p ^ 2 - 1) *
        Absorption.contrastFactor (M / m))) * ENNReal.ofReal ((1 / δ + 2) ^ (p - 1)) *
        ∫⁻ x in box d, ENNReal.ofReal (wslope s x) := by
  rw [mul_assoc]
  have hd : 0 < 1 / δ := by positivity
  refine Absorption.absorption_const hρ (measurable_wslope s) (measurable_quot hs.measurable)
    (integrable_wslope hs hcr) ((wslope_pos hcr).mono fun x hx => hx.2.2) (wslope_le_quot hs)
    hb.pos hb.le hb.bounds (variation hb hs.measurable hs.global hs.periodic hcr hs.fiber)
    (L := 1 / δ + 2) (by positivity) zero_le_one hδ.le (by linarith) (fun l hl => ?_) hp hpq
  have hl0 : 0 < l := by linarith
  rw [superlevel_quot hs.fiber hl0, superlevel_quot hs.fiber (mul_pos (by linarith) hl0), one_mul]
  exact (sun_box hs hδ hδ' (by rw [max_lt_iff]; constructor <;> linarith)).2

end

/-! ### The estimates for critical functions -/

lemma measurable_slope_pow (u : (Fin (d + 1) → ℝ) → ℝ) (p : ℝ) :
    AEStronglyMeasurable (fun x => (grad u x).1 ^ p) (volume.restrict (box d)) := by
  have h := ((measurable_grad_indicator u).fst.pow_const p).aestronglyMeasurable
    (μ := volume.restrict (box d))
  refine h.congr ?_
  filter_upwards [ae_box_interior] with x hx
  rw [indicator_of_mem (show x ∈ openSlab d from hx.2)]

lemma integral_of_lintegral {u : (Fin (d + 1) → ℝ) → ℝ} {p C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ᵐ x ∂(volume.restrict (box d)), 0 ≤ (grad u x).1)
    (h : ∫⁻ x in box d, ENNReal.ofReal ((grad u x).1 ^ p) ≤ ENNReal.ofReal C) :
    IntegrableOn (fun x => (grad u x).1 ^ p) (box d) ∧ ∫ x in box d, (grad u x).1 ^ p ≤ C := by
  have h1 : 0 ≤ᵐ[volume.restrict (box d)] fun x => (grad u x).1 ^ p :=
    h0.mono fun x hx => Real.rpow_nonneg hx p
  refine ⟨⟨measurable_slope_pow u p, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal h1]; exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h1 (measurable_slope_pow u p)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hC)

/-- The bound of Theorem 8.2 for a critical function. -/
lemma slope_bound {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M e : ℝ} (hb : HasBounds ρ m M)
    (hu : IsCritical ρ u) (he0 : 0 < e) (he : e ≤ 1 / (3 * √(M / m))) :
    IntegrableOn (fun x => (grad u x).1 ^ (1 + e)) (box d) ∧
      ∫ x in box d, (grad u x).1 ^ (1 + e) ≤ 11 * 100 ^ e := by
  refine integral_of_lintegral (by positivity)
    (hu.timelike.mono fun x hx => hx.fst_pos.le) ?_
  refine (two_sided hb hu (by linarith) fun ρ s hρ hb hcr hs =>
    one_sided_explicit he0 he hρ hb hcr hs).trans (le_of_eq ?_)
  rw [add_sub_cancel_left, show (11 : ℝ≥0∞) = ENNReal.ofReal 11 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show (100 : ℝ) = 2 * 50 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  ring

lemma normGrad_bound {u : (Fin (d + 1) → ℝ) → ℝ} {p C : ℝ} (hp : 0 ≤ p)
    (ht : ∀ᵐ x ∂(volume.restrict (box d)), Timelike (grad u x))
    (h : IntegrableOn (fun x => (grad u x).1 ^ p) (box d) ∧
      ∫ x in box d, (grad u x).1 ^ p ≤ C) :
    IntegrableOn (fun x => normGrad u x ^ p) (box d) ∧
      ∫ x in box d, normGrad u x ^ p ≤ √2 ^ p * C := by
  have h1 : ∀ᵐ x ∂(volume.restrict (box d)), normGrad u x ^ p ≤ √2 ^ p * (grad u x).1 ^ p := by
    filter_upwards [ht] with x hx
    have h2 := hx.fst_pos
    have h3 : ‖(grad u x).2‖ < (grad u x).1 := hx
    rw [← Real.mul_rpow (by positivity) h2.le]
    refine Real.rpow_le_rpow (Real.sqrt_nonneg _) ?_ hp
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [norm_nonneg (grad u x).2]
  have hm : AEStronglyMeasurable (fun x => normGrad u x ^ p) (volume.restrict (box d)) := by
    have hg := measurable_grad_indicator u
    have h2 : Measurable fun x => √(((openSlab d).indicator (grad u) x).1 ^ 2 +
        ‖((openSlab d).indicator (grad u) x).2‖ ^ 2) ^ p :=
      (((hg.fst.pow_const 2).add (hg.snd.norm.pow_const 2)).sqrt).pow_const p
    refine h2.aestronglyMeasurable.congr ?_
    filter_upwards [ae_box_interior] with x hx
    rw [indicator_of_mem (show x ∈ openSlab d from hx.2)]; rfl
  have hi : IntegrableOn (fun x => normGrad u x ^ p) (box d) := by
    refine (h.1.const_mul (√2 ^ p)).mono' hm (h1.mono fun x hx => ?_)
    have h3 : 0 ≤ normGrad u x := Real.sqrt_nonneg _
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg h3 _)]
  refine ⟨hi, (integral_mono_ae hi (h.1.const_mul _) h1).trans ?_⟩
  rw [MeasureTheory.integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 (by positivity)

lemma hasWeakGrad {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hu : IsCritical ρ u) : HasWeakGrad u := fun _ hφ hc hs v => weak_grad hb hu hφ hc hs v

/-! ### Main statements -/

/-- **Two density bounds give a Sobolev maximizer** (Theorem 8.2), on the flat slab
`[0, 1] × ℝ ^ d / ℤ ^ d`, for every `d`.

Let `ρ` be a measurable density of integral one with `0 < m ≤ ρ ≤ M`, and let `u` maximize the
entropy `∫ F(dσ) ρ dx` among all isotone functions `σ` with values in `[0, 1]`. Neither continuity
of `u` nor boundary values are assumed. For every `0 < e ≤ 1 / (3 √(M / m))`:

* `u` is differentiable almost everywhere, with a timelike differential: `|∂_x u| < ∂_t u`;
* `∫ (∂_t u) ^ (1 + e) dx ≤ 11 · 100 ^ e` over the fundamental domain: the bound does not depend on
  `ρ`, on `u` or on the dimension, and the exponent depends on `ρ` through `M / m` only;
* the distributional differential of `u` is this pointwise differential (no singular part);
* on almost every vertical line `u` is absolutely continuous, with the values `0` and `1` on the
  faces.

The first three points say that `u ∈ W^{1, 1 + e}`. The article proves this for a globally hyperbolic
slab with a general metric, with a constant that depends on the metric. -/
theorem sobolev_maximizer {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M e : ℝ} (hb : HasBounds ρ m M)
    (hu : IsMaximizer ρ u) (he0 : 0 < e) (he : e ≤ 1 / (3 * √(M / m))) :
    (∀ᵐ x ∂(volume.restrict (box d)), DifferentiableAt ℝ u x ∧ ‖(grad u x).2‖ < (grad u x).1) ∧
    IntegrableOn (fun x => (grad u x).1 ^ (1 + e)) (box d) ∧
    ∫ x in box d, (grad u x).1 ^ (1 + e) ≤ 11 * 100 ^ e ∧
    HasWeakGrad u ∧ IsAbsContOnLines u := by
  have hc := isCritical_of_maximizer hb hu
  obtain ⟨h1, h2⟩ := slope_bound hb hc he0 he
  refine ⟨?_, h1, h2, hasWeakGrad hb hc, fiber_formula_ae hb hc⟩
  filter_upwards [ae_box (ae_differentiableAt_of_isotone hu.isotone), hc.timelike] with x h3 h4
    using ⟨h3.2, h4⟩

/-- The same estimate for the Euclidean norm of the whole differential, with the exponent
`1 + 1 / (3 √(M / m))` of the article: an absolute constant. -/
theorem sobolev_maximizer_norm {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hu : IsMaximizer ρ u) :
    IntegrableOn (fun x => normGrad u x ^ (1 + 1 / (3 * √(M / m)))) (box d) ∧
    ∫ x in box d, normGrad u x ^ (1 + 1 / (3 * √(M / m))) ≤ 82 := by
  have hc := isCritical_of_maximizer hb hu
  have hΛ : 1 ≤ M / m := (one_le_div hb.pos).2 hb.le
  set e := 1 / (3 * √(M / m)) with hedef
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 3 := Absorption.exponent_le hΛ le_rfl
  obtain ⟨h1, h2⟩ := normGrad_bound (by linarith) hc.timelike (slope_bound hb hc he0 le_rfl)
  refine ⟨h1, h2.trans ?_⟩
  have h3 : (100 : ℝ) ^ e ≤ 4.65 := by
    calc (100 : ℝ) ^ e ≤ 100 ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
      _ ≤ (4.65 ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
          refine Real.rpow_le_rpow (by norm_num) ?_ (by norm_num)
          rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
      _ = 4.65 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have h4 : √2 ^ (1 + e) ≤ 1.6 := by
    have h5 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    calc √2 ^ (1 + e) ≤ √2 ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h5 (by linarith)
      _ = 2 ^ (2 / 3 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; norm_num
      _ = 4 ^ (1 / 3 : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (1.6 ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
          refine Real.rpow_le_rpow (by norm_num) ?_ (by norm_num)
          rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
      _ = 1.6 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  calc √2 ^ (1 + e) * (11 * 100 ^ e) ≤ 1.6 * (11 * 4.65) := by gcongr
    _ ≤ 82 := by norm_num

/-- **The range of exponents.** For every `Λ ≥ 1` and every `p > 1` with
`p² (1 + Λ) < (1 + √Λ)²`, there is a constant `C`, depending on `Λ` and `p` only, such that
`∫ (∂_t u) ^ p dx ≤ C` for every dimension, every density with `M / m ≤ Λ` and every maximizer `u`.
This is the condition (8.1) of the article. It is weaker than that of version 1
(`Absorption.condition_of_bvcond`), and it allows `p = 1 + κ / √Λ` for every `κ < 1` when `Λ` is
large (`Absorption.condition_large_contrast`). -/
theorem sobolev_maximizer_general {Λ p : ℝ} (hp : 1 < p)
    (hcond : p ^ 2 * (1 + Λ) < (1 + √Λ) ^ 2) :
    ∃ C : ℝ, ∀ (d : ℕ) (ρ u : (Fin (d + 1) → ℝ) → ℝ) (m M : ℝ), HasBounds ρ m M → M / m ≤ Λ →
      IsMaximizer ρ u → IntegrableOn (fun x => (grad u x).1 ^ p) (box d) ∧
        ∫ x in box d, (grad u x).1 ^ p ≤ C := by
  by_cases hΛ : 1 ≤ Λ
  swap
  · refine ⟨0, fun d ρ u m M hb h => absurd (((one_le_div hb.pos).2 hb.le).trans h) hΛ⟩
  have hc := (Absorption.condition_iff hΛ).2 hcond
  have hcont : Tendsto (fun δ : ℝ => 1 * (1 - δ) ^ (-p) * (p ^ 2 - 1) *
      Absorption.contrastFactor Λ) (𝓝[>] 0) (𝓝 ((p ^ 2 - 1) * Absorption.contrastFactor Λ)) := by
    have h1 : ContinuousAt (fun δ : ℝ => 1 * (1 - δ) ^ (-p) * (p ^ 2 - 1) *
        Absorption.contrastFactor Λ) 0 := by
      have h2 : ContinuousAt (fun δ : ℝ => (1 - δ) ^ (-p)) 0 :=
        ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
      exact ((continuousAt_const.mul h2).mul continuousAt_const).mul continuousAt_const
    have h3 := h1.tendsto
    simp only [sub_zero, Real.one_rpow, one_mul] at h3
    simp only [one_mul]
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδq, hδ0, hδ⟩ := ((hcont.eventually (gt_mem_nhds hc)).and
    (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hδ1 : 0 < 1 - δ := by linarith
  set K := 1 * (1 - δ) ^ (-p) * (p ^ 2 - 1)
  have hK : 0 ≤ K := by
    have : 0 ≤ p ^ 2 - 1 := by nlinarith
    have := Real.rpow_nonneg hδ1.le (-p)
    positivity
  have hd : 0 < p ^ 2 - K * Absorption.contrastFactor Λ := by linarith
  refine ⟨2 ^ (p - 1) * (p ^ 2 / (p ^ 2 - K * Absorption.contrastFactor Λ) *
    (1 / δ + 2) ^ (p - 1)), fun d ρ u m M hb hΛ' hu => ?_⟩
  have hcr := isCritical_of_maximizer hb hu
  have hr1 : 1 ≤ M / m := (one_le_div hb.pos).2 hb.le
  have hmono : Absorption.contrastFactor (M / m) ≤ Absorption.contrastFactor Λ := by
    have h1 : 1 ≤ √(M / m) := Real.one_le_sqrt.2 hr1
    have h2 : √(M / m) ≤ √Λ := Real.sqrt_le_sqrt hΛ'
    have h3 := Absorption.factor_le (by linarith) (by linarith) (by nlinarith) h2
    have e1 : ∀ x : ℝ, (1 + x) ^ 2 / (2 * x) = (1 + x) ^ 2 / x / 2 := fun x => by
      rw [div_div, mul_comm]
    unfold Absorption.contrastFactor
    rw [e1, e1]; linarith
  have h1 := mul_le_mul_of_nonneg_left hmono hK
  refine integral_of_lintegral (by positivity) (hcr.timelike.mono fun x hx => hx.fst_pos.le) ?_
  refine (two_sided hb hcr hp.le fun ρ s hρ hb hcr hs =>
    one_sided_general hp hδ0 hδ (h1.trans_lt hδq) hρ hb hcr hs).trans ?_
  rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg p) (by linarith)),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr

/-- **A priori estimate for temporal solutions.** Let `ρ` be a continuous density with
`0 < m ≤ ρ ≤ M` on the slab, and `u` a temporal solution of `div (ρ A(du)) = 0`, of class `C¹`. Then
`∫ (∂_t u) ^ (1 + e) dx ≤ 11 · 100 ^ e` for `0 < e ≤ 1 / (3 √(M / m))`. The estimate does not see the
smoothness of `ρ` or of `u`: it depends on the contrast `M / m` only. -/
theorem temporalSolution_bound {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hu : IsTemporalSolution ρ u) {m M e : ℝ} (hm : 0 < m)
    (hb : ∀ x ∈ slab d, m ≤ ρ x ∧ ρ x ≤ M) (he0 : 0 < e) (he : e ≤ 1 / (3 * √(M / m))) :
    ∫ x in box d, (grad u x).1 ^ (1 + e) ≤ 11 * 100 ^ e :=
  (slope_bound (hasBounds_of_isDensity hρ hm hb) (isCritical_of_temporalSolution hρ hu) he0 he).2

end EntropicTime.Sobolev
