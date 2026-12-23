module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.Absorption

/-!
# Two exponential moments (Theorem 8.21, Lemma 8.23)

The abstract, measure-theoretic content of the theorem "Two exponential moments", at the level of
abstraction of `Absorption.lean`. A slope `g > 0`, a function `F ≥ g` with superlevel sets `E_l`, and a
density `ρ` satisfy the variation inequality (8.5) and the rising sun inequality (8.6), the
latter **with its singular term** `σ`. No bound on `ρ` is assumed: only exponential moments of `ρ` and of
`1 / ρ`. The conclusions are `σ = 0` (no singular part) and an explicit superlinear integrability of `g`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.Moments

open Absorption

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### One slope level -/

/-- **Lemma 8.23.** Let `b = √(U V)`. From the variation inequality alone,
`|E_l| ≤ |{g > l / (4 b)}| + b |{g > l / 2}| + |{ρ < 1 / V}| + (V / b) ∫_{ρ > U} ρ`. -/
theorem one_slope [IsFiniteMeasure μ] {ρ g : Ω → ℝ} {F : Ω → ℝ≥0∞} (hρ : Measurable ρ)
    (hρi : Integrable ρ μ) (hg : Measurable g) (hF : Measurable F) (hρ0 : ∀ᵐ z ∂μ, 0 < ρ z)
    (hg0 : ∀ᵐ z ∂μ, 0 < g z) (hv : VariationInequality μ ρ g F) {l U V : ℝ} (hl : 0 < l)
    (hU : 1 ≤ U) (hV : 1 ≤ V) :
    μ.real (superlevel F l) ≤ μ.real {z | l / (4 * √(U * V)) < g z} +
      √(U * V) * μ.real {z | l / 2 < g z} + μ.real {z | ρ z < 1 / V} +
        V / √(U * V) * ∫ z in {z | U < ρ z}, ρ z ∂μ := by
  set b := √(U * V) with hb
  have hUV : 1 ≤ U * V := by nlinarith
  have hb1 : 1 ≤ b := Real.one_le_sqrt.2 hUV
  have hbb : b * b = U * V := Real.mul_self_sqrt (by linarith)
  have hb0 : 0 < b := by linarith
  have hV0 : 0 < V := by linarith
  set E := superlevel F l
  have hE : MeasurableSet E := measurableSet_superlevel hF l
  set S₁ := {z | l / (4 * b) < g z}
  set S₂ := {z | l / 2 < g z}
  set S₃ := {z | ρ z < 1 / V}
  set S₄ := {z | U < ρ z}
  have m1 : MeasurableSet S₁ := measurableSet_lt measurable_const hg
  have m2 : MeasurableSet S₂ := measurableSet_lt measurable_const hg
  have m3 : MeasurableSet S₃ := measurableSet_lt hρ measurable_const
  have m4 : MeasurableSet S₄ := measurableSet_lt measurable_const hρ
  set G := (E \ S₁) \ S₃
  have mG : MeasurableSet G := (hE.diff m1).diff m3
  obtain ⟨hi, hle⟩ := hv l hl
  -- the pointwise inequality on `E`
  have hpt : ∀ᵐ z ∂(μ.restrict E), G.indicator (fun _ => 2 * b / V) z ≤
      (l / g z - 2) * ρ z + S₂.indicator (fun z => 2 * ρ z) z := by
    filter_upwards [ae_restrict_of_ae hρ0, ae_restrict_of_ae hg0] with z h1 h2
    by_cases hG : z ∈ G
    · have h3 : g z ≤ l / (4 * b) := not_lt.1 hG.1.2
      have h4 : 1 / V ≤ ρ z := not_lt.1 hG.2
      have h5 : 4 * b ≤ l / g z := by
        rw [le_div_iff₀ h2]
        have := (le_div_iff₀ (by positivity)).1 h3
        linarith
      rw [indicator_of_mem hG]
      have h6 : 0 ≤ S₂.indicator (fun z => 2 * ρ z) z :=
        indicator_apply_nonneg (fun _ => by positivity)
      have h7 : 2 * b / V ≤ (l / g z - 2) * ρ z := by
        calc 2 * b / V = (2 * b) * (1 / V) := by ring
          _ ≤ (l / g z - 2) * ρ z := mul_le_mul (by linarith) h4 (by positivity) (by linarith)
      linarith
    · rw [indicator_of_notMem hG]
      by_cases h3 : z ∈ S₂
      · rw [indicator_of_mem h3]
        have : 0 < l / g z := by positivity
        nlinarith
      · rw [indicator_of_notMem h3, add_zero]
        have h4 : g z ≤ l / 2 := not_lt.1 h3
        have : 2 ≤ l / g z := by rw [le_div_iff₀ h2]; linarith
        exact mul_nonneg (by linarith) h1.le
  have h1 : μ.real G * (2 * b / V) ≤ 2 * ∫ z in S₂, ρ z ∂μ := by
    have h2 := integral_mono_ae ((integrable_const (2 * b / V)).indicator mG)
      (hi.add (((hρi.const_mul 2).indicator m2).integrableOn)) hpt
    have h3 := integral_add hi (((hρi.const_mul 2).indicator m2).integrableOn (s := E))
    have h4 : ∫ z in E, G.indicator (fun _ => 2 * b / V) z ∂μ = μ.real G * (2 * b / V) := by
      rw [integral_indicator mG, Measure.restrict_restrict mG, setIntegral_const, smul_eq_mul,
        inter_eq_left.2 (show G ⊆ E from fun z hz => hz.1.1)]
    have h5 : ∫ z in E, S₂.indicator (fun z => 2 * ρ z) z ∂μ ≤ 2 * ∫ z in S₂, ρ z ∂μ := by
      rw [← MeasureTheory.integral_const_mul, ← integral_indicator m2]
      refine setIntegral_le_integral ((hρi.const_mul 2).indicator m2) ?_
      filter_upwards [hρ0] with z hz
      exact indicator_apply_nonneg fun _ => by positivity
    rw [h4] at h2
    refine h2.trans (h3.le.trans ?_)
    linarith
  have h2 : ∫ z in S₂, ρ z ∂μ ≤ U * μ.real S₂ + ∫ z in S₄, ρ z ∂μ := by
    have h3 : ∫ z in S₂, ρ z ∂μ ≤ ∫ z in S₂, (U + S₄.indicator ρ z) ∂μ := by
      refine integral_mono_ae hρi.integrableOn
        ((integrable_const U).add (hρi.indicator m4).integrableOn) ?_
      filter_upwards with z
      by_cases h : z ∈ S₄
      · simp only [indicator_of_mem h]; linarith
      · simp only [indicator_of_notMem h, add_zero]; exact not_lt.1 h
    have h4 : ∫ z in S₂, S₄.indicator ρ z ∂μ ≤ ∫ z in S₄, ρ z ∂μ := by
      rw [← integral_indicator m4]
      refine setIntegral_le_integral (hρi.indicator m4) ?_
      filter_upwards [hρ0] with z hz
      exact indicator_apply_nonneg fun _ => hz.le
    rw [integral_add (integrable_const U) (hρi.indicator m4).integrableOn, setIntegral_const,
      smul_eq_mul] at h3
    linarith
  have h3 : μ.real G ≤ b * μ.real S₂ + V / b * ∫ z in S₄, ρ z ∂μ := by
    have h4 : μ.real G * (2 * b / V) ≤ 2 * (U * μ.real S₂ + ∫ z in S₄, ρ z ∂μ) := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ V / (2 * b))
    have h6 : V / (2 * b) * (μ.real G * (2 * b / V)) = μ.real G := by field_simp
    have h7 : V / (2 * b) * (2 * (U * μ.real S₂ + ∫ z in S₄, ρ z ∂μ)) =
        (U * V) / b * μ.real S₂ + V / b * ∫ z in S₄, ρ z ∂μ := by field_simp
    rw [h6, h7, ← hbb, mul_div_assoc, div_self hb0.ne', mul_one] at h5
    exact h5
  have h4 : E ⊆ (S₁ ∪ G) ∪ S₃ := fun z hz => by
    by_cases h5 : z ∈ S₁
    · exact Or.inl (Or.inl h5)
    · by_cases h6 : z ∈ S₃
      · exact Or.inr h6
      · exact Or.inl (Or.inr ⟨⟨hz, h5⟩, h6⟩)
  have h5 := (measureReal_mono h4).trans (measureReal_union_le (μ := μ) (S₁ ∪ G) S₃)
  have h6 := measureReal_union_le (μ := μ) S₁ G
  linarith

/-! ### Slowly growing scales -/

/-- The properties of the square root `b(l)` of the contrast at the slope level `l` that are used in the
proof, for `l ≥ l₁` (see Remark 8.24): `b ≥ 1` is non-decreasing, `l b'(l) ≤ b(l) / 2`, and
`b(l) ≤ 2 b(max (l₁, l / (4 b(l))))`. The function `P` is a primitive of `1 / (l b(l))`. -/
structure Scale (b b' P : ℝ → ℝ) (l₁ : ℝ) : Prop where
  one_le_start : 1 ≤ l₁
  one_le : ∀ l, l₁ ≤ l → 1 ≤ b l
  mono : MonotoneOn b (Ici l₁)
  deriv : ∀ l, l₁ ≤ l → HasDerivAt b (b' l) l
  slow : ∀ l, l₁ ≤ l → l * b' l ≤ b l / 2
  doubling : ∀ l, l₁ ≤ l → b l ≤ 2 * b (max l₁ (l / (4 * b l)))
  prim : ∀ l, l₁ ≤ l → HasDerivAt P (1 / (l * b l)) l

/-- The weight `φ(l) = exp (c ∫_{l₁}^l dt / (t b(t)))` for `l ≥ l₁`, and `1` for `l ≤ l₁`. -/
noncomputable def gain (P : ℝ → ℝ) (l₁ c l : ℝ) : ℝ := Real.exp (c * (P (max l l₁) - P l₁))

namespace Scale

variable {b b' P : ℝ → ℝ} {l₁ : ℝ} (hS : Scale b b' P l₁)
include hS

lemma pos {l : ℝ} (hl : l₁ ≤ l) : 0 < l := lt_of_lt_of_le one_pos (hS.one_le_start.trans hl)

lemma b_pos {l : ℝ} (hl : l₁ ≤ l) : 0 < b l := one_pos.trans_le (hS.one_le l hl)

lemma monoP : MonotoneOn P (Ici l₁) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici l₁)
    (fun l hl => (hS.prim l hl).continuousAt.continuousWithinAt)
    (fun l hl => (hS.prim l (interior_subset hl)).differentiableAt.differentiableWithinAt)
    fun l hl => ?_
  have hl := interior_subset hl
  rw [(hS.prim l hl).deriv]
  have := hS.pos hl; have := hS.b_pos hl
  positivity

/-- `P(l) - P(y) ≤ (ln l - ln y) / b(y)`. -/
lemma P_sub_le {y l : ℝ} (hy : l₁ ≤ y) (hyl : y ≤ l) :
    P l - P y ≤ (Real.log l - Real.log y) / b y := by
  have h1 : MonotoneOn (fun t => Real.log t / b y - P t) (Ici y) := by
    have hd : ∀ t ∈ Ici y, HasDerivAt (fun t => Real.log t / b y - P t)
        (t⁻¹ / b y - 1 / (t * b t)) t := fun t ht =>
      ((Real.hasDerivAt_log (hS.pos (hy.trans ht)).ne').div_const _).sub (hS.prim t (hy.trans ht))
    refine monotoneOn_of_deriv_nonneg (convex_Ici y)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have ht := interior_subset ht
    rw [(hd t ht).deriv, sub_nonneg]
    have h2 := hS.pos (hy.trans ht)
    have h3 := hS.b_pos hy
    have h4 := hS.mono hy (hy.trans ht) ht
    rw [show t⁻¹ / b y = 1 / (t * b y) by field_simp]
    gcongr
  have h2 := h1 self_mem_Ici hyl hyl
  simp only at h2
  rw [sub_div]; linarith

variable {c : ℝ}

lemma gain_mono (hc : 0 ≤ c) : Monotone (gain P l₁ c) := fun x y hxy => by
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc)
  have := hS.monoP (le_max_right x l₁) (le_max_right y l₁) (max_le_max_right l₁ hxy)
  linarith

omit hS in
lemma gain_of_le {l : ℝ} (hl : l ≤ l₁) : gain P l₁ c l = 1 := by
  rw [gain, max_eq_right hl, sub_self, mul_zero, Real.exp_zero]

lemma one_le_gain (hc : 0 ≤ c) (l : ℝ) : 1 ≤ gain P l₁ c l := by
  rw [← gain_of_le (P := P) (c := c) (min_le_right l l₁)]
  exact hS.gain_mono hc (min_le_left _ _)

omit hS in
lemma exp_three_quarters : Real.exp (3 / 4) ≤ 3 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (3 / 4) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
  linarith

omit hS in
/-- A bound on the increment of `P` gives a bound on the ratio of the weights. -/
lemma gain_le_mul (hc : 0 ≤ c) (hc4 : c ≤ 1 / 4) {y l : ℝ}
    (h : P (max l l₁) - P (max y l₁) ≤ 3) : gain P l₁ c l ≤ 3 * gain P l₁ c y := by
  have h1 : c * (P (max l l₁) - P l₁) ≤ 3 / 4 + c * (P (max y l₁) - P l₁) := by
    have := mul_le_mul_of_nonneg_left h hc
    linarith
  calc _ ≤ Real.exp (3 / 4 + c * (P (max y l₁) - P l₁)) := Real.exp_le_exp.2 h1
    _ = Real.exp (3 / 4) * gain P l₁ c y := Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right exp_three_quarters (Real.exp_pos _).le

lemma gain_half (hc : 0 ≤ c) (hc4 : c ≤ 1 / 4) (l : ℝ) :
    gain P l₁ c l ≤ 3 * gain P l₁ c (l / 2) := by
  refine gain_le_mul hc hc4 ?_
  rcases le_total l l₁ with hl | hl
  · have h1 : l / 2 ≤ l₁ := by linarith [hS.one_le_start]
    rw [max_eq_right hl, max_eq_right h1]; norm_num
  · have h0 := hS.pos hl
    set y := max (l / 2) l₁
    have hy : l₁ ≤ y := le_max_right _ _
    have hyl : y ≤ l := max_le (by linarith) hl
    rw [max_eq_left hl]
    refine (hS.P_sub_le hy hyl).trans ?_
    have h1 : Real.log l - Real.log y ≤ Real.log 2 := by
      have h2 : Real.log (l / 2) ≤ Real.log y := Real.log_le_log (by positivity) (le_max_left _ _)
      rw [Real.log_div h0.ne' two_ne_zero] at h2
      linarith
    have h2 := Real.log_two_lt_d9
    have h3 := hS.one_le y hy
    rw [div_le_iff₀ (hS.b_pos hy)]
    linarith

lemma gain_scale (hc : 0 ≤ c) (hc4 : c ≤ 1 / 4) {l : ℝ} (hl : l₁ ≤ l) :
    gain P l₁ c l ≤ 3 * gain P l₁ c (l / (4 * b l)) := by
  refine gain_le_mul hc hc4 ?_
  have h0 := hS.pos hl
  have hb := hS.one_le l hl
  have hb0 := hS.b_pos hl
  set y := max (l / (4 * b l)) l₁ with hyd
  have hy : l₁ ≤ y := le_max_right _ _
  have hyl : y ≤ l := max_le (div_le_self h0.le (by linarith)) hl
  rw [max_eq_left hl]
  refine (hS.P_sub_le hy hyl).trans ?_
  have h1 : Real.log l - Real.log y ≤ Real.log 4 + Real.log (b l) := by
    have h2 : Real.log (l / (4 * b l)) ≤ Real.log y :=
      Real.log_le_log (by positivity) (le_max_left _ _)
    rw [Real.log_div h0.ne' (by positivity), Real.log_mul (by norm_num) hb0.ne'] at h2
    linarith
  have h2 : Real.log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  have h3 := Real.log_le_sub_one_of_pos hb0
  have h4 := hS.doubling l hl
  rw [max_comm, ← hyd] at h4
  rw [div_le_iff₀ (hS.b_pos hy)]
  linarith

lemma gain_le_rpow (hc : 0 ≤ c) (hc4 : c ≤ 1 / 4) {l : ℝ} (hl : l₁ ≤ l) :
    gain P l₁ c l ≤ l ^ (1 / 4 : ℝ) := by
  rw [gain, max_eq_left hl, Real.rpow_def_of_pos (hS.pos hl)]
  refine Real.exp_le_exp.2 ?_
  have h1 := hS.P_sub_le le_rfl hl
  have h2 : 0 ≤ Real.log l₁ := Real.log_nonneg hS.one_le_start
  have h3 : Real.log l₁ ≤ Real.log l := Real.log_le_log (hS.pos le_rfl) hl
  have h4 : (Real.log l - Real.log l₁) / b l₁ ≤ Real.log l - Real.log l₁ :=
    div_le_self (by linarith) (hS.one_le l₁ le_rfl)
  have h5 : 0 ≤ P l - P l₁ := sub_nonneg.2 (hS.monoP self_mem_Ici hl hl)
  nlinarith

lemma hasDerivAt_gain {l : ℝ} (hl : l₁ < l) :
    HasDerivAt (gain P l₁ c) (c * (gain P l₁ c l / (l * b l))) l := by
  have h1 : HasDerivAt (fun l => Real.exp (c * (P l - P l₁)))
      (Real.exp (c * (P l - P l₁)) * (c * (1 / (l * b l)))) l :=
    (((hS.prim l hl.le).sub_const (P l₁)).const_mul c).exp
  have h2 : gain P l₁ c =ᶠ[𝓝 l] fun l => Real.exp (c * (P l - P l₁)) := by
    filter_upwards [lt_mem_nhds hl] with y hy
    rw [gain, max_eq_left hy.le]
  convert h1.congr_of_eventuallyEq h2 using 1
  rw [gain, max_eq_left hl.le]; ring

lemma continuous_gain : Continuous (gain P l₁ c) := by
  have h1 : Continuous fun l => P (max l l₁) := by
    have h2 : ContinuousOn P (Ici l₁) := fun l hl =>
      (hS.prim l hl).continuousAt.continuousWithinAt
    exact h2.comp_continuous (by fun_prop) fun l => mem_Ici.2 (le_max_right _ _)
  exact Real.continuous_exp.comp (continuous_const.mul (h1.sub continuous_const))

end Scale

/-! ### Integration of the level inequality -/

/-- The level inequality (8.11), with the singular mass `σ` and a remainder `C₀ l ^ (-3/2)`: for
`l ≥ l₁`, `σ + ∫_{g > 2 l} g ≤ 4 l (|{g > l / (4 b)}| + b |{g > l / 2}| + C₀ l ^ (-3/2))`. -/
def LevelInequality (μ : Measure Ω) (g : Ω → ℝ) (σ : ℝ≥0∞) (b : ℝ → ℝ) (l₁ C₀ : ℝ) : Prop :=
  ∀ l, l₁ ≤ l → σ + ∫⁻ z in {z | 2 * l < g z}, ENNReal.ofReal (g z) ∂μ ≤
    ENNReal.ofReal (4 * l) * (μ {z | l / (4 * b l) < g z} + ENNReal.ofReal (b l) * μ {z | l / 2 < g z} +
      ENNReal.ofReal (C₀ * l ^ (-(3 / 2) : ℝ)))

/-- The layer cake integral of the weight `φ` below the height `N`. -/
noncomputable def layer (μ : Measure Ω) (g : Ω → ℝ) (φ : ℝ → ℝ) (N : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioc 0 N, μ {z | y < g z} * ENNReal.ofReal (φ y)

lemma measurable_tail (g : Ω → ℝ) : Measurable fun y : ℝ => μ {z | y < g z} :=
  Antitone.measurable fun _ _ h => measure_mono fun _ hz => lt_of_le_of_lt h hz

lemma layer_le [SFinite μ] {g : Ω → ℝ} (hg : Measurable g) (hg0 : ∀ᵐ z ∂μ, 0 < g z) {φ : ℝ → ℝ}
    (hφ : Monotone φ) (N : ℝ) :
    layer μ g φ N ≤ ∫⁻ z, ENNReal.ofReal (g z) * ENNReal.ofReal (φ (min (g z) N)) ∂μ := by
  have hS : MeasurableSet {w : ℝ × Ω | w.1 < g w.2} :=
    measurableSet_lt measurable_fst (hg.comp measurable_snd)
  have h1 : layer μ g φ N = ∫⁻ y in Ioc 0 N, ∫⁻ z,
      {w : ℝ × Ω | w.1 < g w.2}.indicator (fun w => ENNReal.ofReal (φ w.1)) (y, z) ∂μ := by
    refine lintegral_congr fun y => ?_
    have : (fun z => {w : ℝ × Ω | w.1 < g w.2}.indicator (fun w => ENNReal.ofReal (φ w.1)) (y, z)) =
        {z | y < g z}.indicator fun _ => ENNReal.ofReal (φ y) := by
      ext z; by_cases h : y < g z <;> simp [indicator, h]
    rw [this, lintegral_indicator (measurableSet_lt measurable_const hg), setLIntegral_const, mul_comm]
  have hm : Measurable ({w : ℝ × Ω | w.1 < g w.2}.indicator fun w => ENNReal.ofReal (φ w.1)) :=
    (hφ.measurable.comp measurable_fst).ennreal_ofReal.indicator hS
  rw [h1, lintegral_lintegral_swap (f := fun y z =>
    {w : ℝ × Ω | w.1 < g w.2}.indicator (fun w => ENNReal.ofReal (φ w.1)) (y, z)) hm.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [hg0] with z hz
  calc _ ≤ ∫⁻ y in Ioc 0 N, (Ioc 0 (g z)).indicator
        (fun _ => ENNReal.ofReal (φ (min (g z) N))) y := by
        refine setLIntegral_mono' measurableSet_Ioc fun y hy => ?_
        by_cases h : y < g z
        · have h2 : y ∈ Ioc 0 (g z) := ⟨hy.1, h.le⟩
          have h3 : ((y, z) : ℝ × Ω) ∈ {w : ℝ × Ω | w.1 < g w.2} := h
          rw [indicator_of_mem h2, indicator_of_mem h3]
          exact ENNReal.ofReal_le_ofReal (hφ (le_min h.le hy.2))
        · have h3 : ((y, z) : ℝ × Ω) ∉ {w : ℝ × Ω | w.1 < g w.2} := h
          rw [indicator_of_notMem h3]; exact zero_le
    _ ≤ ∫⁻ y, (Ioc 0 (g z)).indicator (fun _ => ENNReal.ofReal (φ (min (g z) N))) y :=
        setLIntegral_le_lintegral _ _
    _ = _ := by
        rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc, sub_zero,
          mul_comm]

lemma measurable_layerfun (g : Ω → ℝ) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    Measurable fun y : ℝ => μ {z | y < g z} * ENNReal.ofReal (φ y) :=
  (measurable_tail g).mul hφ.measurable.ennreal_ofReal

namespace Scale

variable {b b' P : ℝ → ℝ} {l₁ : ℝ} (hS : Scale b b' P l₁)
include hS

/-- The change of variables `y = l / (4 b(l))`. -/
lemma term_one {g : Ω → ℝ} {c N : ℝ} (hc : 0 ≤ c) (hc4 : c ≤ 1 / 4) :
    ∫⁻ l in Ioc l₁ N, μ {z | l / (4 * b l) < g z} * ENNReal.ofReal (gain P l₁ c l / b l) ≤
      24 * layer μ g (gain P l₁ c) N := by
  have hd : ∀ l ∈ Ici l₁, HasDerivAt (fun l => l / (4 * b l))
      ((1 * (4 * b l) - l * (4 * b' l)) / (4 * b l) ^ 2) l := fun l hl =>
    (hasDerivAt_id l).div ((hS.deriv l hl).const_mul 4) (by have := hS.b_pos hl; positivity)
  have hlow : ∀ l ∈ Ici l₁, 1 / (8 * b l) ≤ (1 * (4 * b l) - l * (4 * b' l)) / (4 * b l) ^ 2 := by
    intro l hl
    have h1 := hS.b_pos hl
    have h2 := hS.slow l hl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hinj : InjOn (fun l => l / (4 * b l)) (Ioc l₁ N) := by
    refine StrictMonoOn.injOn ((strictMonoOn_of_deriv_pos (convex_Ici l₁)
      (fun l hl => (hd l hl).continuousAt.continuousWithinAt) fun l hl => ?_).mono
        fun l hl => mem_Ici.2 hl.1.le)
    have hl := interior_subset hl
    rw [(hd l hl).deriv]
    have := hS.b_pos hl
    exact (by positivity : 0 < 1 / (8 * b l)).trans_le (hlow l hl)
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
    (fun l hl => (hd l hl.1.le).hasDerivWithinAt) hinj
    (fun y => μ {z | y < g z} * ENNReal.ofReal (gain P l₁ c y))
  have h2 : (fun l => l / (4 * b l)) '' Ioc l₁ N ⊆ Ioc 0 N := by
    rintro _ ⟨l, hl, rfl⟩
    have h3 := hS.pos hl.1.le
    have h4 := hS.one_le l hl.1.le
    exact ⟨by positivity, (div_le_self h3.le (by linarith)).trans hl.2⟩
  calc _ ≤ ∫⁻ l in Ioc l₁ N, 24 * (ENNReal.ofReal
          |(1 * (4 * b l) - l * (4 * b' l)) / (4 * b l) ^ 2| *
        (μ {z | l / (4 * b l) < g z} * ENNReal.ofReal (gain P l₁ c (l / (4 * b l))))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun l hl => ?_
        have h3 := hS.b_pos hl.1.le
        have h4 := hlow l hl.1.le
        have h5 := hS.gain_scale hc hc4 hl.1.le
        have h6 : gain P l₁ c l / b l ≤ 24 * (|(1 * (4 * b l) - l * (4 * b' l)) / (4 * b l) ^ 2| *
            gain P l₁ c (l / (4 * b l))) := by
          calc gain P l₁ c l / b l ≤ 3 * gain P l₁ c (l / (4 * b l)) / b l := by gcongr
            _ = 24 * (1 / (8 * b l) * gain P l₁ c (l / (4 * b l))) := by field_simp; ring
            _ ≤ _ := by
              have : 0 < gain P l₁ c (l / (4 * b l)) := Real.exp_pos _
              gcongr
              exact h4.trans (le_abs_self _)
        calc _ ≤ μ {z | l / (4 * b l) < g z} * ENNReal.ofReal (24 *
              (|(1 * (4 * b l) - l * (4 * b' l)) / (4 * b l) ^ 2| *
                gain P l₁ c (l / (4 * b l)))) := by gcongr
          _ = _ := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (abs_nonneg _),
                ENNReal.ofReal_ofNat]
              ring
    _ = 24 * ∫⁻ y in (fun l => l / (4 * b l)) '' Ioc l₁ N,
          μ {z | y < g z} * ENNReal.ofReal (gain P l₁ c y) := by
        rw [lintegral_const_mul' _ _ (by simp), h1]
    _ ≤ _ := by gcongr; exact lintegral_mono_set h2

/-- The change of variables `y = l / 2`. -/
lemma term_two {g : Ω → ℝ} {c N : ℝ} (hc : 0 ≤ c) (hc4 : c ≤ 1 / 4) :
    ∫⁻ l in Ioc l₁ N, ENNReal.ofReal (b l) * μ {z | l / 2 < g z} *
      ENNReal.ofReal (gain P l₁ c l / b l) ≤ 6 * layer μ g (gain P l₁ c) N := by
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioc l₁ N) measurableSet_Ioc
    (fun l _ => ((hasDerivAt_id l).div_const 2).hasDerivWithinAt)
    (fun x _ y _ h => by simpa using h)
    (fun y => μ {z | y < g z} * ENNReal.ofReal (gain P l₁ c y))
  have h2 : (fun l : ℝ => id l / 2) '' Ioc l₁ N ⊆ Ioc 0 N := by
    rintro _ ⟨l, hl, rfl⟩
    have h3 := hS.pos hl.1.le
    exact ⟨by simp only [id]; positivity, by simp only [id]; linarith [hl.2]⟩
  calc _ ≤ ∫⁻ l in Ioc l₁ N, 6 * (ENNReal.ofReal |(1 : ℝ) / 2| *
        (μ {z | id l / 2 < g z} * ENNReal.ofReal (gain P l₁ c (id l / 2)))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun l hl => ?_
        have h3 := hS.b_pos hl.1.le
        have h6 : b l * (gain P l₁ c l / b l) ≤ 6 * (|(1 : ℝ) / 2| * gain P l₁ c (l / 2)) := by
          rw [mul_div_cancel₀ _ h3.ne', abs_of_pos (by norm_num)]
          linarith [hS.gain_half hc hc4 l]
        calc _ = μ {z | l / 2 < g z} * ENNReal.ofReal (b l * (gain P l₁ c l / b l)) := by
              rw [ENNReal.ofReal_mul h3.le]; ring
          _ ≤ μ {z | l / 2 < g z} * ENNReal.ofReal (6 * (|(1 : ℝ) / 2| * gain P l₁ c (l / 2))) := by
              gcongr
          _ = _ := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (abs_nonneg _),
                ENNReal.ofReal_ofNat]
              simp only [id]; ring
    _ = 6 * ∫⁻ y in (fun l : ℝ => id l / 2) '' Ioc l₁ N,
          μ {z | y < g z} * ENNReal.ofReal (gain P l₁ c y) := by
        rw [lintegral_const_mul' _ _ (by simp), h1]
    _ ≤ _ := by gcongr; exact lintegral_mono_set h2

/-- The remainder. -/
lemma term_three {c N C₀ : ℝ} (hc : 0 ≤ c) (hc4 : c ≤ 1 / 4) (hC₀ : 0 ≤ C₀) :
    ∫⁻ l in Ioc l₁ N, ENNReal.ofReal (C₀ * l ^ (-(3 / 2) : ℝ)) *
      ENNReal.ofReal (gain P l₁ c l / b l) ≤ ENNReal.ofReal (4 * C₀) := by
  have h0 := hS.pos le_rfl
  calc _ ≤ ∫⁻ l in Ioi l₁, ENNReal.ofReal (C₀ * l ^ (-(5 / 4) : ℝ)) := by
        refine (setLIntegral_mono' measurableSet_Ioc fun l hl => ?_).trans
          (lintegral_mono_set Ioc_subset_Ioi_self)
        have h1 := hS.pos hl.1.le
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : gain P l₁ c l / b l ≤ l ^ (1 / 4 : ℝ) :=
          (div_le_self (Real.exp_pos _).le (hS.one_le l hl.1.le)).trans
            (hS.gain_le_rpow hc hc4 hl.1.le)
        calc _ ≤ C₀ * l ^ (-(3 / 2) : ℝ) * l ^ (1 / 4 : ℝ) := by gcongr
          _ = _ := by rw [mul_assoc, ← Real.rpow_add h1]; norm_num
    _ = ENNReal.ofReal (∫ l in Ioi l₁, C₀ * l ^ (-(5 / 4) : ℝ)) := by
        refine (ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_Ioi_rpow_of_lt (by norm_num) h0).const_mul _) ?_).symm
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
        have : 0 < l := h0.trans hl
        positivity
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) h0]
        have h1 : l₁ ^ (-(5 / 4) + 1 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hS.one_le_start (by norm_num)
        have h2 : -l₁ ^ (-(5 / 4) + 1 : ℝ) / (-(5 / 4) + 1) = 4 * l₁ ^ (-(5 / 4) + 1 : ℝ) := by ring
        rw [h2]; nlinarith

/-- The level inequality, integrated against `φ(l) dl / (l b(l))` on `(l₁, N]`. -/
lemma integrated {g : Ω → ℝ} {σ : ℝ≥0∞} {C₀ c N : ℝ} (hL : LevelInequality μ g σ b l₁ C₀)
    (hC₀ : 0 ≤ C₀) (hc : 0 ≤ c) (hc4 : c ≤ 1 / 4) :
    ∫⁻ l in Ioc l₁ N, ENNReal.ofReal (gain P l₁ c l / (l * b l)) *
        (σ + ∫⁻ z in {z | 2 * l < g z}, ENNReal.ofReal (g z) ∂μ) ≤
      120 * layer μ g (gain P l₁ c) N + ENNReal.ofReal (16 * C₀) := by
  have hbm : AEMeasurable b (volume.restrict (Ioc l₁ N)) :=
    ContinuousOn.aemeasurable (fun l hl =>
      (hS.deriv l hl.1.le).continuousAt.continuousWithinAt) measurableSet_Ioc
  have hgm : Measurable (gain P l₁ c) := hS.continuous_gain.measurable
  have hw : AEMeasurable (fun l => ENNReal.ofReal (gain P l₁ c l / b l)) (volume.restrict (Ioc l₁ N)) :=
    (hgm.aemeasurable.div hbm).ennreal_ofReal
  have hr : AEMeasurable (fun l => ENNReal.ofReal (C₀ * l ^ (-(3 / 2) : ℝ)) *
      ENNReal.ofReal (gain P l₁ c l / b l)) (volume.restrict (Ioc l₁ N)) :=
    AEMeasurable.mul (by fun_prop) hw
  have h2m : AEMeasurable (fun l => ENNReal.ofReal (b l) * μ {z | l / 2 < g z} *
      ENNReal.ofReal (gain P l₁ c l / b l)) (volume.restrict (Ioc l₁ N)) :=
    (hbm.ennreal_ofReal.mul ((measurable_tail g).comp (measurable_id.div_const 2)).aemeasurable).mul hw
  calc _ ≤ ∫⁻ l in Ioc l₁ N, 4 * ((μ {z | l / (4 * b l) < g z} * ENNReal.ofReal (gain P l₁ c l / b l) +
          ENNReal.ofReal (b l) * μ {z | l / 2 < g z} * ENNReal.ofReal (gain P l₁ c l / b l)) +
          ENNReal.ofReal (C₀ * l ^ (-(3 / 2) : ℝ)) * ENNReal.ofReal (gain P l₁ c l / b l)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun l hl => ?_
        have h1 := hS.pos hl.1.le
        have h2 := hS.b_pos hl.1.le
        have h3 : 0 < gain P l₁ c l := Real.exp_pos _
        have h4 : ENNReal.ofReal (gain P l₁ c l / (l * b l)) * ENNReal.ofReal (4 * l) =
            4 * ENNReal.ofReal (gain P l₁ c l / b l) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 4,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; field_simp
        refine (mul_le_mul_right (hL l hl.1.le) _).trans (le_of_eq ?_)
        rw [← mul_assoc, h4]; ring
    _ = 4 * ((∫⁻ l in Ioc l₁ N, μ {z | l / (4 * b l) < g z} * ENNReal.ofReal (gain P l₁ c l / b l)) +
          (∫⁻ l in Ioc l₁ N, ENNReal.ofReal (b l) * μ {z | l / 2 < g z} *
            ENNReal.ofReal (gain P l₁ c l / b l)) +
          ∫⁻ l in Ioc l₁ N, ENNReal.ofReal (C₀ * l ^ (-(3 / 2) : ℝ)) *
            ENNReal.ofReal (gain P l₁ c l / b l)) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right' _ hr, lintegral_add_right' _ h2m]
    _ ≤ 4 * (24 * layer μ g (gain P l₁ c) N + 6 * layer μ g (gain P l₁ c) N + ENNReal.ofReal (4 * C₀)) := by
        gcongr
        · exact hS.term_one hc hc4
        · exact hS.term_two hc hc4
        · exact hS.term_three hc hc4 hC₀
    _ = _ := by
        have e : ENNReal.ofReal (16 * C₀) = 4 * ENNReal.ofReal (4 * C₀) := by
          rw [show 16 * C₀ = 4 * (4 * C₀) by ring, ENNReal.ofReal_mul (by norm_num) (p := 4),
            ENNReal.ofReal_ofNat]
        rw [e]; ring

lemma continuousOn_b : ContinuousOn b (Ici l₁) := fun l hl =>
  (hS.deriv l hl).continuousAt.continuousWithinAt

omit hS in
lemma lintegral_deriv {f f' : ℝ → ℝ} {a m : ℝ} (ham : a ≤ m) (hf : ContinuousOn f (Icc a m))
    (hd : ∀ x ∈ Ioo a m, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ Ioo a m, 0 ≤ f' x) :
    ∫⁻ x in Ioc a m, ENNReal.ofReal (f' x) = ENNReal.ofReal (f m - f a) := by
  have h1 := intervalIntegral.integrableOn_deriv_of_nonneg hf hd h0
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ham hf hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ham).2 h1)
  rw [← h2, intervalIntegral.integral_of_le ham, ofReal_integral_eq_lintegral_ofReal h1]
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact (ae_restrict_mem measurableSet_Ioo).mono h0

/-- **No singular part.** If the level inequality holds and `∫^∞ dl / (l b(l)) = ∞`, then `σ = 0`. -/
theorem singular_eq_zero [SFinite μ] {g : Ω → ℝ} {σ : ℝ≥0∞} {C₀ : ℝ} (hg : Measurable g)
    (hg0 : ∀ᵐ z ∂μ, 0 < g z) (hgi : ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≠ ⊤)
    (hL : LevelInequality μ g σ b l₁ C₀) (hC₀ : 0 ≤ C₀) (hP : Tendsto P atTop atTop) : σ = 0 := by
  by_contra hσ
  set K := 120 * ∫⁻ z, ENNReal.ofReal (g z) ∂μ + ENNReal.ofReal (16 * C₀) with hK
  have hKt : K ≠ ⊤ := by finiteness
  have h1 : ∀ N, l₁ ≤ N → ENNReal.ofReal (P N - P l₁) * σ ≤ K := by
    intro N hN
    have h2 := hS.integrated (N := N) hL hC₀ le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h3 := layer_le (μ := μ) hg hg0 (hS.gain_mono (c := 0) le_rfl) N
    have e : ∀ l, gain P l₁ 0 l = 1 := fun l => by simp [gain]
    simp only [e, ENNReal.ofReal_one, mul_one] at h3
    have h4 : ∫⁻ l in Ioc l₁ N, ENNReal.ofReal (1 / (l * b l)) = ENNReal.ofReal (P N - P l₁) :=
      lintegral_deriv hN (fun l hl => (hS.prim l hl.1).continuousAt.continuousWithinAt)
        (fun l hl => hS.prim l hl.1.le) fun l hl => by
          have := hS.pos hl.1.le; have := hS.b_pos hl.1.le; positivity
    calc _ = ∫⁻ l in Ioc l₁ N, ENNReal.ofReal (1 / (l * b l)) * σ := by
          rw [lintegral_mul_const'' _ ?_, h4]
          refine AEMeasurable.ennreal_ofReal ?_
          exact aemeasurable_const.div (aemeasurable_id.mul
            ((hS.continuousOn_b.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aemeasurable measurableSet_Ioc))
      _ ≤ _ := by
          refine lintegral_mono fun l => ?_
          rw [e]; gcongr; exact le_self_add
      _ ≤ _ := h2
      _ ≤ _ := by rw [hK]; gcongr
  have h2 : Tendsto (fun N => ENNReal.ofReal (P N - P l₁) * σ) atTop (𝓝 (⊤ * σ)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl ENNReal.top_ne_zero)
    exact ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_add_const_right _ _ hP)
  rw [ENNReal.top_mul hσ] at h2
  exact hKt (top_le_iff.1 (le_of_tendsto h2 ((eventually_ge_atTop l₁).mono h1)))

omit hS in
/-- Tonelli for the left side of the level inequality. -/
lemma tonelli_level [SFinite μ] {g : Ω → ℝ} (hg : Measurable g) {W : ℝ → ℝ≥0∞} {N : ℝ}
    (hWm : AEMeasurable W (volume.restrict (Ioc l₁ N))) (hWt : ∀ l, W l ≠ ⊤) :
    ∫⁻ l in Ioc l₁ N, W l * ∫⁻ z in {z | 2 * l < g z}, ENNReal.ofReal (g z) ∂μ =
      ∫⁻ z, ENNReal.ofReal (g z) * (∫⁻ l in Ioc l₁ N, (Iio (g z / 2)).indicator W l) ∂μ := by
  have hA : MeasurableSet {w : ℝ × Ω | 2 * w.1 < g w.2} :=
    measurableSet_lt (by fun_prop) (hg.comp measurable_snd)
  have e1 : ∀ l, W l * ∫⁻ z in {z | 2 * l < g z}, ENNReal.ofReal (g z) ∂μ =
      ∫⁻ z, W l * {w : ℝ × Ω | 2 * w.1 < g w.2}.indicator (fun w => ENNReal.ofReal (g w.2)) (l, z) ∂μ := by
    intro l
    rw [lintegral_const_mul' _ _ (hWt l),
      ← lintegral_indicator (measurableSet_lt measurable_const hg)]
    congr 1
  simp only [e1]
  rw [lintegral_lintegral_swap (f := fun l z =>
    W l * {w : ℝ × Ω | 2 * w.1 < g w.2}.indicator (fun w => ENNReal.ofReal (g w.2)) (l, z))]
  · refine lintegral_congr fun z => ?_
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun l => ?_
    by_cases h : 2 * l < g z
    · have h2 : l ∈ Iio (g z / 2) := by rw [mem_Iio]; linarith
      have h3 : ((l, z) : ℝ × Ω) ∈ {w : ℝ × Ω | 2 * w.1 < g w.2} := h
      rw [indicator_of_mem h2, indicator_of_mem h3, mul_comm]
    · have h2 : l ∉ Iio (g z / 2) := by rw [mem_Iio]; linarith
      have h3 : ((l, z) : ℝ × Ω) ∉ {w : ℝ × Ω | 2 * w.1 < g w.2} := h
      rw [indicator_of_notMem h2, indicator_of_notMem h3, mul_zero, mul_zero]
  · exact hWm.comp_fst.mul
      ((hg.comp measurable_snd).ennreal_ofReal.indicator hA).aemeasurable

/-- The inner integral, bounded from below. -/
lemma inner_bound {c N : ℝ} (hc0 : 0 ≤ c) (hc4 : c ≤ 1 / 4) (y : ℝ) :
    ENNReal.ofReal (gain P l₁ c (min y N)) ≤ 3 + ENNReal.ofReal (3 * c) *
      ∫⁻ l in Ioc l₁ N, (Iio (y / 2)).indicator
        (fun l => ENNReal.ofReal (gain P l₁ c l / (l * b l))) l := by
  set φ := gain P l₁ c with hφ
  have hφm : Monotone φ := hS.gain_mono hc0
  set W : ℝ → ℝ≥0∞ := fun l => ENNReal.ofReal (φ l / (l * b l)) with hW
  set m := min (y / 2) N with hm
  have h3 : φ (min (y) N) ≤ 3 * φ m := by
    have h4 := hS.gain_half hc0 hc4 (min (y) N)
    rcases le_total l₁ (min (y) N) with h5 | h5
    · have h6 := hS.pos h5
      have h7 : min (y) N / 2 ≤ m := by
        refine le_min (by linarith [min_le_left (y) N]) ?_
        have := min_le_right (y) N
        linarith
      exact h4.trans (mul_le_mul_of_nonneg_left (hφm h7) (by norm_num))
    · rw [hφ, gain_of_le h5]
      linarith [hS.one_le_gain hc0 m]
  rcases le_total m l₁ with h4 | h4
  · rw [hφ, gain_of_le h4] at h3
    refine le_trans ?_ le_self_add
    rw [← ENNReal.ofReal_ofNat 3]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have h5 : ∫⁻ l in Ioc l₁ m, ENNReal.ofReal (c * (φ l / (l * b l))) =
        ENNReal.ofReal (φ m - φ l₁) :=
      lintegral_deriv h4 hS.continuous_gain.continuousOn (fun l hl => hS.hasDerivAt_gain hl.1)
        fun l hl => by
          have := hS.pos hl.1.le; have := hS.b_pos hl.1.le
          have : 0 < φ l := Real.exp_pos _
          positivity
    have h6 : ENNReal.ofReal c * ∫⁻ l in Ioc l₁ N, (Iio (y / 2)).indicator W l ≥
        ENNReal.ofReal (φ m - φ l₁) := by
      rw [← h5, ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := l₁) (b := m)), ← lintegral_const_mul' _ _ (by simp)]
      calc _ = ∫⁻ l in Ioo l₁ m, ENNReal.ofReal c * (Iio (y / 2)).indicator W l := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun l hl => ?_
            have h7 : l ∈ Iio (y / 2) := hl.2.trans_le (min_le_left _ _)
            simp only [indicator_of_mem h7, hW]
            rw [ENNReal.ofReal_mul hc0]
        _ ≤ _ := lintegral_mono_set (show Ioo l₁ m ⊆ Ioc l₁ N from
              fun l hl => ⟨hl.1, hl.2.le.trans (min_le_right _ _)⟩)
    have h7 : φ l₁ = 1 := gain_of_le le_rfl
    calc ENNReal.ofReal (φ (min (y) N)) ≤ ENNReal.ofReal (3 + 3 * (φ m - φ l₁)) :=
          ENNReal.ofReal_le_ofReal (by rw [h7]; linarith)
      _ = 3 + 3 * ENNReal.ofReal (φ m - φ l₁) := by
          have : 0 ≤ φ m - φ l₁ := sub_nonneg.2 (hφm h4)
          rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
      _ ≤ 3 + 3 * (ENNReal.ofReal c * ∫⁻ l in Ioc l₁ N, (Iio (y / 2)).indicator W l) := by
          gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]

/-- The truncated estimate. -/
lemma truncated [SFinite μ] {g : Ω → ℝ} {σ : ℝ≥0∞} {C₀ N : ℝ} (hg : Measurable g)
    (hg0 : ∀ᵐ z ∂μ, 0 < g z) (hgi : ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≠ ⊤)
    (hL : LevelInequality μ g σ b l₁ C₀) (hC₀ : 0 ≤ C₀) :
    ∫⁻ z, ENNReal.ofReal (g z) * ENNReal.ofReal (gain P l₁ (1 / 720) (min (g z) N)) ∂μ ≤
      6 * ∫⁻ z, ENNReal.ofReal (g z) ∂μ + ENNReal.ofReal C₀ := by
  set c : ℝ := 1 / 720 with hc
  have hc0 : 0 ≤ c := by norm_num [hc]
  have hc4 : c ≤ 1 / 4 := by norm_num [hc]
  set φ := gain P l₁ c with hφ
  have hφm : Monotone φ := hS.gain_mono hc0
  set I := ∫⁻ z, ENNReal.ofReal (g z) * ENNReal.ofReal (φ (min (g z) N)) ∂μ with hI
  set G := ∫⁻ z, ENNReal.ofReal (g z) ∂μ with hG
  have hIt : I ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := G * ENNReal.ofReal (φ N)) (by finiteness) ?_
    rw [← lintegral_mul_const' _ _ (by simp)]
    refine lintegral_mono fun z => ?_
    gcongr
    exact hφm (min_le_right _ _)
  have hφp : ∀ l, 0 < φ l := fun l => Real.exp_pos _
  set W : ℝ → ℝ≥0∞ := fun l => ENNReal.ofReal (φ l / (l * b l)) with hW
  have hWm : AEMeasurable W (volume.restrict (Ioc l₁ N)) := by
    refine AEMeasurable.ennreal_ofReal ?_
    exact hS.continuous_gain.measurable.aemeasurable.div (aemeasurable_id.mul
      ((hS.continuousOn_b.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aemeasurable
        measurableSet_Ioc))
  have h1 := tonelli_level (μ := μ) (l₁ := l₁) (N := N) hg hWm (fun l => by simp [hW])
  have h2 := fun z => hS.inner_bound (N := N) hc0 hc4 (g z)
  have h3 : I ≤ 3 * G + ENNReal.ofReal (3 * c) * (120 * I + ENNReal.ofReal (16 * C₀)) := by
    calc I ≤ ∫⁻ z, (3 * ENNReal.ofReal (g z) + ENNReal.ofReal (3 * c) *
          (ENNReal.ofReal (g z) * (∫⁻ l in Ioc l₁ N, (Iio (g z / 2)).indicator W l))) ∂μ := by
          refine lintegral_mono fun z => ?_
          refine (mul_le_mul_right (h2 z) _).trans (le_of_eq ?_)
          ring
      _ = 3 * G + ENNReal.ofReal (3 * c) *
          ∫⁻ l in Ioc l₁ N, W l * ∫⁻ z in {z | 2 * l < g z}, ENNReal.ofReal (g z) ∂μ := by
          rw [lintegral_add_left (hg.ennreal_ofReal.const_mul 3), lintegral_const_mul' _ _ (by finiteness),
            lintegral_const_mul' _ _ (by finiteness), h1]
      _ ≤ _ := by
          gcongr
          calc _ ≤ ∫⁻ l in Ioc l₁ N, W l * (σ + ∫⁻ z in {z | 2 * l < g z}, ENNReal.ofReal (g z) ∂μ) := by
                refine lintegral_mono fun l => ?_
                gcongr; exact le_add_self
            _ ≤ _ := hS.integrated hL hC₀ hc0 hc4
            _ ≤ _ := by gcongr; exact layer_le hg hg0 hφm N
  have hGt : G ≠ ⊤ := hgi
  have h4 := ENNReal.toReal_mono (by finiteness) h3
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h4
  norm_num [hc] at h4
  have h5 : I.toReal ≤ 6 * G.toReal + C₀ := by linarith
  calc I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hIt).symm
    _ ≤ ENNReal.ofReal (6 * G.toReal + C₀) := ENNReal.ofReal_le_ofReal h5
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) hC₀, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_toReal hGt, ENNReal.ofReal_ofNat]

/-- **The gain.** If the level inequality holds, then `∫ g φ(g) ≤ 6 ∫ g + C₀`, with
`φ(l) = exp ((1/720) ∫_{l₁}^l dt / (t b(t)))`. -/
theorem gain_bound [SFinite μ] {g : Ω → ℝ} {σ : ℝ≥0∞} {C₀ : ℝ} (hg : Measurable g)
    (hg0 : ∀ᵐ z ∂μ, 0 < g z) (hgi : ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≠ ⊤)
    (hL : LevelInequality μ g σ b l₁ C₀) (hC₀ : 0 ≤ C₀) :
    ∫⁻ z, ENNReal.ofReal (g z * gain P l₁ (1 / 720) (g z)) ∂μ ≤
      6 * ∫⁻ z, ENNReal.ofReal (g z) ∂μ + ENNReal.ofReal C₀ := by
  have hφ : Monotone (gain P l₁ (1 / 720)) := hS.gain_mono (by norm_num)
  have h1 : Tendsto (fun n : ℕ => ∫⁻ z, ENNReal.ofReal (g z) *
      ENNReal.ofReal (gain P l₁ (1 / 720) (min (g z) n)) ∂μ) atTop
      (𝓝 (∫⁻ z, ENNReal.ofReal (g z * gain P l₁ (1 / 720) (g z)) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) ?_ ?_
    · exact (hg.ennreal_ofReal.mul (hφ.measurable.comp (hg.min measurable_const)).ennreal_ofReal).aemeasurable
    · filter_upwards with z n m hnm
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      simp only
      gcongr
      exact hφ (min_le_min_left _ this)
    · filter_upwards with z
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈g z⌉₊] with n hn
      rw [min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn)),
        ENNReal.ofReal_mul' (show 0 ≤ gain P l₁ (1 / 720) (g z) from (Real.exp_pos _).le)]
  exact le_of_tendsto' h1 fun n => hS.truncated hg hg0 hgi hL hC₀

end Scale

/-! ### Powers of the logarithm -/

/-- A primitive of `1 / (l b₀ (ln l) ^ χ)`. -/
noncomputable def primLog (b₀ χ l : ℝ) : ℝ :=
  if χ = 1 then Real.log (Real.log l) / b₀ else Real.log l ^ (1 - χ) / ((1 - χ) * b₀)

lemma rpow_le_exp {s a t : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (ht : 0 ≤ t) :
    t ^ s ≤ (s / a) ^ s * Real.exp (a * t) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp only [Real.rpow_zero, one_mul]; exact Real.one_le_exp (by positivity)
  · have h1 : a * t / s ≤ Real.exp (a * t / s) := by linarith [Real.add_one_le_exp (a * t / s)]
    have h2 : (a * t / s) ^ s ≤ Real.exp (a * t) := by
      calc _ ≤ Real.exp (a * t / s) ^ s := Real.rpow_le_rpow (by positivity) h1 hs.le
        _ = Real.exp (a * t) := by rw [← Real.exp_mul]; congr 1; field_simp
    calc t ^ s = (s / a) ^ s * (a * t / s) ^ s := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
      _ ≤ _ := by gcongr

lemma one_le_log {l : ℝ} (hl : Real.exp 2 ≤ l) : 2 ≤ Real.log l :=
  (Real.le_log_iff_exp_le ((Real.exp_pos 2).trans_le hl)).2 hl

lemma tendsto_primLog {b₀ χ : ℝ} (hb : 0 < b₀) (hχ : χ ≤ 1) : Tendsto (primLog b₀ χ) atTop atTop := by
  unfold primLog
  split_ifs with h
  · exact (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).atTop_div_const hb
  · have h1 : 0 < 1 - χ := sub_pos.2 (lt_of_le_of_ne hχ h)
    exact ((tendsto_rpow_atTop h1).comp Real.tendsto_log_atTop).atTop_div_const (by positivity)

/-- The powers of the logarithm of exponent at most `1` are admissible scales. -/
lemma exists_scale {b₀ χ : ℝ} (hb : 1 ≤ b₀) (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1) :
    ∃ L, Real.exp 2 ≤ L ∧ ∀ l₁, L ≤ l₁ → Scale (fun l => b₀ * Real.log l ^ χ)
      (fun l => b₀ * (l⁻¹ * χ * Real.log l ^ (χ - 1))) (primLog b₀ χ) l₁ := by
  have h1 : ∀ᶠ l : ℝ in atTop, 4 * b₀ * Real.log l ≤ √l := by
    have h2 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def
      (by positivity : 0 < 1 / (4 * b₀))
    filter_upwards [h2, eventually_ge_atTop 1] with l h3 h4
    rw [Real.norm_of_nonneg (Real.log_nonneg h4), Real.norm_of_nonneg (by positivity),
      ← Real.sqrt_eq_rpow] at h3
    calc 4 * b₀ * Real.log l ≤ 4 * b₀ * (1 / (4 * b₀) * √l) := by gcongr
      _ = √l := by field_simp
  obtain ⟨L, hL⟩ := eventually_atTop.1 h1
  refine ⟨max L (Real.exp 2), le_max_right _ _, fun l₁ hl₁ => ?_⟩
  have hb0 : 0 < b₀ := by linarith
  have h2 : ∀ l, l₁ ≤ l → 2 ≤ Real.log l := fun l hl =>
    one_le_log ((le_max_right _ _).trans (hl₁.trans hl))
  have h3 : ∀ l, l₁ ≤ l → 1 ≤ l := fun l hl => by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 2 by norm_num)
    exact this.trans ((le_max_right _ _).trans (hl₁.trans hl))
  have hpow : ∀ l, l₁ ≤ l → 1 ≤ Real.log l ^ χ := fun l hl =>
    Real.one_le_rpow (by linarith [h2 l hl]) hχ0
  refine ⟨h3 _ le_rfl, fun l hl => ?_, fun x hx y hy hxy => ?_, fun l hl => ?_, fun l hl => ?_,
    fun l hl => ?_, fun l hl => ?_⟩
  · nlinarith [hpow l hl]
  · have := h2 x hx
    have := Real.log_le_log (by linarith [h3 x hx] : 0 < x) hxy
    show b₀ * Real.log x ^ χ ≤ b₀ * Real.log y ^ χ
    gcongr
  · have := h2 l hl
    exact ((Real.hasDerivAt_log (by linarith [h3 l hl])).rpow_const (Or.inl (by linarith))).const_mul b₀
  · have h4 := h2 l hl
    have h5 : 0 < l := by linarith [h3 l hl]
    have h6 : l * (b₀ * (l⁻¹ * χ * Real.log l ^ (χ - 1))) = b₀ * Real.log l ^ χ * (χ / Real.log l) := by
      rw [Real.rpow_sub (by linarith), Real.rpow_one]; field_simp
    have h7 : χ / Real.log l ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
    have h8 : 0 < b₀ * Real.log l ^ χ := mul_pos hb0 (one_pos.trans_le (hpow l hl))
    rw [h6]; nlinarith
  · have h4 := h2 l hl
    have h5 : 0 < l := by linarith [h3 l hl]
    have h6 : Real.log l ^ χ ≤ Real.log l := by
      calc _ ≤ Real.log l ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hχ
        _ = _ := Real.rpow_one _
    have h7 : 4 * (b₀ * Real.log l ^ χ) ≤ √l := by
      refine le_trans ?_ (hL l ((le_max_left _ _).trans (hl₁.trans hl)))
      rw [mul_assoc]; gcongr
    have h8 : √l ≤ l / (4 * (b₀ * Real.log l ^ χ)) := by
      have : 0 < 4 * (b₀ * Real.log l ^ χ) := by have := hpow l hl; positivity
      rw [le_div_iff₀ this]
      calc √l * (4 * (b₀ * Real.log l ^ χ)) ≤ √l * √l := by gcongr
        _ = l := Real.mul_self_sqrt h5.le
    have h9 : Real.log l / 2 ≤ Real.log (max l₁ (l / (4 * (b₀ * Real.log l ^ χ)))) := by
      rw [← Real.log_sqrt h5.le]
      exact Real.log_le_log (Real.sqrt_pos.2 h5) (h8.trans (le_max_right _ _))
    have h10 : Real.log l ^ χ ≤ 2 * (Real.log l / 2) ^ χ := by
      rw [Real.div_rpow (by linarith) (by norm_num)]
      have h11 : (2 : ℝ) ^ χ ≤ 2 := by
        calc _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hχ
          _ = 2 := Real.rpow_one _
      have h12 : (0 : ℝ) < 2 ^ χ := by positivity
      rw [← mul_div_assoc, le_div_iff₀ h12]
      nlinarith [hpow l hl]
    calc b₀ * Real.log l ^ χ ≤ b₀ * (2 * (Real.log l / 2) ^ χ) := by gcongr
      _ ≤ b₀ * (2 * Real.log (max l₁ (l / (4 * (b₀ * Real.log l ^ χ)))) ^ χ) := by
          have : 0 ≤ Real.log l / 2 := by linarith
          gcongr
      _ = _ := by ring
  · have h4 := h2 l hl
    have h5 : 0 < l := by linarith [h3 l hl]
    have h6 : 0 < Real.log l := by linarith
    have hlog := Real.hasDerivAt_log h5.ne'
    by_cases h : χ = 1
    · have e : primLog b₀ χ = fun l => Real.log (Real.log l) / b₀ := by
        ext l; rw [primLog, ite_eq_left h]
      rw [e]
      convert (hlog.log h6.ne').div_const b₀ using 1
      rw [h, Real.rpow_one]; field_simp
    · have h7 : 0 < 1 - χ := sub_pos.2 (lt_of_le_of_ne hχ h)
      have e : primLog b₀ χ = fun l => Real.log l ^ (1 - χ) / ((1 - χ) * b₀) := by
        ext l; rw [primLog, ite_eq_right h]
      rw [e]
      convert (hlog.rpow_const (p := 1 - χ) (Or.inl h6.ne')).div_const ((1 - χ) * b₀) using 1
      rw [show 1 - χ - 1 = -χ by ring, Real.rpow_neg h6.le]; field_simp

/-! ### Tails from exponential moments -/

/-- The coefficient of the threshold `K (ln l) ^ s`: `max 1 M` if `s = 0`, `max 1 ((3 / α) ^ s)` else. -/
noncomputable def thr (α s M : ℝ) : ℝ := max 1 (if s = 0 then M else (3 / α) ^ s)

lemma tail {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ᵐ z ∂μ, 0 < f z) {α s M : ℝ} (hα : 0 < α)
    (h : ExpMoment μ f α s M) {l : ℝ} (hl : 1 ≤ Real.log l) (hl0 : 0 < l) :
    μ.real {z | thr α s M * Real.log l ^ s < f z} ≤ |M| * l ^ (-3 : ℝ) ∧
      ∫ z in {z | thr α s M * Real.log l ^ s < f z}, f z ∂μ ≤
        (s / (α / 3)) ^ s * |M| * l ^ (-2 : ℝ) := by
  set S := {z | thr α s M * Real.log l ^ s < f z} with hS
  have mS : MeasurableSet S := measurableSet_lt measurable_const hf
  rcases h with ⟨rfl, hM⟩ | ⟨hs, hi, hM⟩
  · have h1 : μ S = 0 := by
      rw [← compl_mem_ae_iff]
      filter_upwards [hM] with z hz
      have : M ≤ thr α 0 M := by rw [thr, ite_eq_left rfl]; exact le_max_right _ _
      rw [mem_compl_iff, hS, mem_ofPred_eq, not_lt, Real.rpow_zero, mul_one]
      exact hz.trans this
    rw [Measure.restrict_eq_zero.2 h1, integral_zero_measure, measureReal_def, h1]
    exact ⟨by rw [ENNReal.toReal_zero]; positivity, by positivity⟩
  · set e := fun z => Real.exp (α * f z ^ (1 / s)) with he
    have hM0 : ∫ z, e z ∂μ ≤ |M| := hM.trans (le_abs_self _)
    have key : ∀ᵐ z ∂μ, z ∈ S → 3 * Real.log l ≤ α * f z ^ (1 / s) := by
      filter_upwards [hf0] with z hz hzS
      have h1 : (3 / α * Real.log l) ^ s < f z := by
        refine lt_of_le_of_lt ?_ (show thr α s M * Real.log l ^ s < f z from hzS)
        rw [Real.mul_rpow (by positivity) (by linarith)]
        have : (3 / α) ^ s ≤ thr α s M := by
          rw [thr, ite_eq_right hs.ne']; exact le_max_right _ _
        exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (by linarith) _)
      have h2 : 3 / α * Real.log l ≤ f z ^ (1 / s) := by
        have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1.le
          (by positivity : 0 ≤ 1 / s)
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hs.ne', Real.rpow_one] at h3
      calc 3 * Real.log l = α * (3 / α * Real.log l) := by field_simp
        _ ≤ _ := by gcongr
    have hlp : ∀ p : ℝ, l ^ p = Real.exp (Real.log l * p) := fun p => Real.rpow_def_of_pos hl0 p
    constructor
    · have h1 : μ.real S * 1 ≤ ∫ z, e z * l ^ (-3 : ℝ) ∂μ := by
        have hfin : μ S ≠ ⊤ := by
          refine ne_top_of_le_ne_top (hi.measure_ge_lt_top one_pos).ne (measure_mono_ae ?_)
          filter_upwards [key, hf0] with z hz hz0 _
          exact Real.one_le_exp (by positivity)
        have h2 : ∫ z in S, (1 : ℝ) ∂μ = μ.real S * 1 := by
          rw [setIntegral_const, smul_eq_mul]
        rw [← h2, ← integral_indicator mS]
        refine integral_mono_ae ((integrable_indicator_iff mS).2 (integrableOn_const hfin))
          (hi.mul_const _) ?_
        filter_upwards [key] with z hz
        by_cases hzS : z ∈ S
        · rw [indicator_of_mem hzS, hlp, ← Real.exp_add]
          exact Real.one_le_exp (by linarith [hz hzS])
        · rw [indicator_of_notMem hzS]; positivity
      rw [mul_one, MeasureTheory.integral_mul_const] at h1
      exact h1.trans (by gcongr)
    · have h1 : ∫ z in S, f z ∂μ ≤ ∫ z, (s / (α / 3)) ^ s * (e z * l ^ (-2 : ℝ)) ∂μ := by
        rw [← integral_indicator mS]
        refine integral_mono_of_nonneg ?_ ((hi.mul_const _).const_mul _) ?_
        · filter_upwards [hf0] with z hz
          exact indicator_apply_nonneg fun _ => hz.le
        · filter_upwards [key, hf0] with z hz hz0
          by_cases hzS : z ∈ S
          · rw [indicator_of_mem hzS]
            have h2 := rpow_le_exp hs.le (by positivity : 0 < α / 3)
              (Real.rpow_nonneg hz0.le (1 / s))
            rw [← Real.rpow_mul hz0.le, one_div_mul_cancel hs.ne', Real.rpow_one] at h2
            refine h2.trans ?_
            gcongr
            simp only [he]
            rw [hlp, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith [hz hzS])
          · rw [indicator_of_notMem hzS]; positivity
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const] at h1
      refine h1.trans ?_
      rw [mul_assoc]; gcongr

/-! ### The theorem -/

/-- The rising sun inequality (8.6) at the level `2 l` with `δ = 1/2`, integrated over the base:
`σ + ∫_{E_{2 l}} g ≤ 4 l |E_l|` for `l ≥ l₀`, where `σ` is the mass of the singular part. -/
def SunInequality (μ : Measure Ω) (g : Ω → ℝ) (F : Ω → ℝ≥0∞) (σ : ℝ≥0∞) (l₀ : ℝ) : Prop :=
  ∀ l, l₀ ≤ l → σ + ∫⁻ z in superlevel F (2 * l), ENNReal.ofReal (g z) ∂μ ≤
    ENNReal.ofReal (4 * l) * μ (superlevel F l)

/-- The constant `b₀` of the scale `b(l) = b₀ (ln l) ^ χ`. -/
noncomputable def scaleConst (α s₁ s₂ M₁ M₂ : ℝ) : ℝ := √(thr α s₁ M₁ * thr α s₂ M₂)

/-- The constant of the remainder in the level inequality. -/
noncomputable def remConst (α s₁ s₂ M₁ M₂ : ℝ) : ℝ :=
  |M₂| + thr α s₂ M₂ * (s₂ / (1 / 2)) ^ s₂ * ((s₁ / (α / 3)) ^ s₁ * |M₁|)

/-- **The level inequality** (8.11). -/
theorem levelInequality [IsFiniteMeasure μ] {ρ g : Ω → ℝ} {F : Ω → ℝ≥0∞} (hρ : Measurable ρ)
    (hρi : Integrable ρ μ) (hg : Measurable g) (hF : Measurable F) (hρ0 : ∀ᵐ z ∂μ, 0 < ρ z)
    (hg0 : ∀ᵐ z ∂μ, 0 < g z) (hgF : ∀ᵐ z ∂μ, ENNReal.ofReal (g z) ≤ F z)
    (hv : VariationInequality μ ρ g F) {σ : ℝ≥0∞} {l₀ : ℝ} (hs : SunInequality μ g F σ l₀)
    {α s₁ s₂ M₁ M₂ : ℝ} (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (h1 : ExpMoment μ ρ α s₁ M₁) (h2 : ExpMoment μ (fun z => 1 / ρ z) α s₂ M₂)
    {l₁ : ℝ} (hl₁ : Real.exp 2 ≤ l₁) (hl₀ : l₀ ≤ l₁) :
    LevelInequality μ g σ (fun l => scaleConst α s₁ s₂ M₁ M₂ * Real.log l ^ ((s₁ + s₂) / 2)) l₁
      (remConst α s₁ s₂ M₁ M₂) := by
  intro l hl
  have hL2 := one_le_log (hl₁.trans hl)
  have hl0 : 0 < l := (Real.exp_pos 2).trans_le (hl₁.trans hl)
  set K₁ := thr α s₁ M₁ with hK₁
  set K₂ := thr α s₂ M₂ with hK₂
  have k1 : 1 ≤ K₁ := le_max_left _ _
  have k2 : 1 ≤ K₂ := le_max_left _ _
  set L := Real.log l with hLd
  set U := K₁ * L ^ s₁ with hU
  set V := K₂ * L ^ s₂ with hV
  have u1 : 1 ≤ L ^ s₁ := Real.one_le_rpow (by linarith) hs₁
  have u2 : 1 ≤ L ^ s₂ := Real.one_le_rpow (by linarith) hs₂
  have hU1 : 1 ≤ U := by nlinarith
  have hV1 : 1 ≤ V := by nlinarith
  have hb : √(U * V) = scaleConst α s₁ s₂ M₁ M₂ * L ^ ((s₁ + s₂) / 2) := by
    have e : U * V = (K₁ * K₂) * (L ^ ((s₁ + s₂) / 2)) ^ 2 := by
      rw [hU, hV, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      push_cast
      rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_add (by linarith)]; ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; rfl
  have hb1 : 1 ≤ √(U * V) := Real.one_le_sqrt.2 (by nlinarith)
  have hslope := one_slope hρ hρi hg hF hρ0 hg0 hv hl0 hU1 hV1
  obtain ⟨-, t1⟩ := tail hρ hρ0 hα h1 (by linarith : 1 ≤ Real.log l) hl0
  obtain ⟨t2, -⟩ := tail (hρ.const_div 1) (hρ0.mono fun z hz => one_div_pos.2 hz) hα h2
    (by linarith : 1 ≤ Real.log l) hl0
  have t3 : μ.real {z | ρ z < 1 / V} ≤ |M₂| * l ^ (-3 : ℝ) := by
    refine le_trans (ENNReal.toReal_mono (by finiteness) (measure_mono_ae ?_)) t2
    filter_upwards [hρ0] with z hz hz2
    have hz3 : ρ z < 1 / V := hz2
    show V < 1 / ρ z
    rw [lt_div_iff₀ hz]
    rw [lt_div_iff₀ (by linarith)] at hz3
    linarith
  have hrem : μ.real {z | ρ z < 1 / V} + V / √(U * V) * ∫ z in {z | U < ρ z}, ρ z ∂μ ≤
      remConst α s₁ s₂ M₁ M₂ * l ^ (-(3 / 2) : ℝ) := by
    have h3 : 0 ≤ ∫ z in {z | U < ρ z}, ρ z ∂μ :=
      integral_nonneg_of_ae (ae_restrict_of_ae (hρ0.mono fun z hz => hz.le))
    have hl1 : 1 ≤ l := by
      have := Real.one_le_exp (show (0 : ℝ) ≤ 2 by norm_num); exact this.trans (hl₁.trans hl)
    have h4 : V ≤ K₂ * ((s₂ / (1 / 2)) ^ s₂ * l ^ (1 / 2 : ℝ)) := by
      have := rpow_le_exp hs₂ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 ≤ L)
      rw [mul_comm (1 / 2) L, ← Real.rpow_def_of_pos hl0] at this
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have h5 : V / √(U * V) * ∫ z in {z | U < ρ z}, ρ z ∂μ ≤
        K₂ * ((s₂ / (1 / 2)) ^ s₂ * l ^ (1 / 2 : ℝ)) * ((s₁ / (α / 3)) ^ s₁ * |M₁| * l ^ (-2 : ℝ)) := by
      refine mul_le_mul ((div_le_self (by linarith) hb1).trans h4) t1 h3 (by positivity)
    have h6 : l ^ (-3 : ℝ) ≤ l ^ (-(3 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)
    have h7 : l ^ (1 / 2 : ℝ) * l ^ (-2 : ℝ) = l ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_add hl0]; norm_num
    calc _ ≤ |M₂| * l ^ (-(3 / 2) : ℝ) + K₂ * ((s₂ / (1 / 2)) ^ s₂ * l ^ (1 / 2 : ℝ)) *
          ((s₁ / (α / 3)) ^ s₁ * |M₁| * l ^ (-2 : ℝ)) := by
          refine add_le_add (t3.trans (by gcongr)) h5
      _ = _ := by rw [remConst, ← hK₂, ← h7]; ring
  -- in `ℝ≥0∞`
  have hE : μ (superlevel F l) ≤ μ {z | l / (4 * √(U * V)) < g z} + ENNReal.ofReal √(U * V) *
      μ {z | l / 2 < g z} + ENNReal.ofReal (remConst α s₁ s₂ M₁ M₂ * l ^ (-(3 / 2) : ℝ)) := by
    have h3 := ENNReal.ofReal_le_ofReal (show μ.real (superlevel F l) ≤
      μ.real {z | l / (4 * √(U * V)) < g z} + √(U * V) * μ.real {z | l / 2 < g z} +
        remConst α s₁ s₂ M₁ M₂ * l ^ (-(3 / 2) : ℝ) by linarith)
    refine (le_of_eq (ofReal_measureReal (by finiteness)).symm).trans (h3.trans ?_)
    refine ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _)
    refine ENNReal.ofReal_add_le.trans ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_measureReal (by finiteness),
      ofReal_measureReal (by finiteness)]
  have hsub : ∫⁻ z in {z | 2 * l < g z}, ENNReal.ofReal (g z) ∂μ ≤
      ∫⁻ z in superlevel F (2 * l), ENNReal.ofReal (g z) ∂μ := by
    refine lintegral_mono' (Measure.restrict_mono_ae ?_) le_rfl
    filter_upwards [hgF] with z hz hz2
    have hz3 : 2 * l < g z := hz2
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hz3).trans_le hz
  simp only [← hLd]
  rw [← hb]
  calc _ ≤ σ + ∫⁻ z in superlevel F (2 * l), ENNReal.ofReal (g z) ∂μ := by gcongr
    _ ≤ _ := hs l (hl₀.trans hl)
    _ ≤ _ := by gcongr

/-- The constant `c` of the gain, an explicit function of `χ` and of `b₀`. -/
noncomputable def gainConst (χ b₀ : ℝ) : ℝ :=
  if χ = 1 then 1 / (720 * b₀) else 1 / (1440 * (1 - χ) * b₀)

lemma gainConst_pos {χ b₀ : ℝ} (hb : 0 < b₀) (hχ : χ ≤ 1) : 0 < gainConst χ b₀ := by
  unfold gainConst
  split_ifs with h
  · positivity
  · have : 0 < 1 - χ := sub_pos.2 (lt_of_le_of_ne hχ h)
    positivity

lemma omega_mono {χ c : ℝ} (hc : 0 ≤ c) (hχ : χ ≤ 1) : MonotoneOn (omega χ c) (Ici 0) := by
  intro x hx y hy hxy
  have h0 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hx0 : 0 ≤ x := hx
  have h1 : 0 ≤ Real.log (Real.exp 1 + x) := Real.log_nonneg (by linarith)
  have h2 : Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + y) :=
    Real.log_le_log (by linarith) (by linarith)
  unfold omega
  split_ifs with h
  · gcongr
  · have : 0 < 1 - χ := sub_pos.2 (lt_of_le_of_ne hχ h)
    gcongr

lemma omega_le {χ b₀ l₁ y : ℝ} (hb : 1 ≤ b₀) (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1) (hl₁ : Real.exp 2 ≤ l₁)
    (hy : 0 ≤ y) : omega χ (gainConst χ b₀) y ≤
      2 * Real.exp (1 / 720 * primLog b₀ χ l₁) * gain (primLog b₀ χ) l₁ (1 / 720) y := by
  have hb0 : 0 < b₀ := by linarith
  set m := max y l₁
  have hm : l₁ ≤ m := le_max_right _ _
  have hm2 : Real.exp 2 ≤ m := hl₁.trans hm
  have hlog : 2 ≤ Real.log m := one_le_log hm2
  have he0 := Real.exp_pos 2
  have hm0 : 0 < m := he0.trans_le hm2
  have hrhs : 2 * Real.exp (1 / 720 * primLog b₀ χ l₁) * gain (primLog b₀ χ) l₁ (1 / 720) y =
      2 * Real.exp (1 / 720 * primLog b₀ χ m) := by
    rw [gain, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hrhs]
  refine (omega_mono (gainConst_pos hb0 hχ).le hχ hy (mem_Ici.2 hm0.le) (le_max_left y l₁)).trans ?_
  have he1 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.2 (by norm_num)
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : Real.log (Real.exp 1 + m) ≤ 2 * Real.log m := by
    calc _ ≤ Real.log (m ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; norm_num
  have h2 : 1 ≤ Real.log (Real.exp 1 + m) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  unfold omega gainConst primLog
  split_ifs with h
  · set c := 1 / (720 * b₀) with hc
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := by
      rw [hc, div_le_one (by positivity)]; linarith
    calc Real.log (Real.exp 1 + m) ^ c ≤ (2 * Real.log m) ^ c := by gcongr
      _ = 2 ^ c * Real.log m ^ c := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * Real.log m ^ c := by
          gcongr
          calc (2 : ℝ) ^ c ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
            _ = 2 := Real.rpow_one _
      _ = _ := by
          rw [Real.rpow_def_of_pos (by linarith)]
          congr 2; rw [hc]; field_simp
  · have h3 : 0 < 1 - χ := sub_pos.2 (lt_of_le_of_ne hχ h)
    have h4 : Real.log (Real.exp 1 + m) ^ (1 - χ) ≤ 2 * Real.log m ^ (1 - χ) := by
      calc _ ≤ (2 * Real.log m) ^ (1 - χ) := by gcongr
        _ = 2 ^ (1 - χ) * Real.log m ^ (1 - χ) := Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ _ := by
          gcongr
          calc (2 : ℝ) ^ (1 - χ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one _
    calc _ ≤ Real.exp (1 / 720 * (Real.log m ^ (1 - χ) / ((1 - χ) * b₀))) := by
          refine Real.exp_le_exp.2 ?_
          calc _ ≤ 1 / (1440 * (1 - χ) * b₀) * (2 * Real.log m ^ (1 - χ)) := by gcongr
            _ = _ := by field_simp; norm_num
      _ ≤ _ := by linarith [Real.exp_pos (1 / 720 * (Real.log m ^ (1 - χ) / ((1 - χ) * b₀)))]

/-- **Two exponential moments** (Theorem 8.21), abstract form. Let `α > 0`, `s₁ = 1 / β`, `s₂ = 1 / γ`
in `[0, ∞)` with `s₁ + s₂ ≤ 2`, `χ = (s₁ + s₂) / 2`, and moment bounds `M₁`, `M₂`. There are constants
`A`, `B`, that depend only on these numbers and on `l₀`, such that for every finite measure space, every
density `ρ > 0` with `∫ exp (α ρ ^ β) ≤ M₁` and `∫ exp (α ρ ^ (-γ)) ≤ M₂` (`ρ ≤ M₁` if `β = ∞`,
`1 / ρ ≤ M₂` if `γ = ∞`), every slope `g > 0`, function `F ≥ g`, and singular mass `σ` which satisfy the
variation inequality and the rising sun inequality with its singular term above `l₀`:

* `σ = 0`: there is no singular part;
* `∫ g ω_c(g) ≤ A ∫ g + B`, with the explicit constant `c = gainConst χ b₀ > 0`,
  `b₀ = √(K₁ K₂)`, `K₁ = max 1 ((3 / α) ^ (1 / β))` (or `max 1 M₁` if `β = ∞`), and the same for `K₂`. -/
theorem two_moments.{u} {α s₁ s₂ : ℝ} (M₁ M₂ l₀ : ℝ) (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs : s₁ + s₂ ≤ 2) :
    0 < gainConst ((s₁ + s₂) / 2) (scaleConst α s₁ s₂ M₁ M₂) ∧
    ∃ A B : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
      {ρ g : Ω → ℝ} {F : Ω → ℝ≥0∞} {σ : ℝ≥0∞}, Measurable ρ → Integrable ρ μ → Measurable g →
      Integrable g μ → Measurable F → (∀ᵐ z ∂μ, 0 < ρ z) → (∀ᵐ z ∂μ, 0 < g z) →
      (∀ᵐ z ∂μ, ENNReal.ofReal (g z) ≤ F z) → ExpMoment μ ρ α s₁ M₁ →
      ExpMoment μ (fun z => 1 / ρ z) α s₂ M₂ → VariationInequality μ ρ g F → SunInequality μ g F σ l₀ →
      σ = 0 ∧ ∫⁻ z, ENNReal.ofReal
        (g z * omega ((s₁ + s₂) / 2) (gainConst ((s₁ + s₂) / 2) (scaleConst α s₁ s₂ M₁ M₂)) (g z)) ∂μ ≤
          ENNReal.ofReal A * ∫⁻ z, ENNReal.ofReal (g z) ∂μ + ENNReal.ofReal B := by
  set χ := (s₁ + s₂) / 2 with hχd
  set b₀ := scaleConst α s₁ s₂ M₁ M₂ with hb₀
  have hχ0 : 0 ≤ χ := by positivity
  have hχ : χ ≤ 1 := by rw [hχd]; linarith
  have hb : 1 ≤ b₀ := by
    have k1 : 1 ≤ thr α s₁ M₁ := le_max_left _ _
    have k2 : 1 ≤ thr α s₂ M₂ := le_max_left _ _
    exact Real.one_le_sqrt.2 (by nlinarith)
  obtain ⟨L, hL, hscale⟩ := exists_scale hb hχ0 hχ
  set l₁ := max L l₀
  have hS := hscale l₁ (le_max_left _ _)
  have hl₁ : Real.exp 2 ≤ l₁ := hL.trans (le_max_left _ _)
  set k := 2 * Real.exp (1 / 720 * primLog b₀ χ l₁) with hk
  have hk0 : 0 < k := by positivity
  refine ⟨gainConst_pos (by linarith) hχ, 6 * k, k * remConst α s₁ s₂ M₁ M₂, ?_⟩
  intro Ω _ μ _ ρ g F σ hρ hρi hg hgi hF hρ0 hg0 hgF h1 h2 hv hsun
  have hlev := levelInequality hρ hρi hg hF hρ0 hg0 hgF hv hsun hα hs₁ hs₂ h1 h2 hl₁
    (le_max_right L l₀)
  have hC₀ : 0 ≤ remConst α s₁ s₂ M₁ M₂ := by
    have k2 : 0 ≤ thr α s₂ M₂ := zero_le_one.trans (le_max_left _ _)
    unfold remConst; positivity
  have hgi' : ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≠ ⊤ := hgi.lintegral_lt_top.ne
  refine ⟨hS.singular_eq_zero hg hg0 hgi' hlev hC₀ (tendsto_primLog (by linarith) hχ), ?_⟩
  have h3 := hS.gain_bound hg hg0 hgi' hlev hC₀
  calc _ ≤ ∫⁻ z, ENNReal.ofReal k *
        ENNReal.ofReal (g z * gain (primLog b₀ χ) l₁ (1 / 720) (g z)) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hg0] with z hz
        rw [← ENNReal.ofReal_mul hk0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ g z * (k * gain (primLog b₀ χ) l₁ (1 / 720) (g z)) := by
              gcongr; exact omega_le hb hχ0 hχ hl₁ hz.le
          _ = _ := by ring
    _ = ENNReal.ofReal k * ∫⁻ z, ENNReal.ofReal (g z * gain (primLog b₀ χ) l₁ (1 / 720) (g z)) ∂μ :=
        lintegral_const_mul' _ _ (by simp)
    _ ≤ ENNReal.ofReal k * (6 * ∫⁻ z, ENNReal.ofReal (g z) ∂μ +
          ENNReal.ofReal (remConst α s₁ s₂ M₁ M₂)) := by gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_mul hk0.le,
          ENNReal.ofReal_ofNat]
        ring

/-! ### The statement on fibers, in the notation of the article -/

/-- The rising sun inequality (8.6) of Lemma 8.6 **with its singular term**: `S x` is the
singular mass `∫ J dη_x^s` of the fiber of `x`. For almost every `x`, every `δ ∈ (0, 1/2]` and every
`l > max (ℓ_x / δ, 2 / r₁)`,
`S x + ∫ 1_{E_l}(t, x) g J dt ≤ e^(D/l) l ∫ 1_{E_{(1-δ) l}}(t, x) J dt`. (`Absorption.RisingSun` is the same
inequality without `S x`; the inequality itself is proved on each fiber in `RisingSun.rising_sun`.) -/
def RisingSunSing {B : Type*} [MeasurableSpace B] (β : Measure B) (J g : B × ℝ → ℝ)
    (F : B × ℝ → ℝ≥0∞) (S : B → ℝ≥0∞) (ℓ : B → ℝ) (r₁ D : ℝ) : Prop :=
  ∀ᵐ x ∂β, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ l : ℝ, max (ℓ x / δ) (2 / r₁) < l →
    S x + ∫⁻ t in {t | ENNReal.ofReal l < F (x, t)}, ENNReal.ofReal (g (x, t) * J (x, t))
      ≤ ENNReal.ofReal (Real.exp (D / l) * l) *
        ∫⁻ t in {t | ENNReal.ofReal ((1 - δ) * l) < F (x, t)}, ENNReal.ofReal (J (x, t))

section Article

variable {B : Type*} [MeasurableSpace B] {β : Measure B}

/-- The rising sun inequality on the fibers, integrated over the base. -/
lemma sunInequality_of_fibers [SFinite β] {J g : B × ℝ → ℝ} {F : B × ℝ → ℝ≥0∞} {S : B → ℝ≥0∞}
    (hJ : Measurable J) (hJ0 : ∀ z, 0 ≤ J z) (hg : Measurable g) (hF : Measurable F)
    (hSm : Measurable S) {ℓ : B → ℝ} {ℓ₀ r₁ D : ℝ} (hℓ : ∀ᵐ x ∂β, ℓ x ≤ ℓ₀)
    (hs : RisingSunSing β J g F S ℓ r₁ D) :
    SunInequality (vol β J) g F (∫⁻ x, S x ∂β) (max (max (|ℓ₀| + 1) (|2 / r₁|)) |D|) := by
  intro l hl
  have hl1 : |ℓ₀| + 1 ≤ l := (le_max_left _ _).trans ((le_max_left _ _).trans hl)
  have hl2 : |2 / r₁| ≤ l := (le_max_right _ _).trans ((le_max_left _ _).trans hl)
  have hl3 : |D| ≤ l := (le_max_right _ _).trans hl
  have hl0 : 0 < l := by linarith [abs_nonneg ℓ₀]
  have mE : ∀ l, MeasurableSet (superlevel F l) := measurableSet_superlevel hF
  have fib : ∀ (f : B × ℝ → ℝ), Measurable f → (∀ z, 0 ≤ J z) → ∀ l,
      ∫⁻ z in superlevel F l, ENNReal.ofReal (f z) ∂(vol β J) =
        ∫⁻ x, (∫⁻ t in {t | ENNReal.ofReal l < F (x, t)}, ENNReal.ofReal (f (x, t) * J (x, t))) ∂β := by
    intro f hf _ l
    rw [← lintegral_indicator (mE l), vol_disint hJ _ (hf.ennreal_ofReal.indicator (mE l))]
    refine lintegral_congr fun x => ?_
    have hFx : Measurable fun t => F (x, t) := hF.comp measurable_prodMk_left
    rw [← fiber_mass hJ hJ0 hf x (measurableSet_lt measurable_const hFx),
      ← lintegral_indicator (measurableSet_lt measurable_const hFx)]
    rfl
  have h1 := fib g hg hJ0 (2 * l)
  have h2 : vol β J (superlevel F l) =
      ∫⁻ x, (∫⁻ t in {t | ENNReal.ofReal l < F (x, t)}, ENNReal.ofReal (J (x, t))) ∂β := by
    have := fib (fun _ => 1) measurable_const hJ0 l
    simpa using this
  rw [h1, h2, ← lintegral_add_left hSm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hs, hℓ] with x hx hℓx
  have h3 : max (ℓ x / (1 / 2)) (2 / r₁) < 2 * l := by
    refine max_lt ?_ ?_
    · have := le_abs_self ℓ₀; linarith
    · have := le_abs_self (2 / r₁); linarith
  have h4 := hx (1 / 2) (by norm_num) le_rfl (2 * l) h3
  rw [show (1 - 1 / 2) * (2 * l) = l by ring] at h4
  refine h4.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have h5 : Real.exp (D / (2 * l)) ≤ 2 := by
    have h6 : D / (2 * l) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [le_abs_self D]
    have h7 : Real.exp (1 / 2) ^ 2 ≤ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
      linarith [Real.exp_one_lt_d9]
    have h8 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
    exact (Real.exp_le_exp.2 h6).trans h8
  nlinarith

/-- **Two exponential moments** (Theorem 8.21), in the notation of the article. On `B × ℝ` with
`d vol = J dt dβ` finite, let `g = ζ f > 0` be the weighted vertical slope of the maximizer, `F ≥ g` the
function whose superlevel sets are the `E_l`, `S x` the singular mass of the fiber of `x`, and `ρ > 0` an
integrable density with `∫ (e^(α ρ^β) + e^(α ρ^(-γ))) d vol < ∞` and `1 / β + 1 / γ ≤ 2`
(`s₁ = 1 / β`, `s₂ = 1 / γ`; the value `0` stands for a bound). Hypotheses replacing the geometry:

* `hv`, the variation inequality (8.5) of Lemma 8.5(b);
* `hs`, the rising sun inequality (8.6) of Lemma 8.6, with its singular term;
* `hgF`, the last claim of Lemma 8.6; `hℓ`, a common bound of the Lipschitz constants of the weight.

Then `S x = 0` for almost every `x`: on almost every fiber the singular part vanishes. Moreover
`∫ g ω_c(g) d vol < ∞` with the explicit constant `c = gainConst χ b₀ > 0` of `two_moments`, that depends
only on `α, β, γ` (and on the bound of `ρ`, respectively of `1 / ρ`, when `β = ∞`, respectively
`γ = ∞`). -/
theorem two_moments_fibers [SFinite β] {J ρ g : B × ℝ → ℝ} {F : B × ℝ → ℝ≥0∞} {S : B → ℝ≥0∞}
    [IsFiniteMeasure (vol β J)] (hJ : Measurable J) (hJ0 : ∀ z, 0 ≤ J z) (hρ : Measurable ρ)
    (hρi : Integrable ρ (vol β J)) (hg : Measurable g) (hgi : Integrable g (vol β J))
    (hF : Measurable F) (hSm : Measurable S) (hρ0 : ∀ᵐ z ∂(vol β J), 0 < ρ z)
    (hg0 : ∀ᵐ z ∂(vol β J), 0 < g z) (hgF : ∀ᵐ z ∂(vol β J), ENNReal.ofReal (g z) ≤ F z)
    {α s₁ s₂ M₁ M₂ : ℝ} (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs12 : s₁ + s₂ ≤ 2)
    (h1 : ExpMoment (vol β J) ρ α s₁ M₁) (h2 : ExpMoment (vol β J) (fun z => 1 / ρ z) α s₂ M₂)
    (hv : VariationInequality (vol β J) ρ g F) {ℓ : B → ℝ} {ℓ₀ r₁ D : ℝ} (hℓ : ∀ᵐ x ∂β, ℓ x ≤ ℓ₀)
    (hs : RisingSunSing β J g F S ℓ r₁ D) :
    (∀ᵐ x ∂β, S x = 0) ∧ 0 < gainConst ((s₁ + s₂) / 2) (scaleConst α s₁ s₂ M₁ M₂) ∧
      ∫⁻ z, ENNReal.ofReal (g z * omega ((s₁ + s₂) / 2)
        (gainConst ((s₁ + s₂) / 2) (scaleConst α s₁ s₂ M₁ M₂)) (g z)) ∂(vol β J) < ⊤ := by
  obtain ⟨hc, A, C, H⟩ := two_moments M₁ M₂ (max (max (|ℓ₀| + 1) (|2 / r₁|)) |D|) hα hs₁ hs₂ hs12
  obtain ⟨h3, h4⟩ := H hρ hρi hg hgi hF hρ0 hg0 hgF h1 h2 hv
    (sunInequality_of_fibers hJ hJ0 hg hF hSm hℓ hs)
  refine ⟨(lintegral_eq_zero_iff hSm).1 h3, hc, h4.trans_lt ?_⟩
  have := hgi.lintegral_lt_top
  finiteness

end Article

end EntropicTime.Moments
