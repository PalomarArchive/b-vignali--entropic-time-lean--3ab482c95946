module

public import Mathlib
public import EntropicTime.NullEdge

/-!
# The universal edge profile, for the null square of the plane

Theorem 14.1 for the region `0 < u, v < 1` of the plane, whose edge is a corner `u = 0`, `v = 1`, with
an arbitrary density satisfying `IsLipDensity ρ N K` and explicit constants. Here `a = u`, `b = 1 - v`,
`C = K / (1 - e ^ (-K))` (`cHi`) and `c = K / (e ^ K - 1)` (`cLo`). The entropic time `τ` is any maximizer
among all isotone functions; its existence is not proved here.

* `edge_sandwich`: `G (c a, 1 - C b) ≤ τ ≤ G (C a, 1 - c b)`.
* `edge_rate`: `|τ - G (a', 1 - b')| ≤ (K + 2 ln l) / √(π L)`, `L = ln (1 / (C l max (a, b)))`.
* `mapClusterPt_corner`: every `h ∈ (0, 1)` is a cluster value of `τ` at the corner.
* `edge_values`: `τ → 0` at the past edges and `τ → 1` at the future edges.

Not covered: curved regions and higher dimension, the limit `Φ (z / 2)` along `ln (a / b) / √L → z`, and
the position of the fronts.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Real
open scoped ENNReal

namespace EntropicTime.NullProfile

open EntropicTime.Tilt EntropicTime.Barrier EntropicTime.NullEdge

/-! ## Gaussian tail estimates -/

lemma dens_le_exp (a : ℝ) : dens a ≤ exp (1 / 2) * exp a := by
  rw [dens_eq, ← Real.exp_add]
  have h1 : (√(2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three]))
  have h2 : exp (-a ^ 2 / 2) ≤ exp (1 / 2 + a) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg (a + 1)])
  calc _ ≤ 1 * exp (-a ^ 2 / 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ _ := by linarith

lemma Φ_le_exp (a : ℝ) : Φ a ≤ exp (1 / 2) * exp a := by
  have hd : ∀ a, HasDerivAt (fun a => exp (1 / 2) * exp a - Φ a) (exp (1 / 2) * exp a - dens a) a :=
    fun a => ((Real.hasDerivAt_exp a).const_mul _).sub (hasDerivAt_Φ a)
  have hm : Monotone fun a => exp (1 / 2) * exp a - Φ a :=
    monotone_of_deriv_nonneg (fun a => (hd a).differentiableAt) fun a => by
      rw [(hd a).deriv]; linarith [dens_le_exp a]
  have hl : Tendsto (fun a => exp (1 / 2) * exp a - Φ a) atBot (𝓝 (exp (1 / 2) * 0 - 0)) :=
    (Real.tendsto_exp_atBot.const_mul _).sub tendsto_Φ_atBot
  have := hm.le_of_tendsto hl a
  simp only [mul_zero, sub_zero] at this
  linarith

/-- The Mills inequality `|a| Φ(a) ≤ Φ'(a)` for `a < 0`. -/
lemma mills (a : ℝ) : -a * Φ a ≤ dens a := by
  have hd : ∀ a, HasDerivAt (fun a => dens a + a * Φ a) (Φ a) a := fun a =>
    ((hasDerivAt_dens a).add ((hasDerivAt_id a).mul (hasDerivAt_Φ a))).congr_deriv (by simp)
  have hm : Monotone fun a => dens a + a * Φ a :=
    monotone_of_deriv_nonneg (fun a => (hd a).differentiableAt) fun a => by
      rw [(hd a).deriv]; exact (Φ_mem a).1.le
  have h1 : Tendsto (fun a : ℝ => exp (1 / 2) * exp a) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul (exp (1 / 2))
  have h2 : Tendsto (fun a : ℝ => exp (1 / 2) * (-a * exp a)) atBot (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using this.const_mul (exp (1 / 2))
  have h3 : Tendsto dens atBot (𝓝 0) :=
    squeeze_zero (fun a => (dens_pos a).le) dens_le_exp h1
  have h4 : Tendsto (fun a : ℝ => a * Φ a) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_le_atBot 0] with a ha
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos ha, abs_of_pos (Φ_mem a).1]
    nlinarith [mul_le_mul_of_nonneg_left (Φ_le_exp a) (neg_nonneg.2 ha)]
  have hl := h3.add h4
  have := hm.le_of_tendsto hl a
  simp only [add_zero] at this
  linarith

/-- `ln Φ` increases at rate at least `|β|` on `(-∞, β]`. -/
lemma log_gap {α β : ℝ} (h : α ≤ β) : -β * (β - α) ≤ log (Φ β) - log (Φ α) := by
  have hd : ∀ a, HasDerivAt (fun a => log (Φ a)) (dens a / Φ a) a := fun a =>
    (hasDerivAt_Φ a).log (Φ_mem a).1.ne'
  refine Convex.mul_sub_le_image_sub_of_le_deriv (f := fun a => log (Φ a)) (convex_Iic β)
    (fun a _ => (hd a).continuousAt.continuousWithinAt)
    (fun a _ => (hd a).differentiableAt.differentiableWithinAt) (fun a ha => ?_) α h β self_mem_Iic h
  rw [interior_Iic] at ha
  rw [(hd a).deriv, le_div_iff₀ (Φ_mem a).1]
  have ha' : a < β := ha
  nlinarith [mills a, mul_lt_mul_of_pos_right ha' (Φ_mem a).1]

/-- `Φ(-T) ≥ e ^ (-T²)` for `T ≥ 3`. -/
lemma tail_lower {T : ℝ} (hT : 3 ≤ T) : exp (-T ^ 2) ≤ Φ (-T) := by
  have h1 : exp (-T ^ 2) * (-T - (-T - 1)) ≤ Φ (-T) - Φ (-T - 1) := by
    refine Convex.mul_sub_le_image_sub_of_le_deriv (f := Φ) (convex_Icc (-T - 1) (-T))
      continuous_Φ.continuousOn (fun a _ => (hasDerivAt_Φ a).differentiableAt.differentiableWithinAt)
      (fun a ha => ?_) _ ⟨le_rfl, by linarith⟩ _ ⟨by linarith, le_rfl⟩ (by linarith)
    rw [interior_Icc] at ha
    rw [(hasDerivAt_Φ a).deriv, dens_eq]
    have h2 : √(2 * π) ≤ exp 1 := by
      rw [Real.sqrt_le_left (Real.exp_pos _).le]
      nlinarith [Real.pi_lt_d2, Real.exp_one_gt_d9]
    have h3 : exp (-1) ≤ (√(2 * π))⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) h2
    calc exp (-T ^ 2) ≤ exp (-1) * exp (-a ^ 2 / 2) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith [ha.1, ha.2]
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  linarith [(Φ_mem (-T - 1)).1]

lemma Φ_lip {α β : ℝ} (h : α ≤ β) : Φ β - Φ α ≤ (√(2 * π))⁻¹ * (β - α) :=
  image_sub_le_mul_sub_of_deriv_le (fun a => (hasDerivAt_Φ a).differentiableAt)
    (fun a => by rw [(hasDerivAt_Φ a).deriv]; exact dens_le a) h

/-- The quantile gap: if `0 < p ≤ p' ≤ q ≤ e ^ (-9)` then
`√(ln (1 / q)) (Φ⁻¹(p') - Φ⁻¹(p)) ≤ ln (p' / p)`. -/
lemma quantile_gap {p p' q : ℝ} (hp : 0 < p) (hpp : p ≤ p') (hq : p' ≤ q) (hq9 : q ≤ exp (-9)) :
    √(log (1 / q)) * (Φinv p' - Φinv p) ≤ log (p' / p) := by
  have hq0 : 0 < q := hp.trans_le (hpp.trans hq)
  have hq1 : q < 1 := hq9.trans_lt (exp_lt_one_of_neg (by norm_num))
  have hpm : p ∈ Ioo (0 : ℝ) 1 := ⟨hp, by linarith⟩
  have hpm' : p' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hl : 9 ≤ log (1 / q) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hq0 hq9
    rw [Real.log_exp] at this; linarith
  set T := √(log (1 / q)) with hT
  have hT2 : T ^ 2 = log (1 / q) := Real.sq_sqrt (by linarith)
  have hT3 : 3 ≤ T := Real.le_sqrt_of_sq_le (by linarith)
  have h1 : q ≤ Φ (-T) := by
    have := tail_lower hT3
    rwa [hT2, one_div, Real.log_inv, neg_neg, Real.exp_log hq0] at this
  have h2 : Φinv p' ≤ -T := by
    rw [← strictMono_Φ.le_iff_le, Φ_Φinv hpm']; linarith
  have h3 : Φinv p ≤ Φinv p' := strictMonoOn_Φinv.monotoneOn hpm hpm' hpp
  have h4 := log_gap h3
  rw [Φ_Φinv hpm, Φ_Φinv hpm', ← Real.log_div hpm'.1.ne' hp.ne'] at h4
  nlinarith [mul_le_mul_of_nonneg_right (show T ≤ -Φinv p' by linarith) (sub_nonneg.2 h3)]

/-! ## The constants of the edge profile -/

/-- `C_K = K / (1 - e ^ (-K))`, the larger constant of the edge profile. -/
noncomputable def cHi (K : ℝ) : ℝ := K / (1 - exp (-K))
/-- `c_K = K / (e ^ K - 1)`, the smaller constant of the edge profile. -/
noncomputable def cLo (K : ℝ) : ℝ := K / (exp K - 1)

lemma exp_den {K : ℝ} (hK : 0 < K) : 0 < exp K - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hK)

lemma cLo_pos {K : ℝ} (hK : 0 < K) : 0 < cLo K := div_pos hK (exp_den hK)

lemma cLo_le_one {K : ℝ} (hK : 0 < K) : cLo K ≤ 1 :=
  (div_le_one (exp_den hK)).2 (by linarith [Real.add_one_le_exp K])

lemma one_le_cHi {K : ℝ} (hK : 0 < K) : 1 ≤ cHi K :=
  (one_le_div (expo_den hK)).2 (by linarith [Real.add_one_le_exp (-K)])

/-- `C_K = e ^ K c_K`. -/
lemma cHi_eq {K : ℝ} (hK : 0 < K) : cHi K = exp K * cLo K := by
  have h1 := (exp_den hK).ne'
  have h2 := (expo_den hK).ne'
  have e2 : exp (-K) * exp K = 1 := by rw [← Real.exp_add]; simp
  rw [cHi, cLo]
  field_simp
  linear_combination e2

lemma expo_le {K a : ℝ} (hK : 0 < K) : expo K a ≤ cHi K * a := by
  rw [expo, cHi, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (-(K * a))]) (expo_den hK).le

lemma le_expo {K a : ℝ} (hK : 0 < K) : cLo K * a ≤ expo (-K) a := by
  rw [expo_neg, cLo, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (K * a)]) (exp_den hK).le

/-! ## The profile near an edge -/

/-- The purely numerical part of the edge profile. -/
lemma sandwich {K a b s : ℝ} (hK : 0 < K) (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (haC : cHi K * a < 1) (hbC : cHi K * b < 1)
    (hs : G (expo (-K) a) (expo (-K) (1 - b)) ≤ s ∧ s ≤ G (expo K a) (expo K (1 - b))) :
    G (cLo K * a) (1 - cHi K * b) ≤ s ∧ s ≤ G (cHi K * a) (1 - cLo K * b) := by
  have h0 := cLo_pos hK
  have h1 := cLo_le_one hK
  have h2 := one_le_cHi hK
  have hb' : 1 - b ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have e1 : expo K (1 - b) = 1 - expo (-K) b := by rw [← expo_one_sub hK]; ring
  have e2 : expo (-K) (1 - b) = 1 - expo K b := by
    rw [← expo_one_sub hK]; congr 2; ring
  have h3 := expo_le (a := a) hK
  have h4 := expo_le (a := b) hK
  have h5 := le_expo (a := a) hK
  have h6 := le_expo (a := b) hK
  have m1 := expo_mem hK ha
  have m2 := expo_mem hK hb
  have m3 := expo_mem' hK ha
  have m4 := expo_mem' hK hb
  have p1 := mul_pos h0 ha.1
  have p2 := mul_pos h0 hb.1
  have q1 : cLo K * a < 1 := by nlinarith [ha.1, ha.2]
  have q2 : cLo K * b < 1 := by nlinarith [hb.1, hb.2]
  rw [e1, e2] at hs
  refine ⟨le_trans ?_ hs.1, hs.2.trans ?_⟩
  · exact G_mono ⟨p1, q1⟩ m3 ⟨by linarith, by nlinarith [hb.1]⟩ ⟨by linarith [m2.2], by linarith [m2.1]⟩
      h5 (by linarith)
  · exact G_mono m1 ⟨by nlinarith [ha.1], haC⟩ ⟨by linarith [m4.2], by linarith [m4.1]⟩
      ⟨by linarith, by linarith⟩ h3 (by linarith)

lemma rate_aux {K l a b a' b' s : ℝ} (hK : 0 < K) (hl : 1 ≤ l) (ha : 0 < a) (hb : 0 < b)
    (ha' : a / l ≤ a' ∧ a' ≤ l * a) (hb' : b / l ≤ b' ∧ b' ≤ l * b)
    (hm : cHi K * l * max a b ≤ exp (-9))
    (hs : G (cLo K * a) (1 - cHi K * b) ≤ s ∧ s ≤ G (cHi K * a) (1 - cLo K * b)) :
    |s - G a' (1 - b')| ≤ (K + 2 * log l) / (√π * √(log (1 / (cHi K * l * max a b)))) := by
  have h0 := cLo_pos hK
  have h1 := cLo_le_one hK
  have h2 := one_le_cHi hK
  have hl0 : 0 < l := by linarith
  set q := cHi K * l * max a b with hq
  have hq1 : q < 1 := hm.trans_lt (exp_lt_one_of_neg (by norm_num))
  set T := √(log (1 / q)) with hT
  have hm0 : 0 < max a b := lt_max_of_lt_left ha
  have hq0 : 0 < q := by positivity
  have hTpos : 0 < T := by
    refine Real.sqrt_pos.2 (Real.log_pos ?_)
    rw [one_div]; exact (one_lt_inv₀ hq0).2 hq1
  -- one-variable statement
  have key : ∀ y y', 0 < y → y ≤ max a b → y / l ≤ y' → y' ≤ l * y →
      (0 < cLo K * y / l) ∧ cLo K * y / l ≤ y' ∧ y' ≤ cHi K * l * y ∧ cHi K * l * y ≤ q ∧
      cLo K * y / l ≤ cLo K * y ∧ cHi K * y ≤ cHi K * l * y ∧
      cLo K * y ≤ cHi K * l * y ∧ cLo K * y / l ≤ cHi K * y ∧
      T * (Φinv (cHi K * l * y) - Φinv (cLo K * y / l)) ≤ K + 2 * log l := by
    intro y y' hy hym hy1 hy2
    have c0 : 0 < cLo K * y := mul_pos h0 hy
    have c1 : cLo K * y / l ≤ cLo K * y := div_le_self c0.le hl
    have c2 : cLo K * y ≤ y := by nlinarith
    have c3 : y ≤ cHi K * y := by nlinarith
    have c4 : cHi K * y ≤ cHi K * l * y := by
      have : 0 ≤ cHi K * y * (l - 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have c5 : l * y ≤ cHi K * l * y := by
      have : 0 ≤ l * y * (cHi K - 1) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have c6 : cHi K * l * y ≤ q := mul_le_mul_of_nonneg_left hym (by positivity)
    have c7 : cLo K * y / l ≤ y / l := div_le_div_of_nonneg_right c2 hl0.le
    have c8 := div_pos c0 hl0
    refine ⟨c8, c7.trans hy1, hy2.trans c5, c6, c1, c4, by linarith, by linarith, ?_⟩
    refine (quantile_gap c8 (by linarith) c6 hm).trans (le_of_eq ?_)
    have : cHi K * l * y / (cLo K * y / l) = exp K * l ^ 2 := by
      rw [cHi_eq hK]; field_simp
    rw [this, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
    norm_num
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := key a a' ha (le_max_left _ _) ha'.1 ha'.2
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := key b b' hb (le_max_right _ _) hb'.1 hb'.2
  set A₁ := cLo K * a / l
  set A₂ := cHi K * l * a
  set B₁ := cLo K * b / l
  set B₂ := cHi K * l * b
  have mem : ∀ {y}, 0 < y → y < 1 → y ∈ Ioo (0 : ℝ) 1 := fun h h' => ⟨h, h'⟩
  have mem' : ∀ {y : ℝ}, 0 < y → y < 1 → 1 - y ∈ Ioo (0 : ℝ) 1 := fun h h' =>
    ⟨by linarith, by linarith⟩
  have hA₁ : A₁ ∈ Ioo (0 : ℝ) 1 := mem a0 (by linarith)
  have hA₂ : A₂ ∈ Ioo (0 : ℝ) 1 := mem (by linarith) (by linarith)
  have hB₁ : B₁ ∈ Ioo (0 : ℝ) 1 := mem b0 (by linarith)
  have hB₂ : B₂ ∈ Ioo (0 : ℝ) 1 := mem (by linarith) (by linarith)
  have lo1 : G A₁ (1 - B₂) ≤ s := le_trans (G_mono hA₁ (mem (by linarith) (by linarith))
    (mem' hB₂.1 hB₂.2) (mem' (by linarith) (by linarith)) a4 (by linarith)) hs.1
  have up1 : s ≤ G A₂ (1 - B₁) := hs.2.trans (G_mono (mem (by linarith) (by linarith)) hA₂
    (mem' (by linarith) (by linarith)) (mem' hB₁.1 hB₁.2) a5 (by linarith))
  have lo2 : G A₁ (1 - B₂) ≤ G a' (1 - b') := G_mono hA₁ (mem (by linarith) (by linarith))
    (mem' hB₂.1 hB₂.2) (mem' (by linarith) (by linarith)) a1 (by linarith)
  have up2 : G a' (1 - b') ≤ G A₂ (1 - B₁) := G_mono (mem (by linarith) (by linarith)) hA₂
    (mem' (by linarith) (by linarith)) (mem' hB₁.1 hB₁.2) a2 (by linarith)
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hsπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have main : G A₂ (1 - B₁) - G A₁ (1 - B₂) ≤ (K + 2 * log l) / (√π * T) := by
    have m1 := strictMonoOn_Φinv.monotoneOn hA₁ hA₂ (a1.trans a2)
    have m2 := strictMonoOn_Φinv.monotoneOn hB₁ hB₂ (b1.trans b2)
    rw [G, G, Φinv_one_sub hB₁, Φinv_one_sub hB₂]
    refine (Φ_lip (div_le_div_of_nonneg_right (by linarith) hs2.le)).trans ?_
    have e : (√(2 * π))⁻¹ * ((Φinv A₂ + -Φinv B₁) / √2 - (Φinv A₁ + -Φinv B₂) / √2) =
        (T * (Φinv A₂ - Φinv A₁) + T * (Φinv B₂ - Φinv B₁)) / (2 * (√π * T)) := by
      have e2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [Real.sqrt_mul (by norm_num)]
      field_simp
      rw [Real.sq_sqrt (by norm_num)]; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < √π * T := by positivity
    nlinarith
  rw [abs_le]
  constructor <;> linarith

section Edge
variable {ρ : (Fin 2 → ℝ) → ℝ} {N : Set (Fin 2 → ℝ)} {K : ℝ} {τ : (Fin 2 → ℝ) → ℝ}

/-- **Universal edge profile, first display** (Theorem 14.1, null square of the plane). Let `ρ` be a density
with `|∂_u ln ρ|, |∂_v ln ρ| ≤ K` (`IsLipDensity`) and `τ` an entropic time of `ρ dx`. With `a = u`,
`b = 1 - v`, `C = K / (1 - e ^ (-K))` and `c = K / (e ^ K - 1)`,
`G (c a, 1 - C b) ≤ τ ≤ G (C a, 1 - c b)` at every point of the diamond with `C a < 1` and `C b < 1`. -/
theorem edge_sandwich (hK : 0 < K) (hρ : IsLipDensity ρ N K)
    (hτ : IsEntropicTimeOn (d := 1) diamond (dmass ρ) τ) {x : Fin 2 → ℝ} (hx : x ∈ diamond)
    (ha : cHi K * (x 0 - x 1) < 1) (hb : cHi K * (1 - (x 0 + x 1)) < 1) :
    G (cLo K * (x 0 - x 1)) (1 - cHi K * (1 - (x 0 + x 1))) ≤ τ x ∧
      τ x ≤ G (cHi K * (x 0 - x 1)) (1 - cLo K * (1 - (x 0 + x 1))) := by
  have h := two_sided_bound hK hρ hτ x hx
  refine sandwich hK hx.1 ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩ ha hb ?_
  rwa [sub_sub_cancel]

/-- **Universal edge profile, with rate** (Theorem 14.1, second display, null square of the plane). In the
situation of `edge_sandwich`, let `l ≥ 1` and let `a', b'` satisfy `a / l ≤ a' ≤ l a`, `b / l ≤ b' ≤ l b`.
If `C l max (a, b) ≤ e ^ (-9)`, then
`|τ - G (a', 1 - b')| ≤ (K + 2 ln l) / (√π √(ln (1 / (C l max (a, b)))))`.
The article states the rate `O (L ^ (-1/2))`, `L = ln (1 / max (a, b))`, with a constant that depends on
`l`. -/
theorem edge_rate (hK : 0 < K) (hρ : IsLipDensity ρ N K)
    (hτ : IsEntropicTimeOn (d := 1) diamond (dmass ρ) τ) {l : ℝ} (hl : 1 ≤ l) {x : Fin 2 → ℝ}
    (hx : x ∈ diamond) {a' b' : ℝ}
    (ha' : (x 0 - x 1) / l ≤ a' ∧ a' ≤ l * (x 0 - x 1))
    (hb' : (1 - (x 0 + x 1)) / l ≤ b' ∧ b' ≤ l * (1 - (x 0 + x 1)))
    (hm : cHi K * l * max (x 0 - x 1) (1 - (x 0 + x 1)) ≤ exp (-9)) :
    |τ x - G a' (1 - b')| ≤ (K + 2 * log l) /
      (√π * √(log (1 / (cHi K * l * max (x 0 - x 1) (1 - (x 0 + x 1)))))) := by
  have hb0 : 0 < 1 - (x 0 + x 1) := by linarith [hx.2.2]
  have ha0 := hx.1.1
  have h1 := one_le_cHi hK
  have h9 : exp (-9) < 1 := exp_lt_one_of_neg (by norm_num)
  have key : ∀ y, 0 < y → y ≤ max (x 0 - x 1) (1 - (x 0 + x 1)) → cHi K * y < 1 := fun y hy hym => by
    have : cHi K * y ≤ cHi K * l * max (x 0 - x 1) (1 - (x 0 + x 1)) :=
      mul_le_mul (le_mul_of_one_le_right (by linarith) hl) hym hy.le (by positivity)
    linarith
  exact rate_aux hK hl ha0 hb0 ha' hb' hm
    (edge_sandwich hK hρ hτ hx (key _ ha0 (le_max_left _ _)) (key _ hb0 (le_max_right _ _)))

/-- The corner `u = 0, v = 1` of the diamond, i.e. `(t, x) = (1/2, 1/2)`. -/
noncomputable def corner : Fin 2 → ℝ := pt (0, 1)

/-- Near the corner the entropic time of `ρ dx` is asymptotic to that of the uniform square, whatever
the density: `τ - G (u, v) → 0`. -/
theorem tendsto_sub_model (hK : 0 < K) (hρ : IsLipDensity ρ N K)
    (hτ : IsEntropicTimeOn (d := 1) diamond (dmass ρ) τ) :
    Tendsto (fun x => τ x - G (x 0 - x 1) (x 0 + x 1)) (𝓝[diamond] corner) (𝓝 0) := by
  have hC : 0 < cHi K := by linarith [one_le_cHi hK]
  have h1 : Tendsto (fun x : Fin 2 → ℝ => cHi K * 1 * max (x 0 - x 1) (1 - (x 0 + x 1)))
      (𝓝[diamond] corner) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun x : Fin 2 → ℝ => cHi K * 1 * max (x 0 - x 1) (1 - (x 0 + x 1)) := by
        fun_prop
      have h := hc.tendsto corner
      have e : cHi K * 1 * max (corner 0 - corner 1) (1 - (corner 0 + corner 1)) = 0 := by
        rw [corner, pt_sub, pt_add]; simp
      rw [e] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have : 0 < max (x 0 - x 1) (1 - (x 0 + x 1)) := lt_max_of_lt_left hx.1.1
      exact mul_pos (mul_pos hC one_pos) this
  have h2 : Tendsto (fun x : Fin 2 → ℝ => (K + 2 * log 1) /
      (√π * √(log (1 / (cHi K * 1 * max (x 0 - x 1) (1 - (x 0 + x 1))))))) (𝓝[diamond] corner)
      (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds (Tendsto.const_mul_atTop
      (Real.sqrt_pos.2 Real.pi_pos) (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ?_)))
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero.comp h1
  refine squeeze_zero_norm' ?_ h2
  have h3 := (h1.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (Real.exp_pos (-9)))
  filter_upwards [h3, self_mem_nhdsWithin] with x h4 hx
  have := edge_rate hK hρ hτ le_rfl hx (a' := x 0 - x 1) (b' := 1 - (x 0 + x 1)) (by simp) (by simp)
    h4.le
  rwa [sub_sub_cancel] at this

/-- **Every value between `0` and `1` is a cluster value at the corner** (Theorem 14.1): every `h ∈ (0, 1)` is a cluster value of `τ`
at the corner `u = 0`, `v = 1`. In particular `τ` has no limit there. That the value `h` is attained near
the corner (Proposition 14.2) is not proved. -/
theorem mapClusterPt_corner (hK : 0 < K) (hρ : IsLipDensity ρ N K)
    (hτ : IsEntropicTimeOn (d := 1) diamond (dmass ρ) τ) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    MapClusterPt h (𝓝[diamond] corner) τ := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  have hpt : Tendsto pt (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 1)) (𝓝[diamond] corner) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_pt.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz => pt_mem.2 hz⟩
  have h1 := (tendsto_sub_model hK hρ hτ).comp hpt
  have h2 := h1.const_add h
  rw [add_zero] at h2
  refine hpt.frequently (((G_boundary.2.2 h hh).1.and_eventually (h2 hs)).mono ?_)
  rintro z ⟨h3, h4⟩
  simp only [Function.comp_apply, pt_sub, pt_add, h3] at h4
  simpa using h4

/-- **Boundary values.** No boundary value is prescribed in the maximization; every entropic time tends to
`0` at the points of the two past edges and to `1` at the points of the two future edges, except the two
corners `(u, v) = (0, 1), (1, 0)`. -/
theorem edge_values (hK : 0 < K) (hρ : IsLipDensity ρ N K)
    (hτ : IsEntropicTimeOn (d := 1) diamond (dmass ρ) τ) :
    (∀ y ∈ Ico (0 : ℝ) 1, Tendsto τ (𝓝[diamond] pt (0, y)) (𝓝 0) ∧
      Tendsto τ (𝓝[diamond] pt (y, 0)) (𝓝 0)) ∧
    ∀ y ∈ Ioc (0 : ℝ) 1, Tendsto τ (𝓝[diamond] pt (1, y)) (𝓝 1) ∧
      Tendsto τ (𝓝[diamond] pt (y, 1)) (𝓝 1) := by
  have hc : ∀ K : ℝ, Continuous (expo K) := fun K => by unfold expo; fun_prop
  have e0 : ∀ K : ℝ, expo K 0 = 0 := fun K => by simp [expo]
  have e1 : expo K 1 = 1 := by rw [expo, mul_one, div_self (expo_den hK).ne']
  have e1' : expo (-K) 1 = 1 := by
    rw [expo_neg, mul_one, div_self (exp_den hK).ne']
  have hmap : ∀ K' : ℝ, (∀ u ∈ Ioo (0 : ℝ) 1, expo K' u ∈ Ioo (0 : ℝ) 1) → ∀ z : ℝ × ℝ,
      Tendsto (fun x : Fin 2 → ℝ => (expo K' (x 0 - x 1), expo K' (x 0 + x 1))) (𝓝[diamond] pt z)
        (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (expo K' z.1, expo K' z.2)) := fun K' hK' z => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun x : Fin 2 → ℝ => (expo K' (x 0 - x 1), expo K' (x 0 + x 1)) :=
        ((hc K').comp (by fun_prop)).prodMk ((hc K').comp (by fun_prop))
      have := h.tendsto (pt z)
      simp only [pt_sub, pt_add] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using ⟨hK' _ hx.1, hK' _ hx.2⟩
  have hup := hmap K (fun u hu => expo_mem hK hu)
  have hlo := hmap (-K) (fun u hu => expo_mem' hK hu)
  have hb := two_sided_bound hK hρ hτ
  have past : ∀ z : ℝ × ℝ, Tendsto (fun z : ℝ × ℝ => G z.1 z.2)
      (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (expo K z.1, expo K z.2)) (𝓝 0) → Tendsto τ (𝓝[diamond] pt z) (𝓝 0) :=
    fun z hz => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hz.comp (hup z))
      (by filter_upwards [self_mem_nhdsWithin] with x hx using (G_mem _ _).1.le.trans (hb x hx).1)
      (by filter_upwards [self_mem_nhdsWithin] with x hx using (hb x hx).2)
  have fut : ∀ z : ℝ × ℝ, Tendsto (fun z : ℝ × ℝ => G z.1 z.2)
      (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (expo (-K) z.1, expo (-K) z.2)) (𝓝 1) →
      Tendsto τ (𝓝[diamond] pt z) (𝓝 1) :=
    fun z hz => tendsto_of_tendsto_of_tendsto_of_le_of_le' (hz.comp (hlo z)) tendsto_const_nhds
      (by filter_upwards [self_mem_nhdsWithin] with x hx using (hb x hx).1)
      (by filter_upwards [self_mem_nhdsWithin] with x hx using (hb x hx).2.trans (G_mem _ _).2.le)
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have hy' : expo K y ∈ Ico (0 : ℝ) 1 := by
      rcases eq_or_lt_of_le hy.1 with h | h
      · rw [← h, e0]; exact ⟨le_rfl, zero_lt_one⟩
      · exact Ioo_subset_Ico_self (expo_mem hK ⟨h, hy.2⟩)
    have := G_boundary.1 _ hy'
    exact ⟨past (0, y) (by simpa only [e0] using this.1), past (y, 0) (by simpa only [e0] using this.2)⟩
  · have hy' : expo (-K) y ∈ Ioc (0 : ℝ) 1 := by
      rcases eq_or_lt_of_le hy.2 with h | h
      · rw [h, e1']; exact ⟨zero_lt_one, le_rfl⟩
      · exact Ioo_subset_Ioc_self (expo_mem' hK ⟨hy.1, h⟩)
    have := G_boundary.2.1 _ hy'
    exact ⟨fut (1, y) (by simpa only [e1'] using this.1), fut (y, 1) (by simpa only [e1'] using this.2)⟩

end Edge

end EntropicTime.NullProfile
