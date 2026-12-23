module

public import Mathlib
public import EntropicTime.WeakFailFlow

/-!
# A density bounded below: the functions of one variable

The second example of `WeakFail`: the density is bounded below by a positive constant, and is in `L^p` for
every `p < 2`. This file contains the real functions `T`, `σ`, `Φ`, `gg` used in the formulas, with their
derivatives. All of them are of class `C¹` (except at `0` for `σ` and `Φ`).
-/

@[expose] public section

open Set Filter Topology

namespace EntropicTime.WeakFail.Low

lemma hasDerivAt_ite {f g : ℝ → ℝ} {c f' : ℝ} (hf : HasDerivAt f f' c) (hg : HasDerivAt g f' c)
    (h : f c = g c) : HasDerivAt (fun x => if x ≤ c then f x else g x) f' c := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := c)]
  refine HasDerivWithinAt.union ?_ ?_
  · exact hf.hasDerivWithinAt.congr (fun x hx => ite_eq_left hx) (ite_eq_left le_rfl)
  · refine hg.hasDerivWithinAt.congr (fun x hx => ?_) (by rw [ite_eq_left le_rfl, h])
    rcases (show c ≤ x from hx).eq_or_lt with h1 | h1
    · rw [← h1, ite_eq_left le_rfl, h]
    · exact ite_eq_right (not_le.2 h1)

/-- A piecewise function that is differentiable on both sides, with the same derivative at the junction. -/
lemma hasDerivAt_glue {f g f' g' : ℝ → ℝ} {c x : ℝ} (hf : x ≤ c → HasDerivAt f (f' x) x)
    (hg : c ≤ x → HasDerivAt g (g' x) x) (h : f c = g c) (h' : f' c = g' c) :
    HasDerivAt (fun x => if x ≤ c then f x else g x) (if x ≤ c then f' x else g' x) x := by
  rcases lt_trichotomy x c with h1 | h1 | h1
  · rw [ite_eq_left h1.le]
    refine (hf h1.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with y hy using ite_eq_left (le_of_lt hy)
  · subst h1
    rw [ite_eq_left le_rfl]
    exact hasDerivAt_ite (hf le_rfl) (h' ▸ hg le_rfl) h
  · rw [ite_eq_right (not_le.2 h1)]
    refine (hg h1.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h1] with y hy using ite_eq_right (not_le.2 hy)

/-- The constant `e^{π/4}`. -/
noncomputable def c₁ : ℝ := Real.exp (Real.pi / 4)

lemma one_lt_c₁ : 1 < c₁ := Real.one_lt_exp_iff.2 (by positivity)
lemma c₁_pos : 0 < c₁ := Real.exp_pos _

/-- `T v = 2 v` for `v ≤ 1/2`, `exp (arctan (2 v - 1))` for `1/2 ≤ v ≤ 1`, `e^{π/4} v` for `v ≥ 1`. -/
noncomputable def T (v : ℝ) : ℝ :=
  if v ≤ 1 / 2 then 2 * v else if v ≤ 1 then Real.exp (Real.arctan (2 * v - 1)) else c₁ * v

/-- The derivative of `T`. -/
noncomputable def dT (v : ℝ) : ℝ :=
  if v ≤ 1 / 2 then 2 else if v ≤ 1 then
    Real.exp (Real.arctan (2 * v - 1)) * (2 / (1 + (2 * v - 1) ^ 2)) else c₁

lemma hasDerivAt_expArctan (v : ℝ) : HasDerivAt (fun v : ℝ => Real.exp (Real.arctan (2 * v - 1)))
    (Real.exp (Real.arctan (2 * v - 1)) * (2 / (1 + (2 * v - 1) ^ 2))) v := by
  have h1 : HasDerivAt (fun v : ℝ => 2 * v - 1) 2 v := by
    simpa using ((hasDerivAt_id v).const_mul 2).sub_const 1
  refine (h1.arctan.exp).congr_deriv ?_
  ring

lemma hasDerivAt_T (v : ℝ) : HasDerivAt T (dT v) v := by
  have h2 : ∀ v : ℝ, HasDerivAt (fun v : ℝ => 2 * v) 2 v := fun v => by
    simpa using (hasDerivAt_id v).const_mul 2
  have h3 : ∀ v : ℝ, HasDerivAt (fun v : ℝ => c₁ * v) c₁ v := fun v => by
    simpa using (hasDerivAt_id v).const_mul c₁
  refine hasDerivAt_glue (f' := fun _ => 2)
    (g := fun v => if v ≤ 1 then Real.exp (Real.arctan (2 * v - 1)) else c₁ * v)
    (g' := fun v => if v ≤ 1 then Real.exp (Real.arctan (2 * v - 1)) * (2 / (1 + (2 * v - 1) ^ 2))
      else c₁) (fun _ => h2 v) (fun _ => hasDerivAt_glue
    (f' := fun v => Real.exp (Real.arctan (2 * v - 1)) * (2 / (1 + (2 * v - 1) ^ 2)))
    (g' := fun _ => c₁) (fun _ => hasDerivAt_expArctan v) (fun _ => h3 v) ?_ ?_) ?_ ?_
  · norm_num [c₁]
  · norm_num [c₁]
  · norm_num
  · norm_num

lemma continuous_T : Continuous T := continuous_iff_continuousAt.2 fun v => (hasDerivAt_T v).continuousAt

lemma one_le_dT (v : ℝ) : 1 ≤ dT v := by
  unfold dT
  split_ifs with h h'
  · norm_num
  · have h1 : 1 ≤ Real.exp (Real.arctan (2 * v - 1)) :=
      Real.one_le_exp (Real.arctan_nonneg.2 (by linarith))
    have h2 : 1 ≤ 2 / (1 + (2 * v - 1) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  · exact one_lt_c₁.le

lemma dT_pos (v : ℝ) : 0 < dT v := one_pos.trans_le (one_le_dT v)

lemma dT_le (v : ℝ) : dT v ≤ 2 * c₁ := by
  have h0 := one_lt_c₁
  unfold dT
  split_ifs with h h'
  · linarith
  · have h1 : Real.exp (Real.arctan (2 * v - 1)) ≤ c₁ := by
      refine Real.exp_le_exp.2 ?_
      rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone (by linarith)
    have h2 : 2 / (1 + (2 * v - 1) ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (2 * v - 1)]
    have h3 := Real.exp_pos (Real.arctan (2 * v - 1))
    have h4 : 0 ≤ 2 / (1 + (2 * v - 1) ^ 2) := by positivity
    nlinarith
  · linarith

lemma strictMono_of_hasDerivAt {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (h' : ∀ x, 0 < f' x) :
    StrictMono f := strictMono_of_deriv_pos fun x => by rw [(h x).deriv]; exact h' x

lemma T_strictMono : StrictMono T := strictMono_of_hasDerivAt hasDerivAt_T dT_pos

lemma T_of_le {v : ℝ} (h : v ≤ 1 / 2) : T v = 2 * v := ite_eq_left h
lemma T_mid {v : ℝ} (h : 1 / 2 ≤ v) (h' : v ≤ 1) : T v = Real.exp (Real.arctan (2 * v - 1)) := by
  rcases h.eq_or_lt with h1 | h1
  · subst h1; norm_num [T]
  · rw [T, ite_eq_right (not_le.2 h1), ite_eq_left h']
lemma T_of_ge {v : ℝ} (h : 1 ≤ v) : T v = c₁ * v := by
  rcases h.eq_or_lt with h1 | h1
  · subst h1; rw [T_mid (by norm_num) le_rfl]; norm_num [c₁]
  · rw [T, ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 h1)]
lemma T_zero : T 0 = 0 := by rw [T_of_le (by norm_num)]; norm_num
lemma T_pos {v : ℝ} (h : 0 < v) : 0 < T v := T_zero ▸ T_strictMono h

/-- `v ≤ T v` for `v ≥ 0`. -/
lemma le_T {v : ℝ} (h : 0 ≤ v) : v ≤ T v := by
  have hd : ∀ x, HasDerivAt (fun v => T v - v) (dT x - 1) x :=
    fun x => (hasDerivAt_T x).sub (hasDerivAt_id x)
  have h1 : Monotone fun v => T v - v := monotone_of_deriv_nonneg
    (fun x => (hd x).differentiableAt) fun x => by rw [(hd x).deriv]; linarith [one_le_dT x]
  have h2 := h1 h
  simp only [T_zero] at h2
  linarith

lemma T_le {v : ℝ} (h : 0 ≤ v) : T v ≤ 2 * c₁ * v := by
  have hd : ∀ x, HasDerivAt (fun v => 2 * c₁ * v - T v) (2 * c₁ * 1 - dT x) x :=
    fun x => ((hasDerivAt_id x).const_mul (2 * c₁)).sub (hasDerivAt_T x)
  have h1 : Monotone fun v => 2 * c₁ * v - T v := monotone_of_deriv_nonneg
    (fun x => (hd x).differentiableAt) fun x => by rw [(hd x).deriv]; linarith [dT_le x]
  have h2 := h1 h
  simp only [T_zero] at h2
  linarith

/-- `σ η = 1 / (1 - log (2 η))` for `0 < η ≤ 1/2` and `σ η = 2 η` for `η ≥ 1/2`. -/
noncomputable def σ (η : ℝ) : ℝ := if η ≤ 1 / 2 then (1 - Real.log (2 * η))⁻¹ else 2 * η

/-- The derivative of `σ`. -/
noncomputable def dσ (η : ℝ) : ℝ := if η ≤ 1 / 2 then η⁻¹ * ((1 - Real.log (2 * η)) ^ 2)⁻¹ else 2

lemma log_nonpos_of {η : ℝ} (h0 : 0 < η) (h : η ≤ 1 / 2) : Real.log (2 * η) ≤ 0 :=
  Real.log_nonpos (by linarith) (by linarith)

lemma hasDerivAt_σ {η : ℝ} (h0 : 0 < η) : HasDerivAt σ (dσ η) η := by
  refine hasDerivAt_glue (f' := fun η => η⁻¹ * ((1 - Real.log (2 * η)) ^ 2)⁻¹) (g' := fun _ => 2)
    (fun h => ?_) (fun _ => by simpa using (hasDerivAt_id η).const_mul 2) ?_ ?_
  · have h1 : HasDerivAt (fun v : ℝ => 2 * v) 2 η := by simpa using (hasDerivAt_id η).const_mul 2
    have h2 := (h1.log (by positivity)).const_sub 1
    have h3 := log_nonpos_of h0 h
    refine (h2.fun_inv (by linarith)).congr_deriv ?_
    field_simp
  · norm_num
  · norm_num

lemma dσ_pos {η : ℝ} (h0 : 0 < η) : 0 < dσ η := by
  unfold dσ; split_ifs with h
  · have := log_nonpos_of h0 h
    have : 0 < 1 - Real.log (2 * η) := by linarith
    positivity
  · norm_num

lemma σ_of_le {η : ℝ} (h : η ≤ 1 / 2) : σ η = (1 - Real.log (2 * η))⁻¹ := ite_eq_left h
lemma σ_of_ge {η : ℝ} (h : 1 / 2 ≤ η) : σ η = 2 * η := by
  rcases h.eq_or_lt with h1 | h1
  · subst h1; norm_num [σ]
  · exact ite_eq_right (not_le.2 h1)

lemma σ_pos {η : ℝ} (h0 : 0 < η) : 0 < σ η := by
  unfold σ; split_ifs with h
  · have := log_nonpos_of h0 h
    exact inv_pos.2 (by linarith)
  · linarith

lemma σ_strictMonoOn : StrictMonoOn σ (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (hasDerivAt_σ hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_σ hx).deriv]; exact dσ_pos hx

lemma tendsto_σ : Tendsto σ (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun η : ℝ => 2 * η) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun η : ℝ => 2 * η := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos two_pos (show (0 : ℝ) < x from hx)
  have h2 := Real.tendsto_log_nhdsGT_zero.comp h1
  have h3 : Tendsto (fun η : ℝ => 1 - Real.log (2 * η)) (𝓝[>] 0) atTop := by
    refine (tendsto_atTop_add_const_left _ 1 (tendsto_neg_atBot_atTop.comp h2)).congr fun x => ?_
    simp only [Function.comp]; ring
  refine (tendsto_inv_atTop_zero.comp h3).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with x hx
  exact (σ_of_le (le_of_lt hx)).symm

/-- `Φ x = x (3 - log x)²` for `0 ≤ x ≤ 1` and `Φ x = 6 + 3 x` for `x ≥ 1`. -/
noncomputable def Φ (x : ℝ) : ℝ := if x ≤ 1 then x * (3 - Real.log x) ^ 2 else 6 + 3 * x

/-- The derivative of `Φ`. -/
noncomputable def dΦ (x : ℝ) : ℝ := if x ≤ 1 then (3 - Real.log x) * (1 - Real.log x) else 3

lemma hasDerivAt_Φ {x : ℝ} (h0 : 0 < x) : HasDerivAt Φ (dΦ x) x := by
  refine hasDerivAt_glue (f' := fun x => (3 - Real.log x) * (1 - Real.log x)) (g' := fun _ => 3)
    (fun h => ?_) (fun _ => by simpa using ((hasDerivAt_id x).const_mul 3).const_add 6) ?_ ?_
  · refine ((hasDerivAt_id x).mul (((Real.hasDerivAt_log h0.ne').const_sub 3).pow 2)).congr_deriv ?_
    simp only [id, Pi.pow_apply]
    field_simp
    ring
  · norm_num
  · norm_num

lemma Φ_of_le {x : ℝ} (h : x ≤ 1) : Φ x = x * (3 - Real.log x) ^ 2 := ite_eq_left h
lemma Φ_of_ge {x : ℝ} (h : 1 ≤ x) : Φ x = 6 + 3 * x := by
  rcases h.eq_or_lt with h1 | h1
  · subst h1; norm_num [Φ]
  · exact ite_eq_right (not_le.2 h1)
lemma Φ_zero : Φ 0 = 0 := by simp [Φ]

lemma continuousOn_Φ : ContinuousOn Φ (Ici 0) := by
  have h1 : Continuous fun x : ℝ => if x ≤ 1 then (3 * √x - 2 * (√x * Real.log √x)) ^ 2 else 6 + 3 * x := by
    refine Continuous.if_le ?_ (by fun_prop) continuous_id continuous_const fun x hx => by
      subst hx; norm_num
    have := Real.continuous_mul_log.comp Real.continuous_sqrt
    exact ((continuous_const.mul Real.continuous_sqrt).sub (continuous_const.mul this)).pow 2
  refine h1.continuousOn.congr fun x hx => ?_
  have hx : 0 ≤ x := hx
  unfold Φ
  by_cases h : x ≤ 1
  · simp only [h, ite_true]
    rw [Real.log_sqrt hx]
    linear_combination -(3 - Real.log x) ^ 2 * Real.sq_sqrt hx
  · simp only [h, ite_false]

lemma three_le_dΦ {x : ℝ} (h0 : 0 < x) : 3 ≤ dΦ x := by
  unfold dΦ; split_ifs with h
  · nlinarith [Real.log_nonpos h0.le h]
  · exact le_rfl

lemma dΦ_pos {x : ℝ} (h0 : 0 < x) : 0 < dΦ x := by linarith [three_le_dΦ h0]

lemma Φ_strictMonoOn : StrictMonoOn Φ (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuousOn_Φ fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_Φ hx).deriv]; exact dΦ_pos hx

/-- `gg p = H (G p / 2)`: the conformal change of the coordinate `p` at the border of the fan. -/
noncomputable def gg (p : ℝ) : ℝ := H (G p / 2)

lemma G_gg (p : ℝ) : G (gg p) = G p / 2 := G_H _
lemma gg_zero : gg 0 = 0 := by simp [gg, G_zero, H_zero]
lemma gg_strictMono : StrictMono gg := fun _ _ h =>
  H_strictMono (by linarith [G_strictMono h])
lemma gg_pos {p : ℝ} (h : 0 < p) : 0 < gg p := by rw [← gg_zero]; exact gg_strictMono h
lemma continuous_gg : Continuous gg := continuous_H.comp (continuous_G.div_const 2)
lemma gg_lt {p : ℝ} (h : 0 < p) : gg p < p := by
  rw [← G_strictMono.lt_iff_lt, G_gg]
  linarith [G_pos h]
lemma gg_of_le {p : ℝ} (h : p ≤ 1) : gg p = p / 2 := by
  rw [gg, G_of_le h, H_of_le (by linarith)]
lemma gg_one : gg 1 = 1 / 2 := gg_of_le le_rfl

/-- The derivative of `gg`. -/
noncomputable def dgg (p : ℝ) : ℝ := (max 1 (G p / 2))⁻¹ * (dG p / 2)

lemma hasDerivAt_gg (p : ℝ) : HasDerivAt gg (dgg p) p := by
  have h := (hasDerivAt_H (G p / 2)).comp p ((hasDerivAt_G p).div_const 2)
  rwa [dG_H] at h

lemma dgg_bounds (p : ℝ) : 1 / 2 ≤ dgg p ∧ dgg p ≤ 1 := by
  have h1 : 1 ≤ max 1 (G p / 2) := le_max_left _ _
  have h2 : 0 < max 1 (G p / 2) := by linarith
  constructor
  · rw [dgg, inv_mul_eq_div, le_div_iff₀ h2]
    have : max 1 (G p / 2) ≤ dG p := by
      refine max_le (one_le_dG p) ?_
      rcases le_total 0 (G p) with h | h
      · linarith [G_le_dG p]
      · linarith [one_le_dG p]
    linarith
  · rw [dgg, inv_mul_eq_div, div_le_iff₀ h2, one_mul]
    have : dG p ≤ 2 * max 1 (G p / 2) := by
      refine max_le (by linarith) ?_
      linarith [le_max_right 1 (G p / 2)]
    linarith

end EntropicTime.WeakFail.Low
