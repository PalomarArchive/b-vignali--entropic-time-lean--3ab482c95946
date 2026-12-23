module

public import Mathlib
public import EntropicTime.ThresholdRef

/-!
# The monotone function `W`
-/

@[expose] public section

open Real Set Filter Topology
open scoped ContDiff

namespace EntropicTime.Threshold

noncomputable def th (y : ℝ) : ℝ := y / √(1 + y ^ 2)
noncomputable def th1 (y : ℝ) : ℝ := 1 / (√(1 + y ^ 2) * (1 + y ^ 2))

lemma hasDerivAt_th (y : ℝ) : HasDerivAt th (th1 y) y := by
  refine ((hasDerivAt_id y).div (hasDerivAt_sqrt' y) (sqrt_pos' y).ne').congr_deriv ?_
  have h1 := (sqrt_pos' y).ne'
  have h2 := sq_sqrt' y
  have h3 : (1 + y ^ 2) ≠ 0 := by positivity
  simp only [id, one_mul, th1]
  rw [h2]
  field_simp
  linarith

lemma th_mem {y : ℝ} (hy : 0 ≤ y) : 0 ≤ th y ∧ th y ≤ 1 :=
  ⟨div_nonneg hy (sqrt_pos' y).le, (div_le_one (sqrt_pos' y)).2 (le_sqrt' hy)⟩

lemma th1_mem (y : ℝ) : 0 ≤ th1 y ∧ th1 y ≤ 1 := by
  have h1 := one_le_sqrt' y
  unfold th1
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  nlinarith [sq_nonneg y]

lemma th1_ge {y Λ : ℝ} (hy : 0 ≤ y) (hΛ : y ≤ Λ) : 1 / (1 + Λ) ^ 3 ≤ th1 y := by
  have h1 := sqrt_le' hy
  have h0 := one_le_sqrt' y
  have h2 : √(1 + y ^ 2) ≤ 1 + Λ := by linarith
  have h3 : 1 + y ^ 2 ≤ (1 + Λ) ^ 2 := by nlinarith
  unfold th1
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc _ ≤ (1 + Λ) * (1 + Λ) ^ 2 := mul_le_mul h2 h3 (by positivity) (by linarith)
    _ = _ := by ring

namespace Prof
variable {k : ℕ} (P : Prof k)

/-- The monotone function: a bounded function of `y` inside the cone, the normalized `v / r`, and the
time `u + v`. -/
noncomputable def W (K0 K1 K2 u v s : ℝ) : ℝ :=
  K2 * (th (P.y u v s) * (1 - P.β (al v s))) + K1 * (v / √(s + v ^ 2)) + K0 * (u + v)

noncomputable def Wu (K0 K2 u v s : ℝ) : ℝ :=
  K2 * (th1 (P.y u v s) * (P.A 1 0 0 u v s / S v s) * (1 - P.β (al v s))) + K0
noncomputable def Wv (K0 K1 K2 u v s : ℝ) : ℝ :=
  K2 * (th1 (P.y u v s) * ((P.y u v s + al v s / 2 * P.A 0 1 0 u v s) / v) * (1 - P.β (al v s)) -
    th (P.y u v s) * (P.β1 (al v s) * (2 * al v s / v))) + K1 * (s / (√(s + v ^ 2) * (s + v ^ 2))) + K0
noncomputable def Ws (K1 K2 u v s : ℝ) : ℝ :=
  K2 * (th1 (P.y u v s) * ((-P.y u v s + v / 2 * P.A 0 0 1 u v s) / s) * (1 - P.β (al v s)) +
    th (P.y u v s) * (P.β1 (al v s) * (al v s / s))) - K1 * (v / (2 * (√(s + v ^ 2) * (s + v ^ 2))))

/-- `s (df)♯ · ∇ψ` for a function with partial derivatives `ψu, ψv, ψs`. -/
noncomputable def tr (ψu ψv ψs u v s : ℝ) : ℝ :=
  S v s * (P.FN u v s * ψu + P.FU u v s * (v * ψv)) - 4 * P.FD u v s * (s * ψs)

variable {u v s K0 K1 K2 : ℝ}

lemma dW_u (hv : 0 < v) (hs : 0 < s) :
    HasDerivAt (fun u => P.W K0 K1 K2 u v s) (P.Wu K0 K2 u v s) u := by
  have h1 := (hasDerivAt_th (P.y u v s)).comp u (dy_u P (u := u) hv hs)
  have h2 := (((h1.mul_const (1 - P.β (al v s))).const_mul K2).add_const
    (K1 * (v / √(s + v ^ 2)))).add (((hasDerivAt_id u).add_const v).const_mul K0)
  exact h2.congr_deriv (by unfold Wu; ring)

lemma dW_v (hv : 0 < v) (hs : 0 < s) :
    HasDerivAt (fun v => P.W K0 K1 K2 u v s) (P.Wv K0 K1 K2 u v s) v := by
  have h1 := (hasDerivAt_th (P.y u v s)).comp v (dy_v P (u := u) hv hs)
  have hb : HasDerivAt (fun v => P.β (al v s)) (P.β1 (al v s) * (2 * al v s / v)) v :=
    (P.hβ _).comp v (dal_v hv)
  have h3 : HasDerivAt (fun v : ℝ => v / √(s + v ^ 2)) (s / (√(s + v ^ 2) * (s + v ^ 2))) v := by
    have h4 := ((hasDerivAt_pow 2 v).const_add s).sqrt (by positivity)
    refine ((hasDerivAt_id v).fun_div h4 (by positivity)).congr_deriv ?_
    have h5 : √(s + v ^ 2) ^ 2 = s + v ^ 2 := Real.sq_sqrt (by positivity)
    have h6 : √(s + v ^ 2) ≠ 0 := by positivity
    simp only [id, one_mul]
    rw [h5]
    field_simp
    rw [h5]
    norm_num
    ring
  have h2 := (((h1.fun_mul (hb.const_sub 1)).const_mul K2).add (h3.const_mul K1)).add
    (((hasDerivAt_id v).const_add u).const_mul K0)
  refine h2.congr_deriv ?_
  unfold Wv; simp only [Function.comp]; ring

lemma dW_s (hv : 0 < v) (hs : 0 < s) :
    HasDerivAt (fun s => P.W K0 K1 K2 u v s) (P.Ws K1 K2 u v s) s := by
  have h1 := (hasDerivAt_th (P.y u v s)).comp s (dy_s P (u := u) hv hs)
  have hb : HasDerivAt (fun s => P.β (al v s)) (P.β1 (al v s) * (-al v s / s)) s :=
    (P.hβ _).comp s (dal_s hs)
  have h3 : HasDerivAt (fun s : ℝ => v / √(s + v ^ 2))
      (-(v / (2 * (√(s + v ^ 2) * (s + v ^ 2))))) s := by
    have h4 := ((hasDerivAt_id s).add_const (v ^ 2)).sqrt (by simp; positivity)
    refine ((hasDerivAt_const s v).fun_div h4 (by simp; positivity)).congr_deriv ?_
    have h5 : √(s + v ^ 2) ^ 2 = s + v ^ 2 := Real.sq_sqrt (by positivity)
    have h6 : √(s + v ^ 2) ≠ 0 := by positivity
    simp only [id, zero_mul, zero_sub]
    rw [h5]
    field_simp
  have h2 := (((h1.fun_mul (hb.const_sub 1)).const_mul K2).add (h3.const_mul K1)).add_const
    (K0 * (u + v))
  refine h2.congr_deriv ?_
  unfold Ws; simp only [Function.comp]; ring

/-- The derivative of `W` along the field. -/
lemma tr_W (hv : 0 < v) (hs : 0 < s) :
    P.tr (P.Wu K0 K2 u v s) (P.Wv K0 K1 K2 u v s) (P.Ws K1 K2 u v s) u v s =
      K2 * ((1 - P.β (al v s)) * th1 (P.y u v s) * P.Gy u v s -
        th (P.y u v s) * (al v s * P.β1 (al v s)) * (2 * P.Ga u v s)) +
      K1 * (s * v * P.Ga u v s / (√(s + v ^ 2) * (s + v ^ 2))) +
      K0 * (S v s * P.FN u v s + 2 * s * P.FU u v s) := by
  have e1 := P.y_mul_S (u := u) hv hs
  have e2 := al_mul_S hv hs
  have e3 := S_mul_v (s := s) hv
  have hS := (S_pos hv hs).ne'
  have hR : √(s + v ^ 2) ≠ 0 := by positivity
  have hR2 : s + v ^ 2 ≠ 0 := by positivity
  unfold tr Wu Wv Ws Gy Ga
  rw [← e1]
  have e4 : v * P.A 0 1 0 u v s = al v s * S v s / 2 * P.A 0 1 0 u v s := by rw [e2]; ring
  rw [e4]
  have e5 : K0 * (S v s * P.FN u v s + 2 * s * P.FU u v s) =
      K0 * (S v s * P.FN u v s + S v s * v * P.FU u v s) := by rw [e3]
  rw [e5]
  generalize P.β1 (al v s) = b1
  generalize P.β (al v s) = b0
  generalize al v s = al
  generalize S v s = S at *
  generalize √(s + v ^ 2) = R at *
  generalize s + v ^ 2 = R2 at *
  field_simp
  ring

lemma K1_ge (hv : 0 < v) (hs : 0 < s) (ha : al v s ≤ P.Λ) : v / (2 * (1 + P.Λ) ^ 2) ≤
    s * v * P.Ga u v s / (√(s + v ^ 2) * (s + v ^ 2)) := by
  have hΛ := P.hΛ
  obtain ⟨g1, -⟩ := P.Ga_mem (u := u) hv hs
  have hvR : v ≤ √(s + v ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hR2 : √(s + v ^ 2) ^ 2 = s + v ^ 2 := Real.sq_sqrt (by positivity)
  have hvs : s + v ^ 2 ≤ s * (1 + P.Λ) := by
    have : v ^ 2 ≤ P.Λ * s := by
      unfold al at ha; rwa [div_le_iff₀ hs] at ha
    linarith
  have h2 : s ^ 2 ≤ s * v * P.Ga u v s := by
    have := mul_le_mul_of_nonneg_left g1 (show 0 ≤ s * v by positivity)
    have e := S_mul_v (s := s) hv
    have e' : s * v * (S v s / 2) = s ^ 2 := by linear_combination (s / 2) * e
    linarith
  have h3 : v * (√(s + v ^ 2) * (s + v ^ 2)) ≤ s ^ 2 * (1 + P.Λ) ^ 2 := by
    calc _ ≤ √(s + v ^ 2) * (√(s + v ^ 2) * (s + v ^ 2)) :=
          mul_le_mul_of_nonneg_right hvR (by positivity)
      _ = (s + v ^ 2) ^ 2 := by rw [← mul_assoc, ← pow_two, hR2]; ring
      _ ≤ (s * (1 + P.Λ)) ^ 2 := by gcongr
      _ = _ := by ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (1 + P.Λ) ^ 2 by positivity)
  have h5 : 0 ≤ s ^ 2 * (1 + P.Λ) ^ 2 := by positivity
  linarith

lemma K2_ring (hv : 0 < v) (hs : 0 < s) :
    th (P.y u v s) * (al v s * P.β1 (al v s)) * (2 * P.Ga u v s) ≤
      if al v s ≤ P.Λ then v else 0 := by
  have ha0 := al_pos hv hs
  have hS := S_pos hv hs
  obtain ⟨g1, g2⟩ := P.Ga_mem (u := u) hv hs
  have ht := th_mem (P.y_nonneg (u := u) hv hs)
  have hβ1 := P.hβ_slow _ ha0
  have hV0 : 0 ≤ (if al v s ≤ P.Λ then v else 0) := by split_ifs <;> linarith
  by_cases ha : al v s ≤ 1
  · rw [(P.hβ_zero _ (abs_le.2 ⟨by linarith, ha⟩)).2.1]; simpa using hV0
  push Not at ha
  by_cases ha' : P.Λ ≤ al v s
  · rw [(P.hβ_one _ ha').2.1]; simpa using hV0
  push Not at ha'
  rw [ite_eq_left ha'.le]
  have e := al_mul_S hv hs
  have h1 : S v s ≤ 2 * v := by nlinarith
  calc _ ≤ 1 * (1 / 10 ^ 8) * (2 * (20 * S v s)) := by
        refine mul_le_mul (mul_le_mul ht.2 hβ1.2 hβ1.1 (by norm_num)) (by linarith)
          (by linarith) (by norm_num)
    _ ≤ v := by linarith

lemma K2_core (hv : 0 < v) (hs : 0 < s) :
    2 / 5 * (1 / (1 + P.Λ) ^ 3) *
        (if al v s ≤ 1 ∧ P.y u v s ≤ P.Λ then P.A 0 0 0 u v s else 0) -
      ((if al v s ≤ P.Λ then v else 0) + s) ≤
    (1 - P.β (al v s)) * th1 (P.y u v s) * P.Gy u v s := by
  have hΛ := P.hΛ
  have ha0 := al_pos hv hs
  have hy0 := P.y_nonneg (u := u) hv hs
  have hA := P.A_nonneg u v s
  have h0 := P.hβ_mem (al v s)
  have hG := P.Gy_ge (u := u) hv hs
  have ht1 := th1_mem (P.y u v s)
  by_cases ha' : P.Λ ≤ al v s
  · rw [(P.hβ_one _ ha').1, ite_eq_right (by rintro ⟨h, -⟩; linarith)]
    have : 0 ≤ (if al v s ≤ P.Λ then v else 0) := by split_ifs <;> linarith
    simp only [mul_zero, sub_self, zero_mul, zero_sub]
    linarith
  push Not at ha'
  rw [ite_eq_left (c := al v s ≤ P.Λ) ha'.le]
  set χ := (1 - P.β (al v s)) * th1 (P.y u v s) with hχ
  have hχ0 : 0 ≤ χ := mul_nonneg (by linarith [h0.2]) ht1.1
  have hχ1 : χ ≤ 1 := by
    calc χ ≤ 1 * 1 := mul_le_mul (by linarith [h0.1]) ht1.2 ht1.1 (by norm_num)
      _ = 1 := one_mul 1
  have h1 := mul_le_mul_of_nonneg_left hG hχ0
  have h2 : 1 / (1 + P.Λ) ^ 3 *
      (if al v s ≤ 1 ∧ P.y u v s ≤ P.Λ then P.A 0 0 0 u v s else 0) ≤ χ * P.A 0 0 0 u v s := by
    by_cases hq : al v s ≤ 1 ∧ P.y u v s ≤ P.Λ
    · rw [ite_eq_left hq]
      refine mul_le_mul_of_nonneg_right ?_ hA
      rw [hχ, (P.hβ_zero _ (abs_le.2 ⟨by linarith, hq.1⟩)).1]
      simpa using th1_ge hy0 hq.2
    · rw [ite_eq_right hq, mul_zero]; positivity
  have h3 : χ * (v + s) ≤ 1 * (v + s) := mul_le_mul_of_nonneg_right hχ1 (by linarith)
  linarith

/-- **The monotone function controls the basic terms.** -/
theorem W_control {C : ℝ} (hC : 0 ≤ C) : ∃ K0 K1 K2 : ℝ, 0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2 ∧
    ∀ u v s, 0 < v → 0 < s →
      C * (s + S v s * P.FN u v s + (if al v s ≤ P.Λ then v else 0) +
        if al v s ≤ 1 ∧ P.y u v s ≤ P.Λ then P.A 0 0 0 u v s else 0) ≤
      P.tr (P.Wu K0 K2 u v s) (P.Wv K0 K1 K2 u v s) (P.Ws K1 K2 u v s) u v s := by
  have hΛ := P.hΛ
  set K2 := C * (5 / 2) * (1 + P.Λ) ^ 3 with hK2
  have hK20 : 0 ≤ K2 := by positivity
  set K1 := 2 * (C + 2 * K2) * (1 + P.Λ) ^ 2 with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨C + K2, K1, K2, by positivity, hK10, hK20, fun u v s hv hs => ?_⟩
  rw [P.tr_W hv hs]
  have hS := S_pos hv hs
  obtain ⟨g1, g2⟩ := P.Ga_mem (u := u) hv hs
  obtain ⟨-, c2, -⟩ := P.cone (u := u) hv hs
  have hU := abs_le.1 (P.FU_mem (u := u) hv hs)
  have hGa0 : 0 ≤ P.Ga u v s := by linarith
  -- the `K0` term
  have k0 : (C + K2) * (S v s * P.FN u v s + s) ≤
      (C + K2) * (S v s * P.FN u v s + 2 * s * P.FU u v s) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  have k0' : 0 ≤ K2 * (S v s * P.FN u v s) := mul_nonneg hK20 (by linarith)
  have r1 := P.K2_ring (u := u) hv hs
  have r2 := P.K2_core (u := u) hv hs
  -- the `K1` term
  have k1 : (C + 2 * K2) * (if al v s ≤ P.Λ then v else 0) ≤
      K1 * (s * v * P.Ga u v s / (√(s + v ^ 2) * (s + v ^ 2))) := by
    by_cases ha : al v s ≤ P.Λ
    · rw [ite_eq_left ha]
      have h2 := mul_le_mul_of_nonneg_left (P.K1_ge (u := u) hv hs ha) hK10
      have h3 : K1 * (v / (2 * (1 + P.Λ) ^ 2)) = (C + 2 * K2) * v := by
        rw [hK1]; field_simp
      rwa [h3] at h2
    · rw [ite_eq_right ha, mul_zero]; positivity
  generalize (if al v s ≤ P.Λ then v else 0) = V at *
  generalize (if al v s ≤ 1 ∧ P.y u v s ≤ P.Λ then P.A 0 0 0 u v s else 0) = Q at *
  generalize s * v * P.Ga u v s / (√(s + v ^ 2) * (s + v ^ 2)) = X at *
  generalize th (P.y u v s) * (al v s * P.β1 (al v s)) * (2 * P.Ga u v s) = Y at *
  generalize (1 - P.β (al v s)) * th1 (P.y u v s) * P.Gy u v s = Z at *
  have a3 : K2 * (2 / 5 * (1 / (1 + P.Λ) ^ 3) * Q) = C * Q := by rw [hK2]; field_simp
  have a4 := mul_le_mul_of_nonneg_left r1 hK20
  have a5 := mul_le_mul_of_nonneg_left r2 hK20
  rw [mul_sub, a3] at a5
  linarith

/-- `W` is bounded when `u + v` is. -/
lemma W_abs (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2) (hv : 0 < v) (hs : 0 < s)
    (huv : |u + v| ≤ 1) : |P.W K0 K1 K2 u v s| ≤ K0 + K1 + K2 := by
  have ht := th_mem (P.y_nonneg (u := u) hv hs)
  have hb := P.hβ_mem (al v s)
  have h3 : v / √(s + v ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have h4 : 0 ≤ v / √(s + v ^ 2) := by positivity
  have h5 : |th (P.y u v s) * (1 - P.β (al v s))| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg ht.1 (by linarith [hb.2]))]
    nlinarith [ht.1, ht.2, hb.1, hb.2]
  unfold W
  refine (abs_add_le _ _).trans ?_
  have a3 : |K0 * (u + v)| ≤ K0 := by
    rw [abs_mul, abs_of_nonneg h0]; nlinarith
  have a2 : |K1 * (v / √(s + v ^ 2))| ≤ K1 := by
    rw [abs_mul, abs_of_nonneg h1, abs_of_nonneg h4]; nlinarith
  have a1 : |K2 * (th (P.y u v s) * (1 - P.β (al v s)))| ≤ K2 := by
    rw [abs_mul, abs_of_nonneg h2]; nlinarith
  have := abs_add_le (K2 * (th (P.y u v s) * (1 - P.β (al v s)))) (K1 * (v / √(s + v ^ 2)))
  linarith

end Prof
end EntropicTime.Threshold
