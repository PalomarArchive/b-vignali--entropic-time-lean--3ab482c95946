module

public import Mathlib
public import EntropicTime.Threshold

/-!
# The function of the example and its gradient

In the light-cone variables `u, v` and `s = |z|²`, for `v > 0`. The derivatives are given in the
logarithmic variables `ln v` and `ln s`.
-/

@[expose] public section

open Real Set Filter Topology
open scoped ContDiff

namespace EntropicTime.Threshold

/-! ### The core profile -/

/-- The core profile `y (d - F₀ y)`, with `d = 1/8` and `F₀ y = d y / (1 + √(1 + y²))`. -/
noncomputable def e0 (y : ℝ) : ℝ := (1 + y - √(1 + y ^ 2)) / 8
noncomputable def e1 (y : ℝ) : ℝ := (1 - y / √(1 + y ^ 2)) / 8
noncomputable def e2 (y : ℝ) : ℝ := -(1 / (√(1 + y ^ 2) * (1 + y ^ 2))) / 8
/-- `w0 = e0 - y e0'`. -/
noncomputable def w0 (y : ℝ) : ℝ := (1 - 1 / √(1 + y ^ 2)) / 8

lemma sqrt_pos' (y : ℝ) : 0 < √(1 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
lemma sq_sqrt' (y : ℝ) : √(1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)

lemma hasDerivAt_sqrt' (y : ℝ) : HasDerivAt (fun y : ℝ => √(1 + y ^ 2)) (y / √(1 + y ^ 2)) y := by
  have h := ((hasDerivAt_pow 2 y).const_add 1).sqrt (by positivity)
  refine h.congr_deriv ?_
  have := (sqrt_pos' y).ne'
  field_simp
  norm_num

lemma hasDerivAt_e0 (y : ℝ) : HasDerivAt e0 (e1 y) y :=
  ((((hasDerivAt_id y).const_add 1).sub (hasDerivAt_sqrt' y)).div_const 8)

lemma hasDerivAt_e1 (y : ℝ) : HasDerivAt e1 (e2 y) y := by
  have h := (((hasDerivAt_id y).div (hasDerivAt_sqrt' y) (sqrt_pos' y).ne').const_sub 1).div_const 8
  refine h.congr_deriv ?_
  have h1 := (sqrt_pos' y).ne'
  have h2 := sq_sqrt' y
  have h3 : (1 + y ^ 2) ≠ 0 := by positivity
  simp only [id, one_mul, e2]
  rw [h2]
  field_simp
  linarith

lemma w0_eq (y : ℝ) : w0 y = e0 y - y * e1 y := by
  have h1 := (sqrt_pos' y).ne'
  have h2 := sq_sqrt' y
  simp only [w0, e0, e1]
  field_simp
  linarith

lemma hasDerivAt_w0 (y : ℝ) : HasDerivAt w0 (-(y * e2 y)) y := by
  have h : HasDerivAt (fun y => e0 y - y * e1 y) (e1 y - (1 * e1 y + y * e2 y)) y :=
    (hasDerivAt_e0 y).sub ((hasDerivAt_id y).mul (hasDerivAt_e1 y))
  rw [show w0 = fun y => e0 y - y * e1 y from funext w0_eq]
  exact h.congr_deriv (by ring)

lemma contDiff_e0 : ContDiff ℝ ∞ e0 := by
  unfold e0
  have : ContDiff ℝ ∞ fun y : ℝ => √(1 + y ^ 2) :=
    (by fun_prop : ContDiff ℝ ∞ fun y : ℝ => 1 + y ^ 2).sqrt fun y => by positivity
  fun_prop

namespace Prof
variable {k : ℕ} (P : Prof k)

/-! ### The variables -/

/-- The amplitude and its derivatives. -/
def A (i j l : ℕ) (u v s : ℝ) : ℝ := P.ε * P.a i u * P.a j v * P.a l s

/-- `S = 2 r² / v`, `y = A v / (2 r²)`, `α = v² / r²` and the phase `τ = ln r - V ln v`. -/
noncomputable def S (v s : ℝ) : ℝ := 2 * s / v
noncomputable def y (u v s : ℝ) : ℝ := P.A 0 0 0 u v s * v / (2 * s)
noncomputable def al (v s : ℝ) : ℝ := v ^ 2 / s
noncomputable def ta (v s : ℝ) : ℝ := log s / 2 - P.V * log v
noncomputable def p0 (u v s : ℝ) : ℝ := 1 + P.A 1 0 0 u v s / 8

/-- The profile across the layer, as a function of `y`, `p₀` and the phase. -/
noncomputable def eh (y p t : ℝ) : ℝ := (1 - P.β y) * e0 y + P.β y * p * P.b t
noncomputable def ehy (y p t : ℝ) : ℝ := (1 - P.β y) * e1 y + P.β1 y * (p * P.b t - e0 y)
/-- `Eh = eh - y ∂_y eh`. -/
noncomputable def Eh (y p t : ℝ) : ℝ :=
  (1 - P.β y) * w0 y + P.β y * p * P.b t + y * P.β1 y * (e0 y - p * P.b t)

/-- The value of the function above the null line. -/
noncomputable def fp (u v s : ℝ) : ℝ :=
  u + v + P.A 0 0 0 u v s / 8 - (1 - P.β (al v s)) * S v s * P.eh (P.y u v s) (P.p0 u v s) (P.ta v s)

noncomputable def Mm (u v s : ℝ) : ℝ :=
  (1 - P.β (al v s)) * (P.Eh (P.y u v s) (P.p0 u v s) (P.ta v s) -
    P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * (al v s / 2 * P.A 0 1 0 u v s) +
    P.β (P.y u v s) * (P.V * P.p0 u v s * P.b1 (P.ta v s) - P.b (P.ta v s) * (v * P.A 1 1 0 u v s / 8)))
  + 2 * (al v s * P.β1 (al v s)) * P.eh (P.y u v s) (P.p0 u v s) (P.ta v s)

noncomputable def Pp (u v s : ℝ) : ℝ :=
  (1 - P.β (al v s)) * (P.Eh (P.y u v s) (P.p0 u v s) (P.ta v s) +
    P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * (v / 2 * P.A 0 0 1 u v s) +
    P.β (P.y u v s) * (P.p0 u v s * P.b1 (P.ta v s) / 2 + P.b (P.ta v s) * (s * P.A 1 0 1 u v s / 8)))
  + (al v s * P.β1 (al v s)) * P.eh (P.y u v s) (P.p0 u v s) (P.ta v s)

/-- `∂ᵤ f`, `v ∂ᵥ f` and `s ∂ₛ f`. -/
noncomputable def FU (u v s : ℝ) : ℝ :=
  P.p0 u v s - (1 - P.β (al v s)) * (P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * P.A 1 0 0 u v s +
    P.β (P.y u v s) * S v s * P.b (P.ta v s) * P.A 2 0 0 u v s / 8)
noncomputable def FN (u v s : ℝ) : ℝ := v + v * P.A 0 1 0 u v s / 8 + S v s * P.Mm u v s
noncomputable def FD (u v s : ℝ) : ℝ := s * P.A 0 0 1 u v s / 8 - S v s * P.Pp u v s

/-! ### Derivatives of the variables along the coordinate lines -/
variable {u v s : ℝ}

lemma dA_u (i j l : ℕ) : HasDerivAt (fun u => P.A i j l u v s) (P.A (i + 1) j l u v s) u := by
  unfold A
  exact (((P.ha i u).const_mul P.ε).mul_const _).mul_const _

lemma dA_v (i j l : ℕ) : HasDerivAt (fun v => P.A i j l u v s) (P.A i (j + 1) l u v s) v := by
  unfold A
  exact ((P.ha j v).const_mul (P.ε * P.a i u)).mul_const _

lemma dA_s (i j l : ℕ) : HasDerivAt (fun s => P.A i j l u v s) (P.A i j (l + 1) u v s) s := by
  unfold A
  exact (P.ha l s).const_mul (P.ε * P.a i u * P.a j v)

lemma dS_v (hv : 0 < v) : HasDerivAt (fun v => S v s) (-S v s / v) v := by
  unfold S
  refine ((hasDerivAt_const v (2 * s)).fun_div (hasDerivAt_id v) hv.ne').congr_deriv ?_
  simp only [id]; field_simp; ring

lemma dS_s (hs : 0 < s) : HasDerivAt (fun s => S v s) (S v s / s) s := by
  unfold S
  refine (((hasDerivAt_id s).const_mul 2).div_const v).congr_deriv ?_
  field_simp

lemma dal_v (_hv : 0 < v) : HasDerivAt (fun v => al v s) (2 * al v s / v) v := by
  unfold al
  refine ((hasDerivAt_pow 2 v).div_const s).congr_deriv ?_
  field_simp; norm_num

lemma dal_s (hs : 0 < s) : HasDerivAt (fun s => al v s) (-al v s / s) s := by
  unfold al
  refine ((hasDerivAt_const s (v ^ 2)).fun_div (hasDerivAt_id s) hs.ne').congr_deriv ?_
  simp only [id]; field_simp; ring

lemma dta_v (hv : 0 < v) : HasDerivAt (fun v => P.ta v s) (-P.V / v) v := by
  unfold ta
  exact (((hasDerivAt_log hv.ne').const_mul P.V).const_sub _).congr_deriv (by ring)

lemma dta_s (hs : 0 < s) : HasDerivAt (fun s => P.ta v s) (1 / 2 / s) s := by
  unfold ta
  exact (((hasDerivAt_log hs.ne').div_const 2).sub_const _).congr_deriv (by ring)

lemma dy_u (hv : 0 < v) (hs : 0 < s) :
    HasDerivAt (fun u => P.y u v s) (P.A 1 0 0 u v s / S v s) u := by
  unfold y S
  refine (((dA_u P 0 0 0).mul_const v).div_const (2 * s)).congr_deriv ?_
  field_simp

lemma dy_v (hv : 0 < v) (hs : 0 < s) : HasDerivAt (fun v => P.y u v s)
    ((P.y u v s + al v s / 2 * P.A 0 1 0 u v s) / v) v := by
  unfold y al
  refine (((dA_v P 0 0 0).mul (hasDerivAt_id v)).div_const (2 * s)).congr_deriv ?_
  simp only [id]; field_simp; ring

lemma dy_s (hv : 0 < v) (hs : 0 < s) : HasDerivAt (fun s => P.y u v s)
    ((-P.y u v s + v / 2 * P.A 0 0 1 u v s) / s) s := by
  unfold y
  refine (((dA_s P 0 0 0).mul_const v).fun_div ((hasDerivAt_id s).const_mul 2)
    (by simpa using hs.ne')).congr_deriv ?_
  simp only [id]; field_simp; ring

lemma dp0_u : HasDerivAt (fun u => P.p0 u v s) (P.A 2 0 0 u v s / 8) u := by
  unfold p0; exact ((dA_u P 1 0 0).div_const 8).const_add 1
lemma dp0_v : HasDerivAt (fun v => P.p0 u v s) (P.A 1 1 0 u v s / 8) v := by
  unfold p0; exact ((dA_v P 1 0 0).div_const 8).const_add 1
lemma dp0_s : HasDerivAt (fun s => P.p0 u v s) (P.A 1 0 1 u v s / 8) s := by
  unfold p0; exact ((dA_s P 1 0 0).div_const 8).const_add 1

/-- The chain rule for the profile across the layer. -/
lemma deh {Y Q T : ℝ → ℝ} {Y' Q' T' t : ℝ} (hY : HasDerivAt Y Y' t) (hQ : HasDerivAt Q Q' t)
    (hT : HasDerivAt T T' t) : HasDerivAt (fun t => P.eh (Y t) (Q t) (T t))
      (P.ehy (Y t) (Q t) (T t) * Y' + P.β (Y t) * (Q' * P.b (T t) + Q t * P.b1 (T t) * T')) t := by
  unfold eh ehy
  have h1 : HasDerivAt (fun t => P.β (Y t)) (P.β1 (Y t) * Y') t := (P.hβ (Y t)).comp t hY
  have h2 : HasDerivAt (fun t => e0 (Y t)) (e1 (Y t) * Y') t := (hasDerivAt_e0 (Y t)).comp t hY
  have h3 : HasDerivAt (fun t => P.b (T t)) (P.b1 (T t) * T') t := (P.hb (T t)).comp t hT
  exact (((h1.const_sub 1).fun_mul h2).fun_add ((h1.fun_mul hQ).fun_mul h3)).congr_deriv (by ring)

/-- `∂ᵤ f`. -/
theorem dfp_u (hv : 0 < v) (hs : 0 < s) :
    HasDerivAt (fun u => P.fp u v s) (P.FU u v s) u := by
  have h := deh P (dy_u P (u := u) hv hs) (dp0_u P (u := u) (v := v) (s := s)) (hasDerivAt_const u (P.ta v s))
  have h1 := ((((hasDerivAt_id u).add_const v).add ((dA_u P (u := u) (v := v) (s := s)
    0 0 0).div_const 8))).sub (h.const_mul ((1 - P.β (al v s)) * S v s))
  refine h1.congr_deriv ?_
  have hS : S v s ≠ 0 := by unfold S; positivity
  simp only [FU, p0]
  field_simp
  ring

/-- `v ∂ᵥ f`. -/
theorem dfp_v (hv : 0 < v) (hs : 0 < s) :
    HasDerivAt (fun v => P.fp u v s) (P.FN u v s / v) v := by
  have h := deh P (dy_v P (u := u) hv hs) (dp0_v P (u := u) (v := v) (s := s)) (dta_v P (s := s) hv)
  have hb : HasDerivAt (fun v => P.β (al v s)) (P.β1 (al v s) * (2 * al v s / v)) v :=
    (P.hβ _).comp v (dal_v hv)
  have h1 := ((((hasDerivAt_id v).const_add u).add ((dA_v P (u := u) (v := v) (s := s)
    0 0 0).div_const 8))).sub (((hb.const_sub 1).fun_mul (dS_v (s := s) hv)).fun_mul h)
  refine h1.congr_deriv ?_
  simp only [FN, Mm, Eh, w0_eq, eh, ehy]
  field_simp
  ring

/-- `s ∂ₛ f`. -/
theorem dfp_s (hv : 0 < v) (hs : 0 < s) :
    HasDerivAt (fun s => P.fp u v s) (P.FD u v s / s) s := by
  have h := deh P (dy_s P (u := u) hv hs) (dp0_s P (u := u) (v := v) (s := s)) (dta_s P (v := v) hs)
  have hb : HasDerivAt (fun s => P.β (al v s)) (P.β1 (al v s) * (-al v s / s)) s :=
    (P.hβ _).comp s (dal_s hs)
  have h1 := (((dA_s P (u := u) (v := v) (s := s)
    0 0 0).div_const 8).const_add (u + v)).sub (((hb.const_sub 1).fun_mul (dS_s (v := v) hs)).fun_mul h)
  refine h1.congr_deriv ?_
  simp only [FD, Pp, Eh, w0_eq, eh, ehy]
  field_simp
  ring

end Prof
end EntropicTime.Threshold
