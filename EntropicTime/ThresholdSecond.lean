module

public import Mathlib
public import EntropicTime.ThresholdW

/-!
# Second derivatives and the divergence of the reference current

`Er` is `s div (gg (df)♯) / gg`. All derivatives are explicit.
-/

@[expose] public section

open Real Set Filter Topology
open scoped ContDiff

namespace EntropicTime.Threshold
namespace Prof
variable {k : ℕ} (P : Prof k)

/-- The `y`-derivatives of `Eh` and `ehy`. -/
noncomputable def Ehy (y p t : ℝ) : ℝ := P.β1 y * (p * P.b t - w0 y) - (1 - P.β y) * (y * e2 y) +
  (P.β1 y + y * P.β2 y) * (e0 y - p * P.b t) + y * P.β1 y * e1 y
noncomputable def ehyy (y p t : ℝ) : ℝ :=
  (1 - P.β y) * e2 y - 2 * (P.β1 y * e1 y) + P.β2 y * (p * P.b t - e0 y)

lemma dEh {Y Q T : ℝ → ℝ} {Y' Q' T' t : ℝ} (hY : HasDerivAt Y Y' t) (hQ : HasDerivAt Q Q' t)
    (hT : HasDerivAt T T' t) : HasDerivAt (fun t => P.Eh (Y t) (Q t) (T t))
      (P.Ehy (Y t) (Q t) (T t) * Y' + (P.β (Y t) - Y t * P.β1 (Y t)) *
        (Q' * P.b (T t) + Q t * P.b1 (T t) * T')) t := by
  unfold Eh Ehy
  have h1 : HasDerivAt (fun t => P.β (Y t)) (P.β1 (Y t) * Y') t := (P.hβ (Y t)).comp t hY
  have h1' : HasDerivAt (fun t => P.β1 (Y t)) (P.β2 (Y t) * Y') t := (P.hβ1 (Y t)).comp t hY
  have h2 : HasDerivAt (fun t => e0 (Y t)) (e1 (Y t) * Y') t := (hasDerivAt_e0 (Y t)).comp t hY
  have h2' : HasDerivAt (fun t => w0 (Y t)) (-(Y t * e2 (Y t)) * Y') t :=
    (hasDerivAt_w0 (Y t)).comp t hY
  have h3 : HasDerivAt (fun t => P.b (T t)) (P.b1 (T t) * T') t := (P.hb (T t)).comp t hT
  exact ((((h1.const_sub 1).fun_mul h2').fun_add ((h1.fun_mul hQ).fun_mul h3)).fun_add
    ((hY.fun_mul h1').fun_mul (h2.fun_sub (hQ.fun_mul h3)))).congr_deriv (by ring)

lemma dehy {Y Q T : ℝ → ℝ} {Y' Q' T' t : ℝ} (hY : HasDerivAt Y Y' t) (hQ : HasDerivAt Q Q' t)
    (hT : HasDerivAt T T' t) : HasDerivAt (fun t => P.ehy (Y t) (Q t) (T t))
      (P.ehyy (Y t) (Q t) (T t) * Y' + P.β1 (Y t) * (Q' * P.b (T t) + Q t * P.b1 (T t) * T')) t := by
  unfold ehy ehyy
  have h1 : HasDerivAt (fun t => P.β (Y t)) (P.β1 (Y t) * Y') t := (P.hβ (Y t)).comp t hY
  have h1' : HasDerivAt (fun t => P.β1 (Y t)) (P.β2 (Y t) * Y') t := (P.hβ1 (Y t)).comp t hY
  have h2 : HasDerivAt (fun t => e0 (Y t)) (e1 (Y t) * Y') t := (hasDerivAt_e0 (Y t)).comp t hY
  have h2' : HasDerivAt (fun t => e1 (Y t)) (e2 (Y t) * Y') t := (hasDerivAt_e1 (Y t)).comp t hY
  have h3 : HasDerivAt (fun t => P.b (T t)) (P.b1 (T t) * T') t := (P.hb (T t)).comp t hT
  exact (((h1.const_sub 1).fun_mul h2').fun_add
    (h1'.fun_mul ((hQ.fun_mul h3).fun_sub h2))).congr_deriv (by ring)

/-- `S²` times the `u`-derivative of `Mm`. -/
noncomputable def Mu2 (u v s : ℝ) : ℝ :=
  (1 - P.β (al v s)) * (S v s * P.Ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * P.A 1 0 0 u v s +
    S v s * S v s * (P.β (P.y u v s) - P.y u v s * P.β1 (P.y u v s)) *
      (P.A 2 0 0 u v s / 8 * P.b (P.ta v s)) -
    v * ((P.ehyy (P.y u v s) (P.p0 u v s) (P.ta v s) * P.A 1 0 0 u v s +
      S v s * P.β1 (P.y u v s) * (P.A 2 0 0 u v s / 8 * P.b (P.ta v s))) * P.A 0 1 0 u v s) -
    s * (2 * (P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * P.A 1 1 0 u v s)) +
    S v s * P.β1 (P.y u v s) * (P.A 1 0 0 u v s *
      (P.V * P.p0 u v s * P.b1 (P.ta v s) - P.b (P.ta v s) * (v * P.A 1 1 0 u v s / 8))) +
    S v s * S v s * P.β (P.y u v s) * (P.V * (P.A 2 0 0 u v s / 8) * P.b1 (P.ta v s) -
      P.b (P.ta v s) * (v * P.A 2 1 0 u v s / 8))) +
  (v * (4 * P.β1 (al v s) * (P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * P.A 1 0 0 u v s)) +
    S v s * S v s * P.β (P.y u v s) * (2 * (al v s * P.β1 (al v s)) *
      (P.A 2 0 0 u v s / 8 * P.b (P.ta v s))))

/-- `s ∂ₛ` of the bracket of `Pp` and of `eh`. -/
noncomputable def ehd (u v s : ℝ) : ℝ :=
  P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * (-P.y u v s + v / 2 * P.A 0 0 1 u v s) +
    P.β (P.y u v s) * (s * P.A 1 0 1 u v s / 8 * P.b (P.ta v s) +
      P.p0 u v s * P.b1 (P.ta v s) / 2)
noncomputable def Xx (u v s : ℝ) : ℝ :=
  P.Eh (P.y u v s) (P.p0 u v s) (P.ta v s) +
    P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * (v / 2 * P.A 0 0 1 u v s) +
    P.β (P.y u v s) * (P.p0 u v s * P.b1 (P.ta v s) / 2 + P.b (P.ta v s) * (s * P.A 1 0 1 u v s / 8))
noncomputable def Xd (u v s : ℝ) : ℝ :=
  P.Ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * (-P.y u v s + v / 2 * P.A 0 0 1 u v s) +
    (P.β (P.y u v s) - P.y u v s * P.β1 (P.y u v s)) * (s * P.A 1 0 1 u v s / 8 * P.b (P.ta v s) +
      P.p0 u v s * P.b1 (P.ta v s) / 2) +
    (P.ehyy (P.y u v s) (P.p0 u v s) (P.ta v s) * (-P.y u v s + v / 2 * P.A 0 0 1 u v s) +
      P.β1 (P.y u v s) * (s * P.A 1 0 1 u v s / 8 * P.b (P.ta v s) +
        P.p0 u v s * P.b1 (P.ta v s) / 2)) * (v / 2 * P.A 0 0 1 u v s) +
    P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * (v / 2 * (s * P.A 0 0 2 u v s)) +
    P.β1 (P.y u v s) * (-P.y u v s + v / 2 * P.A 0 0 1 u v s) *
      (P.p0 u v s * P.b1 (P.ta v s) / 2 + P.b (P.ta v s) * (s * P.A 1 0 1 u v s / 8)) +
    P.β (P.y u v s) * (s * P.A 1 0 1 u v s / 8 * P.b1 (P.ta v s) / 2 +
      P.p0 u v s * P.b2 (P.ta v s) / 4 + P.b1 (P.ta v s) / 2 * (s * P.A 1 0 1 u v s / 8) +
      P.b (P.ta v s) * (s * P.A 1 0 1 u v s / 8 + s ^ 2 * P.A 1 0 2 u v s / 8))
noncomputable def Pd (u v s : ℝ) : ℝ :=
  al v s * P.β1 (al v s) * P.Xx u v s + (1 - P.β (al v s)) * P.Xd u v s -
    (al v s * P.β1 (al v s) + al v s ^ 2 * P.β2 (al v s)) *
      P.eh (P.y u v s) (P.p0 u v s) (P.ta v s) + al v s * P.β1 (al v s) * P.ehd u v s

lemma Pp_eq (u v s : ℝ) : P.Pp u v s = (1 - P.β (al v s)) * P.Xx u v s +
    al v s * P.β1 (al v s) * P.eh (P.y u v s) (P.p0 u v s) (P.ta v s) := rfl

variable {u v s : ℝ}

/-- `∂ᵤ (v ∂ᵥ f)`. -/
lemma dFN_u (hv : 0 < v) (hs : 0 < s) : HasDerivAt (fun u => P.FN u v s)
    (v * P.A 1 1 0 u v s / 8 + P.Mu2 u v s / S v s) u := by
  have hy := dy_u P (u := u) hv hs
  have hp := dp0_u P (u := u) (v := v) (s := s)
  have ht := hasDerivAt_const u (P.ta v s)
  have h1 := P.dEh hy hp ht
  have h2 := P.dehy hy hp ht
  have h3 := P.deh hy hp ht
  have h4 : HasDerivAt (fun u => P.β (P.y u v s)) (P.β1 (P.y u v s) * (P.A 1 0 0 u v s / S v s)) u :=
    (P.hβ _).comp u hy
  have h5 := (((h1.fun_sub (h2.fun_mul ((dA_u P (u := u) (v := v) (s := s) 0 1 0).const_mul
    (al v s / 2)))).fun_add (h4.fun_mul (((hp.const_mul P.V).mul_const (P.b1 (P.ta v s))).fun_sub
      ((((dA_u P (u := u) (v := v) (s := s) 1 1 0).const_mul v).div_const 8).const_mul
        (P.b (P.ta v s)))))).const_mul (1 - P.β (al v s))).fun_add
    (h3.const_mul (2 * (al v s * P.β1 (al v s))))
  have h6 := ((((dA_u P (u := u) (v := v) (s := s) 0 1 0).const_mul v).div_const 8).const_add
    v).fun_add (h5.const_mul (S v s))
  refine h6.congr_deriv ?_
  have hS := (S_pos hv hs).ne'
  have e2 := al_mul_S hv hs
  have e3 := S_mul_v (s := s) hv
  have e4 : v = al v s * S v s / 2 := by rw [e2]; ring
  have e5 : s = S v s * v / 2 := by rw [e3]; ring
  simp only [Nat.reduceAdd, mul_zero, add_zero] at *
  refine congrArg₂ (· + ·) rfl ?_
  rw [eq_div_iff hS]
  unfold Mu2
  obtain ⟨q, hq⟩ : ∃ q, q = P.A 1 0 0 u v s / S v s := ⟨_, rfl⟩
  have hq' : P.A 1 0 0 u v s = q * S v s := by rw [hq]; field_simp
  rw [← hq, hq']
  generalize P.Ehy (P.y u v s) (P.p0 u v s) (P.ta v s) = X1
  generalize P.ehyy (P.y u v s) (P.p0 u v s) (P.ta v s) = X2
  generalize P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) = X3
  generalize P.β1 (al v s) = X4
  generalize P.β (al v s) = X5
  generalize P.β1 (P.y u v s) = X6
  generalize P.β (P.y u v s) = X7
  generalize P.A 0 1 0 u v s = X8
  generalize P.A 1 1 0 u v s = X9
  generalize P.A 2 1 0 u v s = X10
  generalize P.A 2 0 0 u v s = X11
  generalize P.b1 (P.ta v s) = X12
  generalize P.b (P.ta v s) = X13
  generalize P.p0 u v s = X14
  generalize P.y u v s = X15
  generalize al v s = a at *
  generalize S v s = S at *
  subst e5
  subst e4
  ring

/-- `s ∂ₛ (s ∂ₛ f)`. -/
lemma dFD_s (hv : 0 < v) (hs : 0 < s) : HasDerivAt (fun s => P.FD u v s)
    (((s * P.A 0 0 1 u v s + s ^ 2 * P.A 0 0 2 u v s) / 8 - S v s * P.Pp u v s -
      S v s * P.Pd u v s) / s) s := by
  have hy := dy_s P (u := u) hv hs
  have hp := dp0_s P (u := u) (v := v) (s := s)
  have ht := dta_s P (v := v) hs
  have h1 := P.dEh hy hp ht
  have h2 := P.dehy hy hp ht
  have h3 := P.deh hy hp ht
  have hS := dS_s (v := v) hs
  have ha := dal_s (v := v) hs
  have h4 : HasDerivAt (fun s => P.β (P.y u v s))
    (P.β1 (P.y u v s) * ((-P.y u v s + v / 2 * P.A 0 0 1 u v s) / s)) s := (P.hβ _).comp s hy
  have h5 : HasDerivAt (fun s => P.β (al v s)) (P.β1 (al v s) * (-al v s / s)) s :=
    (P.hβ _).comp s ha
  have h6 : HasDerivAt (fun s => P.β1 (al v s)) (P.β2 (al v s) * (-al v s / s)) s :=
    (P.hβ1 _).comp s ha
  have h7 : HasDerivAt (fun s => P.b (P.ta v s)) (P.b1 (P.ta v s) * (1 / 2 / s)) s :=
    (P.hb _).comp s ht
  have h8 : HasDerivAt (fun s => P.b1 (P.ta v s)) (P.b2 (P.ta v s) * (1 / 2 / s)) s :=
    (P.hb1 _).comp s ht
  have a1 := dA_s P (u := u) (v := v) (s := s) 0 0 1
  have a2 := dA_s P (u := u) (v := v) (s := s) 1 0 1
  have hX := (h1.fun_add (h2.fun_mul (a1.const_mul (v / 2)))).fun_add (h4.fun_mul
    (((hp.fun_mul h8).div_const 2).fun_add (h7.fun_mul (((hasDerivAt_id s).fun_mul a2).div_const 8))))
  have hM := ((h5.const_sub 1).fun_mul hX).fun_add ((ha.fun_mul h6).fun_mul h3)
  have h9 := (((hasDerivAt_id s).fun_mul a1).div_const 8).fun_sub (hS.fun_mul hM)
  refine h9.congr_deriv ?_
  simp only [Pp_eq, Pd, Xx, Xd, ehd, id, Nat.reduceAdd, one_mul]
  generalize P.Ehy (P.y u v s) (P.p0 u v s) (P.ta v s) = X1
  generalize P.Eh (P.y u v s) (P.p0 u v s) (P.ta v s) = X0
  generalize P.eh (P.y u v s) (P.p0 u v s) (P.ta v s) = X0'
  generalize P.ehyy (P.y u v s) (P.p0 u v s) (P.ta v s) = X2
  generalize P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) = X3
  generalize P.β1 (al v s) = X4
  generalize P.β2 (al v s) = X4'
  generalize P.β (al v s) = X5
  generalize P.β1 (P.y u v s) = X6
  generalize P.β (P.y u v s) = X7
  generalize P.A 0 0 1 u v s = X8
  generalize P.A 0 0 2 u v s = X9
  generalize P.A 1 0 1 u v s = X10
  generalize P.A 1 0 2 u v s = X11
  generalize P.b2 (P.ta v s) = X12'
  generalize P.b1 (P.ta v s) = X12
  generalize P.b (P.ta v s) = X13
  generalize P.p0 u v s = X14
  generalize P.y u v s = X15
  generalize al v s = a at *
  generalize S v s = S at *
  field_simp
  ring

end Prof
end EntropicTime.Threshold
