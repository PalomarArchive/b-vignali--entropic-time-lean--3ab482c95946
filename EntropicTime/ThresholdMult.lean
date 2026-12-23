module

public import Mathlib
public import EntropicTime.ThresholdSecond

/-!
# Derivatives of the reference multiplier and the residue `Er`
-/

@[expose] public section

open Real Set Filter Topology
open scoped ContDiff

namespace EntropicTime.Threshold
namespace Prof
variable {k : ℕ} (P : Prof k)

/-- The core multiplier `s / (s + A²)` and the inner part of `gg`. -/
noncomputable def C0 (u v s : ℝ) : ℝ := s / (s + P.A 0 0 0 u v s ^ 2)
noncomputable def In (u v s : ℝ) : ℝ := (1 - P.β (P.y u v s)) * P.C0 u v s +
    P.β (P.y u v s) * (al v s * P.H (P.ta v s))

noncomputable def gu (u v s : ℝ) : ℝ := (1 - P.β (al v s)) * (P.β1 (P.y u v s) *
  (P.A 1 0 0 u v s / S v s) * (al v s * P.H (P.ta v s) - P.C0 u v s) + (1 - P.β (P.y u v s)) *
    (-(s * (2 * P.A 0 0 0 u v s * P.A 1 0 0 u v s)) / (s + P.A 0 0 0 u v s ^ 2) ^ 2))
noncomputable def gv (u v s : ℝ) : ℝ := P.β1 (al v s) * (2 * al v s / v) * (1 - P.In u v s) +
  (1 - P.β (al v s)) * (P.β1 (P.y u v s) *
  ((P.y u v s + al v s / 2 * P.A 0 1 0 u v s) / v) * (al v s * P.H (P.ta v s) - P.C0 u v s) +
    (1 - P.β (P.y u v s)) *
    (-(s * (2 * P.A 0 0 0 u v s * P.A 0 1 0 u v s)) / (s + P.A 0 0 0 u v s ^ 2) ^ 2) +
    P.β (P.y u v s) * (2 * al v s / v * P.H (P.ta v s) + al v s * (P.H1 (P.ta v s) * (-P.V / v))))
noncomputable def gs (u v s : ℝ) : ℝ := P.β1 (al v s) * (-al v s / s) * (1 - P.In u v s) +
  (1 - P.β (al v s)) * (P.β1 (P.y u v s) *
  ((-P.y u v s + v / 2 * P.A 0 0 1 u v s) / s) * (al v s * P.H (P.ta v s) - P.C0 u v s) +
    (1 - P.β (P.y u v s)) * ((P.A 0 0 0 u v s ^ 2 - s * (2 * P.A 0 0 0 u v s * P.A 0 0 1 u v s)) /
      (s + P.A 0 0 0 u v s ^ 2) ^ 2) +
    P.β (P.y u v s) * (-al v s / s * P.H (P.ta v s) + al v s * (P.H1 (P.ta v s) * (1 / 2 / s))))

variable {u v s : ℝ}

lemma gg_eq (u v s : ℝ) : P.gg u v s = P.β (al v s) + (1 - P.β (al v s)) * P.In u v s := rfl

lemma dgg_u (hv : 0 < v) (hs : 0 < s) : HasDerivAt (fun u => P.gg u v s) (P.gu u v s) u := by
  have hy := dy_u P (u := u) hv hs
  have h4 : HasDerivAt (fun u => P.β (P.y u v s)) (P.β1 (P.y u v s) * (P.A 1 0 0 u v s / S v s)) u :=
    (P.hβ _).comp u hy
  have h5 := ((hasDerivAt_const u s).fun_div (((dA_u P (u := u) (v := v) (s := s)
    0 0 0).fun_pow 2).const_add s) (by positivity))
  have h6 := (((h4.const_sub 1).fun_mul h5).fun_add (h4.mul_const (al v s * P.H (P.ta v s)))).const_mul
    (1 - P.β (al v s)) |>.const_add (P.β (al v s))
  refine h6.congr_deriv ?_
  simp only [gu, C0]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Nat.reduceAdd]
  ring

lemma dgg_v (hv : 0 < v) (hs : 0 < s) : HasDerivAt (fun v => P.gg u v s) (P.gv u v s) v := by
  have hy := dy_v P (u := u) hv hs
  have h3 : HasDerivAt (fun v => P.β (al v s)) (P.β1 (al v s) * (2 * al v s / v)) v :=
    (P.hβ _).comp v (dal_v hv)
  have h4 : HasDerivAt (fun v => P.β (P.y u v s))
    (P.β1 (P.y u v s) * ((P.y u v s + al v s / 2 * P.A 0 1 0 u v s) / v)) v := (P.hβ _).comp v hy
  have h7 : HasDerivAt (fun v => P.H (P.ta v s)) (P.H1 (P.ta v s) * (-P.V / v)) v :=
    (P.hH _).comp v (dta_v P hv)
  have h5 := ((hasDerivAt_const v s).fun_div (((dA_v P (u := u) (v := v) (s := s)
    0 0 0).fun_pow 2).const_add s) (by positivity))
  have h6 := h3.fun_add ((h3.const_sub 1).fun_mul (((h4.const_sub 1).fun_mul h5).fun_add
    (h4.fun_mul ((dal_v (s := s) hv).fun_mul h7))))
  refine h6.congr_deriv ?_
  simp only [gv, C0, In]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Nat.reduceAdd]
  ring

lemma dgg_s (hv : 0 < v) (hs : 0 < s) : HasDerivAt (fun s => P.gg u v s) (P.gs u v s) s := by
  have hy := dy_s P (u := u) hv hs
  have h3 : HasDerivAt (fun s => P.β (al v s)) (P.β1 (al v s) * (-al v s / s)) s :=
    (P.hβ _).comp s (dal_s hs)
  have h4 : HasDerivAt (fun s => P.β (P.y u v s))
    (P.β1 (P.y u v s) * ((-P.y u v s + v / 2 * P.A 0 0 1 u v s) / s)) s := (P.hβ _).comp s hy
  have h7 : HasDerivAt (fun s => P.H (P.ta v s)) (P.H1 (P.ta v s) * (1 / 2 / s)) s :=
    (P.hH _).comp s (dta_s P hs)
  have h5 := ((hasDerivAt_id s).fun_div ((hasDerivAt_id s).fun_add ((dA_s P (u := u) (v := v) (s := s)
    0 0 0).fun_pow 2)) (by simp only [id]; positivity))
  have h6 := h3.fun_add ((h3.const_sub 1).fun_mul (((h4.const_sub 1).fun_mul h5).fun_add
    (h4.fun_mul ((dal_s (v := v) hs).fun_mul h7))))
  refine h6.congr_deriv ?_
  simp only [gs, C0, In, id]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Nat.reduceAdd]
  ring

/-- `s (df)♯ · ∇` of the core multiplier and of the phase. -/
noncomputable def XC (u v s : ℝ) : ℝ := -(s * (2 * P.A 0 0 0 u v s * (S v s * P.FN u v s *
  P.A 1 0 0 u v s + S v s * v * P.FU u v s * P.A 0 1 0 u v s)) +
    4 * P.FD u v s * (s * (P.A 0 0 0 u v s ^ 2 - s * (2 * P.A 0 0 0 u v s * P.A 0 0 1 u v s)))) /
      (s + P.A 0 0 0 u v s ^ 2) ^ 2

lemma tr_g (hv : 0 < v) (hs : 0 < s) : P.tr (P.gu u v s) (P.gv u v s) (P.gs u v s) u v s =
    P.β1 (al v s) * (1 - P.In u v s) * (2 * al v s * P.Ga u v s) + (1 - P.β (al v s)) *
      (P.β1 (P.y u v s) * (al v s * P.H (P.ta v s) - P.C0 u v s) * P.Gy u v s +
        (1 - P.β (P.y u v s)) * P.XC u v s + P.β (P.y u v s) * (al v s * (P.H (P.ta v s) *
          (2 * P.Ga u v s) + P.H1 (P.ta v s) * (-P.V * (S v s * P.FU u v s) - 2 * P.FD u v s)))) := by
  have e1 := P.y_mul_S (u := u) hv hs
  have e2 := al_mul_S hv hs
  have hS := (S_pos hv hs).ne'
  have hR : s + P.A 0 0 0 u v s ^ 2 ≠ 0 := by positivity
  unfold tr gu gv gs XC Gy Ga
  have e1' : ∀ x, P.FU u v s * (P.A 0 0 0 u v s + x) = P.FU u v s * (P.y u v s * S v s + x) := by
    rw [e1]; simp
  have e4 : v * P.A 0 1 0 u v s = al v s * S v s / 2 * P.A 0 1 0 u v s := by rw [e2]; ring
  rw [e1', e4]
  generalize P.In u v s = I
  generalize P.C0 u v s = C
  generalize P.β1 (al v s) = b1
  generalize P.β (al v s) = b0
  generalize P.β1 (P.y u v s) = b1'
  generalize P.β (P.y u v s) = b0'
  generalize P.A 0 0 0 u v s = A at *
  generalize al v s = al
  generalize S v s = S at *
  generalize s + A ^ 2 = R2 at *
  field_simp
  ring

/-- The residue `s div (gg (df)♯) / gg`. -/
noncomputable def Er (u v s : ℝ) : ℝ :=
  2 * S v s * (v * P.A 1 1 0 u v s / 8 + P.Mu2 u v s / S v s) -
  4 * ((s * P.A 0 0 1 u v s + s ^ 2 * P.A 0 0 2 u v s) / 8 - S v s * P.Pp u v s -
      S v s * P.Pd u v s) - 4 * ((k : ℝ) / 2 - 1) * P.FD u v s +
  P.tr (P.gu u v s) (P.gv u v s) (P.gs u v s) u v s / P.gg u v s

/-- The part of the residue without `gg`. -/
lemma Er_eq (hv : 0 < v) (hs : 0 < s) : P.Er u v s =
    s * (P.A 1 1 0 u v s / 2 - (P.A 0 0 1 u v s + s * P.A 0 0 2 u v s) / 2 -
      ((k : ℝ) / 2 - 1) * P.A 0 0 1 u v s / 2) + 2 * P.Mu2 u v s + 4 * (S v s * P.Pd u v s) +
      2 * k * (S v s * P.Pp u v s) +
  P.tr (P.gu u v s) (P.gv u v s) (P.gs u v s) u v s / P.gg u v s := by
  have hS := (S_pos hv hs).ne'
  have e3 := S_mul_v (s := s) hv
  unfold Er FD
  have : 2 * S v s * (v * P.A 1 1 0 u v s / 8 + P.Mu2 u v s / S v s) =
      s * P.A 1 1 0 u v s / 2 + 2 * P.Mu2 u v s := by
    rw [mul_add]
    congr 1
    · linear_combination (P.A 1 1 0 u v s / 4) * e3
    · field_simp
  rw [this]; ring

end Prof
end EntropicTime.Threshold
