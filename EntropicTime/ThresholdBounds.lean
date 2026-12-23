module

public import Mathlib
public import EntropicTime.ThresholdDiv

/-!
# Uniform bounds for the field and along its trajectories
-/

@[expose] public section

open Real Set Filter Topology SmoothFlow
open scoped ContDiff

namespace EntropicTime.Threshold
variable {k : ℕ}

namespace Prof
variable (P : Prof k)

/-- **The field is bounded.** -/
theorem XX_bound : ∃ B : ℝ, ∀ x ∈ Oo k, ‖P.XX x‖ ≤ B := by
  have h1 : ∀ x ∈ Oo k, 0 ≤ VV x → P.XX x 0 ≤ 10 ^ 5 := by
    intro x hx hv
    have hs : 0 < ZZ x := hx
    rcases hv.eq_or_lt with h | h
    · rw [P.XX_eq (P.hasFDerivAt_G_zero hx h.symm)]
      have : 0 ≤ P.A 0 0 0 (UU x) (VV x) (ZZ x) ^ 2 / (32 * ZZ x) := by positivity
      generalize P.A 0 0 0 (UU x) (VV x) (ZZ x) ^ 2 / (32 * ZZ x) = r at *
      simp only [vec, ite_true]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num; linarith)]
      norm_num; linarith
    · rw [P.XX_eq (P.hasFDerivAt_G_pos hx h)]
      have hq := P.sq_pos (u := UU x) h hs
      obtain ⟨c0, c1, c2, -⟩ := P.cone (u := UU x) h hs
      have hU := abs_le.1 (P.FU_mem (u := UU x) h hs)
      simp only [vec, ite_true]
      rw [P.sq_eq h hs]
      have e : 2 / (P.sq (UU x) (VV x) (ZZ x) / ZZ x) *
          (P.FU (UU x) (VV x) (ZZ x) + P.FN (UU x) (VV x) (ZZ x) / VV x) =
          (2 * (ZZ x * P.FU (UU x) (VV x) (ZZ x)) + S (VV x) (ZZ x) * P.FN (UU x) (VV x) (ZZ x)) /
            P.sq (UU x) (VV x) (ZZ x) := by
        unfold S; field_simp
      rw [e, div_le_iff₀ hq]
      have : ZZ x * P.FU (UU x) (VV x) (ZZ x) ≤ ZZ x * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hs.le
      linarith
  have h2 : ∀ x ∈ Oo k, P.XX x 0 ≤ 10 ^ 5 := by
    intro x hx
    rcases le_total 0 (VV x) with h | h
    · exact h1 x hx h
    · have := h1 (refl x) (refl_mem hx) (by rw [VV_refl]; linarith)
      rw [P.XX_refl hx] at this
      simpa using this
  refine ⟨10 ^ 5, fun x hx => (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_⟩
  have ht := P.timelike_XX hx
  have h0 : 0 < P.XX x 0 := ht.fst_pos
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Real.norm_eq_abs, abs_of_pos h0]; exact h2 x hx
  · have h3 : ‖P.XX x i.succ‖ ≤ ‖(split (P.XX x)).2‖ :=
      PiLp.norm_apply_le (split (P.XX x)).2 i
    exact h3.trans (ht.le.trans (h2 x hx))

/-- The light-cone coordinate `v` increases along the field. -/
lemma dVV_pos {x : Sp k} (hx : x ∈ Oo k) : 0 < fderiv ℝ VV x (P.XX x) := by
  have ht := P.timelike_XX hx
  have h3 : ‖P.XX x 1‖ ≤ ‖(split (P.XX x)).2‖ := PiLp.norm_apply_le (split (P.XX x)).2 0
  have h4 : ‖P.XX x 1‖ < P.XX x 0 := h3.trans_lt ht
  rw [(hasFDerivAt_VV x).fderiv, cov_apply]
  have := (abs_lt.1 h4).2
  simp; linarith

/-- An upper bound of `Y` in terms of `v / s`. -/
noncomputable def Yb (r : ℝ) : ℝ := 160 * (log (1 + r ^ 2) / 2)

/-- The data used along the trajectories in the half space `v > 0`: `L` and `W` are bounded, the
divergence is `-dL` up to `dW`, and `ln s` is controlled by `ln (1 + y²)` and `W` inside the cone. -/
structure Ctrl (P : Prof k) (L W Y : Sp k → ℝ) (B : ℝ) : Prop where
  pos : 0 ≤ B
  dL : ∀ x ∈ Oo k, 0 < VV x → DifferentiableAt ℝ L x
  dW : ∀ x ∈ Oo k, 0 < VV x → DifferentiableAt ℝ W x
  dY : ∀ x ∈ Oo k, 0 < VV x → DifferentiableAt ℝ Y x
  bL : ∀ x ∈ Oo k, 0 < VV x → |L x| ≤ B
  bW : ∀ x ∈ Oo k, 0 < VV x → |UU x + VV x| ≤ 1 → |W x| ≤ B
  bY : ∀ x ∈ Oo k, 0 < VV x → 0 ≤ Y x
  div : ∀ x ∈ Oo k, 0 < VV x → |divergence P.XX x + fderiv ℝ L x (P.XX x)| ≤ fderiv ℝ W x (P.XX x)
  log_in : ∀ x ∈ Oo k, 0 < VV x → al (VV x) (ZZ x) ≤ P.Λ →
    |fderiv ℝ (fun x => log (ZZ x)) x (P.XX x)| ≤ fderiv ℝ Y x (P.XX x) + fderiv ℝ W x (P.XX x)
  log_out : ∀ x ∈ Oo k, 0 < VV x → P.Λ ≤ al (VV x) (ZZ x) →
    |fderiv ℝ (fun x => log (ZZ x)) x (P.XX x)| ≤ 1
  bY' : ∀ x ∈ Oo k, 0 < VV x → Y x ≤ Yb (VV x / ZZ x)
  al_mono : ∀ x ∈ Oo k, 0 < VV x → 0 ≤ fderiv ℝ (fun x : Sp k => al (VV x) (ZZ x)) x (P.XX x)

theorem exists_ctrl : ∃ L W Y B, Ctrl P L W Y B := by
  obtain ⟨K0, K1, K2, h0, h1, h2, hW⟩ := P.exists_W
  obtain ⟨m, M, hm, hgg⟩ := P.gg_mem
  obtain ⟨sf, sU, sN, sD, sg, sW⟩ := P.smooth_all
  have sph : Sm P.ph := by
    have h1 : Sm P.sq := by
      have := sm_S
      unfold sq; sm
    exact (sg.mul h1).div ((sm_const 2).mul sm_s) fun _ _ _ _ h => by positivity
  have hd : ∀ {f : ℝ → ℝ → ℝ → ℝ}, Sm f → ∀ x ∈ Oo k, 0 < VV x →
      DifferentiableAt ℝ (fun x : Sp k => f (UU x) (VV x) (ZZ x)) x := fun {f} hf x hx hv =>
    (hasFDerivAt_tri (x := x) (hasFDerivAt_un' ((hf (tri x) hv hx).differentiableAt
      (by simp)))).differentiableAt
  have hp : ∀ x ∈ Oo k, 0 < VV x → m / 2 ≤ P.ph (UU x) (VV x) (ZZ x) ∧
      P.ph (UU x) (VV x) (ZZ x) ≤ M / 2 := by
    intro x hx hv
    have hs : 0 < ZZ x := hx
    obtain ⟨a1, a2⟩ := hgg (UU x) (VV x) (ZZ x) hv hs
    unfold ph
    constructor
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have sY : Sm (fun u v s => 160 * (log (1 + P.y u v s ^ 2) / 2)) := by
    have h1 : Sm (fun u v s => log (1 + P.y u v s ^ 2)) := fun p h h' => by
      have := ((sm_const 1).add (P.sm_y.pow 2)) p h h'
      exact this.log (by unfold un; positivity)
    sm
  have aW : ∀ x ∈ Oo k, ∀ hv : 0 < VV x, fderiv ℝ (fun x : Sp k => P.W K0 K1 K2 (UU x) (VV x) (ZZ x)) x
      (P.XX x) = 2 * P.tr (P.Wu K0 K2 (UU x) (VV x) (ZZ x)) (P.Wv K0 K1 K2 (UU x) (VV x) (ZZ x))
        (P.Ws K1 K2 (UU x) (VV x) (ZZ x)) (UU x) (VV x) (ZZ x) / P.sq (UU x) (VV x) (ZZ x) := by
    intro x hx hv
    exact P.along hx hv (hasFDerivAt_un ((sW K0 K1 K2 (tri x) hv hx).differentiableAt (by simp))
      (P.dW_u hv hx) (P.dW_v hv hx) (P.dW_s hv hx))
  have alog : ∀ x ∈ Oo k, ∀ hv : 0 < VV x, fderiv ℝ (fun x : Sp k => log (ZZ x)) x (P.XX x) =
      2 * (-4 * P.FD (UU x) (VV x) (ZZ x)) / P.sq (UU x) (VV x) (ZZ x) := by
    intro x hx hv
    have hs : 0 < ZZ x := hx
    have h3 : HasFDerivAt (un fun _ _ s => log s) (lf 0 0 (1 / ZZ x)) (tri x) := by
      have h4 : DifferentiableAt ℝ (un fun _ _ s => log s) (tri x) :=
        differentiableAt_snd.snd.log hs.ne'
      exact hasFDerivAt_un h4 (hasDerivAt_const _ _) (hasDerivAt_const _ _)
        ((hasDerivAt_log hs.ne').congr_deriv (by simp))
    have := P.along (f := fun _ _ s => log s) hx hv h3
    rw [this]; unfold tr
    congr 2
    field_simp
    ring
  have aY : ∀ x ∈ Oo k, ∀ hv : 0 < VV x, fderiv ℝ (fun x : Sp k =>
      160 * (log (1 + P.y (UU x) (VV x) (ZZ x) ^ 2) / 2)) x (P.XX x) =
      2 * (80 * (2 * P.y (UU x) (VV x) (ZZ x) / (1 + P.y (UU x) (VV x) (ZZ x) ^ 2) *
        P.Gy (UU x) (VV x) (ZZ x))) / P.sq (UU x) (VV x) (ZZ x) := by
    intro x hx hv
    have hs : 0 < ZZ x := hx
    have key : ∀ {f : ℝ → ℝ} {c t : ℝ}, HasDerivAt f c t → HasDerivAt (fun t => 160 * (log (1 + f t ^ 2) / 2))
        (80 * (2 * f t / (1 + f t ^ 2)) * c) t := fun {f c t} h => by
      have h5 := (((h.fun_pow 2).const_add 1).log (by positivity)).div_const 2 |>.const_mul 160
      refine h5.congr_deriv ?_
      norm_num; ring
    have h3 := P.along hx hv (hasFDerivAt_un ((sY (tri x) hv hx).differentiableAt (by simp))
      (key (P.dy_u hv hs)) (key (P.dy_v hv hs)) (key (P.dy_s hv hs)))
    rw [h3]
    congr 2
    have e2 := al_mul_S hv hs
    have e1 := P.y_mul_S (u := UU x) hv hs
    have hS := (S_pos hv hs).ne'
    unfold tr Gy
    rw [← e1]
    have e4 : VV x * P.A 0 1 0 (UU x) (VV x) (ZZ x) = al (VV x) (ZZ x) * S (VV x) (ZZ x) / 2 *
      P.A 0 1 0 (UU x) (VV x) (ZZ x) := by rw [e2]; ring
    rw [e4]
    field_simp
  refine ⟨fun x => log (P.ph (UU x) (VV x) (ZZ x)), fun x => P.W K0 K1 K2 (UU x) (VV x) (ZZ x),
    fun x => 160 * (log (1 + P.y (UU x) (VV x) (ZZ x) ^ 2) / 2),
    max (max |log (m / 2)| |log (M / 2)|) (K0 + K1 + K2), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  · intro x hx hv
    exact (hd sph x hx hv).log (by linarith [(hp x hx hv).1])
  · exact fun x hx hv => hd (sW K0 K1 K2) x hx hv
  · exact fun x hx hv => hd sY x hx hv
  · intro x hx hv
    obtain ⟨a1, a2⟩ := hp x hx hv
    refine le_trans ?_ (le_max_left _ _)
    have b1 := Real.log_le_log (by linarith) a1
    have b2 := Real.log_le_log (by linarith) a2
    have b3 := neg_abs_le (log (m / 2))
    have b4 := le_abs_self (log (M / 2))
    have b5 := le_max_left |log (m / 2)| |log (M / 2)|
    have b6 := le_max_right |log (m / 2)| |log (M / 2)|
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro x hx hv huv
    exact (P.W_abs h0 h1 h2 hv hx huv).trans (le_max_right _ _)
  · intro x hx hv
    have : 0 ≤ log (1 + P.y (UU x) (VV x) (ZZ x) ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg (P.y (UU x) (VV x) (ZZ x))])
    positivity
  · intro x hx hv
    have hs : 0 < ZZ x := hx
    have hq := P.sq_pos (u := UU x) hv hs
    rw [P.div_XX hx hv, aW x hx hv, sub_add_cancel, abs_div, abs_of_pos hq, abs_mul, abs_two]
    have h3 := hW (UU x) (VV x) (ZZ x) hv hs
    have hA := P.A_nonneg (UU x) (VV x) (ZZ x)
    have h4 : 0 ≤ 200 * (ZZ x + VV x + if al (VV x) (ZZ x) ≤ 1 ∧ P.y (UU x) (VV x) (ZZ x) ≤ P.Λ then
      P.A 0 0 0 (UU x) (VV x) (ZZ x) else 0) * (if al (VV x) (ZZ x) ≤ P.Λ then 1 else 0) := by
      split_ifs <;> positivity
    gcongr
    linarith
  · intro x hx hv ha
    have hs : 0 < ZZ x := hx
    have hq := P.sq_pos (u := UU x) hv hs
    rw [alog x hx hv, aW x hx hv, aY x hx hv, ← add_div, abs_div, abs_of_pos hq, abs_mul, abs_two,
      ← mul_add]
    have h3 := hW (UU x) (VV x) (ZZ x) hv hs
    have h4 := P.log_control (u := UU x) hv hs
    rw [ite_eq_left ha] at h3
    have h5 := abs_nonneg (P.Er (UU x) (VV x) (ZZ x))
    rw [abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    gcongr
    linarith
  · intro x hx hv ha
    have hs : 0 < ZZ x := hx
    have hq := P.sq_pos (u := UU x) hv hs
    obtain ⟨-, c1, c2, -⟩ := P.cone (u := UU x) hv hs
    obtain ⟨b0, b1, -⟩ := P.hβ_one _ ha
    have hA := P.A_small (i := 0) (j := 0) (l := 1) (by norm_num) (by norm_num) (by norm_num)
      (UU x) (VV x) (ZZ x)
    have e : P.FD (UU x) (VV x) (ZZ x) = ZZ x * P.A 0 0 1 (UU x) (VV x) (ZZ x) / 8 := by
      unfold FD Pp; rw [b0, b1]; ring
    rw [alog x hx hv, e, abs_div, abs_of_pos hq, div_le_one hq, abs_mul, abs_mul, abs_div, abs_mul,
      abs_of_pos hs]
    norm_num
    have := mul_le_mul_of_nonneg_left hA hs.le
    linarith
  · intro x hx hv
    have hs : 0 < ZZ x := hx
    have hy := P.y_nonneg (u := UU x) hv hs
    have hA := (le_abs_self _).trans (P.A_small (i := 0) (j := 0) (l := 0) (by norm_num) (by norm_num)
      (by norm_num) (UU x) (VV x) (ZZ x))
    have h1 : P.y (UU x) (VV x) (ZZ x) ≤ VV x / ZZ x := by
      unfold y
      rw [div_le_div_iff₀ (by positivity) hs]
      have : P.A 0 0 0 (UU x) (VV x) (ZZ x) * (VV x * ZZ x) ≤ 1 * (VV x * ZZ x) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith [mul_pos hv hs]
    unfold Yb
    gcongr
  · intro x hx hv
    have hs : 0 < ZZ x := hx
    have hq := P.sq_pos (u := UU x) hv hs
    have hG := (P.Ga_mem (u := UU x) hv hs).1
    have hS := S_pos hv hs
    have ha := al_pos hv hs
    have := P.along (f := fun _ v s => al v s) hx hv (hasFDerivAt_un
      ((sm_al (tri x) hv hx).differentiableAt (by simp)) (hasDerivAt_const _ _) (dal_v hv) (dal_s hs))
    rw [this]
    have e : P.tr 0 (2 * al (VV x) (ZZ x) / VV x) (-al (VV x) (ZZ x) / ZZ x) (UU x) (VV x) (ZZ x) =
        2 * al (VV x) (ZZ x) * P.Ga (UU x) (VV x) (ZZ x) := by
      unfold tr Ga; field_simp; ring
    rw [e]
    have : 0 ≤ P.Ga (UU x) (VV x) (ZZ x) := by linarith
    positivity

end Prof
end EntropicTime.Threshold
