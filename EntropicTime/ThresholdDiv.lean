module

public import Mathlib
public import EntropicTime.ThresholdX

/-!
# The divergence of the field and the derivatives along the trajectories
-/

@[expose] public section

open Real Set Filter Topology SmoothFlow
open scoped ContDiff

namespace EntropicTime.Threshold
variable {k : ℕ}

lemma hasFDerivAt_un' {f : ℝ → ℝ → ℝ → ℝ} {u v s : ℝ} (h : DifferentiableAt ℝ (un f) (u, v, s)) :
    HasFDerivAt (un f) (lf (deriv (fun u => f u v s) u) (deriv (fun v => f u v s) v)
      (deriv (fun s => f u v s) s)) (u, v, s) := by
  have h1 := h.hasFDerivAt
  refine hasFDerivAt_un h ?_ ?_ ?_
  · exact (h1.comp_hasDerivAt (f := fun u : ℝ => (u, v, s)) u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u (v, s)))).differentiableAt.hasDerivAt
  · exact (h1.comp_hasDerivAt (f := fun v : ℝ => (u, v, s)) v
      ((hasDerivAt_const v u).prodMk ((hasDerivAt_id v).prodMk
        (hasDerivAt_const v s)))).differentiableAt.hasDerivAt
  · exact (h1.comp_hasDerivAt (f := fun s : ℝ => (u, v, s)) s
      ((hasDerivAt_const s u).prodMk ((hasDerivAt_const s v).prodMk
        (hasDerivAt_id s)))).differentiableAt.hasDerivAt

lemma cov_e0 (a b c : ℝ) (x : Sp k) : cov a b c x (Pi.single 0 1) = a + b :=
  congrArg Prod.fst (comps_cov a b c x)
lemma cov_e1 (a b c : ℝ) (x : Sp k) : cov a b c x (Pi.single 1 1) = a - b := by
  have := congrArg (fun p => p.2 0) (comps_cov a b c x)
  simpa [comps] using this
lemma cov_ess (a b c : ℝ) (x : Sp k) (j : Fin k) : cov a b c x (Pi.single j.succ.succ 1) =
    c * (2 * (x j.succ.succ - 1 / 2)) := by
  have := congrArg (fun p => p.2 j.succ) (comps_cov a b c x)
  simpa [comps] using this

lemma divergence_eq {Y : Sp k → Sp k} {L : Fin (k + 1 + 1) → Sp k →L[ℝ] ℝ} {x : Sp k}
    (h : ∀ i, HasFDerivAt (fun x => Y x i) (L i) x) :
    divergence Y x = ∑ i, L i (Pi.single i 1) := by
  have h1 : HasFDerivAt Y (ContinuousLinearMap.pi L) x := hasFDerivAt_pi.2 h
  unfold divergence
  rw [h1.fderiv]; rfl

lemma divergence_smul {φ : Sp k → ℝ} {Y : Sp k → Sp k} {x : Sp k} (hφ : DifferentiableAt ℝ φ x)
    (hY : DifferentiableAt ℝ Y x) : divergence (fun x => φ x • Y x) x =
      φ x * divergence Y x + fderiv ℝ φ x (Y x) := by
  have h1 := hφ.hasFDerivAt.fun_smul hY.hasFDerivAt
  unfold divergence
  rw [h1.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have h : Y x = ∑ i, Y x i • (Pi.single i 1 : Sp k) := by
    conv_lhs => rw [← Finset.univ_sum_single (Y x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul]; simp
  conv_rhs => rw [h]
  simp [map_sum, mul_comm]

namespace Prof
variable (P : Prof k)

/-- The derivative along the field of a function of the three variables, for `v > 0`. -/
lemma along {f : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ} {x : Sp k} (hx : x ∈ Oo k) (hv : 0 < VV x)
    (h : HasFDerivAt (un f) (lf a b c) (tri x)) :
    fderiv ℝ (fun x : Sp k => f (UU x) (VV x) (ZZ x)) x (P.XX x) =
      2 * P.tr a b c (UU x) (VV x) (ZZ x) / P.sq (UU x) (VV x) (ZZ x) := by
  have hs : 0 < ZZ x := hx
  rw [(hasFDerivAt_tri h).fderiv, P.XX_eq (P.hasFDerivAt_G_pos hx hv), cov_vec,
    P.sq_eq hv hs]
  have h4 := (P.sq_pos (u := UU x) hv hs).ne'
  unfold tr S
  field_simp

/-- The current `gg (dG)♯`, by components. -/
noncomputable def Zv (x : Sp k) : Sp k := fun i =>
  if i = 0 then P.gg (UU x) (VV x) (ZZ x) * P.FU (UU x) (VV x) (ZZ x) +
      P.gg (UU x) (VV x) (ZZ x) * (P.FN (UU x) (VV x) (ZZ x) / VV x)
  else if i = 1 then P.gg (UU x) (VV x) (ZZ x) * (P.FN (UU x) (VV x) (ZZ x) / VV x) -
      P.gg (UU x) (VV x) (ZZ x) * P.FU (UU x) (VV x) (ZZ x)
  else -2 * ((x i - 1 / 2) * (P.gg (UU x) (VV x) (ZZ x) * (P.FD (UU x) (VV x) (ZZ x) / ZZ x)))

/-- The density `gg q(dG) / 2`. -/
noncomputable def ph (u v s : ℝ) : ℝ := P.gg u v s * P.sq u v s / (2 * s)

lemma Zv_eq {x : Sp k} (hx : x ∈ Oo k) (hv : 0 < VV x) :
    P.Zv x = P.ph (UU x) (VV x) (ZZ x) • P.XX x := by
  have hs : 0 < ZZ x := hx
  rw [P.XX_eq (P.hasFDerivAt_G_pos hx hv)]
  funext i
  simp only [Zv, vec, Pi.smul_apply, smul_eq_mul]
  rw [P.sq_eq hv hs]
  have h4 := (P.sq_pos (u := UU x) hv hs).ne'
  unfold ph
  split_ifs <;> field_simp

/-- The divergence of the current `gg (dG)♯` is `gg Er / s`. -/
lemma div_Zv {x : Sp k} (hx : x ∈ Oo k) (hv : 0 < VV x) : divergence P.Zv x =
    P.gg (UU x) (VV x) (ZZ x) * P.Er (UU x) (VV x) (ZZ x) / ZZ x := by
  have hs : 0 < ZZ x := hx
  obtain ⟨sf, sU, sN, sD, sg, -⟩ := P.smooth_all
  have hmem : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (UU x, VV x, ZZ x), 0 < p.2.1 ∧ 0 < p.2.2 :=
    ((continuous_snd.fst.tendsto (UU x, VV x, ZZ x)).eventually (lt_mem_nhds hv)).and
      ((continuous_snd.snd.tendsto (UU x, VV x, ZZ x)).eventually (lt_mem_nhds hs))
  have sφ : Sm (fun u v s => P.gg u v s * P.FU u v s) := sg.mul sU
  have sψ : Sm (fun u v s => P.gg u v s * (P.FN u v s / v)) :=
    sg.mul (sN.div sm_v fun _ _ _ h _ => h.ne')
  have sχ : Sm (fun u v s => P.gg u v s * (P.FD u v s / s)) :=
    sg.mul (sD.div sm_s fun _ _ _ _ h => h.ne')
  have dφ := hasFDerivAt_tri (x := x) (hasFDerivAt_un' ((sφ (tri x) hv hs).differentiableAt (by simp)))
  have dψ := hasFDerivAt_tri (x := x) (hasFDerivAt_un' ((sψ (tri x) hv hs).differentiableAt (by simp)))
  have dχ := hasFDerivAt_tri (x := x) (hasFDerivAt_un' ((sχ (tri x) hv hs).differentiableAt (by simp)))
  have m1 : HasDerivAt (fun v => P.FU (UU x) v (ZZ x))
      ((VV x * P.A 1 1 0 (UU x) (VV x) (ZZ x) / 8 + P.Mu2 (UU x) (VV x) (ZZ x) / S (VV x) (ZZ x)) /
        VV x) (VV x) := by
    refine mixed (f := P.fp) (fu := P.FU) (fv := fun u v s => P.FN u v s / v)
      ((sf (tri x) hv hs).of_le (by simp)) ?_ ?_
      ((P.dFN_u hv hs).div_const _)
    · filter_upwards [hmem] with p hp using P.dfp_u hp.1 hp.2
    · filter_upwards [hmem] with p hp using P.dfp_v hp.1 hp.2
  have eφ := ((P.dgg_v (u := UU x) hv hs).fun_mul m1).deriv
  have eψ := ((P.dgg_u (u := UU x) hv hs).fun_mul ((P.dFN_u (u := UU x) hv hs).div_const (VV x))).deriv
  have eχ := ((P.dgg_s (u := UU x) hv hs).fun_mul ((P.dFD_s (u := UU x) hv hs).fun_div
    (hasDerivAt_id (ZZ x)) hs.ne')).deriv
  have h0 : ∀ j : Fin k, (j.succ.succ : Fin (k + 1 + 1)) ≠ 0 := fun j => Fin.succ_ne_zero _
  have h1 : ∀ j : Fin k, (j.succ.succ : Fin (k + 1 + 1)) ≠ 1 := fun j => by
    rw [← Fin.succ_zero_eq_one, Ne, Fin.succ_inj]; exact Fin.succ_ne_zero _
  have key := divergence_eq (Y := P.Zv) (x := x) (L := fun i =>
    if i = 0 then _ else if i = 1 then _ else _) (fun i => by
      by_cases hi : i = 0
      · simp only [Zv, hi, ite_true]; exact dφ.fun_add dψ
      · by_cases hi1 : i = 1
        · simp only [Zv, hi1, ite_true, ite_false, one_ne_zero]; exact dψ.fun_sub dφ
        · simp only [Zv, hi, hi1, ite_false]
          exact (((hasFDerivAt_apply (𝕜 := ℝ) i x).sub_const (1 / 2)).fun_mul dχ).const_mul (-2))
  rw [key, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [h0, h1, ite_true, ite_false, Fin.succ_zero_eq_one, one_ne_zero, id] at eχ ⊢
  rw [eφ, eψ, eχ]
  have h2 := (P.gg_lower (u := UU x) hv hs).1
  have hsum : ∀ c K : ℝ, ∑ j : Fin k, -2 * ((x j.succ.succ - 1 / 2) *
      (c * (2 * (x j.succ.succ - 1 / 2))) + K * 1) = -4 * c * ZZ x - 2 * k * K := by
    intro c K
    have : ∀ j : Fin k, -2 * ((x j.succ.succ - 1 / 2) * (c * (2 * (x j.succ.succ - 1 / 2))) + K * 1) =
        -4 * c * (x j.succ.succ - 1 / 2) ^ 2 - 2 * K := fun j => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ZZ]
    simp; ring
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, cov_e0, cov_e1, cov_ess,
    smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
  rw [hsum]
  unfold Er tr
  have hS := (S_pos hv hs).ne'
  have e3 := S_mul_v (s := ZZ x) hv
  have e4 : ZZ x = S (VV x) (ZZ x) * VV x / 2 := by rw [e3]; ring
  generalize P.gu (UU x) (VV x) (ZZ x) = y1
  generalize P.gv (UU x) (VV x) (ZZ x) = y2
  generalize P.gs (UU x) (VV x) (ZZ x) = y3
  generalize P.gg (UU x) (VV x) (ZZ x) = y4 at *
  generalize P.FU (UU x) (VV x) (ZZ x) = y5
  generalize P.FN (UU x) (VV x) (ZZ x) = y6
  generalize P.FD (UU x) (VV x) (ZZ x) = y7
  generalize P.A 1 1 0 (UU x) (VV x) (ZZ x) = y8
  generalize P.A 0 0 1 (UU x) (VV x) (ZZ x) = y9
  generalize P.A 0 0 2 (UU x) (VV x) (ZZ x) = y10
  generalize P.Mu2 (UU x) (VV x) (ZZ x) = y11
  generalize P.Pp (UU x) (VV x) (ZZ x) = y12
  generalize P.Pd (UU x) (VV x) (ZZ x) = y13
  generalize S (VV x) (ZZ x) = S at *
  generalize ZZ x = s at *
  generalize VV x = v at *
  subst e4
  field_simp
  ring

/-- **The divergence of the field**, for `v > 0`. -/
theorem div_XX {x : Sp k} (hx : x ∈ Oo k) (hv : 0 < VV x) : divergence P.XX x =
    2 * P.Er (UU x) (VV x) (ZZ x) / P.sq (UU x) (VV x) (ZZ x) -
      fderiv ℝ (fun x : Sp k => log (P.ph (UU x) (VV x) (ZZ x))) x (P.XX x) := by
  have hs : 0 < ZZ x := hx
  obtain ⟨sf, sU, sN, sD, sg, -⟩ := P.smooth_all
  have hq := P.sq_pos (u := UU x) hv hs
  have hg := (P.gg_lower (u := UU x) hv hs).1
  have sph : Sm P.ph := by
    have h1 : Sm P.sq := by
      have := sm_S
      unfold sq; sm
    exact (sg.mul h1).div ((sm_const 2).mul sm_s) fun _ _ _ _ h => by positivity
  have hd : DifferentiableAt ℝ (fun x : Sp k => P.ph (UU x) (VV x) (ZZ x)) x :=
    (hasFDerivAt_tri (x := x) (hasFDerivAt_un' ((sph (tri x) hv hs).differentiableAt
      (by simp)))).differentiableAt
  have hp : 0 < P.ph (UU x) (VV x) (ZZ x) := by unfold ph; positivity
  have h1 := divergence_smul hd ((P.contDiffAt_XX hx).differentiableAt (by simp))
  have h2 : divergence (fun x => P.ph (UU x) (VV x) (ZZ x) • P.XX x) x = divergence P.Zv x := by
    unfold divergence
    have : (fun x => P.ph (UU x) (VV x) (ZZ x) • P.XX x) =ᶠ[𝓝 x] P.Zv := by
      filter_upwards [isOpen_Oo.mem_nhds hx, (contDiff_VV.continuous.tendsto x).eventually
        (lt_mem_nhds hv)] with z hz hz' using (P.Zv_eq hz hz').symm
    rw [this.fderiv_eq]
  rw [h2, P.div_Zv hx hv] at h1
  have h3 := (hd.hasFDerivAt.log hp.ne').fderiv
  rw [h3, _root_.smul_apply, smul_eq_mul]
  have h4 : P.gg (UU x) (VV x) (ZZ x) * P.Er (UU x) (VV x) (ZZ x) / ZZ x =
      P.ph (UU x) (VV x) (ZZ x) * (2 * P.Er (UU x) (VV x) (ZZ x) / P.sq (UU x) (VV x) (ZZ x)) := by
    unfold ph; field_simp
  rw [h4] at h1
  field_simp at h1 ⊢
  linarith

end Prof
end EntropicTime.Threshold
