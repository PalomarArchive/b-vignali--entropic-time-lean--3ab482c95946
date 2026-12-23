module

public import Mathlib
public import EntropicTime.ThresholdField

/-!
# The field of the trajectories

`XX = A(dG / 2)`: the parameter of the trajectories is the entropic time `(1 + G) / 2`.
-/

@[expose] public section

open Real Set Filter Topology SmoothFlow
open scoped ContDiff

namespace EntropicTime.Threshold
variable {k : ℕ}

/-- The covector of a linear form, by components. -/
noncomputable def comps (L : Sp k →L[ℝ] ℝ) : ℝ × EuclideanSpace ℝ (Fin (k + 1)) :=
  (L (Pi.single 0 1), WithLp.toLp 2 fun i => L (Pi.single i.succ 1))

lemma apply_eq_pair (L : Sp k →L[ℝ] ℝ) (w : Sp k) : L w = pair (comps L) (split w) := by
  have h : w = ∑ i, w i • (Pi.single i 1 : Sp k) := by
    conv_lhs => rw [← Finset.univ_sum_single w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul]; simp
  conv_lhs => rw [h]
  simp only [map_sum, map_smul]
  simp [Fin.sum_univ_succ, pair, comps, split, PiLp.inner_apply, mul_comm]

lemma comps_cov (a b c : ℝ) (x : Sp k) : comps (cov a b c x) = (a + b, WithLp.toLp 2
    (Fin.cons (a - b) fun j => c * (2 * (x j.succ.succ - 1 / 2)))) := by
  have h01 : (0 : Fin (k + 1 + 1)) ≠ 1 := by simp
  have hs : ∀ j : Fin k, (j.succ.succ : Fin (k + 1 + 1)) ≠ 0 := fun j => Fin.succ_ne_zero _
  have hs1 : ∀ j : Fin k, (j.succ.succ : Fin (k + 1 + 1)) ≠ 1 := fun j => by
    rw [← Fin.succ_zero_eq_one, Ne, Fin.succ_inj]; exact Fin.succ_ne_zero _
  unfold comps
  refine Prod.ext ?_ ?_
  · simp only [cov_apply]
    simp [h01.symm, hs]
  · ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [cov_apply, Fin.succ_zero_eq_one]
      simp [h01, hs1]
      ring
    · simp only [cov_apply]
      simp [Pi.single_apply, (hs j).symm, (hs1 j).symm, Fin.succ_inj]

lemma q_cov (a b c : ℝ) (x : Sp k) : q (comps (cov a b c x)) = 4 * a * b - 4 * c ^ 2 * ZZ x := by
  rw [comps_cov, q, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs, mul_pow,
    ← Finset.mul_sum, ZZ]
  ring

lemma timelike_cov {a b c : ℝ} {x : Sp k} (h1 : 0 < a + b) (h2 : c ^ 2 * ZZ x < a * b) :
    Timelike (comps (cov a b c x)) := by
  have hq : 0 < q (comps (cov a b c x)) := by rw [q_cov]; linarith
  have h3 : (comps (cov a b c x)).1 = a + b := by rw [comps_cov]
  have h4 := norm_nonneg (comps (cov a b c x)).2
  unfold q at hq; unfold Timelike
  rw [h3] at hq ⊢
  by_contra hc
  push Not at hc
  nlinarith

/-- The vector `A(p / 2)` of the covector `a du + b dv + c ds`. -/
noncomputable def vec (a b c : ℝ) (x : Sp k) : Sp k := fun i =>
  2 / (4 * a * b - 4 * c ^ 2 * ZZ x) *
    (if i = 0 then a + b else if i = 1 then b - a else -(c * (2 * (x i - 1 / 2))))

lemma unsplit_A_half (p : ℝ × EuclideanSpace ℝ (Fin (k + 1))) :
    unsplit (A ((1 / 2 : ℝ) • p)) = fun i => Fin.cases (2 / q p * p.1) (fun i => 2 / q p * -p.2 i) i := by
  have h : (q ((1 / 2 : ℝ) • p))⁻¹ * (1 / 2) = 2 / q p := by
    rw [q_smul]
    by_cases h : q p = 0
    · simp [h]
    · field_simp
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [unsplit, A, sharp, Fin.cons_zero, Fin.cases_zero, Prod.smul_fst, smul_eq_mul]
    rw [← h]; ring
  · simp only [unsplit, A, sharp, Fin.cons_succ, Fin.cases_succ, Prod.smul_snd, smul_eq_mul,
      PiLp.smul_apply, PiLp.neg_apply]
    rw [← h]; ring

lemma vec_eq (a b c : ℝ) (x : Sp k) :
    unsplit (A ((1 / 2 : ℝ) • comps (cov a b c x))) = vec a b c x := by
  rw [unsplit_A_half, q_cov, comps_cov]
  funext i
  unfold vec
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
  · simp
  · rw [Fin.cases_succ]
    simp only [Fin.cons_zero, Fin.succ_zero_eq_one, one_ne_zero, ite_true, ite_false]
    ring
  · have h0 : j.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have h1 : j.succ.succ ≠ 1 := by
      rw [← Fin.succ_zero_eq_one, Ne, Fin.succ_inj]; exact Fin.succ_ne_zero _
    simp [h0, h1]

/-- A linear form on the vector. -/
lemma cov_vec (a b c a' b' c' : ℝ) (x : Sp k) : cov a' b' c' x (vec a b c x) =
    2 / (4 * a * b - 4 * c ^ 2 * ZZ x) * (a' * (2 * b) + b' * (2 * a) - 4 * c' * c * ZZ x) := by
  have h0 : ∀ j : Fin k, (j.succ.succ : Fin (k + 1 + 1)) ≠ 0 := fun j => Fin.succ_ne_zero _
  have h1 : ∀ j : Fin k, (j.succ.succ : Fin (k + 1 + 1)) ≠ 1 := fun j => by
    rw [← Fin.succ_zero_eq_one, Ne, Fin.succ_inj]; exact Fin.succ_ne_zero _
  rw [cov_apply]
  have e : ∑ j : Fin k, 2 * (x j.succ.succ - 1 / 2) * vec a b c x j.succ.succ =
      2 / (4 * a * b - 4 * c ^ 2 * ZZ x) * (-4 * c * ZZ x) := by
    unfold vec
    simp only [h0, h1, ite_false]
    generalize 2 / (4 * a * b - 4 * c ^ 2 * ZZ x) = K
    unfold ZZ
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  simp only [vec, ite_true, one_ne_zero, ite_false]
  ring

namespace Prof
variable (P : Prof k)

/-- **The field `A(dG / 2)`.** -/
noncomputable def XX (x : Sp k) : Sp k := unsplit (EntropicTime.A ((1 / 2 : ℝ) • comps (fderiv ℝ P.G x)))

lemma XX_eq {a b c : ℝ} {x : Sp k} (h : HasFDerivAt P.G (cov a b c x) x) : P.XX x = vec a b c x := by
  unfold XX; rw [h.fderiv, vec_eq]

lemma hasFDerivAt_G_pos {x : Sp k} (hx : x ∈ Oo k) (h : 0 < VV x) :
    HasFDerivAt P.G (cov (P.FU (UU x) (VV x) (ZZ x)) (P.FN (UU x) (VV x) (ZZ x) / VV x)
      (P.FD (UU x) (VV x) (ZZ x) / ZZ x) x) x := by
  have h1 := hasFDerivAt_un ((P.smooth_all.1 (tri x) h hx).differentiableAt (by simp))
    (P.dfp_u h hx) (P.dfp_v h hx) (P.dfp_s h hx)
  refine (hasFDerivAt_tri h1).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const contDiff_VV.continuous).mem_nhds
    (show x ∈ {y | 0 < VV y} from h)] with z hz
  exact P.G_pos hz

lemma hasFDerivAt_G_zero {x : Sp k} (hx : x ∈ Oo k) (h : VV x = 0) :
    HasFDerivAt P.G (cov 1 (1 + P.A 0 0 0 (UU x) (VV x) (ZZ x) ^ 2 / (32 * ZZ x)) 0 x) x := by
  have hs : 0 < ZZ x := hx
  have hsm : DifferentiableAt ℝ (un P.nr) (tri x) := by
    have hA : ∀ i j l, DifferentiableAt ℝ (un (P.A i j l)) (tri x) := fun i j l => by
      have h1 := fun i t => (P.ha_smooth i).differentiable (by simp) t
      unfold un A
      exact (((((h1 i _).comp (tri x) differentiableAt_fst).const_mul P.ε).mul
        ((h1 j _).comp (tri x) differentiableAt_snd.fst))).mul
          ((h1 l _).comp (tri x) differentiableAt_snd.snd)
    have hA0 := hA 0 0 0
    have hy : DifferentiableAt ℝ (un P.y) (tri x) := by
      have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => un (P.A 0 0 0) p * p.2.1) (tri x) :=
        hA0.fun_mul differentiableAt_snd.fst
      have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => 2 * p.2.2) (tri x) :=
        differentiableAt_snd.snd.const_mul 2
      have h0 : 2 * (tri x).2.2 ≠ 0 := by unfold tri; positivity
      have h3 := h1.fun_mul (h2.fun_inv h0)
      simp only [← div_eq_mul_inv] at h3
      exact h3
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => un (P.A 0 0 0) p * un P.y p) (tri x) :=
      hA0.fun_mul hy
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => 8 * (1 + √(1 + un P.y p ^ 2))) (tri x) :=
      (((hy.fun_pow 2).const_add 1).sqrt (by positivity)).const_add 1 |>.const_mul 8
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p.1 + p.2.1) (tri x) :=
      differentiableAt_fst.fun_add differentiableAt_snd.fst
    have h4 := h1.fun_mul (h2.fun_inv (by positivity))
    simp only [← div_eq_mul_inv] at h4
    exact h3.fun_add h4
  have hu : HasDerivAt (fun u => P.nr u (VV x) (ZZ x)) 1 (UU x) := by
    have : (fun u => P.nr u (VV x) (ZZ x)) = fun u => u := by funext u; simp [nr, y, h]
    rw [this]; exact hasDerivAt_id _
  have hs' : HasDerivAt (fun s => P.nr (UU x) (VV x) s) 0 (ZZ x) := by
    have : (fun s => P.nr (UU x) (VV x) s) = fun s => UU x := by funext u; simp [nr, y, h]
    rw [this]; exact hasDerivAt_const _ _
  have hv : HasDerivAt (fun v => P.nr (UU x) v (ZZ x))
      (1 + P.A 0 0 0 (UU x) (VV x) (ZZ x) ^ 2 / (32 * ZZ x)) (VV x) := by
    have h1 := dA_v P (u := UU x) (v := VV x) (s := ZZ x) 0 0 0
    have h2 := (h1.fun_mul (hasDerivAt_id (VV x))).div_const (2 * ZZ x)
    have h3 := (((h2.fun_pow 2).const_add 1).sqrt (by positivity)).const_add 1 |>.const_mul 8
    have h4 := ((hasDerivAt_id (VV x)).const_add (UU x)).fun_add
      ((h1.fun_mul h2).fun_div h3 (by positivity))
    refine h4.congr_deriv ?_
    simp only [id, h]
    norm_num
    field_simp
    ring
  refine (hasFDerivAt_tri (hasFDerivAt_un hsm hu hv hs')).congr_of_eventuallyEq ?_
  filter_upwards [P.isOpen_near.mem_nhds (P.near_of_zero hx h)] with z hz
  exact P.G_near hz.1 hz.2.1 hz.2.2


/-- The three coefficients of `dG` for `v > 0`. -/
lemma sq_eq {u v s : ℝ} (hv : 0 < v) (hs : 0 < s) : 4 * P.FU u v s * (P.FN u v s / v) -
    4 * (P.FD u v s / s) ^ 2 * s = P.sq u v s / s := by
  unfold sq S
  field_simp
  ring

lemma FU_pos {u v s : ℝ} (hv : 0 < v) (hs : 0 < s) : 0 < P.FU u v s := by
  have := abs_le.1 (P.FU_mem (u := u) hv hs); linarith

lemma sq_pos {u v s : ℝ} (hv : 0 < v) (hs : 0 < s) : 0 < P.sq u v s := by
  obtain ⟨-, h1, h2, -⟩ := P.cone (u := u) hv hs; linarith

lemma timelike_pos {x : Sp k} (hx : x ∈ Oo k) (h : 0 < VV x) : Timelike (comps (fderiv ℝ P.G x)) := by
  have hs : 0 < ZZ x := hx
  rw [(P.hasFDerivAt_G_pos hx h).fderiv]
  have h1 := P.FU_pos (u := UU x) h hs
  have h2 : 0 < P.FN (UU x) (VV x) (ZZ x) := by linarith [(P.cone (u := UU x) h hs).1]
  have h3 := P.sq_eq (u := UU x) h hs
  have h4 := P.sq_pos (u := UU x) h hs
  have h5 : 0 < P.sq (UU x) (VV x) (ZZ x) / ZZ x := by positivity
  exact timelike_cov (by positivity) (by linarith)

lemma timelike_zero {x : Sp k} (hx : x ∈ Oo k) (h : VV x = 0) :
    Timelike (comps (fderiv ℝ P.G x)) := by
  have hs : 0 < ZZ x := hx
  rw [(P.hasFDerivAt_G_zero hx h).fderiv]
  have : 0 ≤ P.A 0 0 0 (UU x) (VV x) (ZZ x) ^ 2 / (32 * ZZ x) := by positivity
  exact timelike_cov (by linarith) (by simp; linarith)

/-! ### The reflection -/

lemma fderiv_refl {x : Sp k} (hx : x ∈ Oo k) (w : Sp k) :
    fderiv ℝ P.G (refl x) w = -fderiv ℝ P.G x (lrefl w) := by
  have h1 := ((P.contDiffAt_G (refl_mem hx)).differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_refl x)
  have h2 := ((P.contDiffAt_G hx).differentiableAt (by simp)).hasFDerivAt.fun_neg
  have h3 : P.G ∘ refl = fun x => -P.G x := funext P.G_refl
  rw [h3] at h1
  have := congrArg (fun L => L (lrefl w)) (h1.unique h2)
  simpa [lrefl_lrefl] using this

lemma lrefl_single (i : Fin (k + 1 + 1)) (c : ℝ) :
    lrefl (Pi.single i c : Sp k) = sg i • (Pi.single i c : Sp k) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma comps_refl {x : Sp k} (hx : x ∈ Oo k) : comps (fderiv ℝ P.G (refl x)) =
    ((comps (fderiv ℝ P.G x)).1, WithLp.toLp 2 fun i => -(sg i.succ * (comps (fderiv ℝ P.G x)).2 i)) := by
  unfold comps
  refine Prod.ext ?_ ?_
  · simp [P.fderiv_refl hx, lrefl_single]
  · ext i; simp [P.fderiv_refl hx, lrefl_single]

lemma sg_abs (i : Fin (k + 1 + 1)) : sg i ^ 2 = 1 := by rw [pow_two, sg_sq]

lemma norm_comps_refl {x : Sp k} (hx : x ∈ Oo k) :
    ‖(comps (fderiv ℝ P.G (refl x))).2‖ = ‖(comps (fderiv ℝ P.G x)).2‖ := by
  rw [P.comps_refl hx, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [norm_neg, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, sg_abs, one_mul]

/-- **`dG` is future timelike outside the axis.** -/
theorem timelike_G {x : Sp k} (hx : x ∈ Oo k) : Timelike (comps (fderiv ℝ P.G x)) := by
  rcases lt_trichotomy (VV x) 0 with h | h | h
  · have h1 := P.timelike_pos (refl_mem hx) (by rw [VV_refl]; linarith)
    unfold Timelike at *
    rw [P.norm_comps_refl hx] at h1
    rwa [P.comps_refl hx] at h1
  · exact P.timelike_zero hx h
  · exact P.timelike_pos hx h

lemma XX_refl {x : Sp k} (hx : x ∈ Oo k) : P.XX (refl x) = -lrefl (P.XX x) := by
  have hq : q (comps (fderiv ℝ P.G (refl x))) = q (comps (fderiv ℝ P.G x)) := by
    unfold q; rw [P.norm_comps_refl hx, P.comps_refl hx]
  unfold XX
  rw [unsplit_A_half, unsplit_A_half, hq, P.comps_refl hx]
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp; ring

lemma contDiffAt_XX {x : Sp k} (hx : x ∈ Oo k) : ContDiffAt ℝ ∞ P.XX x := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ P.G) x := (P.contDiffAt_G hx).fderiv_right (by simp)
  have h2 : ∀ w : Sp k, ContDiffAt ℝ ∞ (fun x => fderiv ℝ P.G x w) x := fun w =>
    h1.clm_apply contDiffAt_const
  have hq : ContDiffAt ℝ ∞ (fun x => q (comps (fderiv ℝ P.G x))) x := by
    have : (fun x => q (comps (fderiv ℝ P.G x))) = fun x => (fderiv ℝ P.G x (Pi.single 0 1)) ^ 2 -
        ∑ i : Fin (k + 1), (fderiv ℝ P.G x (Pi.single i.succ 1)) ^ 2 := by
      funext x
      simp [q, comps, EuclideanSpace.norm_sq_eq]
    rw [this]
    exact ((h2 _).pow 2).sub (ContDiffAt.sum fun i _ => (h2 _).pow 2)
  have h0 : q (comps (fderiv ℝ P.G x)) ≠ 0 := (P.timelike_G hx).q_pos.ne'
  have hd := (contDiffAt_const (c := (2 : ℝ))).mul (hq.inv h0)
  unfold XX
  simp only [unsplit_A_half]
  refine contDiffAt_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cases_zero, div_eq_mul_inv]
    exact hd.mul (h2 _)
  · simp only [Fin.cases_succ, div_eq_mul_inv]
    exact hd.mul (h2 _).neg

/-- `d G (X) = 2`: the parameter of the trajectories is `(1 + G) / 2`. -/
lemma dG_XX {x : Sp k} (hx : x ∈ Oo k) : fderiv ℝ P.G x (P.XX x) = 2 := by
  have ht := P.timelike_G hx
  rw [apply_eq_pair, XX, split_unsplit]
  set p := comps (fderiv ℝ P.G x)
  have hq := ht.q_pos
  have e : EntropicTime.A ((1 / 2 : ℝ) • p) = (2 : ℝ) • EntropicTime.A p := by
    unfold EntropicTime.A
    rw [q_smul, smul_smul]
    ext <;> simp [sharp] <;> field_simp
  rw [e, pair_smul_right, pair_A_self ht, mul_one]

/-- The vector `X` is future timelike. -/
lemma timelike_XX {x : Sp k} (hx : x ∈ Oo k) : Timelike (split (P.XX x)) := by
  have ht := P.timelike_G hx
  rw [XX, split_unsplit]
  refine timelike_A ?_
  unfold Timelike at *
  simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul]
  norm_num
  exact ht

end Prof
end EntropicTime.Threshold
