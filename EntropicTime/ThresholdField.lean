module

public import Mathlib
public import EntropicTime.ThresholdSmooth
public import EntropicTime.Trajectories
public import EntropicTime.Flow

/-!
# The function and the field in dimension `D = k + 2`

The coordinates of `ℝ × ℝ ^ (k + 1)` are `x 0` (time), `x 1` and the `k` transverse ones. The light-cone
variables are centred at the middle of the box.
-/

@[expose] public section

open Real Set Filter Topology
open scoped ContDiff

namespace EntropicTime.Threshold

/-- The space `ℝ × ℝ ^ (k + 1)`. -/
abbrev Sp (k : ℕ) := Fin (k + 1 + 1) → ℝ

variable {k : ℕ}

/-- The light-cone variables `u = t + x₁ - 1`, `v = t - x₁`, and `s = |z|²`. -/
def UU (x : Sp k) : ℝ := x 0 + x 1 - 1
def VV (x : Sp k) : ℝ := x 0 - x 1
noncomputable def ZZ (x : Sp k) : ℝ := ∑ j : Fin k, (x j.succ.succ - 1 / 2) ^ 2

/-- The covector `a du + b dv + c ds`. -/
noncomputable def cov (a b c : ℝ) (x : Sp k) : Sp k →L[ℝ] ℝ :=
  a • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0 + ContinuousLinearMap.proj 1) +
  b • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0 - ContinuousLinearMap.proj 1) +
  c • ∑ j : Fin k, (2 * (x j.succ.succ - 1 / 2)) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j.succ.succ

lemma cov_apply (a b c : ℝ) (x w : Sp k) : cov a b c x w =
    a * (w 0 + w 1) + b * (w 0 - w 1) + c * ∑ j : Fin k, 2 * (x j.succ.succ - 1 / 2) * w j.succ.succ := by
  simp [cov]
  ring

lemma hasFDerivAt_UU (x : Sp k) : HasFDerivAt UU (cov 1 0 0 x) x := by
  have := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (k + 1 + 1)) x).add
    (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin (k + 1 + 1)) x)).sub_const 1
  exact this.congr_fderiv (by simp [cov])
lemma hasFDerivAt_VV (x : Sp k) : HasFDerivAt VV (cov 0 1 0 x) x := by
  have := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (k + 1 + 1)) x).sub
    (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin (k + 1 + 1)) x))
  exact this.congr_fderiv (by simp [cov])
lemma hasFDerivAt_ZZ (x : Sp k) : HasFDerivAt ZZ (cov 0 0 1 x) x := by
  have := HasFDerivAt.fun_sum (u := Finset.univ) fun (j : Fin k) _ =>
    ((hasFDerivAt_apply (𝕜 := ℝ) (j.succ.succ : Fin (k + 1 + 1)) x).sub_const (1 / 2)).pow 2
  refine this.congr_fderiv ?_
  ext w
  simp [cov]

lemma contDiff_UU : ContDiff ℝ ∞ (UU (k := k)) := by unfold UU; fun_prop
lemma contDiff_VV : ContDiff ℝ ∞ (VV (k := k)) := by unfold VV; fun_prop
lemma contDiff_ZZ : ContDiff ℝ ∞ (ZZ (k := k)) := by unfold ZZ; fun_prop

/-- The three variables. -/
noncomputable def tri (x : Sp k) : ℝ × ℝ × ℝ := (UU x, VV x, ZZ x)
lemma contDiff_tri : ContDiff ℝ ∞ (tri (k := k)) :=
  contDiff_UU.prodMk (contDiff_VV.prodMk contDiff_ZZ)
lemma ZZ_nonneg (x : Sp k) : 0 ≤ ZZ x := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The chain rule for a function of the three variables. -/
lemma hasFDerivAt_tri {f : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ} {x : Sp k}
    (h : HasFDerivAt (un f) (lf a b c) (tri x)) :
    HasFDerivAt (fun x : Sp k => f (UU x) (VV x) (ZZ x)) (cov a b c x) x := by
  have h1 : HasFDerivAt (tri (k := k)) ((cov 1 0 0 x).prod ((cov 0 1 0 x).prod (cov 0 0 1 x))) x :=
    (hasFDerivAt_UU x).prodMk ((hasFDerivAt_VV x).prodMk (hasFDerivAt_ZZ x))
  have := h.comp x h1
  refine this.congr_fderiv ?_
  ext w
  simp [lf_apply, cov_apply]

/-! ### The reflection -/

/-- The sign `-1` on the two light-cone directions. -/
def sg (i : Fin (k + 1 + 1)) : ℝ := if i = 0 ∨ i = 1 then -1 else 1
/-- The reflection `(t, x₁, z) ↦ (1 - t, 1 - x₁, z)`. -/
def refl (x : Sp k) : Sp k := fun i => sg i * x i + (if i = 0 ∨ i = 1 then 1 else 0)
/-- Its linear part. -/
noncomputable def lrefl : Sp k →L[ℝ] Sp k :=
  ContinuousLinearMap.pi fun i => (sg i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i

@[simp] lemma sg_zero : sg (0 : Fin (k + 1 + 1)) = -1 := by simp [sg]
@[simp] lemma sg_one : sg (1 : Fin (k + 1 + 1)) = -1 := by simp [sg]
@[simp] lemma sg_ss (j : Fin k) : sg (j.succ.succ) = 1 := by
  have h0 : j.succ.succ ≠ 0 := Fin.succ_ne_zero _
  have h1 : j.succ.succ ≠ 1 := by
    rw [← Fin.succ_zero_eq_one, Ne, Fin.succ_inj]; exact Fin.succ_ne_zero _
  simp [sg, h0, h1]
lemma sg_sq (i : Fin (k + 1 + 1)) : sg i * sg i = 1 := by unfold sg; split_ifs <;> norm_num
@[simp] lemma lrefl_apply (w : Sp k) (i : Fin (k + 1 + 1)) : lrefl w i = sg i * w i := by simp [lrefl]
@[simp] lemma refl_zero (x : Sp k) : refl x 0 = 1 - x 0 := by simp [refl]; ring
@[simp] lemma refl_one (x : Sp k) : refl x 1 = 1 - x 1 := by simp [refl]; ring
@[simp] lemma refl_ss (x : Sp k) (j : Fin k) : refl x j.succ.succ = x j.succ.succ := by
  have h0 : j.succ.succ ≠ 0 := Fin.succ_ne_zero _
  have h1 : j.succ.succ ≠ 1 := by
    rw [← Fin.succ_zero_eq_one, Ne, Fin.succ_inj]; exact Fin.succ_ne_zero _
  simp [refl, h0, h1]
lemma refl_refl (x : Sp k) : refl (refl x) = x := by
  funext i; unfold refl sg; split_ifs <;> ring
lemma lrefl_lrefl (w : Sp k) : lrefl (lrefl w) = w := by
  funext i; rw [lrefl_apply, lrefl_apply, ← mul_assoc, sg_sq, one_mul]
lemma hasFDerivAt_refl (x : Sp k) : HasFDerivAt refl lrefl x := by
  refine hasFDerivAt_pi.2 fun i => ?_
  exact ((hasFDerivAt_apply (𝕜 := ℝ) i x).const_mul (sg i)).add_const _
lemma UU_refl (x : Sp k) : UU (refl x) = -UU x := by simp [UU]; ring
lemma VV_refl (x : Sp k) : VV (refl x) = -VV x := by simp [VV]
lemma ZZ_refl (x : Sp k) : ZZ (refl x) = ZZ x := by simp [ZZ]
lemma continuous_refl : Continuous (refl (k := k)) := by unfold refl; fun_prop

/-- The complement of the axis `z = 0`. -/
def Oo (k : ℕ) : Set (Sp k) := {x | 0 < ZZ x}
lemma isOpen_Oo : IsOpen (Oo k) := isOpen_lt continuous_const contDiff_ZZ.continuous
lemma refl_mem {x : Sp k} (hx : x ∈ Oo k) : refl x ∈ Oo k := by
  unfold Oo at *; simpa [ZZ_refl] using hx

namespace Prof
variable (P : Prof k)

/-- **The function of the example**, with values in `[-1, 1]` on the slab (the entropic time is
`(1 + G) / 2`). -/
noncomputable def G (x : Sp k) : ℝ :=
  if 0 < VV x then P.fp (UU x) (VV x) (ZZ x)
  else if VV x < 0 then -P.fp (-UU x) (-VV x) (ZZ x) else UU x + VV x

lemma G_pos {x : Sp k} (h : 0 < VV x) : P.G x = P.fp (UU x) (VV x) (ZZ x) := by simp [G, h]
lemma G_zero {x : Sp k} (h : VV x = 0) : P.G x = UU x + VV x := by simp [G, h]

lemma G_refl (x : Sp k) : P.G (refl x) = -P.G x := by
  unfold G
  rw [UU_refl, VV_refl, ZZ_refl]
  rcases lt_trichotomy (VV x) 0 with h | h | h
  · simp [h, not_lt.2 h.le]
  · simp [h]
  · simp [h, not_lt.2 h.le]

/-! ### The formula near `v = 0` -/

lemma A_neg (l : ℕ) (u v s : ℝ) : P.A 0 0 l (-u) (-v) s = P.A 0 0 l u v s := by
  simp [A, P.ha_even]

/-- The function near `v = 0`, away from the axis. -/
noncomputable def nr (u v s : ℝ) : ℝ := u + v + P.A 0 0 0 u v s * P.y u v s /
  (8 * (1 + √(1 + P.y u v s ^ 2)))

lemma fp_near {u v s : ℝ} (hv : 0 < v) (hs : 0 < s) (ha : al v s ≤ 1) (hy : P.y u v s ≤ 1) :
    P.fp u v s = P.nr u v s := by
  have hy0 := P.y_nonneg (u := u) hv hs
  have h1 := (P.hβ_zero _ (abs_le.2 ⟨by linarith [al_pos hv hs], ha⟩)).1
  have h2 := (P.hβ_zero _ (abs_le.2 ⟨by linarith, hy⟩ : |P.y u v s| ≤ 1)).1
  have h3 := sq_sqrt' (P.y u v s)
  have h4 := one_le_sqrt' (P.y u v s)
  unfold fp nr eh e0
  rw [h1, h2, ← P.y_mul_S (u := u) hv hs]
  generalize √(1 + P.y u v s ^ 2) = r at *
  have : 1 + r ≠ 0 := by positivity
  field_simp
  linear_combination (S v s) * h3

lemma G_near {x : Sp k} (hx : x ∈ Oo k) (h1 : VV x ^ 2 < ZZ x)
    (h2 : P.A 0 0 0 (UU x) (VV x) (ZZ x) * |VV x| < 2 * ZZ x) :
    P.G x = P.nr (UU x) (VV x) (ZZ x) := by
  have hs : 0 < ZZ x := hx
  have key : ∀ u v s : ℝ, 0 < v → 0 < s → v ^ 2 < s → P.A 0 0 0 u v s * |v| < 2 * s →
      P.fp u v s = P.nr u v s := fun u v s hv hs h1 h2 => by
    refine P.fp_near hv hs ?_ ?_
    · unfold al; exact (div_le_one hs).2 h1.le
    · rw [abs_of_pos hv] at h2
      unfold y; exact (div_le_one (by positivity)).2 h2.le
  rcases lt_trichotomy (VV x) 0 with h | h | h
  · have := key (-UU x) (-VV x) (ZZ x) (by linarith) hs (by simpa using h1) (by
      rw [P.A_neg, abs_neg]; exact h2)
    simp only [G, not_lt.2 h.le, h, ite_true, ite_false, this]
    have hy : P.y (-UU x) (-VV x) (ZZ x) = -P.y (UU x) (VV x) (ZZ x) := by
      unfold y; rw [P.A_neg]; ring
    unfold nr
    rw [hy, P.A_neg, neg_sq]; ring
  · rw [P.G_zero h]; simp [nr, h, y]
  · rw [P.G_pos h]; exact key _ _ _ h hs h1 h2

lemma isOpen_near : IsOpen {x : Sp k | x ∈ Oo k ∧ VV x ^ 2 < ZZ x ∧
    P.A 0 0 0 (UU x) (VV x) (ZZ x) * |VV x| < 2 * ZZ x} := by
  have hA : Continuous fun x : Sp k => P.A 0 0 0 (UU x) (VV x) (ZZ x) := by
    unfold A
    have h1 := (P.ha_smooth 0).continuous
    exact (((continuous_const.mul (h1.comp contDiff_UU.continuous))).mul
      (h1.comp contDiff_VV.continuous)).mul (h1.comp contDiff_ZZ.continuous)
  exact isOpen_Oo.inter ((isOpen_lt (contDiff_VV.continuous.pow 2) contDiff_ZZ.continuous).inter
    (isOpen_lt (hA.mul contDiff_VV.continuous.abs) (contDiff_ZZ.continuous.const_mul 2)))

lemma near_of_zero {x : Sp k} (hx : x ∈ Oo k) (h : VV x = 0) : x ∈ {x : Sp k | x ∈ Oo k ∧
    VV x ^ 2 < ZZ x ∧ P.A 0 0 0 (UU x) (VV x) (ZZ x) * |VV x| < 2 * ZZ x} := by
  have : 0 < ZZ x := hx
  exact ⟨hx, by simpa [h] using this, by simpa [h] using this⟩

lemma contDiffAt_G_pos {x : Sp k} (hx : x ∈ Oo k) (h : 0 < VV x) : ContDiffAt ℝ ∞ P.G x := by
  have h1 : ContDiffAt ℝ ∞ (un P.fp ∘ tri) x :=
    (P.smooth_all.1 (tri x) h hx).comp x contDiff_tri.contDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const contDiff_VV.continuous).mem_nhds
    (show x ∈ {y | 0 < VV y} from h)] with z hz
  exact P.G_pos hz

lemma contDiff_refl : ContDiff ℝ ∞ (refl (k := k)) := by unfold refl; fun_prop

/-- `G` is smooth outside the axis. -/
lemma contDiffAt_G {x : Sp k} (hx : x ∈ Oo k) : ContDiffAt ℝ ∞ P.G x := by
  rcases lt_trichotomy (VV x) 0 with h | h | h
  · have h1 := P.contDiffAt_G_pos (refl_mem hx) (by rw [VV_refl]; linarith)
    have h2 := (h1.comp x contDiff_refl.contDiffAt).neg
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [P.G_refl]
  · have hs : 0 < ZZ x := hx
    have h1 : ContDiffAt ℝ ∞ (fun x : Sp k => P.nr (UU x) (VV x) (ZZ x)) x := by
      have hA : ContDiffAt ℝ ∞ (fun x : Sp k => P.A 0 0 0 (UU x) (VV x) (ZZ x)) x := by
        unfold A
        exact ((contDiffAt_const.mul ((P.ha_smooth 0).comp contDiff_UU).contDiffAt).mul
          ((P.ha_smooth 0).comp contDiff_VV).contDiffAt).mul
          ((P.ha_smooth 0).comp contDiff_ZZ).contDiffAt
      have hy : ContDiffAt ℝ ∞ (fun x : Sp k => P.y (UU x) (VV x) (ZZ x)) x := by
        unfold y
        exact (hA.mul contDiff_VV.contDiffAt).div (contDiffAt_const.mul contDiff_ZZ.contDiffAt)
          (by positivity)
      have hq := (contDiffAt_const (c := (1 : ℝ))).add (hy.pow 2)
      unfold nr
      exact (contDiff_UU.contDiffAt.add contDiff_VV.contDiffAt).add ((hA.mul hy).div
        (contDiffAt_const.mul (contDiffAt_const.add (hq.sqrt (by positivity)))) (by positivity))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [P.isOpen_near.mem_nhds (P.near_of_zero hx h)] with z hz
    exact P.G_near hz.1 hz.2.1 hz.2.2
  · exact P.contDiffAt_G_pos hx h

end Prof
end EntropicTime.Threshold
