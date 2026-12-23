module

public import Mathlib
public import EntropicTime.Jump4
public import EntropicTime.JumpCore

/-!
# A jump with a density bounded below (Theorem 10.7), part 1: the profile

A steeper profile at the null segment. With `P = r (L-r)⁵`, `Q = r⁵ (L-r)`, `m = 1 - t` and
`X = √(P / (t+P))`, `Z = √(Q / (m+Q))` it is given by `U / (1 - U) = e ^ G · (1-X) / (1-Z)`, with an
exponent `G` of the same form as in part 4. The square roots play the role of the fourth roots of the
article.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump.Low

/-- The coefficient `N` of the exponent, large enough to make the differential timelike. -/
noncomputable def coN (L c : ℝ) : ℝ := (80 + 2 * kap L c) / (L - 4)

/-- The exponent `G` of the profile. -/
noncomputable def expo (L c : ℝ) (z : ℝ × ℝ) : ℝ :=
  gam c + kap L c * (L * z.2 ^ 2 / 2 - z.2 ^ 3 / 3) +
    coN L c * (z.2 ^ 2 * (L - z.2) * z.1 - z.2 * (L - z.2) ^ 2 * (1 - z.1))

/-- `P = r (L-r)⁵`. -/
def fP (L r : ℝ) : ℝ := r * (L - r) ^ 5

/-- `Q = r⁵ (L-r)`. -/
def fQ (L r : ℝ) : ℝ := r ^ 5 * (L - r)

/-- `X = √(P / (t+P))`. -/
noncomputable def fX (L : ℝ) (z : ℝ × ℝ) : ℝ := √(fP L z.2 / (z.1 + fP L z.2))

/-- `Z = √(Q / (1-t+Q))`. -/
noncomputable def fZ (L : ℝ) (z : ℝ × ℝ) : ℝ := √(fQ L z.2 / (1 - z.1 + fQ L z.2))

/-- The numerator of the profile. -/
noncomputable def numA (L c : ℝ) (z : ℝ × ℝ) : ℝ := (1 - fX L z) * Real.exp (expo L c z)

/-- **The profile**, a function of `(t, r)`, `r = x - t`. -/
noncomputable def prof (L c : ℝ) (z : ℝ × ℝ) : ℝ := numA L c z / (numA L c z + (1 - fZ L z))

/-- `∂ₜU` up to the positive factor `amp`. -/
noncomputable def kT (L c : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 - fZ L z) * fX L z / (2 * (z.1 + fP L z.2)) +
    (1 - fX L z) * fZ L z / (2 * (1 - z.1 + fQ L z.2)) +
    (1 - fX L z) * (1 - fZ L z) * (coN L c * (z.2 * (L - z.2) * L))

/-- `∂ₜU - 2 ∂ᵣU` up to the positive factor `amp`. -/
noncomputable def kD (L c : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 - fZ L z) * fX L z / (z.1 + fP L z.2) * (1 / 2 + z.1 * (1 / z.2 - 5 / (L - z.2))) +
    (1 - fX L z) * fZ L z / (1 - z.1 + fQ L z.2) *
      (1 / 2 - (1 - z.1) * (5 / z.2 - 1 / (L - z.2))) +
    (1 - fX L z) * (1 - fZ L z) * (coN L c * (z.2 * (L - z.2) * (L - 4) +
      2 * (1 - z.1) * (L - z.2) ^ 2 + 2 * z.1 * z.2 ^ 2) - 2 * kap L c * (z.2 * (L - z.2)))

/-- The positive factor of the derivatives. -/
noncomputable def amp (L c : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (expo L c z) / (numA L c z + (1 - fZ L z)) ^ 2

/-- The derivative of the profile in `t` at fixed `r`. -/
noncomputable def profT (L c : ℝ) (z : ℝ × ℝ) : ℝ := amp L c z * kT L c z

/-- The derivative of the profile in `r` at fixed `t`. -/
noncomputable def profR (L c : ℝ) (z : ℝ × ℝ) : ℝ := amp L c z * ((kT L c z - kD L c z) / 2)

/-- The velocity `dr/dt` of the trajectories. -/
noncomputable def vel (L c : ℝ) (z : ℝ × ℝ) : ℝ := -(2 * kT L c z) / (kT L c z + kD L c z)

/-- The derivative of the velocity in `r`. -/
noncomputable def velR (L c : ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ (vel L c) z (0, 1)

/-! ### The point reflection -/

lemma fP_symm (L r : ℝ) : fP L (L - r) = fQ L r := by unfold fP fQ; ring
lemma fQ_symm (L r : ℝ) : fQ L (L - r) = fP L r := by unfold fP fQ; ring
lemma fX_symm (L t r : ℝ) : fX L (1 - t, L - r) = fZ L (t, r) := by simp only [fX, fZ, fP_symm]
lemma fZ_symm (L t r : ℝ) : fZ L (1 - t, L - r) = fX L (t, r) := by
  simp only [fX, fZ, fQ_symm, sub_sub_cancel]

lemma kT_symm {L c t r : ℝ} : kT L c (1 - t, L - r) = kT L c (t, r) := by
  unfold kT; simp only [fX_symm, fZ_symm, fP_symm, fQ_symm, sub_sub_cancel]; ring

lemma kD_symm {L c t r : ℝ} : kD L c (1 - t, L - r) = kD L c (t, r) := by
  unfold kD; simp only [fX_symm, fZ_symm, fP_symm, fQ_symm, sub_sub_cancel]; ring

lemma vel_symm {L c t r : ℝ} : vel L c (1 - t, L - r) = vel L c (t, r) := by
  rw [vel, kT_symm, kD_symm, vel]

section
variable {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))

/-! ### Elementary bounds -/

lemma P_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < fP L z.2 :=
  mul_pos hz.2.1 (pow_pos (sub_pos.2 hz.2.2) 5)

lemma Q_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < fQ L z.2 :=
  mul_pos (pow_pos hz.2.1 5) (sub_pos.2 hz.2.2)

lemma dP_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < z.1 + fP L z.2 := by linarith [P_pos hz, hz.1.1]

lemma dQ_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < 1 - z.1 + fQ L z.2 := by
  linarith [Q_pos hz, hz.1.2]

lemma symm_mem {z : ℝ × ℝ} (hz : z ∈ strip L) : (1 - z.1, L - z.2) ∈ strip L :=
  ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩

lemma X_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < fX L z := Real.sqrt_pos.2 (div_pos (P_pos hz) (dP_pos hz))
lemma Z_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < fZ L z := Real.sqrt_pos.2 (div_pos (Q_pos hz) (dQ_pos hz))

lemma X_sq {z : ℝ × ℝ} (hz : z ∈ strip L) : fX L z ^ 2 = fP L z.2 / (z.1 + fP L z.2) :=
  Real.sq_sqrt (div_pos (P_pos hz) (dP_pos hz)).le
lemma Z_sq {z : ℝ × ℝ} (hz : z ∈ strip L) : fZ L z ^ 2 = fQ L z.2 / (1 - z.1 + fQ L z.2) :=
  Real.sq_sqrt (div_pos (Q_pos hz) (dQ_pos hz)).le

lemma one_sub_X_sq {z : ℝ × ℝ} (hz : z ∈ strip L) : 1 - fX L z ^ 2 = z.1 / (z.1 + fP L z.2) := by
  rw [X_sq hz]; have := (dP_pos hz).ne'; field_simp; ring
lemma one_sub_Z_sq {z : ℝ × ℝ} (hz : z ∈ strip L) :
    1 - fZ L z ^ 2 = (1 - z.1) / (1 - z.1 + fQ L z.2) := by
  rw [Z_sq hz]; have := (dQ_pos hz).ne'; field_simp; ring

lemma X_le {z : ℝ × ℝ} (hz : z ∈ strip L) : fX L z ≤ 1 := by
  have h1 := one_sub_X_sq hz
  have h2 := div_nonneg hz.1.1 (dP_pos hz).le
  nlinarith [X_pos hz]
lemma Z_le {z : ℝ × ℝ} (hz : z ∈ strip L) : fZ L z ≤ 1 := by
  have h1 := one_sub_Z_sq hz
  have h2 := div_nonneg (sub_nonneg.2 hz.1.2) (dQ_pos hz).le
  nlinarith [Z_pos hz]

/-- `1 - X` is comparable to `t / (t+P)`. -/
lemma one_sub_X_ge {z : ℝ × ℝ} (hz : z ∈ strip L) : z.1 / (z.1 + fP L z.2) ≤ 2 * (1 - fX L z) := by
  rw [← one_sub_X_sq hz]; nlinarith [X_pos hz, X_le hz]
lemma one_sub_Z_ge {z : ℝ × ℝ} (hz : z ∈ strip L) :
    (1 - z.1) / (1 - z.1 + fQ L z.2) ≤ 2 * (1 - fZ L z) := by
  rw [← one_sub_Z_sq hz]; nlinarith [Z_pos hz, Z_le hz]

lemma one_sub_X_pos {z : ℝ × ℝ} (hz : z ∈ strip L) (h : 0 < z.1) : 0 < 1 - fX L z := by
  have := one_sub_X_ge hz; have := div_pos h (dP_pos hz); linarith
lemma one_sub_Z_pos {z : ℝ × ℝ} (hz : z ∈ strip L) (h : z.1 < 1) : 0 < 1 - fZ L z := by
  have := one_sub_Z_ge hz; have := div_pos (sub_pos.2 h) (dQ_pos hz); linarith

/-- The negative part of the first term of `kD`. -/
lemma termX {z : ℝ × ℝ} (hz : z ∈ strip L) (hL : 4 < L) : -((1 - fX L z) * (40 * (z.2 * (L - z.2)))) ≤
    fX L z / (z.1 + fP L z.2) * (1 / 2 + z.1 * (1 / z.2 - 5 / (L - z.2))) := by
  have hX := X_pos hz
  have hX1 := X_le hz
  have hd := dP_pos hz
  have hP := P_pos hz
  have hge := one_sub_X_ge hz
  have hsq := X_sq hz
  obtain ⟨t, r⟩ := z
  have ht0 : 0 ≤ t := hz.1.1
  have hr : 0 < r := hz.2.1
  have hw : 0 < L - r := sub_pos.2 hz.2.2
  simp only at *
  set X := fX L (t, r)
  set P := fP L r with hPd
  have hR : 0 ≤ (1 - X) * (40 * (r * (L - r))) := mul_nonneg (by linarith) (by positivity)
  have e0 : 1 / 2 + t * (1 / r - 5 / (L - r)) = 1 / 2 + t * ((L - 6 * r) / (r * (L - r))) := by
    field_simp; ring
  rcases le_or_gt 0 (1 / 2 + t * (1 / r - 5 / (L - r))) with h | h
  · have : 0 ≤ X / (t + P) * (1 / 2 + t * (1 / r - 5 / (L - r))) := by positivity
    linarith
  · -- here `L < 6 r` and `L - r < 10 t`
    have h1 : 5 / (L - r) * t > 1 / 2 := by
      have : 0 ≤ t * (1 / r) := by positivity
      linarith
    have ht : 0 < t := by
      rcases ht0.eq_or_lt with h2 | h2
      · rw [← h2] at h1; norm_num at h1
      · exact h2
    have h2 : L - r < 10 * t := by
      rw [gt_iff_lt, div_mul_eq_mul_div, lt_div_iff₀ hw] at h1; linarith
    have h3 : L < 6 * r := by
      by_contra hcon
      rw [e0] at h
      have : 0 ≤ t * ((L - 6 * r) / (r * (L - r))) := by
        have : 0 ≤ L - 6 * r := by linarith
        positivity
      linarith
    have h4 : -(t * (5 / (L - r))) ≤ 1 / 2 + t * (1 / r - 5 / (L - r)) := by
      have : 0 ≤ t * (1 / r) := by positivity
      linarith
    -- `X ≤ √(10 r) (L-r)²`, in the form `X ≤ 4 r (L-r)²`
    have h5 : X ≤ 4 * (r * (L - r) ^ 2) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [hsq, div_le_iff₀ hd]
      have a1 : P = r * (L - r) ^ 5 := rfl
      have a2 : P * (L - r) ≤ 16 * (r * (L - r) ^ 2) ^ 2 * t * (L - r) := by
        have a3 : (4 * (L - r)) * (r * (L - r) ^ 5) ≤ (6 * r) * (10 * t) * (r * (L - r) ^ 5) := by
          have : 4 * (L - r) ≤ (6 * r) * (10 * t) := by nlinarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
        rw [a1]; nlinarith [a3]
      have a4 := le_of_mul_le_mul_right a2 hw
      nlinarith [mul_nonneg (sq_nonneg (r * (L - r) ^ 2)) hP.le]
    calc -((1 - X) * (40 * (r * (L - r))))
        ≤ -(t / (t + P) / 2 * (40 * (r * (L - r)))) := by
          apply neg_le_neg
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = -(4 * (r * (L - r) ^ 2) / (t + P) * (t * (5 / (L - r)))) := by field_simp; ring
      _ ≤ -(X / (t + P) * (t * (5 / (L - r)))) := by
          apply neg_le_neg; gcongr
      _ = X / (t + P) * -(t * (5 / (L - r))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

lemma termZ {z : ℝ × ℝ} (hz : z ∈ strip L) (hL : 4 < L) : -((1 - fZ L z) * (40 * (z.2 * (L - z.2)))) ≤
    fZ L z / (1 - z.1 + fQ L z.2) * (1 / 2 - (1 - z.1) * (5 / z.2 - 1 / (L - z.2))) := by
  have := termX (symm_mem hz) hL
  simp only [fX_symm, fP_symm, sub_sub_cancel] at this
  refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))

include hL hc

lemma coN_pos : 0 < coN L c := div_pos (by linarith [kap_pos hL hc]) (by linarith)

omit hc in
lemma coN_mul : coN L c * (L - 4) = 80 + 2 * kap L c := div_mul_cancel₀ _ (by linarith)

omit hc in
/-- The third term of `kD` compensates the two others. -/
lemma term3 (z : ℝ × ℝ) : 80 * (z.2 * (L - z.2)) +
    2 * coN L c * ((1 - z.1) * (L - z.2) ^ 2 + z.1 * z.2 ^ 2) =
    coN L c * (z.2 * (L - z.2) * (L - 4) + 2 * (1 - z.1) * (L - z.2) ^ 2 + 2 * z.1 * z.2 ^ 2) -
      2 * kap L c * (z.2 * (L - z.2)) := by
  linear_combination (-(z.2 * (L - z.2))) * (coN_mul (c := c) hL)

lemma kT_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < kT L c z := by
  have h1 := dP_pos hz
  have h2 := dQ_pos hz
  have hX := X_pos hz
  have hZ := Z_pos hz
  have hX1 := sub_nonneg.2 (X_le hz)
  have hZ1 := sub_nonneg.2 (Z_le hz)
  have h6 := (coN_pos hL hc).le
  have h7 : 0 < z.2 := hz.2.1
  have h8 : 0 < L - z.2 := sub_pos.2 hz.2.2
  have hL0 : 0 < L := by linarith
  unfold kT
  rcases hz.1.2.lt_or_eq with h | h
  · have := one_sub_Z_pos hz h
    positivity
  · have := one_sub_X_pos hz (by rw [h]; exact one_pos)
    have : 0 < (1 - fX L z) * fZ L z / (2 * (1 - z.1 + fQ L z.2)) := by positivity
    have : 0 ≤ (1 - fZ L z) * fX L z / (2 * (z.1 + fP L z.2)) := by positivity
    have : 0 ≤ (1 - fX L z) * (1 - fZ L z) * (coN L c * (z.2 * (L - z.2) * L)) := by positivity
    linarith

lemma kD_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < kD L c z := by
  have h1 := dP_pos hz
  have h2 := dQ_pos hz
  have hX := X_pos hz
  have hZ := Z_pos hz
  have hX1 := sub_nonneg.2 (X_le hz)
  have hZ1 := sub_nonneg.2 (Z_le hz)
  have h6 := coN_pos hL hc
  have h7 : 0 < z.2 := hz.2.1
  have h8 : 0 < L - z.2 := sub_pos.2 hz.2.2
  have h4 : 0 ≤ z.1 := hz.1.1
  have h5 : 0 ≤ 1 - z.1 := sub_nonneg.2 hz.1.2
  have e1 := mul_le_mul_of_nonneg_left (termX hz hL) hZ1
  have e2 := mul_le_mul_of_nonneg_left (termZ hz hL) hX1
  have e3 := term3 (c := c) hL z
  have key : (1 - fX L z) * (1 - fZ L z) *
      (2 * coN L c * ((1 - z.1) * (L - z.2) ^ 2 + z.1 * z.2 ^ 2)) ≤ kD L c z := by
    unfold kD
    rw [← e3, mul_div_assoc, mul_div_assoc]
    linarith
  rcases h4.eq_or_lt with h | h
  · have a1 : fX L z = 1 := by
      have := one_sub_X_sq hz
      rw [← h, zero_div] at this; nlinarith
    have a2 := one_sub_Z_pos hz (by rw [← h]; exact one_pos)
    have a3 : kD L c z = (1 - fZ L z) / (z.1 + fP L z.2) * (1 / 2) := by
      unfold kD; rw [a1, ← h]; ring
    rw [a3]; positivity
  rcases h5.eq_or_lt with h' | h'
  · have a1 : fZ L z = 1 := by
      have := one_sub_Z_sq hz
      rw [← h', zero_div] at this; nlinarith
    have a2 := one_sub_X_pos hz h
    have a3 : kD L c z = (1 - fX L z) / (1 - z.1 + fQ L z.2) * (1 / 2) := by
      unfold kD; rw [a1, ← h']; ring
    rw [a3]; positivity
  · have a1 := one_sub_X_pos hz h
    have a2 := one_sub_Z_pos hz (by linarith)
    have : 0 < (1 - fX L z) * (1 - fZ L z) *
      (2 * coN L c * ((1 - z.1) * (L - z.2) ^ 2 + z.1 * z.2 ^ 2)) := by positivity
    linarith

omit hc in
lemma den_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < numA L c z + (1 - fZ L z) := by
  have hX1 := sub_nonneg.2 (X_le hz)
  have hZ1 := sub_nonneg.2 (Z_le hz)
  have h3 := Real.exp_pos (expo L c z)
  unfold numA
  rcases hz.1.2.lt_or_eq with h | h
  · have := one_sub_Z_pos hz h
    positivity
  · have := one_sub_X_pos hz (by rw [h]; exact one_pos)
    positivity

omit hc in
lemma amp_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < amp L c z :=
  div_pos (Real.exp_pos _) (pow_pos (den_pos hL hz) 2)

/-! ### Derivatives of the profile -/

omit hL hc in
lemma contDiff_expo : ContDiff ℝ ∞ (expo L c) := by unfold expo; fun_prop

omit hL hc in
lemma contDiffAt_X {z : ℝ × ℝ} (hz : z ∈ strip L) : ContDiffAt ℝ ∞ (fX L) z := by
  unfold fX
  refine ContDiffAt.sqrt ?_ (div_pos (P_pos hz) (dP_pos hz)).ne'
  refine ContDiffAt.div ?_ ?_ (dP_pos hz).ne' <;> unfold fP <;> fun_prop

omit hL hc in
lemma contDiffAt_Z {z : ℝ × ℝ} (hz : z ∈ strip L) : ContDiffAt ℝ ∞ (fZ L) z := by
  unfold fZ
  refine ContDiffAt.sqrt ?_ (div_pos (Q_pos hz) (dQ_pos hz)).ne'
  refine ContDiffAt.div ?_ ?_ (dQ_pos hz).ne' <;> unfold fQ <;> fun_prop

omit hL hc in
lemma contDiffAt_numA {z : ℝ × ℝ} (hz : z ∈ strip L) : ContDiffAt ℝ ∞ (numA L c) z :=
  (contDiffAt_const.sub (contDiffAt_X hz)).mul contDiff_expo.contDiffAt.exp

omit hc in
lemma contDiffAt_prof {z : ℝ × ℝ} (hz : z ∈ strip L) : ContDiffAt ℝ ∞ (prof L c) z :=
  (contDiffAt_numA hz).div ((contDiffAt_numA hz).add (contDiffAt_const.sub (contDiffAt_Z hz)))
    (den_pos hL hz).ne'

omit hL hc in
lemma contDiffAt_kT {z : ℝ × ℝ} (hz : z ∈ strip L) : ContDiffAt ℝ ∞ (kT L c) z := by
  have h1 := (dP_pos hz).ne'
  have h2 := (dQ_pos hz).ne'
  have hX := contDiffAt_X hz
  have hZ := contDiffAt_Z hz
  have a1 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => 2 * (z.1 + fP L z.2)) z := by unfold fP; fun_prop
  have a2 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => 2 * (1 - z.1 + fQ L z.2)) z := by unfold fQ; fun_prop
  unfold kT
  refine ContDiffAt.add (ContDiffAt.add ?_ ?_) ?_
  · exact ContDiffAt.div (by fun_prop) a1 (by simpa using h1)
  · exact ContDiffAt.div (by fun_prop) a2 (by simpa using h2)
  · fun_prop

omit hL hc in
lemma contDiffAt_kD {z : ℝ × ℝ} (hz : z ∈ strip L) : ContDiffAt ℝ ∞ (kD L c) z := by
  have h1 := (dP_pos hz).ne'
  have h2 := (dQ_pos hz).ne'
  have h3 : z.2 ≠ 0 := hz.2.1.ne'
  have h4 : L - z.2 ≠ 0 := (sub_pos.2 hz.2.2).ne'
  have hX := contDiffAt_X hz
  have hZ := contDiffAt_Z hz
  have a1 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => z.1 + fP L z.2) z := by unfold fP; fun_prop
  have a2 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => 1 - z.1 + fQ L z.2) z := by unfold fQ; fun_prop
  have b1 : ∀ k : ℝ, ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => k / z.2) z := fun k =>
    ContDiffAt.div (by fun_prop) (by fun_prop) h3
  have b2 : ∀ k : ℝ, ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => k / (L - z.2)) z := fun k =>
    ContDiffAt.div (by fun_prop) (by fun_prop) h4
  have b3 := b1 1; have b4 := b1 5; have b5 := b2 1; have b6 := b2 5
  unfold kD
  refine ContDiffAt.add (ContDiffAt.add ?_ ?_) ?_
  · exact (ContDiffAt.div (by fun_prop) a1 h1).mul (by fun_prop)
  · exact (ContDiffAt.div (by fun_prop) a2 h2).mul (by fun_prop)
  · fun_prop

omit hc in
lemma contDiffAt_amp {z : ℝ × ℝ} (hz : z ∈ strip L) : ContDiffAt ℝ ∞ (amp L c) z :=
  contDiff_expo.contDiffAt.exp.div
    (((contDiffAt_numA hz).add (contDiffAt_const.sub (contDiffAt_Z hz))).pow 2)
    (pow_pos (den_pos hL hz) 2).ne'

lemma contDiffAt_vel {z : ℝ × ℝ} (hz : z ∈ strip L) : ContDiffAt ℝ ∞ (vel L c) z := by
  have h1 := contDiffAt_kT (c := c) hz
  have h2 := contDiffAt_kD (c := c) hz
  exact (contDiffAt_const.mul h1).neg.div (h1.add h2) (add_pos (kT_pos hL hc hz) (kD_pos hL hc hz)).ne'

omit hL hc in
lemma hasDerivAt_X_t {t r : ℝ} (hz : (t, r) ∈ strip L) :
    HasDerivAt (fun t => fX L (t, r)) (-(fX L (t, r) / (2 * (t + fP L r)))) t := by
  have h1 := dP_pos hz
  have hP := P_pos hz
  have hX := X_pos hz
  have hs := X_sq hz
  simp only at h1 hP hs
  have h2 := ((hasDerivAt_const t (fP L r)).div ((hasDerivAt_id t).add_const (fP L r)) h1.ne').sqrt
    (div_pos hP h1).ne'
  refine h2.congr_deriv ?_
  change _ / (2 * fX L (t, r)) = _
  have hs' : fX L (t, r) ^ 2 * (t + fP L r) = fP L r := by rw [hs]; field_simp
  simp only [id]
  field_simp
  linear_combination hs'

omit hL hc in
lemma hasDerivAt_Z_t {t r : ℝ} (hz : (t, r) ∈ strip L) :
    HasDerivAt (fun t => fZ L (t, r)) (fZ L (t, r) / (2 * (1 - t + fQ L r))) t := by
  have h := (hasDerivAt_X_t (symm_mem hz)).scomp t ((hasDerivAt_id t).const_sub 1)
  simp only [fX_symm, fP_symm] at h
  refine (h.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp [fX_symm]

omit hL hc in
lemma hasDerivAt_X_r {t r : ℝ} (hz : (t, r) ∈ strip L) :
    HasDerivAt (fun r => fX L (t, r))
      (fX L (t, r) * (t / (t + fP L r)) * (1 / r - 5 / (L - r)) / 2) r := by
  have h1 := dP_pos hz
  have hP := P_pos hz
  have hX := X_pos hz
  have hs := X_sq hz
  have hr : r ≠ 0 := hz.2.1.ne'
  have hw : L - r ≠ 0 := (sub_pos.2 hz.2.2).ne'
  simp only at h1 hP hs
  have dP : HasDerivAt (fP L) (fP L r * (1 / r - 5 / (L - r))) r := by
    refine ((hasDerivAt_id r).mul (((hasDerivAt_id r).const_sub L).pow 5)).congr_deriv ?_
    simp only [fP, id, Pi.pow_apply]; field_simp; push_cast; ring
  have h2 := (dP.div (dP.const_add t) h1.ne').sqrt (div_pos hP h1).ne'
  refine h2.congr_deriv ?_
  change _ / (2 * fX L (t, r)) = _
  have hs' : fX L (t, r) ^ 2 * (t + fP L r) = fP L r := by rw [hs]; field_simp
  generalize 1 / r - 5 / (L - r) = b
  field_simp
  linear_combination (-(t * b)) * hs'

omit hL hc in
lemma hasDerivAt_Z_r {t r : ℝ} (hz : (t, r) ∈ strip L) :
    HasDerivAt (fun r => fZ L (t, r))
      (fZ L (t, r) * ((1 - t) / (1 - t + fQ L r)) * (5 / r - 1 / (L - r)) / 2) r := by
  have h := (hasDerivAt_X_r (symm_mem hz)).scomp r ((hasDerivAt_id r).const_sub L)
  simp only [fX_symm, fP_symm, sub_sub_cancel] at h
  refine (h.congr_deriv (by simp; ring)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp [fX_symm]

omit hc in
lemma hasDerivAt_prof_t {z : ℝ × ℝ} (hz : z ∈ strip L) :
    HasDerivAt (fun t => prof L c (t, z.2)) (profT L c z) z.1 := by
  obtain ⟨t, r⟩ := z
  have h1 := (dP_pos hz).ne'
  have h2 := (dQ_pos hz).ne'
  have h3 := (den_pos (c := c) hL hz).ne'
  simp only at h1 h2 h3 ⊢
  have i := hasDerivAt_id t
  have dG : HasDerivAt (fun t => expo L c (t, r)) (coN L c * (r * (L - r) * L)) t := by
    have := (((i.const_mul (r ^ 2 * (L - r))).sub ((i.const_sub 1).const_mul
      (r * (L - r) ^ 2))).const_mul (coN L c)).const_add
        (gam c + kap L c * (L * r ^ 2 / 2 - r ^ 3 / 3))
    exact this.congr_deriv (by ring)
  have dA := ((hasDerivAt_X_t hz).const_sub 1).mul dG.exp
  have dB := (hasDerivAt_Z_t hz).const_sub 1
  have := dA.div (dA.add dB) h3
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [profT, amp, div_mul_eq_mul_div]
  change _ / (numA L c (t, r) + (1 - fZ L (t, r))) ^ 2 = _
  congr 1
  unfold kT
  simp only
  generalize Real.exp (expo L c (t, r)) = e
  generalize fX L (t, r) = X
  generalize fZ L (t, r) = Z
  generalize fP L r = P at *
  generalize fQ L r = Q at *
  field_simp
  ring

lemma hasDerivAt_prof_r {z : ℝ × ℝ} (hz : z ∈ strip L) :
    HasDerivAt (fun r => prof L c (z.1, r)) (profR L c z) z.2 := by
  obtain ⟨t, r⟩ := z
  have h1 := (dP_pos hz).ne'
  have h2 := (dQ_pos hz).ne'
  have h3 := (den_pos (c := c) hL hz).ne'
  simp only at h1 h2 h3 ⊢
  have i := hasDerivAt_id r
  have w := i.const_sub L
  have dG : HasDerivAt (fun r => expo L c (t, r))
      (kap L c * (r * (L - r)) + coN L c * ((2 * r * (L - r) - r ^ 2) * t -
        ((L - r) ^ 2 - 2 * r * (L - r)) * (1 - t))) r := by
    have := ((((i.pow 2).const_mul L).div_const 2).sub ((i.pow 3).div_const 3)).const_mul (kap L c)
      |>.const_add (gam c) |>.add
      (((((i.pow 2).mul w).mul_const t).sub ((i.mul (w.pow 2)).mul_const (1 - t))).const_mul
        (coN L c))
    refine this.congr_deriv ?_
    simp only [id, Pi.pow_apply]; push_cast; ring
  have dA := ((hasDerivAt_X_r hz).const_sub 1).mul dG.exp
  have dB := (hasDerivAt_Z_r hz).const_sub 1
  have := dA.div (dA.add dB) h3
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [profR, amp, div_mul_eq_mul_div]
  change _ / (numA L c (t, r) + (1 - fZ L (t, r))) ^ 2 = _
  congr 1
  unfold kT kD
  simp only
  generalize Real.exp (expo L c (t, r)) = e
  generalize fX L (t, r) = X
  generalize fZ L (t, r) = Z
  generalize fP L r = P at *
  generalize fQ L r = Q at *
  generalize 1 / r - 5 / (L - r) = b
  generalize 5 / r - 1 / (L - r) = b'
  field_simp
  ring

lemma hasFDerivAt_prof {z : ℝ × ℝ} (hz : z ∈ strip L) : HasFDerivAt (prof L c)
    (profT L c z • ContinuousLinearMap.fst ℝ ℝ ℝ + profR L c z • ContinuousLinearMap.snd ℝ ℝ ℝ)
    z := by
  have hd := ((contDiffAt_prof (c := c) hL hz).differentiableAt (by simp)).hasFDerivAt
  have h1 : fderiv ℝ (prof L c) z (1, 0) = profT L c z :=
    (hd.comp_hasDerivAt (f := fun t => (t, z.2)) z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const _ _))).unique (hasDerivAt_prof_t hL hz)
  have h2 : fderiv ℝ (prof L c) z (0, 1) = profR L c z :=
    (hd.comp_hasDerivAt (f := fun r => (z.1, r)) z.2
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id z.2))).unique (hasDerivAt_prof_r hL hc hz)
  refine hd.congr_fderiv ?_
  ext <;> simp [h1, h2]

lemma vel_neg {z : ℝ × ℝ} (hz : z ∈ strip L) : vel L c z < 0 :=
  div_neg_of_neg_of_pos (by linarith [kT_pos hL hc hz]) (add_pos (kT_pos hL hc hz) (kD_pos hL hc hz))

lemma vel_gt {z : ℝ × ℝ} (hz : z ∈ strip L) : -2 < vel L c z := by
  have h1 := kT_pos hL hc hz
  have h2 := kD_pos hL hc hz
  rw [vel, lt_div_iff₀ (add_pos h1 h2)]; linarith

end

end EntropicTime.Jump.Low
