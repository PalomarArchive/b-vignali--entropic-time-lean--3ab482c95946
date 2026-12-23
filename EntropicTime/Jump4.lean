module

public import Mathlib
public import EntropicTime.Jump3

/-!
# A jump without defect, part 4: an explicit profile

An explicit function `prof` on the strip `[0, 1] × (0, L)`, `L > 4`, equal to `0` and `1` on the faces,
with timelike differential, with the limits `c` at `r = 0` and `1 - c` at `r = L`, and whose
trajectories do not come near `r = 0` and `r = L`.

With `P = r (L-r)³`, `Q = r³ (L-r)` it is given by
`U / (1 - U) = e ^ G · t (1-t+Q) / ((1-t) (t+P))`,
`G = γ r + N (r² (L-r) t - r (L-r)² (1-t))`, `γ` being a cubic polynomial with
`γ 0 = log (c / (1-c)) = - γ L`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump

/-- `log (c / (1 - c))`. -/
noncomputable def gam (c : ℝ) : ℝ := Real.log (c / (1 - c))

/-- The coefficient of the cubic `γ`: `γ' = kap · r (L - r)`. -/
noncomputable def kap (L c : ℝ) : ℝ := -12 * gam c / L ^ 3

/-- The coefficient `N`, large enough to make the differential timelike. -/
noncomputable def coN (L c : ℝ) : ℝ := (19 + 2 * kap L c) / (L - 4)

/-- The exponent `G` of the profile. -/
noncomputable def expo (L c : ℝ) (z : ℝ × ℝ) : ℝ :=
  gam c + kap L c * (L * z.2 ^ 2 / 2 - z.2 ^ 3 / 3) +
    coN L c * (z.2 ^ 2 * (L - z.2) * z.1 - z.2 * (L - z.2) ^ 2 * (1 - z.1))

/-- The numerator of the profile. -/
noncomputable def numA (L c : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 * (1 - z.1 + z.2 ^ 3 * (L - z.2)) * Real.exp (expo L c z)

/-- The complement of the numerator in the denominator. -/
noncomputable def numB (L : ℝ) (z : ℝ × ℝ) : ℝ := (1 - z.1) * (z.1 + z.2 * (L - z.2) ^ 3)

/-- **The profile**, a function of `(t, r)`, `r = x - t`. -/
noncomputable def prof (L c : ℝ) (z : ℝ × ℝ) : ℝ := numA L c z / (numA L c z + numB L z)

/-- `∂ₜU` up to the positive factor `amp`. -/
noncomputable def kT (L c : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 - z.1) * (z.2 * (L - z.2) ^ 3) / (z.1 + z.2 * (L - z.2) ^ 3) +
    z.1 * (z.2 ^ 3 * (L - z.2)) / (1 - z.1 + z.2 ^ 3 * (L - z.2)) +
    z.1 * (1 - z.1) * (coN L c * (z.2 * (L - z.2) * L))

/-- `∂ₜU - 2 ∂ᵣU` up to the positive factor `amp`. -/
noncomputable def kD (L c : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 - z.1) * (z.2 * (L - z.2) ^ 3 + 2 * ((L - z.2) ^ 2 * (L - z.2 - 3 * z.2)) * z.1) /
      (z.1 + z.2 * (L - z.2) ^ 3) +
    z.1 * (z.2 ^ 3 * (L - z.2) - 2 * (z.2 ^ 2 * (3 * (L - z.2) - z.2)) * (1 - z.1)) /
      (1 - z.1 + z.2 ^ 3 * (L - z.2)) +
    z.1 * (1 - z.1) * (coN L c * (z.2 * (L - z.2) * (L - 4) + 2 * (1 - z.1) * (L - z.2) ^ 2 +
      2 * z.1 * z.2 ^ 2) - 2 * kap L c * (z.2 * (L - z.2)))

/-- The positive factor of the derivatives. -/
noncomputable def amp (L c : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 - z.1 + z.2 ^ 3 * (L - z.2)) * (z.1 + z.2 * (L - z.2) ^ 3) * Real.exp (expo L c z) /
    (numA L c z + numB L z) ^ 2

/-- The derivative of the profile in `t` at fixed `r`. -/
noncomputable def profT (L c : ℝ) (z : ℝ × ℝ) : ℝ := amp L c z * kT L c z

/-- The derivative of the profile in `r` at fixed `t`. -/
noncomputable def profR (L c : ℝ) (z : ℝ × ℝ) : ℝ := amp L c z * ((kT L c z - kD L c z) / 2)

/-- The velocity `dr/dt` of the trajectories. -/
noncomputable def vel (L c : ℝ) (z : ℝ × ℝ) : ℝ := -(2 * kT L c z) / (kT L c z + kD L c z)

/-- The derivative of the velocity in `r`. -/
noncomputable def velR (L c : ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ (vel L c) z (0, 1)

section
variable {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
include hL hc

lemma kap_pos : 0 < kap L c := by
  have h1 : gam c < 0 := by
    refine Real.log_neg (div_pos hc.1 (by linarith [hc.2])) ?_
    rw [div_lt_one (by linarith [hc.2])]; linarith [hc.2]
  have : 0 < L ^ 3 := by positivity
  exact div_pos (by linarith) this

lemma coN_pos : 0 < coN L c := div_pos (by linarith [kap_pos hL hc]) (by linarith)

omit hc in
lemma coN_mul : coN L c * (L - 4) = 19 + 2 * kap L c := div_mul_cancel₀ _ (by linarith)

omit hc hL in
lemma P_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < z.2 * (L - z.2) ^ 3 :=
  mul_pos hz.2.1 (pow_pos (sub_pos.2 hz.2.2) 3)

omit hc hL in
lemma Q_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < z.2 ^ 3 * (L - z.2) :=
  mul_pos (pow_pos hz.2.1 3) (sub_pos.2 hz.2.2)

omit hc hL in
lemma dP_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < z.1 + z.2 * (L - z.2) ^ 3 := by
  linarith [P_pos hz, hz.1.1]

omit hc hL in
lemma dQ_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < 1 - z.1 + z.2 ^ 3 * (L - z.2) := by
  linarith [Q_pos hz, hz.1.2]

omit hc in
lemma den_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < numA L c z + numB L z := by
  have h1 := dP_pos hz
  have h2 := dQ_pos hz
  have h3 := Real.exp_pos (expo L c z)
  have h4 : 0 ≤ z.1 := hz.1.1
  have h5 : 0 ≤ 1 - z.1 := sub_nonneg.2 hz.1.2
  unfold numA numB
  rcases h4.eq_or_lt with h | h
  · have : 0 ≤ z.1 * (1 - z.1 + z.2 ^ 3 * (L - z.2)) * Real.exp (expo L c z) := by positivity
    have h6 : 0 < (1 - z.1) * (z.1 + z.2 * (L - z.2) ^ 3) := mul_pos (by linarith) h1
    linarith
  · have : 0 < z.1 * (1 - z.1 + z.2 ^ 3 * (L - z.2)) * Real.exp (expo L c z) := by positivity
    have h6 : 0 ≤ (1 - z.1) * (z.1 + z.2 * (L - z.2) ^ 3) := mul_nonneg h5 h1.le
    linarith

omit hc in
lemma amp_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < amp L c z := by
  have h1 := dP_pos hz
  have h2 := dQ_pos hz
  have h3 := den_pos (c := c) hL hz
  unfold amp; positivity

lemma kT_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < kT L c z := by
  have h1 := dP_pos hz
  have h2 := dQ_pos hz
  have hP := P_pos hz
  have hQ := Q_pos hz
  have h4 : 0 ≤ z.1 := hz.1.1
  have h5 : 0 ≤ 1 - z.1 := sub_nonneg.2 hz.1.2
  have h6 := (coN_pos hL hc).le
  have h7 : 0 < z.2 := hz.2.1
  have h8 : 0 < L - z.2 := sub_pos.2 hz.2.2
  have a3 : 0 ≤ z.1 * (1 - z.1) * (coN L c * (z.2 * (L - z.2) * L)) := by
    have : 0 < L := by linarith
    positivity
  unfold kT
  rcases h4.eq_or_lt with h | h
  · have a1 : 0 < (1 - z.1) * (z.2 * (L - z.2) ^ 3) / (z.1 + z.2 * (L - z.2) ^ 3) :=
      div_pos (mul_pos (by linarith) hP) h1
    have a2 : 0 ≤ z.1 * (z.2 ^ 3 * (L - z.2)) / (1 - z.1 + z.2 ^ 3 * (L - z.2)) :=
      div_nonneg (mul_nonneg h4 hQ.le) h2.le
    linarith
  · have a1 : 0 ≤ (1 - z.1) * (z.2 * (L - z.2) ^ 3) / (z.1 + z.2 * (L - z.2) ^ 3) :=
      div_nonneg (mul_nonneg h5 hP.le) h1.le
    have a2 : 0 < z.1 * (z.2 ^ 3 * (L - z.2)) / (1 - z.1 + z.2 ^ 3 * (L - z.2)) :=
      div_pos (mul_pos h hQ) h2
    linarith

omit hc in
/-- The first term of `kD` is bounded below. -/
lemma term1 {z : ℝ × ℝ} (hz : z ∈ strip L) : -(9 * (z.2 * (L - z.2)) * z.1) ≤
    (z.2 * (L - z.2) ^ 3 + 2 * ((L - z.2) ^ 2 * (L - z.2 - 3 * z.2)) * z.1) /
      (z.1 + z.2 * (L - z.2) ^ 3) := by
  have h1 := dP_pos hz
  have hP := P_pos hz
  have h4 : 0 ≤ z.1 := hz.1.1
  have h7 : 0 < z.2 := hz.2.1
  have h8 : 0 < L - z.2 := sub_pos.2 hz.2.2
  rw [le_div_iff₀ h1]
  have e1 : 0 ≤ z.2 * (L - z.2) * (L - z.2 - 3 * z.1) ^ 2 := by positivity
  have e2 : 0 ≤ (L - z.2) ^ 3 * z.1 := by positivity
  have e3 : 0 ≤ (z.2 * (L - z.2)) * z.1 * (z.2 * (L - z.2) ^ 3) := by positivity
  nlinarith

omit hc hL in
/-- The second term of `kD` is bounded below. -/
lemma term2 {z : ℝ × ℝ} (hz : z ∈ strip L) : -(9 * (z.2 * (L - z.2)) * (1 - z.1)) ≤
    (z.2 ^ 3 * (L - z.2) - 2 * (z.2 ^ 2 * (3 * (L - z.2) - z.2)) * (1 - z.1)) /
      (1 - z.1 + z.2 ^ 3 * (L - z.2)) := by
  have h1 := dQ_pos hz
  have hP := Q_pos hz
  have h4 : 0 ≤ 1 - z.1 := sub_nonneg.2 hz.1.2
  have h7 : 0 < z.2 := hz.2.1
  have h8 : 0 < L - z.2 := sub_pos.2 hz.2.2
  rw [le_div_iff₀ h1]
  have e1 : 0 ≤ z.2 * (L - z.2) * (z.2 - 3 * (1 - z.1)) ^ 2 := by positivity
  have e2 : 0 ≤ z.2 ^ 3 * (1 - z.1) := by positivity
  have e3 : 0 ≤ (z.2 * (L - z.2)) * (1 - z.1) * (z.2 ^ 3 * (L - z.2)) := by positivity
  nlinarith

/-- The third term of `kD` compensates the two others. -/
lemma term3 {z : ℝ × ℝ} (hz : z ∈ strip L) : 19 * (z.2 * (L - z.2)) ≤
    coN L c * (z.2 * (L - z.2) * (L - 4) + 2 * (1 - z.1) * (L - z.2) ^ 2 + 2 * z.1 * z.2 ^ 2) -
      2 * kap L c * (z.2 * (L - z.2)) := by
  have h1 := coN_mul (c := c) hL
  have h2 := (coN_pos hL hc).le
  have h4 : 0 ≤ z.1 := hz.1.1
  have h5 : 0 ≤ 1 - z.1 := sub_nonneg.2 hz.1.2
  have e1 : 0 ≤ coN L c * (2 * (1 - z.1) * (L - z.2) ^ 2 + 2 * z.1 * z.2 ^ 2) := by positivity
  have e2 : coN L c * (z.2 * (L - z.2) * (L - 4)) = (19 + 2 * kap L c) * (z.2 * (L - z.2)) := by
    rw [← h1]; ring
  nlinarith

omit hL hc in
lemma kD_eq (z : ℝ × ℝ) : kD L c z =
    (1 - z.1) * ((z.2 * (L - z.2) ^ 3 + 2 * ((L - z.2) ^ 2 * (L - z.2 - 3 * z.2)) * z.1) /
      (z.1 + z.2 * (L - z.2) ^ 3)) +
    z.1 * ((z.2 ^ 3 * (L - z.2) - 2 * (z.2 ^ 2 * (3 * (L - z.2) - z.2)) * (1 - z.1)) /
      (1 - z.1 + z.2 ^ 3 * (L - z.2))) +
    z.1 * (1 - z.1) * (coN L c * (z.2 * (L - z.2) * (L - 4) + 2 * (1 - z.1) * (L - z.2) ^ 2 +
      2 * z.1 * z.2 ^ 2) - 2 * kap L c * (z.2 * (L - z.2))) := by
  unfold kD; rw [mul_div_assoc, mul_div_assoc]

lemma kD_ge {z : ℝ × ℝ} (hz : z ∈ strip L) : (1 - z.1) * ((z.2 * (L - z.2) ^ 3 +
    2 * ((L - z.2) ^ 2 * (L - z.2 - 3 * z.2)) * z.1) / (z.1 + z.2 * (L - z.2) ^ 3)) +
      z.1 * (1 - z.1) * (10 * (z.2 * (L - z.2))) ≤ kD L c z := by
  rw [kD_eq]
  have h4 : 0 ≤ z.1 := hz.1.1
  have h5 : 0 ≤ 1 - z.1 := sub_nonneg.2 hz.1.2
  have e2 := mul_le_mul_of_nonneg_left (term2 hz) h4
  have e3 := mul_le_mul_of_nonneg_left (term3 hL hc hz) (mul_nonneg h4 h5)
  linarith

lemma kD_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < kD L c z := by
  have h4 : 0 ≤ z.1 := hz.1.1
  have h5 : 0 ≤ 1 - z.1 := sub_nonneg.2 hz.1.2
  have h7 : 0 < z.2 := hz.2.1
  have h8 : 0 < L - z.2 := sub_pos.2 hz.2.2
  rcases h4.eq_or_lt with h | h
  · have e := kD_ge hL hc hz
    have hP := P_pos hz
    rw [← h] at e
    have : (z.2 * (L - z.2) ^ 3 + 2 * ((L - z.2) ^ 2 * (L - z.2 - 3 * z.2)) * 0) /
        (0 + z.2 * (L - z.2) ^ 3) = 1 := by rw [mul_zero, add_zero, zero_add, div_self hP.ne']
    rw [this] at e
    linarith
  rcases h5.eq_or_lt with h' | h'
  · have hQ := Q_pos hz
    rw [kD_eq, ← h']
    have : (z.2 ^ 3 * (L - z.2) - 2 * (z.2 ^ 2 * (3 * (L - z.2) - z.2)) * 0) /
        (0 + z.2 ^ 3 * (L - z.2)) = 1 := by rw [mul_zero, sub_zero, zero_add, div_self hQ.ne']
    rw [this]; linarith
  · have e := kD_ge hL hc hz
    have e1 := mul_le_mul_of_nonneg_left (term1 hL hz) h5
    have : 0 < z.1 * (1 - z.1) * (z.2 * (L - z.2)) := by positivity
    linarith

/-! ### Derivatives of the profile -/

omit hL hc in
lemma contDiff_expo : ContDiff ℝ ∞ (expo L c) := by unfold expo; fun_prop

omit hL hc in
lemma contDiff_numA : ContDiff ℝ ∞ (numA L c) := by
  have := contDiff_expo (L := L) (c := c)
  unfold numA; fun_prop

omit hL hc in
lemma contDiff_numB : ContDiff ℝ ∞ (numB L) := by unfold numB; fun_prop

omit hc in
lemma contDiffAt_prof {z : ℝ × ℝ} (hz : z ∈ strip L) : ContDiffAt ℝ ∞ (prof L c) z :=
  contDiff_numA.contDiffAt.div (contDiff_numA.contDiffAt.add contDiff_numB.contDiffAt)
    (den_pos hL hz).ne'

omit hc in
lemma contDiffAt_kT {z : ℝ × ℝ} (hz : z ∈ strip L) : ContDiffAt ℝ ∞ (kT L c) z := by
  have h1 := (dP_pos hz).ne'
  have h2 := (dQ_pos hz).ne'
  unfold kT
  refine ContDiffAt.add (ContDiffAt.add ?_ ?_) ?_
  · refine ContDiffAt.div ?_ ?_ h1 <;> fun_prop
  · refine ContDiffAt.div ?_ ?_ h2 <;> fun_prop
  · fun_prop

omit hc in
lemma contDiffAt_kD {z : ℝ × ℝ} (hz : z ∈ strip L) : ContDiffAt ℝ ∞ (kD L c) z := by
  have h1 := (dP_pos hz).ne'
  have h2 := (dQ_pos hz).ne'
  unfold kD
  refine ContDiffAt.add (ContDiffAt.add ?_ ?_) ?_
  · refine ContDiffAt.div ?_ ?_ h1 <;> fun_prop
  · refine ContDiffAt.div ?_ ?_ h2 <;> fun_prop
  · fun_prop

omit hc in
lemma contDiffAt_amp {z : ℝ × ℝ} (hz : z ∈ strip L) : ContDiffAt ℝ ∞ (amp L c) z := by
  have h0 := contDiff_expo (L := L) (c := c)
  have h1 := contDiff_numA (L := L) (c := c)
  have h2 := contDiff_numB (L := L)
  unfold amp
  refine ContDiffAt.div (by fun_prop) (by fun_prop) (pow_pos (den_pos hL hz) 2).ne'

lemma contDiffAt_vel {z : ℝ × ℝ} (hz : z ∈ strip L) : ContDiffAt ℝ ∞ (vel L c) z := by
  have h1 := contDiffAt_kT (c := c) hL hz
  have h2 := contDiffAt_kD (c := c) hL hz
  exact (contDiffAt_const.mul h1).neg.div (h1.add h2) (add_pos (kT_pos hL hc hz) (kD_pos hL hc hz)).ne'

omit hc in
lemma hasDerivAt_prof_t {z : ℝ × ℝ} (hz : z ∈ strip L) :
    HasDerivAt (fun t => prof L c (t, z.2)) (profT L c z) z.1 := by
  obtain ⟨t, r⟩ := z
  have h1 := (dP_pos hz).ne'
  have h2 := (dQ_pos hz).ne'
  have h3 := (den_pos (c := c) hL hz).ne'
  simp only at h1 h2 h3 ⊢
  have i := hasDerivAt_id t
  have dG : HasDerivAt (fun t => expo L c (t, r))
      (coN L c * (r ^ 2 * (L - r) + r * (L - r) ^ 2)) t := by
    have := (((i.const_mul (r ^ 2 * (L - r))).sub ((i.const_sub 1).const_mul
      (r * (L - r) ^ 2))).const_mul (coN L c)).const_add
        (gam c + kap L c * (L * r ^ 2 / 2 - r ^ 3 / 3))
    exact this.congr_deriv (by ring)
  have dA := (i.mul ((i.const_sub 1).add_const (r ^ 3 * (L - r)))).mul dG.exp
  have dB := (i.const_sub 1).mul (i.add_const (r * (L - r) ^ 3))
  have := dA.div (dA.add dB) h3
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, id]
  rw [profT, amp, div_mul_eq_mul_div]
  change _ / (numA L c (t, r) + numB L (t, r)) ^ 2 = _
  congr 1
  unfold kT
  simp only
  generalize Real.exp (expo L c (t, r)) = e
  generalize r * (L - r) ^ 3 = P at *
  generalize r ^ 3 * (L - r) = Q at *
  field_simp
  ring

omit hc in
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
  have dQ := (i.pow 3).mul w
  have dP := i.mul (w.pow 3)
  have dA := ((dQ.const_add (1 - t)).const_mul t).mul dG.exp
  have dB := (dP.const_add t).const_mul (1 - t)
  have := dA.div (dA.add dB) h3
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, id]
  rw [profR, amp, div_mul_eq_mul_div]
  change _ / (numA L c (t, r) + numB L (t, r)) ^ 2 = _
  congr 1
  unfold kT kD
  simp only
  generalize Real.exp (expo L c (t, r)) = e
  field_simp
  push_cast
  ring

omit hc in
lemma hasFDerivAt_prof {z : ℝ × ℝ} (hz : z ∈ strip L) : HasFDerivAt (prof L c)
    (profT L c z • ContinuousLinearMap.fst ℝ ℝ ℝ + profR L c z • ContinuousLinearMap.snd ℝ ℝ ℝ)
    z := by
  have hd := ((contDiffAt_prof (c := c) hL hz).differentiableAt (by simp)).hasFDerivAt
  have h1 : fderiv ℝ (prof L c) z (1, 0) = profT L c z :=
    (hd.comp_hasDerivAt (f := fun t => (t, z.2)) z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const _ _))).unique (hasDerivAt_prof_t hL hz)
  have h2 : fderiv ℝ (prof L c) z (0, 1) = profR L c z :=
    (hd.comp_hasDerivAt (f := fun r => (z.1, r)) z.2
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id z.2))).unique (hasDerivAt_prof_r hL hz)
  refine hd.congr_fderiv ?_
  ext <;> simp [h1, h2]

/-! ### The trajectories do not come near the null segment -/

lemma vel_neg {z : ℝ × ℝ} (hz : z ∈ strip L) : vel L c z < 0 :=
  div_neg_of_neg_of_pos (by linarith [kT_pos hL hc hz]) (add_pos (kT_pos hL hc hz) (kD_pos hL hc hz))

lemma vel_gt {z : ℝ × ℝ} (hz : z ∈ strip L) : -2 < vel L c z := by
  have h1 := kT_pos hL hc hz
  have h2 := kD_pos hL hc hz
  rw [vel, lt_div_iff₀ (add_pos h1 h2)]; linarith

/-- Near `r = 0`, and before the last times `1 - t ≤ r / 3`, the velocity is at most linear in `r`. -/
lemma vel_ge {δ : ℝ} (hδ : 0 < δ) {z : ℝ × ℝ} (hz : z ∈ strip L) (h1 : z.2 ≤ L / 8)
    (h2 : z.2 ≤ 3 * (1 - z.1)) (h3 : δ ≤ 2 * z.1 + z.2) :
    -(2 * (2 * L ^ 3 / δ + 9 * L + coN L c * L ^ 2) * z.2) ≤ vel L c z := by
  have hT := kT_pos hL hc hz
  have hD := kD_pos hL hc hz
  have hge := kD_ge hL hc hz
  have hN := (coN_pos hL hc).le
  have dP := dP_pos hz
  have dQ := dQ_pos hz
  have hP := P_pos hz
  have hQ := Q_pos hz
  obtain ⟨t, r⟩ := z
  have ht0 : 0 ≤ t := hz.1.1
  have ht1 : t ≤ 1 := hz.1.2
  have hr : 0 < r := hz.2.1
  have hrL : r < L := hz.2.2
  simp only at h1 h2 h3 hge dP dQ hP hQ ⊢
  have hw : 0 < L - r := sub_pos.2 hrL
  set m := 1 - t with hm
  have hm0 : 0 < m := by linarith
  have hw1 : 1 ≤ L - r := by linarith
  have hw3 : 1 ≤ (L - r) ^ 3 := one_le_pow₀ hw1
  have hwL : (L - r) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hw.le (by linarith) 3
  -- the lower bound of `kD`
  have hDm : m ≤ kD L c (t, r) := by
    have e1 : 1 ≤ (r * (L - r) ^ 3 + 2 * ((L - r) ^ 2 * (L - r - 3 * r)) * t) /
        (t + r * (L - r) ^ 3) := by
      rw [le_div_iff₀ dP]
      have : 1 ≤ (L - r) ^ 2 * (L - r - 3 * r) := by
        have a1 : 1 ≤ (L - r) ^ 2 := one_le_pow₀ hw1
        have a2 : 1 ≤ L - r - 3 * r := by linarith
        nlinarith
      nlinarith
    have e2 := mul_le_mul_of_nonneg_left e1 hm0.le
    have e3 : 0 ≤ t * m * (10 * (r * (L - r))) := by positivity
    linarith
  -- the upper bound of `kT`
  have b1 : m * (r * (L - r) ^ 3) / (t + r * (L - r) ^ 3) ≤ m * (2 * L ^ 3 / δ * r) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hm0.le
    have a1 : δ / 2 ≤ t + r * (L - r) ^ 3 := by nlinarith
    calc r * (L - r) ^ 3 / (t + r * (L - r) ^ 3) ≤ r * L ^ 3 / (δ / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hwL hr.le) (by linarith) a1
      _ = 2 * L ^ 3 / δ * r := by field_simp
  have b2 : t * (r ^ 3 * (L - r)) / (m + r ^ 3 * (L - r)) ≤ m * (9 * L * r) := by
    have a1 : r ^ 3 * (L - r) ≤ 9 * m ^ 2 * L * r := by
      have : r ^ 2 ≤ 9 * m ^ 2 := by nlinarith
      calc r ^ 3 * (L - r) = r ^ 2 * (r * (L - r)) := by ring
        _ ≤ 9 * m ^ 2 * (r * L) := by gcongr; linarith
        _ = _ := by ring
    calc t * (r ^ 3 * (L - r)) / (m + r ^ 3 * (L - r)) ≤ 1 * (9 * m ^ 2 * L * r) / m := by
          refine div_le_div₀ (by positivity) ?_ hm0 (by linarith)
          exact mul_le_mul ht1 a1 hQ.le zero_le_one
      _ = _ := by field_simp
  have b3 : t * m * (coN L c * (r * (L - r) * L)) ≤ m * (coN L c * L ^ 2 * r) := by
    have a1 : coN L c * (r * (L - r) * L) ≤ coN L c * L ^ 2 * r := by
      have : r * (L - r) * L ≤ L ^ 2 * r := by
        have : 0 ≤ r * r * L := by positivity
        linarith
      calc _ ≤ coN L c * (L ^ 2 * r) := mul_le_mul_of_nonneg_left this hN
        _ = _ := by ring
    calc _ ≤ 1 * m * (coN L c * L ^ 2 * r) := by gcongr
      _ = _ := by ring
  have hTm : kT L c (t, r) ≤ m * ((2 * L ^ 3 / δ + 9 * L + coN L c * L ^ 2) * r) := by
    unfold kT
    simp only
    linarith
  rw [vel, le_div_iff₀ (add_pos hT hD)]
  set C := 2 * L ^ 3 / δ + 9 * L + coN L c * L ^ 2
  have hC : 0 ≤ C := by positivity
  have hCr : 0 ≤ C * r := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hDm hCr, mul_nonneg hCr hT.le]

lemma vel_symm {t r : ℝ} : vel L c (1 - t, L - r) = vel L c (t, r) := by
  have h1 : kT L c (1 - t, L - r) = kT L c (t, r) := by
    unfold kT
    simp only [sub_sub_cancel]
    rw [add_comm (_ / _) (_ / _)]
    congr 1
    · congr 1 <;> · congr 1 <;> ring
    · ring
  have h2 : kD L c (1 - t, L - r) = kD L c (t, r) := by
    unfold kD
    simp only [sub_sub_cancel]
    rw [add_comm (_ / _) (_ / _)]
    congr 1
    · congr 1 <;> · congr 1 <;> ring
    · ring
  rw [vel, h1, h2, vel]

lemma sol_antitone {a b : ℝ} {R : ℝ → ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h : IsSol L (vel L c) a b R) :
    AntitoneOn R (Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) h.continuousOn
    (f' := fun t => vel L c (t, R t)) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Icc] at ht ⊢
    exact (h t (Ioo_subset_Icc_self ht)).2.mono Ioo_subset_Icc_self
  · rw [interior_Icc] at ht
    exact (vel_neg hL hc ⟨⟨ha.trans ht.1.le, ht.2.le.trans hb⟩, (h t (Ioo_subset_Icc_self ht)).1⟩).le

lemma sol_mono {a b : ℝ} {R : ℝ → ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h : IsSol L (vel L c) a b R) :
    MonotoneOn (fun t => R t + 2 * t) (Icc a b) := by
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => R t + 2 * t) (vel L c (t, R t) + 2 * 1)
      (Icc a b) t := fun t ht => (h t ht).2.add ((hasDerivWithinAt_id t _).const_mul 2)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht => (hd t ht).continuousWithinAt)
    (f' := fun t => vel L c (t, R t) + 2 * 1) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Icc] at ht ⊢
    exact (hd t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
  · rw [interior_Icc] at ht
    linarith [vel_gt hL hc (z := (t, R t))
      ⟨⟨ha.trans ht.1.le, ht.2.le.trans hb⟩, (h t (Ioo_subset_Icc_self ht)).1⟩]

omit hL hc in
lemma sol_exp {a b C : ℝ} {R : ℝ → ℝ} (hab : a ≤ b) (hab1 : b - a ≤ 1) (hC : 0 ≤ C)
    (h : IsSol L (vel L c) a b R) (hv : ∀ t ∈ Icc a b, -(C * R t) ≤ vel L c (t, R t)) :
    R a * Real.exp (-C) ≤ R b := by
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => R t * Real.exp (C * t))
      (vel L c (t, R t) * Real.exp (C * t) + R t * (Real.exp (C * t) * (C * 1))) (Icc a b) t :=
    fun t ht => (h t ht).2.mul ((hasDerivWithinAt_id t _).const_mul C).exp
  have hm : MonotoneOn (fun t => R t * Real.exp (C * t)) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (hd t ht).continuousWithinAt)
      (f' := fun t => vel L c (t, R t) * Real.exp (C * t) + R t * (Real.exp (C * t) * (C * 1)))
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht ⊢
      exact (hd t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
    · rw [interior_Icc] at ht
      nlinarith [mul_nonneg (sub_nonneg.2 (hv t (Ioo_subset_Icc_self ht))) (Real.exp_pos (C * t)).le]
  have h1 := hm (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only at h1
  have h2 : R a * Real.exp (C * a) * Real.exp (-(C * b)) ≤ R b := by
    calc _ ≤ R b * Real.exp (C * b) * Real.exp (-(C * b)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = R b := by rw [mul_assoc, ← Real.exp_add]; simp
  refine le_trans ?_ h2
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (h a (left_mem_Icc.2 hab)).1.1.le
  nlinarith

/-- **The barrier at `r = 0`.** -/
lemma barrier_low {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0, ∀ a b R, 0 ≤ a → a ≤ b → b ≤ 1 →
    IsSol L (vel L c) a b R → δ ≤ R a → ε ≤ R b := by
  set C := 2 * (2 * L ^ 3 / δ + 9 * L + coN L c * L ^ 2) with hCd
  have hC : 0 ≤ C := by have := (coN_pos hL hc).le; positivity
  set η := min δ (L / 8) with hη
  have hη0 : 0 < η := lt_min hδ (by linarith)
  have hE : 0 < Real.exp (-C) := Real.exp_pos _
  have hE1 : Real.exp (-C) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨η * Real.exp (-C) / 3, by positivity, fun a b R ha hab hb hR hδR => ?_⟩
  have hηE : η * Real.exp (-C) ≤ η := mul_le_of_le_one_right hη0.le hE1
  rcases le_or_gt η (R b) with hc1 | hc1
  · linarith [mul_pos hη0 hE]
  have hanti := sol_antitone hL hc ha hb hR
  have hmono := sol_mono hL hc ha hb hR
  obtain ⟨t₀, ht₀, hRt₀⟩ := intermediate_value_Icc' hab hR.continuousOn
    (show η ∈ Icc (R b) (R a) from ⟨hc1.le, (min_le_left _ _).trans hδR⟩)
  -- the first phase
  have phase : ∀ s ∈ Icc t₀ b, R s + 3 * s ≤ 3 → η * Real.exp (-C) ≤ R s := by
    intro s hs hs3
    have hsol : IsSol L (vel L c) t₀ s R := hR.mono ht₀.1 hs.2
    have := sol_exp hs.1 (by linarith [hs.2, ht₀.1]) hC hsol fun t ht => by
      have htI : t ∈ Icc a b := ⟨ht₀.1.trans ht.1, ht.2.trans hs.2⟩
      have hsI : s ∈ Icc a b := ⟨ht₀.1.trans hs.1, hs.2⟩
      refine vel_ge hL hc hδ (z := (t, R t)) ⟨⟨ha.trans htI.1, htI.2.trans hb⟩, (hR t htI).1⟩
        ?_ ?_ ?_
      · exact (hanti ht₀ htI ht.1).trans (hRt₀.le.trans (min_le_right _ _))
      · have := hmono htI hsI ht.2
        simp only at this ⊢
        linarith [ht.2]
      · have := hmono (left_mem_Icc.2 hab) htI htI.1
        simp only at this ⊢
        linarith
    rwa [hRt₀] at this
  have last : ∀ s ∈ Icc t₀ b, 3 ≤ R s + 3 * s → R s / 3 ≤ R b := fun s hs hs3 => by
    have := hmono ⟨ht₀.1.trans hs.1, hs.2⟩ (right_mem_Icc.2 hab) hs.2
    simp only at this
    linarith
  rcases le_or_gt (R b + 3 * b) 3 with h1 | h1
  · have := phase b (right_mem_Icc.2 ht₀.2) h1
    linarith [mul_pos hη0 hE]
  rcases le_or_gt 3 (R t₀ + 3 * t₀) with h2 | h2
  · have := last t₀ (left_mem_Icc.2 ht₀.2) h2
    rw [hRt₀] at this; linarith
  · obtain ⟨t₁, ht₁, he⟩ := intermediate_value_Icc ht₀.2 (f := fun t => R t + 3 * t)
      ((hR.continuousOn.mono (Icc_subset_Icc_left ht₀.1)).add (by fun_prop))
      (show (3 : ℝ) ∈ Icc _ _ from ⟨h2.le, h1.le⟩)
    have e1 := phase t₁ ht₁ he.le
    have e2 := last t₁ ht₁ he.ge
    linarith

/-- The point reflection `(t, r) ↦ (1 - t, L - r)` reverses the trajectories. -/
lemma sol_symm {a b : ℝ} {R : ℝ → ℝ} (h : IsSol L (vel L c) a b R) :
    IsSol L (vel L c) (1 - b) (1 - a) (fun t => L - R (1 - t)) := by
  intro t ht
  have ht' : 1 - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨h1, h2⟩ := h _ ht'
  refine ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩
  have h3 := (h2.scomp t (h := fun t => 1 - t) ((hasDerivWithinAt_id t (Icc (1 - b) (1 - a))).const_sub 1)
    (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)).const_sub L
  refine h3.congr_deriv ?_
  have := vel_symm hL hc (t := 1 - t) (r := R (1 - t))
  rw [sub_sub_cancel] at this
  rw [this]; simp

/-- The trajectories of the profile satisfy the hypotheses of part 1. -/
theorem flowData : FlowData L (vel L c) (velR L c) where
  pos := by linarith
  hasDeriv t ht r hr := by
    have hd := ((contDiffAt_vel hL hc (z := (t, r)) ⟨ht, hr⟩).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt (f := fun r => (t, r)) r
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id r))
  cont := fun z hz => (contDiffAt_vel hL hc hz).continuousAt.continuousWithinAt
  cont_deriv := fun z hz => by
    have h1 : ContinuousAt (fderiv ℝ (vel L c)) z :=
      ((contDiffAt_vel hL hc hz).fderiv_right (m := 0) (by simp)).continuousAt
    exact (h1.clm_apply continuousAt_const).continuousWithinAt
  neg t ht r hr := vel_neg hL hc ⟨ht, hr⟩
  low δ hδ := barrier_low hL hc hδ
  high δ hδ := by
    obtain ⟨ε, hε, H⟩ := barrier_low hL hc hδ
    refine ⟨ε, hε, fun a b R ha hab hb hR hRb => ?_⟩
    have := H (1 - b) (1 - a) _ (by linarith) (by linarith) (by linarith) (sol_symm hL hc hR)
      (by simp only [sub_sub_cancel]; linarith)
    simp only [sub_sub_cancel] at this
    linarith

/-- **The explicit profile satisfies all the hypotheses of part 2.** -/
theorem stripData : StripData L (prof L c) (profT L c) (profR L c) (vel L c) (velR L c) where
  toFlowData := flowData hL hc
  derivU z hz := hasFDerivAt_prof hL hz
  contT z hz := ((contDiffAt_amp hL hz).mul (contDiffAt_kT hL hz)).continuousAt.continuousWithinAt
  contR z hz := ((contDiffAt_amp hL hz).mul (((contDiffAt_kT hL hz).sub
    (contDiffAt_kD hL hz)).div_const 2)).continuousAt.continuousWithinAt
  posT z hz := mul_pos (amp_pos hL hz) (kT_pos hL hc hz)
  posU z hz := by
    have : profT L c z - 2 * profR L c z = amp L c z * kD L c z := by unfold profT profR; ring
    rw [this]; exact mul_pos (amp_pos hL hz) (kD_pos hL hc hz)
  bot r _ := by simp [prof, numA]
  top r hr := by
    have h1 := den_pos (c := c) hL (z := (1, r)) ⟨by simp, hr⟩
    have h2 : numB L (1, r) = 0 := by simp [numB]
    rw [prof, h2, add_zero]; rw [h2, add_zero] at h1
    exact div_self h1.ne'
  field z hz := by
    have h1 := (amp_pos (c := c) hL hz).ne'
    have h2 := (add_pos (kT_pos hL hc hz) (kD_pos hL hc hz)).ne'
    have : profT L c z - profR L c z = amp L c z * ((kT L c z + kD L c z) / 2) := by
      unfold profT profR; ring
    rw [this, vel, profT]
    field_simp

/-- The limits of the profile at the interior points of the null segment. -/
lemma tendsto_prof_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ContinuousAt (prof L c) (t, 0) ∧
    prof L c (t, 0) = c := by
  have e0 : Real.exp (gam c) = c / (1 - c) :=
    Real.exp_log (div_pos hc.1 (by linarith [hc.2]))
  have h1 : numA L c (t, 0) = t * (1 - t) * (c / (1 - c)) := by
    rw [← e0]; simp [numA, expo]
  have h2 : numB L (t, 0) = t * (1 - t) := by simp [numB]; ring
  have h3 : 0 < 1 - c := by linarith [hc.2]
  have h4 : numA L c (t, 0) + numB L (t, 0) = t * (1 - t) / (1 - c) := by
    rw [h1, h2]; field_simp; ring
  have h5 : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.2 ht.2)
  refine ⟨contDiff_numA.continuous.continuousAt.div
    (contDiff_numA.continuous.continuousAt.add contDiff_numB.continuous.continuousAt) ?_, ?_⟩
  · rw [h4]; positivity
  · have h6 := ht.1.ne'
    have h7 : 1 - t ≠ 0 := (sub_pos.2 ht.2).ne'
    rw [prof, h4, h1]; field_simp

lemma tendsto_prof_top {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ContinuousAt (prof L c) (t, L) ∧
    prof L c (t, L) = 1 - c := by
  have h3 : 0 < 1 - c := by linarith [hc.2]
  have e0 : Real.exp (-gam c) = (1 - c) / c := by
    rw [Real.exp_neg, gam, Real.exp_log (div_pos hc.1 h3), inv_div]
  have e1 : expo L c (t, L) = -gam c := by
    have : L ≠ 0 := by linarith
    simp only [expo, kap, sub_self]; field_simp; ring
  have h1 : numA L c (t, L) = t * (1 - t) * ((1 - c) / c) := by
    rw [← e0, ← e1]; simp [numA]
  have h2 : numB L (t, L) = t * (1 - t) := by simp [numB]; ring
  have hc0 := hc.1
  have h4 : numA L c (t, L) + numB L (t, L) = t * (1 - t) / c := by
    rw [h1, h2]; field_simp; ring
  have h5 : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.2 ht.2)
  refine ⟨contDiff_numA.continuous.continuousAt.div
    (contDiff_numA.continuous.continuousAt.add contDiff_numB.continuous.continuousAt) ?_, ?_⟩
  · rw [h4]; positivity
  · have h6 := ht.1.ne'
    have h7 : 1 - t ≠ 0 := (sub_pos.2 ht.2).ne'
    rw [prof, h4, h1]; field_simp

end

end EntropicTime.Jump
