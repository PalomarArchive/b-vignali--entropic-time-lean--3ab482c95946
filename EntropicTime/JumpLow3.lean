module

public import Mathlib
public import EntropicTime.JumpLow2

/-!
# A jump with a density bounded below (Theorem 10.7), part 3: the field near the null segment

Two bounds of the derivative in `r` of the velocity `g` of the trajectories, in the region `r ≤ 1/20`:
`r |∂ᵣg| ≤ C |g|`, and `-∂ᵣg ≤ (3/2) (2+g) / (2t+r) + C` for `t ≤ 1/2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump.Low

/-- `f` is majorized by `E` at `r`, and its logarithmic derivative by `C E`. -/
def Maj (f : ℝ → ℝ) (r E C : ℝ) : Prop :=
  ∃ f', HasDerivAt f f' r ∧ |f r| ≤ E ∧ |r * f'| ≤ C * E

namespace Maj
variable {f g : ℝ → ℝ} {r E E' C C' : ℝ}

lemma E_nonneg (h : Maj f r E C) : 0 ≤ E := by
  obtain ⟨_, _, h2, _⟩ := h; exact (abs_nonneg _).trans h2

lemma mono (h : Maj f r E C) (hC : C ≤ C') : Maj f r E C' := by
  have h0 := h.E_nonneg
  obtain ⟨f', h1, h2, h3⟩ := h
  exact ⟨f', h1, h2, h3.trans (mul_le_mul_of_nonneg_right hC h0)⟩

lemma add (h : Maj f r E C) (h' : Maj g r E' C) : Maj (fun x => f x + g x) r (E + E') C := by
  obtain ⟨f', h1, h2, h3⟩ := h
  obtain ⟨g', h1', h2', h3'⟩ := h'
  refine ⟨f' + g', h1.add h1', (abs_add_le _ _).trans (add_le_add h2 h2'), ?_⟩
  rw [mul_add, mul_add]
  exact (abs_add_le _ _).trans (add_le_add h3 h3')

lemma mul (h : Maj f r E C) (h' : Maj g r E' C') : Maj (fun x => f x * g x) r (E * E') (C + C') := by
  have h0 := h.E_nonneg
  have h0' := h'.E_nonneg
  obtain ⟨f', h1, h2, h3⟩ := h
  obtain ⟨g', h1', h2', h3'⟩ := h'
  refine ⟨f' * g r + f r * g', h1.mul h1', ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_mul h2 h2' (abs_nonneg _) h0
  · have e : r * (f' * g r + f r * g') = (r * f') * g r + f r * (r * g') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (r * f'), abs_mul (f r)]
    have a1 := mul_le_mul h3 h2' (abs_nonneg _) ((abs_nonneg _).trans h3)
    have a2 := mul_le_mul h2 h3' (abs_nonneg _) h0
    linarith

lemma const_mul (h : Maj f r E C) {k : ℝ} (hk : 0 ≤ k) : Maj (fun x => k * f x) r (k * E) C := by
  obtain ⟨f', h1, h2, h3⟩ := h
  refine ⟨k * f', h1.const_mul k, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hk]; exact mul_le_mul_of_nonneg_left h2 hk
  · rw [mul_left_comm, abs_mul, abs_of_nonneg hk]
    have := mul_le_mul_of_nonneg_left h3 hk
    linarith

lemma inv (h : Maj f r (f r) C) (hf : 0 < f r) : Maj (fun x => (f x)⁻¹) r (f r)⁻¹ C := by
  obtain ⟨f', h1, h2, h3⟩ := h
  refine ⟨-f' / f r ^ 2, h1.inv hf.ne', (abs_of_pos (inv_pos.2 hf)).le, ?_⟩
  have e : r * (-f' / f r ^ 2) = -((r * f') / f r ^ 2) := by ring
  rw [e, abs_neg, abs_div, abs_of_pos (pow_pos hf 2), div_le_iff₀ (pow_pos hf 2)]
  have : C * (f r)⁻¹ * f r ^ 2 = C * f r := by field_simp
  rw [this]; exact h3

lemma of_pos {f' : ℝ} (h1 : HasDerivAt f f' r) (h2 : 0 ≤ f r) (h3 : |r * f'| ≤ C * f r) :
    Maj f r (f r) C := ⟨f', h1, (abs_of_nonneg h2).le, h3⟩

lemma congr (h : Maj f r E C) (hfg : ∀ x, g x = f x) : Maj g r E C := by
  rwa [show g = f from funext hfg]

end Maj

section
variable {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))

lemma aux_sum {A b B D D' n L K T S y : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hD' : 0 ≤ D') (hn : 0 ≤ n) (hL : 4 ≤ L) (hT : 0 ≤ T) (hS : 0 ≤ S) (hK : 6 + 10 * L + n ≤ K)
    (h1 : B * y ≤ 5 * B + 10 * L * D) (h2 : A * (1 / 2 + b) + B / 4 + (40 * D + D') ≤ S)
    (h3 : B / 2 ≤ T) : A * (1 + b) + B * (1 + y) + ((n + 80) * D + D') ≤ K * (T + S) := by
  have h4 : (6 + 10 * L + n) * (T + S) ≤ K * (T + S) := mul_le_mul_of_nonneg_right hK (by linarith)
  have h5 : (6 + 10 * L + n) * (A * (1 / 2 + b) + B / 4 + (40 * D + D')) ≤ (6 + 10 * L + n) * S :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h6 : 46 * T ≤ (6 + 10 * L + n) * T := mul_le_mul_of_nonneg_right (by linarith) hT
  have h7 : 0 ≤ A * b := mul_nonneg hA hb
  have p1 : 46 * (A * (1 / 2 + b) + B / 4 + D') ≤ (6 + 10 * L + n) * (A * (1 / 2 + b) + B / 4 + D') := by
    refine mul_le_mul_of_nonneg_right (by linarith) ?_
    linarith
  have p2 : 0 ≤ n * D := mul_nonneg hn hD
  have p3 : 4 * D ≤ L * D := mul_le_mul_of_nonneg_right hL hD
  linarith

lemma hasDerivAt_P {r : ℝ} (hr : r ≠ 0) (hw : L - r ≠ 0) :
    HasDerivAt (fP L) (fP L r * (1 / r - 5 / (L - r))) r := by
  refine ((hasDerivAt_id r).mul (((hasDerivAt_id r).const_sub L).pow 5)).congr_deriv ?_
  simp only [fP, id, Pi.pow_apply]; field_simp; push_cast; ring

lemma hasDerivAt_Q {r : ℝ} (hr : r ≠ 0) (hw : L - r ≠ 0) :
    HasDerivAt (fQ L) (fQ L r * (5 / r - 1 / (L - r))) r := by
  refine (((hasDerivAt_id r).pow 5).mul ((hasDerivAt_id r).const_sub L)).congr_deriv ?_
  simp only [fQ, id, Pi.pow_apply]; field_simp; push_cast; ring

lemma hasDerivAt_b1 (t : ℝ) {r : ℝ} (hr : r ≠ 0) (hw : L - r ≠ 0) :
    HasDerivAt (fun r => 1 + t * (1 / r - 5 / (L - r))) (t * -(1 / r ^ 2 + 5 / (L - r) ^ 2)) r := by
  have h1 := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id r) hr
  have h2 := (hasDerivAt_const r (5 : ℝ)).div ((hasDerivAt_id r).const_sub L) hw
  refine (((h1.sub h2).const_mul t).const_add 1).congr_deriv ?_
  simp only [id]; ring

lemma hasDerivAt_b2 (m : ℝ) {r : ℝ} (hr : r ≠ 0) (hw : L - r ≠ 0) :
    HasDerivAt (fun r => 1 - m * (5 / r - 1 / (L - r))) (m * (5 / r ^ 2 + 1 / (L - r) ^ 2)) r := by
  have h1 := (hasDerivAt_const r (5 : ℝ)).div (hasDerivAt_id r) hr
  have h2 := (hasDerivAt_const r (1 : ℝ)).div ((hasDerivAt_id r).const_sub L) hw
  refine (((h1.sub h2).const_mul m).const_sub 1).congr_deriv ?_
  simp only [id]; ring

/-- The third factor of `kT + kD`. -/
noncomputable def fH (L c t r : ℝ) : ℝ := coN L c * (r * (L - r) * L) + 80 * (r * (L - r)) +
  2 * coN L c * ((1 - t) * (L - r) ^ 2 + t * r ^ 2)

/-- The derivative of `fH` in `r`. -/
noncomputable def fH' (L c t r : ℝ) : ℝ := coN L c * ((L - 2 * r) * L) + 80 * (L - 2 * r) +
  2 * coN L c * (-(2 * (1 - t) * (L - r)) + 2 * t * r)

lemma hasDerivAt_H (t r : ℝ) : HasDerivAt (fH L c t) (fH' L c t r) r := by
  have i := hasDerivAt_id r
  have w := i.const_sub L
  have h1 := i.mul w
  have := (((h1.mul_const L).const_mul (coN L c)).add (h1.const_mul 80)).add
    ((((w.pow 2).const_mul (1 - t)).add ((i.pow 2).const_mul t)).const_mul (2 * coN L c))
  refine this.congr_deriv ?_
  simp only [id, fH']; push_cast; ring

/-- `kT`, with inverses. -/
lemma kT_eq (z : ℝ × ℝ) : kT L c z =
    1 / 2 * ((1 - fZ L z) * fX L z * (z.1 + fP L z.2)⁻¹) +
    1 / 2 * ((1 - fX L z) * fZ L z * (1 - z.1 + fQ L z.2)⁻¹) +
    coN L c * L * ((1 - fX L z) * (1 - fZ L z) * (z.2 * (L - z.2))) := by
  unfold kT; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring

omit hc in
include hL in
/-- `kT + kD`, in a factored form. -/
lemma kT_add_kD (z : ℝ × ℝ) : kT L c z + kD L c z =
    (1 - fZ L z) * fX L z * (z.1 + fP L z.2)⁻¹ * (1 + z.1 * (1 / z.2 - 5 / (L - z.2))) +
    (1 - fX L z) * fZ L z * (1 - z.1 + fQ L z.2)⁻¹ *
      (1 - (1 - z.1) * (5 / z.2 - 1 / (L - z.2))) +
    (1 - fX L z) * (1 - fZ L z) * fH L c z.1 z.2 := by
  have e := term3 (c := c) hL z
  rw [kT_eq]; unfold kD fH
  linear_combination (-((1 - fX L z) * (1 - fZ L z))) * e

namespace Near
variable {t r : ℝ} (h : Near L t r)
include h hL

omit hL in
lemma r_ne : r ≠ 0 := h.r_pos.ne'
lemma w_pos : 0 < L - r := by linarith [h.w_ge hL]

lemma rb1 : r * (1 / r - 5 / (L - r)) ∈ Icc (9 / 10 : ℝ) 1 := by
  have h1 := h.b1_ge hL
  have h2 := h.b1_le hL
  have hr := h.r_pos
  have e : r * (1 / r) = 1 := by field_simp
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hr.le]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hr.le]

lemma rb2 : r * (5 / r - 1 / (L - r)) ∈ Icc (4 : ℝ) 5 := by
  have h1 := h.b2_ge hL
  have h2 := h.b2_le hL
  have hr := h.r_pos
  have e : r * (1 / r) = 1 := by field_simp
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hr.le]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hr.le]

omit hL in
lemma tX : t / (t + fP L r) = 1 - fX L (t, r) ^ 2 := (one_sub_X_sq (z := (t, r)) h.mem).symm
omit hL in
lemma mZ : (1 - t) / (1 - t + fQ L r) = 1 - fZ L (t, r) ^ 2 := (one_sub_Z_sq (z := (t, r)) h.mem).symm

lemma majX : Maj (fun r => fX L (t, r)) r (fX L (t, r)) 1 := by
  refine Maj.of_pos (hasDerivAt_X_r h.mem) (X_pos h.mem).le ?_
  have h1 := h.rb1 hL
  have h2 := X_pos h.mem
  have h3 := X_le h.mem
  rw [h.tX]
  have e : r * (fX L (t, r) * (1 - fX L (t, r) ^ 2) * (1 / r - 5 / (L - r)) / 2) =
    fX L (t, r) * ((1 - fX L (t, r) ^ 2) * (r * (1 / r - 5 / (L - r))) / 2) := by ring
  rw [e]
  generalize r * (1 / r - 5 / (L - r)) = b at *
  generalize fX L (t, r) = X at *
  have h4 : 0 ≤ (1 - X ^ 2) * b := mul_nonneg (by nlinarith) (by linarith [h1.1])
  have h5 : (1 - X ^ 2) * b ≤ 1 * 1 := mul_le_mul (by nlinarith) h1.2 (by linarith [h1.1]) (by norm_num)
  rw [abs_of_nonneg (mul_nonneg h2.le (by linarith))]
  nlinarith

lemma majX' : Maj (fun r => 1 - fX L (t, r)) r (1 - fX L (t, r)) 1 := by
  refine Maj.of_pos ((hasDerivAt_X_r h.mem).const_sub 1) (sub_nonneg.2 (X_le h.mem)) ?_
  have h1 := h.rb1 hL
  have h2 := X_pos h.mem
  have h3 := X_le h.mem
  rw [h.tX]
  have e : r * -(fX L (t, r) * (1 - fX L (t, r) ^ 2) * (1 / r - 5 / (L - r)) / 2) =
    -((1 - fX L (t, r)) * ((fX L (t, r) * (1 + fX L (t, r))) * (r * (1 / r - 5 / (L - r))) / 2)) := by ring
  rw [e, abs_neg]
  generalize r * (1 / r - 5 / (L - r)) = b at *
  generalize fX L (t, r) = X at *
  have h4 : 0 ≤ (X * (1 + X)) * b := mul_nonneg (by nlinarith) (by linarith [h1.1])
  have h5 : (X * (1 + X)) * b ≤ 2 * 1 := mul_le_mul (by nlinarith) h1.2 (by linarith [h1.1]) (by norm_num)
  rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
  nlinarith

lemma majZ : Maj (fun r => fZ L (t, r)) r (fZ L (t, r)) 3 := by
  refine Maj.of_pos (hasDerivAt_Z_r h.mem) (Z_pos h.mem).le ?_
  have h1 := h.rb2 hL
  have h2 := Z_pos h.mem
  have h3 := Z_le h.mem
  rw [h.mZ]
  have e : r * (fZ L (t, r) * (1 - fZ L (t, r) ^ 2) * (5 / r - 1 / (L - r)) / 2) =
    fZ L (t, r) * ((1 - fZ L (t, r) ^ 2) * (r * (5 / r - 1 / (L - r))) / 2) := by ring
  rw [e]
  generalize r * (5 / r - 1 / (L - r)) = b at *
  generalize fZ L (t, r) = X at *
  have h4 : 0 ≤ (1 - X ^ 2) * b := mul_nonneg (by nlinarith) (by linarith [h1.1])
  have h5 : (1 - X ^ 2) * b ≤ 1 * 5 := mul_le_mul (by nlinarith) h1.2 (by linarith [h1.1]) (by norm_num)
  rw [abs_of_nonneg (mul_nonneg h2.le (by linarith))]
  nlinarith

lemma majZ' : Maj (fun r => 1 - fZ L (t, r)) r (1 - fZ L (t, r)) 5 := by
  refine Maj.of_pos ((hasDerivAt_Z_r h.mem).const_sub 1) (sub_nonneg.2 (Z_le h.mem)) ?_
  have h1 := h.rb2 hL
  have h2 := Z_pos h.mem
  have h3 := Z_le h.mem
  rw [h.mZ]
  have e : r * -(fZ L (t, r) * (1 - fZ L (t, r) ^ 2) * (5 / r - 1 / (L - r)) / 2) =
    -((1 - fZ L (t, r)) * ((fZ L (t, r) * (1 + fZ L (t, r))) * (r * (5 / r - 1 / (L - r))) / 2)) := by ring
  rw [e, abs_neg]
  generalize r * (5 / r - 1 / (L - r)) = b at *
  generalize fZ L (t, r) = X at *
  have h4 : 0 ≤ (X * (1 + X)) * b := mul_nonneg (by nlinarith) (by linarith [h1.1])
  have h5 : (X * (1 + X)) * b ≤ 2 * 5 := mul_le_mul (by nlinarith) h1.2 (by linarith [h1.1]) (by norm_num)
  rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
  nlinarith

lemma majP : Maj (fun r => (t + fP L r)⁻¹) r (t + fP L r)⁻¹ 1 := by
  have hd : 0 < t + fP L r := dP_pos (z := (t, r)) h.mem
  have hP : 0 < fP L r := P_pos (z := (t, r)) h.mem
  refine Maj.inv (f := fun r => t + fP L r) (Maj.of_pos
    ((hasDerivAt_P h.r_ne (h.w_pos hL).ne').const_add t) hd.le ?_) hd
  have h1 := h.rb1 hL
  have ht := h.t_nonneg
  have e : r * (fP L r * (1 / r - 5 / (L - r))) = fP L r * (r * (1 / r - 5 / (L - r))) := by ring
  rw [e, abs_of_nonneg (mul_nonneg hP.le (by linarith [h1.1]))]
  nlinarith [h1.2]

lemma majQ : Maj (fun r => (1 - t + fQ L r)⁻¹) r (1 - t + fQ L r)⁻¹ 5 := by
  have hd : 0 < 1 - t + fQ L r := dQ_pos (z := (t, r)) h.mem
  have hP : 0 < fQ L r := Q_pos (z := (t, r)) h.mem
  refine Maj.inv (f := fun r => 1 - t + fQ L r) (Maj.of_pos
    ((hasDerivAt_Q h.r_ne (h.w_pos hL).ne').const_add (1 - t)) hd.le ?_) hd
  have h1 := h.rb2 hL
  have ht := h.m_nonneg
  have e : r * (fQ L r * (5 / r - 1 / (L - r))) = fQ L r * (r * (5 / r - 1 / (L - r))) := by ring
  rw [e, abs_of_nonneg (mul_nonneg hP.le (by linarith [h1.1]))]
  nlinarith [h1.2]

lemma majB1 : Maj (fun r => 1 + t * (1 / r - 5 / (L - r))) r (1 + t * (1 / r - 5 / (L - r))) 2 := by
  have hb := h.b1_ge hL
  have ht := h.t_nonneg
  have hr := h.r_pos
  have hw := h.w_ge hL
  have h1 : 0 ≤ t * (9 / 10 * (1 / r)) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hb ht
  refine Maj.of_pos (hasDerivAt_b1 t h.r_ne (h.w_pos hL).ne') (by linarith) ?_
  have e : r * (t * -(1 / r ^ 2 + 5 / (L - r) ^ 2)) = -(t * (1 / r) + t * (5 * r / (L - r) ^ 2)) := by
    field_simp
  have h3 : 5 * r / (L - r) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [h.small]
  have h4 : t * (5 * r / (L - r) ^ 2) ≤ 1 * 1 :=
    mul_le_mul h.mem.1.2 h3 (by positivity) (by norm_num)
  have h5 : 0 ≤ t * (1 / r) + t * (5 * r / (L - r) ^ 2) := by positivity
  rw [e, abs_neg, abs_of_nonneg h5]
  linarith

lemma majB2 : Maj (fun r => 1 - (1 - t) * (5 / r - 1 / (L - r))) r (1 + 5 * ((1 - t) * (1 / r))) 1 := by
  have hb := h.b2_ge hL
  have hb' := h.b2_le hL
  have hm := h.m_nonneg
  have hr := h.r_pos
  have hw := h.w_ge hL
  have h1 : 0 ≤ (1 - t) * (4 * (1 / r)) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hb hm
  have h2' := mul_le_mul_of_nonneg_left hb' hm
  refine ⟨_, hasDerivAt_b2 (1 - t) h.r_ne (h.w_pos hL).ne', ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · have e : r * ((1 - t) * (5 / r ^ 2 + 1 / (L - r) ^ 2)) =
        5 * ((1 - t) * (1 / r)) + (1 - t) * (r / (L - r) ^ 2) := by
      field_simp
    have h3 : r / (L - r) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [h.small]
    have h4 : (1 - t) * (r / (L - r) ^ 2) ≤ 1 * 1 :=
      mul_le_mul (by linarith [h.t_nonneg]) h3 (by positivity) (by norm_num)
    have h5 : 0 ≤ 5 * ((1 - t) * (1 / r)) + (1 - t) * (r / (L - r) ^ 2) := by positivity
    rw [e, abs_of_nonneg h5]
    linarith

include hc in
lemma majH : Maj (fH L c t) r (fH L c t r) 2 := by
  have hN := (coN_pos hL hc).le
  have hm := h.m_nonneg
  have ht := h.t_nonneg
  have hr := h.r_pos
  have hw := h.w_pos hL
  have hw1 := h.w_ge hL
  have hs := h.small
  have hL0 : 0 < L := by linarith
  refine Maj.of_pos (hasDerivAt_H t r) (by unfold fH; positivity) ?_
  have e : r * fH' L c t r = coN L c * (r * (L - 2 * r) * L) + 80 * (r * (L - 2 * r)) +
      2 * coN L c * (2 * t * r ^ 2) - 2 * coN L c * ((1 - t) * (2 * r * (L - r))) := by
    unfold fH'; ring
  have p1 : 0 ≤ coN L c * (r * (L - r) * L) := by positivity
  have p2 : 0 ≤ r * (L - r) := by positivity
  have p3 : 0 ≤ 2 * coN L c * ((1 - t) * (L - r) ^ 2) := by positivity
  have p4 : 0 ≤ 2 * coN L c * (t * r ^ 2) := by positivity
  have q1 : coN L c * (r * (L - 2 * r) * L) ≤ coN L c * (r * (L - r) * L) := by
    gcongr; linarith
  have q1' : 0 ≤ coN L c * (r * (L - 2 * r) * L) := by
    have : 0 ≤ L - 2 * r := by linarith
    positivity
  have q2 : r * (L - 2 * r) ≤ r * (L - r) := by gcongr; linarith
  have q2' : 0 ≤ r * (L - 2 * r) := mul_nonneg hr.le (by linarith)
  have q3 : 2 * coN L c * ((1 - t) * (2 * r * (L - r))) ≤ 2 * coN L c * ((1 - t) * (L - r) ^ 2) := by
    have : 2 * r * (L - r) ≤ (L - r) ^ 2 := by nlinarith
    gcongr
  have q3' : 0 ≤ 2 * coN L c * ((1 - t) * (2 * r * (L - r))) := by positivity
  rw [e, abs_le]
  unfold fH
  constructor <;> linarith

include hc in
lemma majT : Maj (fun r => kT L c (t, r)) r (kT L c (t, r)) 12 := by
  have hN := (coN_pos hL hc).le
  have mW : Maj (fun r => r * (L - r)) r (r * (L - r)) 1 := by
    have hs := h.small
    have hr := h.r_pos
    refine Maj.of_pos ((hasDerivAt_id r).mul ((hasDerivAt_id r).const_sub L))
      (mul_nonneg hr.le (h.w_pos hL).le) ?_
    simp only [id]
    have e : r * (1 * (L - r) + r * -1) = r * (L - 2 * r) := by ring
    rw [e, abs_of_nonneg (mul_nonneg hr.le (by linarith))]
    nlinarith
  have hL0 : 0 < L := by linarith
  have m1 := ((((h.majZ' hL).mul (h.majX hL)).mul (h.majP hL)).const_mul (k := 1 / 2) (by norm_num)).mono
    (by norm_num : (5 + 1 + 1 : ℝ) ≤ 12)
  have m2 := ((((h.majX' hL).mul (h.majZ hL)).mul (h.majQ hL)).const_mul (k := 1 / 2) (by norm_num)).mono
    (by norm_num : (1 + 3 + 5 : ℝ) ≤ 12)
  have m3 := ((((h.majX' hL).mul (h.majZ' hL)).mul mW).const_mul (k := coN L c * L) (by positivity)).mono
    (by norm_num : (1 + 5 + 1 : ℝ) ≤ 12)
  have := ((m1.add m2).add m3).congr (g := fun r => kT L c (t, r)) (fun x => kT_eq (t, x))
  rwa [← kT_eq (t, r)] at this

include hc in
/-- `kT + kD` and its derivative, near the null segment. -/
lemma majS {K : ℝ} (hK : 6 + 10 * L + coN L c * L ≤ K) :
    Maj (fun r => kT L c (t, r) + kD L c (t, r)) r (kT L c (t, r) + kD L c (t, r)) (12 * K) := by
  have hN := (coN_pos hL hc).le
  have hL0 : 0 < L := by linarith
  have hr := h.r_pos
  have hm := h.m_nonneg
  have ht := h.t_nonneg
  have hw := h.w_pos hL
  have hw1 := h.w_ge hL
  have m1 := (((h.majZ' hL).mul (h.majX hL)).mul (h.majP hL)).mul (h.majB1 hL) |>.mono
    (by norm_num : (5 + 1 + 1 + 2 : ℝ) ≤ 12)
  have m2 := (((h.majX' hL).mul (h.majZ hL)).mul (h.majQ hL)).mul (h.majB2 hL) |>.mono
    (by norm_num : (1 + 3 + 5 + 1 : ℝ) ≤ 12)
  have m3 := ((h.majX' hL).mul (h.majZ' hL)).mul (h.majH hL hc) |>.mono
    (by norm_num : (1 + 5 + 2 : ℝ) ≤ 12)
  have hT := kT_pos hL hc h.mem
  have hD := kD_pos hL hc h.mem
  obtain ⟨f', d1, -, d3⟩ := ((m1.add m2).add m3).congr (g := fun r => kT L c (t, r) + kD L c (t, r))
    (fun x => by exact kT_add_kD hL (t, x))
  refine Maj.of_pos d1 (by linarith) (d3.trans ?_)
  have e0 : 12 * K * (kT L c (t, r) + kD L c (t, r)) = 12 * (K * (kT L c (t, r) + kD L c (t, r))) := by ring
  rw [e0]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  -- the majorant is at most `K (kT + kD)`
  have hge := h.kD_ge hL hc
  have hX := X_pos h.mem
  have hZ := Z_pos h.mem
  have hX1 := sub_nonneg.2 (X_le h.mem)
  have hZ1 := sub_nonneg.2 (Z_le h.mem)
  have d1 : 0 < t + fP L r := dP_pos (z := (t, r)) h.mem
  have d2 : 0 < 1 - t + fQ L r := dQ_pos (z := (t, r)) h.mem
  have hb := h.b1_ge hL
  have hb0 : 0 ≤ t * (1 / r - 5 / (L - r)) := mul_nonneg ht (le_trans (by positivity) hb)
  have hmZ : (1 - fX L (t, r)) * fZ L (t, r) * (1 - t + fQ L r)⁻¹ * (5 * ((1 - t) * (1 / r))) ≤
      5 * ((1 - fX L (t, r)) * fZ L (t, r) * (1 - t + fQ L r)⁻¹) +
      10 * L * ((1 - fX L (t, r)) * (1 - fZ L (t, r)) * (r * (L - r))) := by
    have hge2 : (1 - t) / (1 - t + fQ L r) ≤ 2 * (1 - fZ L (t, r)) := one_sub_Z_ge (z := (t, r)) h.mem
    have p1 : 0 ≤ (1 - fX L (t, r)) * fZ L (t, r) * (1 - t + fQ L r)⁻¹ := by positivity
    have p2 : 0 ≤ 10 * L * ((1 - fX L (t, r)) * (1 - fZ L (t, r)) * (r * (L - r))) := by positivity
    rcases le_or_gt (1 - t) r with h1 | h1
    · have : 5 * ((1 - t) * (1 / r)) ≤ 5 := by
        have : (1 - t) * (1 / r) ≤ 1 := by rw [mul_one_div, div_le_one hr]; exact h1
        linarith
      nlinarith [mul_le_mul_of_nonneg_left this p1]
    · have h2 := h.Z_le_of hL (k := 1) (by norm_num) (by linarith)
      have h3 : fZ L (t, r) ≤ L * r ^ 2 := by
        refine abs_le_of_sq_le_sq' (h2.trans ?_) (by positivity) |>.2
        have : 0 < r ^ 4 := by positivity
        have : L * r ^ 4 * 1 ≤ L * r ^ 4 * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      calc _ = 5 * (1 - fX L (t, r)) * (fZ L (t, r) * (1 / r)) * ((1 - t) / (1 - t + fQ L r)) := by
            field_simp
        _ ≤ 5 * (1 - fX L (t, r)) * (L * r ^ 2 * (1 / r)) * (2 * (1 - fZ L (t, r))) := by gcongr
        _ = 10 * L * ((1 - fX L (t, r)) * (1 - fZ L (t, r)) * (r * 1)) := by field_simp; ring
        _ ≤ 10 * L * ((1 - fX L (t, r)) * (1 - fZ L (t, r)) * (r * (L - r))) := by
            gcongr; linarith
        _ ≤ _ := by linarith
  have e4 : (1 - fX L (t, r)) * fZ L (t, r) / (4 * (1 - t + fQ L r)) =
      (1 - fX L (t, r)) * fZ L (t, r) * (1 - t + fQ L r)⁻¹ / 4 := by field_simp
  have e5 : (1 - fX L (t, r)) * fZ L (t, r) / (2 * (1 - t + fQ L r)) =
      (1 - fX L (t, r)) * fZ L (t, r) * (1 - t + fQ L r)⁻¹ / 2 := by field_simp
  rw [e4, div_eq_mul_inv _ (t + fP L r)] at hge
  have hTge : (1 - fX L (t, r)) * fZ L (t, r) * (1 - t + fQ L r)⁻¹ / 2 ≤ kT L c (t, r) := by
    unfold kT; simp only
    rw [e5]
    have a1 : 0 ≤ (1 - fZ L (t, r)) * fX L (t, r) / (2 * (t + fP L r)) := by positivity
    have a2 : 0 ≤ (1 - fX L (t, r)) * (1 - fZ L (t, r)) * (coN L c * (r * (L - r) * L)) := by positivity
    linarith
  have pA : 0 ≤ (1 - fZ L (t, r)) * fX L (t, r) * (t + fP L r)⁻¹ := by positivity
  have pB : 0 ≤ (1 - fX L (t, r)) * fZ L (t, r) * (1 - t + fQ L r)⁻¹ := by positivity
  have pD : 0 ≤ (1 - fX L (t, r)) * (1 - fZ L (t, r)) * (r * (L - r)) := by positivity
  have pD' : 0 ≤ (1 - fX L (t, r)) * (1 - fZ L (t, r)) *
    (2 * coN L c * ((1 - t) * (L - r) ^ 2 + t * r ^ 2)) := by positivity
  clear m1 m2 m3 d3 e0 e4 e5
  have e6 : (1 - fX L (t, r)) * (1 - fZ L (t, r)) * fH L c t r = (coN L c * L + 80) *
      ((1 - fX L (t, r)) * (1 - fZ L (t, r)) * (r * (L - r))) + (1 - fX L (t, r)) * (1 - fZ L (t, r)) *
        (2 * coN L c * ((1 - t) * (L - r) ^ 2 + t * r ^ 2)) := by unfold fH; ring
  have e7 : (1 - fX L (t, r)) * (1 - fZ L (t, r)) *
        (40 * (r * (L - r)) + 2 * coN L c * ((1 - t) * (L - r) ^ 2 + t * r ^ 2)) = 40 *
      ((1 - fX L (t, r)) * (1 - fZ L (t, r)) * (r * (L - r))) + (1 - fX L (t, r)) * (1 - fZ L (t, r)) *
        (2 * coN L c * ((1 - t) * (L - r) ^ 2 + t * r ^ 2)) := by ring
  rw [e7] at hge
  rw [e6]
  have pNL : 0 ≤ coN L c * L := by positivity
  exact aux_sum pA hb0 pB pD pD' pNL hL.le hT.le hD.le hK hmZ hge hTge
end Near

include hL hc

/-- **First bound of the derivative of the field**: `r |∂ᵣg| ≤ C |g|` near the null segment. -/
theorem velR_le : ∃ C > 0, ∀ {t r : ℝ}, Near L t r → r * |velR L c (t, r)| ≤ C * |vel L c (t, r)| := by
  have hN := (coN_pos hL hc).le
  have hL0 : 0 < L := by linarith
  refine ⟨12 + 12 * (6 + 10 * L + coN L c * L), by positivity, fun {t r} h => ?_⟩
  have hT := kT_pos hL hc h.mem
  have hD := kD_pos hL hc h.mem
  have hS : 0 < kT L c (t, r) + kD L c (t, r) := by linarith
  have m := (((h.majT hL hc).const_mul (k := 2) (by norm_num)).mul
    ((h.majS hL hc le_rfl).inv hS))
  obtain ⟨f', d1, -, d3⟩ := m
  have d4 := (hasDerivAt_vel hL hc h.mem).unique
    (d1.neg.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp only [vel, Pi.neg_apply]; rw [neg_div, div_eq_mul_inv]))
  have e1 : r * |velR L c (t, r)| = |r * f'| := by
    rw [d4, abs_neg, abs_mul, abs_of_pos h.r_pos]
  have e2 : |vel L c (t, r)| = 2 * kT L c (t, r) * (kT L c (t, r) + kD L c (t, r))⁻¹ := by
    rw [vel, neg_div, abs_neg, abs_of_pos (by positivity), div_eq_mul_inv]
  rw [e1, e2]; exact d3

end
end EntropicTime.Jump.Low
