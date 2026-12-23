module

public import Mathlib
public import EntropicTime.JumpLow1

/-!
# A jump with a density bounded below (Theorem 10.7), part 2: the trajectories

Near the null segment, `r ≤ 1/20`, the velocity of the trajectories is at most linear in `r`, away from
the corner `(0, 0)` and as long as `r ≤ 3 (1-t)`. Hence the trajectories do not come near the null
segment, and the profile satisfies all the hypotheses of the general construction.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump.Low

section
variable {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))

/-- The elementary bounds in the region `r ≤ 1/20`. -/
structure Near (L t r : ℝ) : Prop where
  mem : (t, r) ∈ strip L
  small : r ≤ 1 / 20

namespace Near
variable {t r : ℝ} (h : Near L t r)
include h hL

omit hL in
lemma r_pos : 0 < r := h.mem.2.1
omit hL in
lemma t_nonneg : 0 ≤ t := h.mem.1.1
omit hL in
lemma m_nonneg : 0 ≤ 1 - t := sub_nonneg.2 h.mem.1.2
lemma w_ge : 3.95 ≤ L - r := by linarith [h.small]
omit hL in
lemma w_le : L - r ≤ L := by linarith [h.r_pos]

lemma P_ge : r ≤ fP L r := by
  have h1 : 1 ≤ (L - r) ^ 5 := one_le_pow₀ (by linarith [h.w_ge hL])
  have := h.r_pos
  unfold fP; nlinarith

lemma P_le : fP L r ≤ L ^ 5 * r := by
  have h1 : (L - r) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by linarith [h.w_ge hL]) h.w_le 5
  have := h.r_pos
  unfold fP; nlinarith

omit hL in
lemma Q_le : fQ L r ≤ L * r ^ 5 := by
  have := pow_pos h.r_pos 5
  unfold fQ; nlinarith [h.w_le]

lemma Q_ge : r ^ 5 ≤ fQ L r := by
  have := pow_pos h.r_pos 5
  unfold fQ; nlinarith [h.w_ge hL]

/-- `β₁ = P' / P` is comparable to `1/r`. -/
lemma b1_ge : 9 / 10 * (1 / r) ≤ 1 / r - 5 / (L - r) := by
  have h1 := h.w_ge hL
  have h2 := h.r_pos
  have h3 : 5 / (L - r) ≤ 1 / 10 * (1 / r) := by
    rw [div_le_iff₀ (by linarith)]
    have : 1 / 10 * (1 / r) * (L - r) = (L - r) / (10 * r) := by field_simp
    rw [this, le_div_iff₀ (by positivity)]; linarith [h.small]
  linarith

lemma b1_le : 1 / r - 5 / (L - r) ≤ 1 / r := by
  have h1 := h.w_ge hL
  have : 0 ≤ 5 / (L - r) := div_nonneg (by norm_num) (by linarith)
  linarith

lemma b2_ge : 4 * (1 / r) ≤ 5 / r - 1 / (L - r) := by
  have h1 := h.w_ge hL
  have h2 := h.r_pos
  have h3 : 1 / (L - r) ≤ 1 / r := one_div_le_one_div_of_le h2 (by linarith [h.small])
  have : 5 / r = 5 * (1 / r) := by ring
  linarith

lemma b2_le : 5 / r - 1 / (L - r) ≤ 5 * (1 / r) := by
  have h1 := h.w_ge hL
  have : 0 ≤ 1 / (L - r) := div_nonneg (by norm_num) (by linarith)
  have : 5 / r = 5 * (1 / r) := by ring
  linarith

/-- `Z` is small away from the last times. -/
lemma Z_le_of {k : ℝ} (hk : 0 < k) (h1 : r ≤ k * (1 - t)) : fZ L (t, r) ^ 2 ≤ k * L * r ^ 4 := by
  have h2 := dQ_pos h.mem
  have h3 := Q_pos (z := (t, r)) h.mem
  have h4 := h.Q_le
  have h5 := h.r_pos
  rw [Z_sq h.mem]
  simp only at *
  rw [div_le_iff₀ h2]
  have : L * r ^ 4 * r ≤ L * r ^ 4 * (k * (1 - t)) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h6 : 0 ≤ k * L * r ^ 4 * fQ L r := by positivity
  nlinarith

/-- The negative part of the second term of `kD` near the null segment, with some room. -/
lemma termZ' : -((1 - fZ L (t, r)) * (40 * (r * (L - r)))) ≤
    fZ L (t, r) / (1 - t + fQ L r) * (1 / 4 - (1 - t) * (5 / r - 1 / (L - r))) := by
  have hZ := Z_pos h.mem
  have hZ1 := Z_le h.mem
  have hd := dQ_pos h.mem
  have hge := one_sub_Z_ge (z := (t, r)) h.mem
  have hr := h.r_pos
  have hw := h.w_ge hL
  have hm := h.m_nonneg
  have hb := h.b2_le hL
  have hb' := h.b2_ge hL
  simp only at *
  have hR : 0 ≤ (1 - fZ L (t, r)) * (40 * (r * (L - r))) :=
    mul_nonneg (by linarith) (by nlinarith)
  rcases le_or_gt 0 (1 / 4 - (1 - t) * (5 / r - 1 / (L - r))) with h1 | h1
  · have : 0 ≤ fZ L (t, r) / (1 - t + fQ L r) * (1 / 4 - (1 - t) * (5 / r - 1 / (L - r))) := by
      positivity
    linarith
  have h2 : r ≤ 20 * (1 - t) := by
    have : (1 - t) * (5 / r - 1 / (L - r)) ≤ (1 - t) * (5 * (1 / r)) :=
      mul_le_mul_of_nonneg_left hb hm
    have h3 : 1 / 4 < (1 - t) * (5 * (1 / r)) := by linarith
    have h4 : (1 - t) * (5 * (1 / r)) = 5 * (1 - t) / r := by ring
    rw [h4, lt_div_iff₀ hr] at h3; linarith
  have h3 := h.Z_le_of hL (by norm_num) h2
  have h4 : fZ L (t, r) ≤ 4 * (r ^ 2 * (L - r)) := by
    refine abs_le_of_sq_le_sq' (h3.trans ?_) (by have : 0 < L - r := by linarith
                                                 positivity) |>.2
    have : 20 * L ≤ 16 * (L - r) ^ 2 := by nlinarith [h.small]
    have h5 : 0 < r ^ 4 := by positivity
    nlinarith
  have hw0 : 0 < L - r := by linarith
  calc -((1 - fZ L (t, r)) * (40 * (r * (L - r))))
      ≤ -((1 - t) / (1 - t + fQ L r) / 2 * (40 * (r * (L - r)))) := by
        apply neg_le_neg
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = -(4 * (r ^ 2 * (L - r)) / (1 - t + fQ L r) * ((1 - t) * (5 * (1 / r)))) := by
        field_simp; ring
    _ ≤ -(fZ L (t, r) / (1 - t + fQ L r) * ((1 - t) * (5 / r - 1 / (L - r)))) := by
        apply neg_le_neg; gcongr
        have : 0 < 1 / r := by positivity
        linarith
    _ = fZ L (t, r) / (1 - t + fQ L r) * -((1 - t) * (5 / r - 1 / (L - r))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Near

include hL hc

/-- The lower bound of `kD` near the null segment. -/
lemma Near.kD_ge {t r : ℝ} (h : Near L t r) :
    (1 - fZ L (t, r)) * fX L (t, r) / (t + fP L r) * (1 / 2 + t * (1 / r - 5 / (L - r))) +
      (1 - fX L (t, r)) * fZ L (t, r) / (4 * (1 - t + fQ L r)) +
      (1 - fX L (t, r)) * (1 - fZ L (t, r)) *
        (40 * (r * (L - r)) + 2 * coN L c * ((1 - t) * (L - r) ^ 2 + t * r ^ 2)) ≤ kD L c (t, r) := by
  have e2 := mul_le_mul_of_nonneg_left (h.termZ' hL) (sub_nonneg.2 (X_le h.mem))
  have e3 := term3 (c := c) hL (t, r)
  simp only at e3
  unfold kD
  simp only
  rw [← e3]
  have e4 : (1 - fX L (t, r)) * fZ L (t, r) / (4 * (1 - t + fQ L r)) =
      (1 - fX L (t, r)) * (fZ L (t, r) / (1 - t + fQ L r) * (1 / 4)) := by
    have := (dQ_pos h.mem).ne'
    simp only at this
    field_simp
  rw [e4, mul_div_assoc (1 - fX L (t, r))]
  linarith

/-- `kD` and `kT` are comparable near the null segment. -/
lemma Near.kT_le_kD : ∃ C > 0, ∀ {t r : ℝ}, Near L t r → kT L c (t, r) ≤ C * kD L c (t, r) := by
  have hN := coN_pos hL hc
  refine ⟨2 + coN L c * L, by positivity, fun {t r} h => ?_⟩
  have h1 := h.kD_ge hL hc
  have hX := X_pos h.mem
  have hZ := Z_pos h.mem
  have hX1 := sub_nonneg.2 (X_le h.mem)
  have hZ1 := sub_nonneg.2 (Z_le h.mem)
  have d1 := dP_pos h.mem
  have d2 := dQ_pos h.mem
  have hr := h.r_pos
  have hw : 0 < L - r := by linarith [h.w_ge hL]
  have hm := h.m_nonneg
  have ht := h.t_nonneg
  have hb := h.b1_ge hL
  have hb0 : 0 ≤ t * (1 / r - 5 / (L - r)) := mul_nonneg ht (le_trans (by positivity) hb)
  simp only at *
  set A := (1 - fZ L (t, r)) * fX L (t, r) / (t + fP L r) with hA
  set B := (1 - fX L (t, r)) * fZ L (t, r) / (4 * (1 - t + fQ L r)) with hB
  set D := (1 - fX L (t, r)) * (1 - fZ L (t, r)) with hD
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hD0 : 0 ≤ D := by positivity
  have e1 : kT L c (t, r) = A / 2 + 2 * B + D * (coN L c * (r * (L - r) * L)) := by
    unfold kT; simp only [hA, hB, hD]; field_simp; ring
  have e2 : A / 2 + B + D * (r * (L - r)) ≤ kD L c (t, r) := by
    refine le_trans ?_ h1
    have : A / 2 ≤ A * (1 / 2 + t * (1 / r - 5 / (L - r))) := by nlinarith
    have : D * (r * (L - r)) ≤ D * (40 * (r * (L - r)) +
        2 * coN L c * ((1 - t) * (L - r) ^ 2 + t * r ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hD0
      have : 0 ≤ 2 * coN L c * ((1 - t) * (L - r) ^ 2 + t * r ^ 2) := by positivity
      nlinarith [mul_pos hr hw]
    linarith
  rw [e1]
  have hNL : 0 ≤ coN L c * L := by have : 0 < L := by linarith
                                   positivity
  have hD1 : 0 ≤ D * (r * (L - r)) := by positivity
  calc A / 2 + 2 * B + D * (coN L c * (r * (L - r) * L))
      = A / 2 + 2 * B + coN L c * L * (D * (r * (L - r))) := by ring
    _ ≤ (2 + coN L c * L) * (A / 2 + B + D * (r * (L - r))) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by linarith)

omit hL hc in
/-- The estimate of `kT` by the first term of `kD`, with abstract constants. -/
lemma aux_vel {X Z P Q t r w δ E L N : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hZ : 0 < Z) (hZ1 : Z ≤ 1)
    (hP : 0 < P) (hQ : 0 < Q) (ht : 0 ≤ t) (hm : 0 ≤ 1 - t) (hr : 0 < r) (hw : 0 < w) (hwL : w ≤ L)
    (hN : 0 < N) (hδ : 0 < δ) (hL : 4 < L) (hδt : δ / 4 ≤ t) (hE : t + P ≤ E) (hXr : r ≤ E * X)
    (hZX : Z ≤ 9 * L * E * ((1 - t) * X)) (hZge : (1 - t) / (1 - t + Q) ≤ 2 * (1 - Z)) :
    (1 - Z) * X / (2 * (t + P)) + (1 - X) * Z / (2 * (1 - t + Q)) + (1 - X) * (1 - Z) * (N * (r * w * L))
      ≤ (2 / δ + 4 / δ * (9 * L + N * L ^ 2) * E ^ 2) * ((1 - Z) * X * t / (t + P)) := by
  have hZ' : 0 ≤ 1 - Z := sub_nonneg.2 hZ1
  have hX' : 0 ≤ 1 - X := sub_nonneg.2 hX1
  have hE0 : 0 < E := by linarith
  have hd : 0 < t + P := by linarith
  have hd2 : 0 < 1 - t + Q := by linarith
  have hL0 : 0 < L := by linarith
  set F := (1 - Z) * X with hF
  have hF0 : 0 ≤ F := mul_nonneg hZ' hX.le
  have r0 : F ≤ 4 / δ * E * (F * t / (t + P)) := by
    have : 4 / δ * E * (F * t / (t + P)) = F * ((4 * t / δ) * (E / (t + P))) := by field_simp
    rw [this]
    refine le_mul_of_one_le_right hF0 ?_
    have a1 : 1 ≤ 4 * t / δ := by rw [le_div_iff₀ hδ]; linarith
    have a2 : 1 ≤ E / (t + P) := by rw [le_div_iff₀ hd]; linarith
    nlinarith
  have t1 : F / (2 * (t + P)) ≤ 2 / δ * (F * t / (t + P)) := by
    have : 2 / δ * (F * t / (t + P)) = F / (2 * (t + P)) * (4 * t / δ) := by field_simp; ring
    rw [this]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [le_div_iff₀ hδ]; linarith
  have t2 : (1 - X) * Z / (2 * (1 - t + Q)) ≤ 9 * L * E * F := by
    calc (1 - X) * Z / (2 * (1 - t + Q)) ≤ 1 * (9 * L * E * ((1 - t) * X)) / (2 * (1 - t + Q)) := by
          gcongr; linarith
      _ = 9 * L * E * X * ((1 - t) / (1 - t + Q)) / 2 := by field_simp
      _ ≤ 9 * L * E * X * (2 * (1 - Z)) / 2 := by gcongr
      _ = _ := by rw [hF]; ring
  have t3 : (1 - X) * (1 - Z) * (N * (r * w * L)) ≤ N * L ^ 2 * E * F := by
    calc (1 - X) * (1 - Z) * (N * (r * w * L)) ≤ 1 * (1 - Z) * (N * ((E * X) * L * L)) := by
          gcongr; linarith
      _ = _ := by rw [hF]; ring
  have e : (9 * L * E + N * L ^ 2 * E) * F ≤
      (9 * L * E + N * L ^ 2 * E) * (4 / δ * E * (F * t / (t + P))) :=
    mul_le_mul_of_nonneg_left r0 (by positivity)
  calc _ ≤ 2 / δ * (F * t / (t + P)) + (9 * L * E + N * L ^ 2 * E) * (4 / δ * E * (F * t / (t + P))) := by
        linarith
    _ = _ := by ring

/-- The first term of `kD` near the null segment. -/
lemma Near.kD_ge_first {t r : ℝ} (h : Near L t r) :
    9 / 10 * ((1 - fZ L (t, r)) * fX L (t, r) * t / (t + fP L r)) ≤ r * kD L c (t, r) := by
    have hN := coN_pos hL hc
    have hr := h.r_pos
    have hw : 0 < L - r := by linarith [h.w_ge hL]
    have hm := h.m_nonneg
    have ht := h.t_nonneg
    have hX := X_pos h.mem
    have hXl := X_le h.mem
    have hge := h.kD_ge hL hc
    have hb := h.b1_ge hL
    have hX1 := sub_nonneg.2 hXl
    have hZ1 := sub_nonneg.2 (Z_le h.mem)
    have hZ := Z_pos h.mem
    have d1 := dP_pos h.mem
    have d2 := dQ_pos h.mem
    simp only at *
    have a1 : 0 ≤ (1 - fX L (t, r)) * fZ L (t, r) / (4 * (1 - t + fQ L r)) := by positivity
    have a2 : 0 ≤ (1 - fX L (t, r)) * (1 - fZ L (t, r)) *
        (40 * (r * (L - r)) + 2 * coN L c * ((1 - t) * (L - r) ^ 2 + t * r ^ 2)) := by positivity
    have a3 : (1 - fZ L (t, r)) * fX L (t, r) / (t + fP L r) * (1 / 2 + t * (1 / r - 5 / (L - r))) ≤
      kD L c (t, r) := by linarith
    have a4 : t * (9 / 10 * (1 / r)) ≤ 1 / 2 + t * (1 / r - 5 / (L - r)) := by
      have := mul_le_mul_of_nonneg_left hb ht
      linarith
    calc _ = r * ((1 - fZ L (t, r)) * fX L (t, r) / (t + fP L r) * (t * (9 / 10 * (1 / r)))) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_left a4 (by positivity)) a3) hr.le

omit hc in
lemma Near.tP_le {t r : ℝ} (h : Near L t r) : t + fP L r ≤ 1 + L ^ 5 := by
  have hL0 : 0 < L := by linarith
  have h1 := (h.P_le hL).trans (mul_le_of_le_one_right (b := r) (by positivity) (by linarith [h.small]))
  linarith [h.mem.1.2]

omit hc in
/-- Bounds of `X` and `Z` for `aux_vel`. -/
lemma Near.X_ge {t r : ℝ} (h : Near L t r) : r ≤ (1 + L ^ 5) * fX L (t, r) := by
  have hL0 : 0 < L := by linarith
  have hr := h.r_pos
  have hX := X_pos h.mem
  have hXl := X_le h.mem
  have hE := h.tP_le hL
  have hXs := X_sq h.mem
  have d1 := dP_pos h.mem
  simp only at hXs d1
  have h5 : r ≤ (1 + L ^ 5) * fX L (t, r) ^ 2 := by
    rw [hXs, ← mul_div_assoc, le_div_iff₀ d1]
    calc r * (t + fP L r) ≤ fP L r * (1 + L ^ 5) := by
          have := h.P_ge hL
          have := P_pos (z := (t, r)) h.mem
          simp only at this
          gcongr
      _ = _ := by ring
  have h6 : fX L (t, r) ^ 2 ≤ fX L (t, r) := by nlinarith
  exact h5.trans (by gcongr)

omit hc in
lemma Near.Z_le_X {t r : ℝ} (h : Near L t r) (h3 : r ≤ 3 * (1 - t)) :
    fZ L (t, r) ≤ 9 * L * (1 + L ^ 5) * ((1 - t) * fX L (t, r)) := by
  have hL0 : 0 < L := by linarith
  have hr := h.r_pos
  have hm := h.m_nonneg
  have hXr := h.X_ge hL
  have hZ2 := h.Z_le_of hL (by norm_num) h3
  have h5 : fZ L (t, r) ≤ 3 * L * r ^ 2 := by
    refine abs_le_of_sq_le_sq' (hZ2.trans ?_) (by positivity) |>.2
    have : 0 < r ^ 4 := by positivity
    have : 3 * L * r ^ 4 * 1 ≤ 3 * L * r ^ 4 * (3 * L) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  calc fZ L (t, r) ≤ 3 * L * (r * r) := by linarith
    _ ≤ 3 * L * ((3 * (1 - t)) * ((1 + L ^ 5) * fX L (t, r))) := by gcongr
    _ = _ := by ring

omit hL hc in
lemma aux_end {T D S r K A : ℝ} (hT : 0 < T) (hD : 0 < D) (hr : 0 < r) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (h1 : T ≤ K * S) (h2 : 9 / 10 * S ≤ r * D) : -((A + 4 * K) * r) ≤ -(2 * T) / (T + D) := by
  have h7 : T ≤ 2 * K * (r * D) := by
    calc T ≤ K * S := h1
      _ ≤ K * (2 * (r * D)) := mul_le_mul_of_nonneg_left (by nlinarith [mul_pos hr hD]) hK
      _ = _ := by ring
  rw [le_div_iff₀ (add_pos hT hD)]
  have h8 : 0 ≤ A * r * (T + D) := by positivity
  have h9 : 0 ≤ K * r * T := by positivity
  linarith

/-- **The velocity near the null segment** is at most linear in `r`. -/
lemma Near.vel_ge {δ : ℝ} (hδ : 0 < δ) : ∃ C > 0, ∀ {t r : ℝ}, Near L t r → r ≤ 3 * (1 - t) →
    δ ≤ 2 * t + r → -(C * r) ≤ vel L c (t, r) := by
  have hN := coN_pos hL hc
  have hL0 : 0 < L := by linarith
  set K := 2 / δ + 4 / δ * (9 * L + coN L c * L ^ 2) * (1 + L ^ 5) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨8 / δ + 4 * K, by positivity, fun {t r} h h3 hd => ?_⟩
  have hr := h.r_pos
  rcases le_or_gt (δ / 4) r with h1 | h1
  · have h2 : 2 ≤ 8 / δ * r := by
      calc (2 : ℝ) = 8 / δ * (δ / 4) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    have := vel_gt hL hc h.mem
    have h4 : 0 ≤ K * r := mul_nonneg hK0 hr.le
    have h5 : (8 / δ + 4 * K) * r = 8 / δ * r + 4 * (K * r) := by ring
    rw [h5]; linarith
  have hT := kT_pos hL hc h.mem
  have hD := kD_pos hL hc h.mem
  have hw : 0 < L - r := by linarith [h.w_ge hL]
  have hm := h.m_nonneg
  have ht := h.t_nonneg
  have hX := X_pos h.mem
  have hXl := X_le h.mem
  have hE := h.tP_le hL
  have hXr := h.X_ge hL
  have hZX := h.Z_le_X hL h3
  have hδt : δ / 4 ≤ t := by clear * - hd h1 hδ; linarith
  have hP : 0 < fP L r := P_pos (z := (t, r)) h.mem
  have hQ : 0 < fQ L r := Q_pos (z := (t, r)) h.mem
  have hZg : (1 - t) / (1 - t + fQ L r) ≤ 2 * (1 - fZ L (t, r)) := one_sub_Z_ge (z := (t, r)) h.mem
  have key := aux_vel (X := fX L (t, r)) (Z := fZ L (t, r)) (P := fP L r) (Q := fQ L r) (t := t)
    (r := r) (w := L - r) (δ := δ) (L := L) (E := 1 + L ^ 5) (N := coN L c) hX hXl (Z_pos h.mem) (Z_le h.mem) hP hQ ht hm hr hw
    h.w_le hN hδ hL hδt hE hXr hZX hZg
  have hkT : kT L c (t, r) ≤ K * ((1 - fZ L (t, r)) * fX L (t, r) * t / (t + fP L r)) := by
    unfold kT; exact key
  have hkD := h.kD_ge_first hL hc
  exact aux_end hT hD hr hK0 (by positivity) hkT hkD

/-! ### The barrier -/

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

/-- **The barrier at `r = 0`**, in a linear form: away from the corner `(0, 0)`, the trajectories which
are near the null segment lose at most a fixed factor. -/
lemma barrier_lin {δ : ℝ} (hδ : 0 < δ) : ∃ κ > 0, ∀ a b R, 0 ≤ a → a ≤ b → b ≤ 1 →
    IsSol L (vel L c) a b R → R a ≤ 1 / 20 → δ ≤ 2 * a + R a → κ * R a ≤ R b := by
  obtain ⟨C, hC, hv⟩ := Near.vel_ge hL hc hδ
  have hE : 0 < Real.exp (-C) := Real.exp_pos _
  have hE1 : Real.exp (-C) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨Real.exp (-C) / 3, by positivity, fun a b R ha hab hb hR hRa hδR => ?_⟩
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hab
  have hη0 : 0 < R a := (hR a haI).1.1
  have hanti := sol_antitone hL hc ha hb hR
  have hmono := sol_mono hL hc ha hb hR
  -- the first phase
  have phase : ∀ s ∈ Icc a b, R s + 3 * s ≤ 3 → R a * Real.exp (-C) ≤ R s := by
    intro s hs hs3
    refine sol_exp hs.1 (by linarith [hs.2]) hC.le (hR.mono le_rfl hs.2) fun t ht => ?_
    have htI : t ∈ Icc a b := ⟨ht.1, ht.2.trans hs.2⟩
    refine hv ⟨⟨⟨ha.trans htI.1, htI.2.trans hb⟩, (hR t htI).1⟩, (hanti haI htI htI.1).trans hRa⟩ ?_ ?_
    · have := hmono htI hs ht.2
      simp only at this
      linarith [ht.2]
    · have := hmono haI htI htI.1
      simp only at this
      linarith
  have last : ∀ s ∈ Icc a b, 3 ≤ R s + 3 * s → R s / 3 ≤ R b := fun s hs hs3 => by
    have := hmono hs hbI hs.2
    simp only at this
    linarith
  have hRE : R a * Real.exp (-C) ≤ R a := mul_le_of_le_one_right hη0.le hE1
  have hRE0 : 0 < R a * Real.exp (-C) := mul_pos hη0 hE
  rcases le_or_gt (R b + 3 * b) 3 with h1 | h1
  · have := phase b hbI h1
    linarith
  rcases le_or_gt 3 (R a + 3 * a) with h2 | h2
  · have := last a haI h2
    linarith
  · obtain ⟨t₁, ht₁, he⟩ := intermediate_value_Icc hab (f := fun t => R t + 3 * t)
      (hR.continuousOn.add (by fun_prop)) (show (3 : ℝ) ∈ Icc _ _ from ⟨h2.le, h1.le⟩)
    have e1 := phase t₁ ht₁ he.le
    have e2 := last t₁ ht₁ he.ge
    linarith

lemma barrier_low {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0, ∀ a b R, 0 ≤ a → a ≤ b → b ≤ 1 →
    IsSol L (vel L c) a b R → δ ≤ R a → ε ≤ R b := by
  set η := min δ (1 / 20) with hη
  have hη0 : 0 < η := lt_min hδ (by norm_num)
  obtain ⟨κ, hκ, H⟩ := barrier_lin hL hc hη0
  refine ⟨min η (κ * η), by positivity, fun a b R ha hab hb hR hδR => ?_⟩
  rcases le_or_gt η (R b) with h1 | h1
  · exact (min_le_left _ _).trans h1
  obtain ⟨t₀, ht₀, hRt₀⟩ := intermediate_value_Icc' hab hR.continuousOn
    (show η ∈ Icc (R b) (R a) from ⟨h1.le, (min_le_left _ _).trans hδR⟩)
  have := H t₀ b R (ha.trans ht₀.1) ht₀.2 hb (hR.mono ht₀.1 le_rfl)
    (hRt₀.le.trans (min_le_right _ _)) (by linarith [ha.trans ht₀.1])
  rw [hRt₀] at this
  exact (min_le_right _ _).trans this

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
  have := vel_symm (L := L) (c := c) (t := 1 - t) (r := R (1 - t))
  rw [sub_sub_cancel] at this
  rw [this]; simp

lemma hasDerivAt_vel {t r : ℝ} (hz : (t, r) ∈ strip L) :
    HasDerivAt (fun r => vel L c (t, r)) (velR L c (t, r)) r := by
  have hd := ((contDiffAt_vel hL hc hz).differentiableAt (by simp)).hasFDerivAt
  exact hd.comp_hasDerivAt (f := fun r => (t, r)) r ((hasDerivAt_const _ _).prodMk (hasDerivAt_id r))

/-- The trajectories of the profile satisfy the hypotheses of part 1. -/
theorem flowData : FlowData L (vel L c) (velR L c) where
  pos := by linarith
  hasDeriv t ht r hr := hasDerivAt_vel hL hc ⟨ht, hr⟩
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

/-- The explicit profile satisfies all the hypotheses of part 2. -/
theorem stripData : StripData L (prof L c) (profT L c) (profR L c) (vel L c) (velR L c) where
  toFlowData := flowData hL hc
  derivU z hz := hasFDerivAt_prof hL hc hz
  contT z hz := ((contDiffAt_amp hL hz).mul (contDiffAt_kT hz)).continuousAt.continuousWithinAt
  contR z hz := ((contDiffAt_amp hL hz).mul (((contDiffAt_kT hz).sub
    (contDiffAt_kD hz)).div_const 2)).continuousAt.continuousWithinAt
  posT z hz := mul_pos (amp_pos hL hz) (kT_pos hL hc hz)
  posU z hz := by
    have : profT L c z - 2 * profR L c z = amp L c z * kD L c z := by unfold profT profR; ring
    rw [this]; exact mul_pos (amp_pos hL hz) (kD_pos hL hc hz)
  bot r hr := by
    have hz : ((0 : ℝ), r) ∈ strip L := ⟨by simp, hr⟩
    have h1 := one_sub_X_sq hz
    rw [zero_div] at h1
    have h2 : fX L (0, r) = 1 := by nlinarith [X_pos hz]
    simp [prof, numA, h2]
  top r hr := by
    have hz : ((1 : ℝ), r) ∈ strip L := ⟨by simp, hr⟩
    have h1 := one_sub_Z_sq hz
    rw [sub_self, zero_div] at h1
    have h2 : fZ L (1, r) = 1 := by nlinarith [Z_pos hz]
    have h3 := den_pos (c := c) hL hz
    rw [prof, h2, sub_self, add_zero]; rw [h2, sub_self, add_zero] at h3
    exact div_self h3.ne'
  field z hz := by
    have h1 := (amp_pos (c := c) hL hz).ne'
    have h2 := (add_pos (kT_pos hL hc hz) (kD_pos hL hc hz)).ne'
    have : profT L c z - profR L c z = amp L c z * ((kT L c z + kD L c z) / 2) := by
      unfold profT profR; ring
    rw [this, vel, profT]
    field_simp

lemma lim_zero' {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (prof L c) (𝓝[strip L] (t, 0)) (𝓝 c) := by
  have h3 : 0 < 1 - c := by linarith [hc.2]
  have e0 : Real.exp (gam c) = c / (1 - c) := Real.exp_log (div_pos hc.1 h3)
  have hX : ContinuousAt (fX L) (t, 0) := by
    unfold fX fP
    have a1 : ContinuousAt (fun z : ℝ × ℝ => z.2 * (L - z.2) ^ 5) (t, 0) :=
      Continuous.continuousAt (by fun_prop)
    have a2 : ContinuousAt (fun z : ℝ × ℝ => z.1 + z.2 * (L - z.2) ^ 5) (t, 0) :=
      Continuous.continuousAt (by fun_prop)
    exact (a1.div a2 (by simpa using ht.1.ne')).sqrt
  have hZ : ContinuousAt (fZ L) (t, 0) := by
    unfold fZ fQ
    have a1 : ContinuousAt (fun z : ℝ × ℝ => z.2 ^ 5 * (L - z.2)) (t, 0) :=
      Continuous.continuousAt (by fun_prop)
    have a2 : ContinuousAt (fun z : ℝ × ℝ => 1 - z.1 + z.2 ^ 5 * (L - z.2)) (t, 0) :=
      Continuous.continuousAt (by fun_prop)
    have a3 : 1 - t + (0 : ℝ) ^ 5 * (L - 0) ≠ 0 := by
      have := (sub_pos.2 ht.2).ne'
      simpa using this
    exact (a1.div a2 a3).sqrt
  have hX0 : fX L (t, 0) = 0 := by simp [fX, fP]
  have hZ0 : fZ L (t, 0) = 0 := by simp [fZ, fQ]
  have hA : ContinuousAt (numA L c) (t, 0) :=
    (continuousAt_const.sub hX).mul contDiff_expo.continuous.continuousAt.rexp
  have hA0 : numA L c (t, 0) = c / (1 - c) := by simp [numA, hX0, expo, e0]
  have h1 : ContinuousAt (prof L c) (t, 0) :=
    hA.div (hA.add (continuousAt_const.sub hZ)) (by
      rw [hA0, hZ0]; have := div_pos hc.1 h3; positivity)
  have h2 : prof L c (t, 0) = c := by
    rw [prof, hA0, hZ0]; field_simp; ring
  have h4 := h1.tendsto; rw [h2] at h4; exact h4.mono_left nhdsWithin_le_nhds

lemma lim_top' {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (prof L c) (𝓝[strip L] (t, L)) (𝓝 (1 - c)) := by
  have h3 : 0 < 1 - c := by linarith [hc.2]
  have e0 : Real.exp (-gam c) = (1 - c) / c := by
    rw [Real.exp_neg, gam, Real.exp_log (div_pos hc.1 h3), inv_div]
  have e1 : expo L c (t, L) = -gam c := by
    have : L ≠ 0 := by linarith
    simp only [expo, kap, sub_self]; field_simp; ring
  have hX : ContinuousAt (fX L) (t, L) := by
    unfold fX fP
    have a1 : ContinuousAt (fun z : ℝ × ℝ => z.2 * (L - z.2) ^ 5) (t, L) :=
      Continuous.continuousAt (by fun_prop)
    have a2 : ContinuousAt (fun z : ℝ × ℝ => z.1 + z.2 * (L - z.2) ^ 5) (t, L) :=
      Continuous.continuousAt (by fun_prop)
    exact (a1.div a2 (by simpa using ht.1.ne')).sqrt
  have hZ : ContinuousAt (fZ L) (t, L) := by
    unfold fZ fQ
    have a1 : ContinuousAt (fun z : ℝ × ℝ => z.2 ^ 5 * (L - z.2)) (t, L) :=
      Continuous.continuousAt (by fun_prop)
    have a2 : ContinuousAt (fun z : ℝ × ℝ => 1 - z.1 + z.2 ^ 5 * (L - z.2)) (t, L) :=
      Continuous.continuousAt (by fun_prop)
    have a3 : 1 - t + (L : ℝ) ^ 5 * (L - L) ≠ 0 := by
      have := (sub_pos.2 ht.2).ne'
      simpa using this
    exact (a1.div a2 a3).sqrt
  have hX0 : fX L (t, L) = 0 := by simp [fX, fP]
  have hZ0 : fZ L (t, L) = 0 := by simp [fZ, fQ]
  have hA : ContinuousAt (numA L c) (t, L) :=
    (continuousAt_const.sub hX).mul contDiff_expo.continuous.continuousAt.rexp
  have hA0 : numA L c (t, L) = (1 - c) / c := by simp [numA, hX0, e1, e0]
  have hc0 := hc.1
  have h1 : ContinuousAt (prof L c) (t, L) :=
    hA.div (hA.add (continuousAt_const.sub hZ)) (by rw [hA0, hZ0]; positivity)
  have h2 : prof L c (t, L) = 1 - c := by
    rw [prof, hA0, hZ0]; field_simp; ring
  have h4 := h1.tendsto; rw [h2] at h4; exact h4.mono_left nhdsWithin_le_nhds

/-- **The explicit profile satisfies the hypotheses of the general construction**, with the limits `c`
and `1 - c` on the two sides of the null segment. -/
theorem jumpData : JumpData L c (prof L c) (profT L c) (profR L c) (vel L c) (velR L c) where
  toStripData := stripData hL hc
  two_lt := by linarith
  hc := hc
  smooth _ hz := contDiffAt_prof hL hz
  lim_zero t ht := lim_zero' hL hc ht
  lim_top t ht := lim_top' hL hc ht

end

end EntropicTime.Jump.Low
