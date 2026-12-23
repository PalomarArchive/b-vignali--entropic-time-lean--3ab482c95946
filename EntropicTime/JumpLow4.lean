module

public import Mathlib
public import EntropicTime.JumpLow3

/-!
# A jump with a density bounded below (Theorem 10.7), part 4: the second bound of the field

Near the null segment and for `t ≤ 1/2`, `-∂ᵣg ≤ (3/2) (2+g) / (2t+r) + C`. Since `d(2t+r)/dt = 2+g` along
the trajectories, this controls their spreading in the past of a time by a power of `2t+r`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump.Low

/-! ### The inequality, with abstract coefficients -/

lemma main_ineq {t r s : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hs : 9 / 10 * (t / r) ≤ s) :
    t / r ^ 2 / (1 + s) ^ 2 + 3 / 4 * (1 / r) * (t / (t + r)) / (4 * (1 + s)) ≤
      3 / 2 * (2 - 1 / (1 + s)) / (2 * t + r) := by
  have h0 : 0 ≤ t / r := by positivity
  have hs1 : 0 < 1 + s := by linarith
  set p := 1 / (1 + s) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ r / (r + 9 / 10 * t) := by
    rw [hp, div_le_div_iff₀ hs1 (by positivity)]
    have : r * (9 / 10 * (t / r)) = 9 / 10 * t := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hs hr.le]
  have e1 : t / r ^ 2 / (1 + s) ^ 2 = t / r ^ 2 * p ^ 2 := by rw [hp]; field_simp
  have e2 : 3 / 4 * (1 / r) * (t / (t + r)) / (4 * (1 + s)) = 3 / 16 * (t / (r * (t + r))) * p := by
    rw [hp]; field_simp; ring
  rw [e1, e2]
  calc t / r ^ 2 * p ^ 2 + 3 / 16 * (t / (r * (t + r))) * p
      ≤ t / r ^ 2 * (r / (r + 9 / 10 * t)) ^ 2 + 3 / 16 * (t / (r * (t + r))) * (r / (r + 9 / 10 * t)) := by
        gcongr
    _ = (t / (r + 9 / 10 * t) + 3 / 16 * (t / (t + r))) / (r + 9 / 10 * t) := by
        field_simp
    _ ≤ (3 / 2 * (r + 18 / 10 * t) / (2 * t + r)) / (r + 9 / 10 * t) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have a1 : t / (r + 9 / 10 * t) ≤ 10 / 9 := by rw [div_le_iff₀ (by positivity)]; linarith
        have a2 : t / (t + r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have a3 : 27 / 20 ≤ 3 / 2 * (r + 18 / 10 * t) / (2 * t + r) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
    _ = 3 / 2 * (2 - r / (r + 9 / 10 * t)) / (2 * t + r) := by field_simp; ring
    _ ≤ 3 / 2 * (2 - p) / (2 * t + r) := by gcongr

set_option maxHeartbeats 400000 in
/-- The abstract form of the bound: `n = 1 + T a`, `D = 1 + s + T b`, with `T = t / Y`, `y = Y' / Y`. -/
lemma abs_ineq {t r s T y a a' b b' σ Ca b₀ C₁ : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : 9 / 10 * (t / r) ≤ s) (hT : 0 ≤ T) (hy : 0 ≤ y) (hy1 : y ≤ 3 / 4 * (1 / r) * (t / (t + r)))
    (ha : 0 ≤ a) (ha1 : a ≤ Ca * r) (hb0 : 0 < b₀) (hb : b₀ ≤ b) (ha' : |a'| ≤ C₁) (hb' : |b'| ≤ C₁)
    (hCa : 0 ≤ Ca) (hσ : σ ≤ t / r ^ 2 + 1) (hσ2 : σ ≤ 2 * (t / r ^ 2)) (hσ0 : 0 ≤ σ) :
    ((T * a' - T * a * y) * (1 + s + T * b) - (1 + T * a) * (-σ + T * b' - T * b * y)) /
        (1 + s + T * b) ^ 2 ≤
      3 / 2 * (2 - (1 + T * a) / (1 + s + T * b)) / (2 * t + r) +
        (C₁ / b₀ + (1 + Ca / b₀) * (C₁ / b₀) + 1 + 5 * (Ca / b₀)) := by
  have h0 : 0 ≤ t / r := by positivity
  have hs0 : 0 ≤ s := by linarith
  have hb1 : 0 < b := hb0.trans_le hb
  have hTb : 0 ≤ T * b := by positivity
  set D := 1 + s + T * b with hD
  have hDp : 0 < D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hsD : 1 + s ≤ D := by linarith
  have hC1 : 0 ≤ C₁ := (abs_nonneg _).trans ha'
  have hTD : T / D ≤ 1 / b₀ := by
    rw [div_le_div_iff₀ hDp hb0]
    have : T * b₀ ≤ T * b := mul_le_mul_of_nonneg_left hb hT
    linarith
  have hTaD : T * a / D ≤ Ca / b₀ * r := by
    calc T * a / D ≤ T * (Ca * r) / D := by gcongr
      _ = T / D * (Ca * r) := by ring
      _ ≤ 1 / b₀ * (Ca * r) := by gcongr
      _ = _ := by ring
  have hcb : 0 ≤ Ca / b₀ := by positivity
  have hTaD1 : T * a / D ≤ Ca / b₀ := hTaD.trans (mul_le_of_le_one_right hcb hr1)
  have hnD : (1 + T * a) / D ≤ 1 + Ca / b₀ := by
    rw [add_div]
    have : 1 / D ≤ 1 := by rw [div_le_one hDp]; exact hD1
    linarith
  have hTbD : T * b / D ≤ 1 := by rw [div_le_one hDp]; linarith
  -- the splitting
  have e : ((T * a' - T * a * y) * D - (1 + T * a) * (-σ + T * b' - T * b * y)) / D ^ 2 =
      T / D * a' - T * a * y / D + (1 + T * a) / D * (T / D * -b') + σ / D ^ 2 +
        T * a * σ / D ^ 2 + y * (T * b / D ^ 2) + (T * a / D) * (T * b / D) * y := by
    field_simp; ring
  have i1 : T / D * a' ≤ C₁ / b₀ := by
    calc T / D * a' ≤ T / D * C₁ :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans ha') (by positivity)
      _ ≤ 1 / b₀ * C₁ := mul_le_mul_of_nonneg_right hTD hC1
      _ = _ := by ring
  have i2 : (1 + T * a) / D * (T / D * -b') ≤ (1 + Ca / b₀) * (C₁ / b₀) := by
    have h1 : T / D * -b' ≤ C₁ / b₀ := by
      calc T / D * -b' ≤ T / D * C₁ :=
            mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hb') (by positivity)
        _ ≤ 1 / b₀ * C₁ := mul_le_mul_of_nonneg_right hTD hC1
        _ = _ := by ring
    calc _ ≤ (1 + T * a) / D * (C₁ / b₀) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hnD (by positivity)
  have i3 : σ / D ^ 2 ≤ t / r ^ 2 / (1 + s) ^ 2 + 1 := by
    calc σ / D ^ 2 ≤ (t / r ^ 2 + 1) / D ^ 2 := by gcongr
      _ = t / r ^ 2 / D ^ 2 + 1 / D ^ 2 := add_div _ _ _
      _ ≤ _ := by
        have : 1 / D ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hD1
        have : t / r ^ 2 / D ^ 2 ≤ t / r ^ 2 / (1 + s) ^ 2 := by gcongr
        linarith
  have i4 : T * a * σ / D ^ 2 ≤ 2 * (Ca / b₀) := by
    have h1 : T * a * σ ≤ T * (Ca * r) * (2 * (t / r ^ 2)) := by gcongr
    have h2 : T * (Ca * r) * (2 * (t / r ^ 2)) = Ca / b₀ * (2 * (t / r) * (T * b₀)) := by field_simp
    have h3 : 2 * (t / r) * (T * b₀) ≤ 2 * D ^ 2 := by
      have h4 : T * b₀ ≤ T * b := mul_le_mul_of_nonneg_left hb hT
      have h5 : t / r ≤ 2 * s := by linarith
      have h6 : (t / r) * (T * b₀) ≤ (2 * s) * (T * b) := by gcongr
      have h7 : 4 * (s * (T * b)) ≤ (s + T * b) ^ 2 := by linarith only [sq_nonneg (s - T * b)]
      have h8 : (s + T * b) ^ 2 ≤ D ^ 2 := by gcongr; linarith
      linarith only [h6, h7, h8, sq_nonneg D]
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ Ca / b₀ * (2 * (t / r) * (T * b₀)) := h1.trans h2.le
      _ ≤ Ca / b₀ * (2 * D ^ 2) := by gcongr
      _ = _ := by ring
  have i5 : y * (T * b / D ^ 2) ≤ 3 / 4 * (1 / r) * (t / (t + r)) / (4 * (1 + s)) := by
    have h1 : T * b / D ^ 2 ≤ 1 / (4 * (1 + s)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [hD]; linarith only [sq_nonneg (1 + s - T * b)]
    calc _ ≤ 3 / 4 * (1 / r) * (t / (t + r)) * (1 / (4 * (1 + s))) := by gcongr
      _ = _ := by ring
  have hyr : y * r ≤ 1 := by
    have h1 : t / (t + r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc y * r ≤ 3 / 4 * (1 / r) * (t / (t + r)) * r := by gcongr
      _ = 3 / 4 * (t / (t + r)) := by field_simp
      _ ≤ 1 := by linarith
  have i6 : (T * a / D) * (T * b / D) * y ≤ Ca / b₀ := by
    calc (T * a / D) * (T * b / D) * y ≤ (Ca / b₀ * r) * 1 * y := by gcongr
      _ = Ca / b₀ * (y * r) := by ring
      _ ≤ Ca / b₀ * 1 := by gcongr
      _ = _ := mul_one _
  have i7 : 0 ≤ T * a * y / D := by positivity
  have hm := main_ineq ht hr hs
  have i8 : 3 / 2 * (2 - 1 / (1 + s)) / (2 * t + r) ≤
      3 / 2 * (2 - (1 + T * a) / D) / (2 * t + r) + 2 * (Ca / b₀) := by
    rw [div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
    have h1 : (1 + T * a) / D ≤ 1 / (1 + s) + Ca / b₀ * r := by
      rw [add_div]
      have : 1 / D ≤ 1 / (1 + s) := by gcongr
      linarith
    have h2 : Ca / b₀ * r ≤ Ca / b₀ * (2 * t + r) := by gcongr; linarith
    nlinarith
  rw [e]
  linarith only [i1, i2, i3, i4, i5, i6, i7, i8, hm]

/-! ### The application to the field -/

section
variable {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))

/-- The coefficient `a` of the numerator. -/
noncomputable def cA (L c t r : ℝ) : ℝ :=
  fZ L (t, r) * (1 + fZ L (t, r)) * (1 - t)⁻¹ + 2 * coN L c * L * (r * (L - r))

/-- The coefficient `b` of the denominator. -/
noncomputable def cB (L c t r : ℝ) : ℝ :=
  fZ L (t, r) * (1 + fZ L (t, r)) * (1 - t)⁻¹ * (1 - (1 - t) * (5 / r - 1 / (L - r))) + fH L c t r

include hL hc

/-- The field near the null segment, for `t ≤ 1/2`. -/
lemma vel_eq {t r : ℝ} (hz : (t, r) ∈ strip L) (ht2 : t ≤ 1 / 2) : vel L c (t, r) =
    -((1 + t * (cA L c t r / (fX L (t, r) * (1 + fX L (t, r))))) /
      (1 + t * (1 / r - 5 / (L - r)) + t * (cB L c t r / (fX L (t, r) * (1 + fX L (t, r)))))) := by
  have hX := X_pos hz
  have hZ := Z_pos hz
  have hZ1 := one_sub_Z_pos hz (show (t, r).1 < 1 by simp only; linarith)
  have dP : 0 < t + fP L r := dP_pos (z := (t, r)) hz
  have dQ : 0 < 1 - t + fQ L r := dQ_pos (z := (t, r)) hz
  have hm : 0 < 1 - t := by linarith
  have eX : (1 - fX L (t, r)) * (1 + fX L (t, r)) * (t + fP L r) = t := by
    have := one_sub_X_sq hz; simp only at this; field_simp at this; linear_combination this
  have eZ : (1 - fZ L (t, r)) * (1 + fZ L (t, r)) * (1 - t + fQ L r) = 1 - t := by
    have := one_sub_Z_sq hz; simp only at this; field_simp at this; linear_combination this
  have hS := (add_pos (kT_pos hL hc hz) (kD_pos hL hc hz))
  have e1 := kT_eq (L := L) (c := c) (t, r)
  have e2 := kT_add_kD (c := c) hL (t, r)
  simp only at e1 e2
  set X := fX L (t, r)
  set Z := fZ L (t, r)
  set P := fP L r
  set Q := fQ L r
  have f1 : (1 - X) = t / ((1 + X) * (t + P)) := by rw [eq_div_iff (by positivity)]; linarith
  have f2 : (1 - t)⁻¹ * (1 + Z) = (1 - Z)⁻¹ * (1 - t + Q)⁻¹ := by
    field_simp; linarith
  set W := (1 - Z) * X * (t + P)⁻¹ with hW
  have hW0 : 0 < W := by positivity
  have g1 : 2 * kT L c (t, r) = W * (1 + t * (cA L c t r / (X * (1 + X)))) := by
    have : cA L c t r = Z * ((1 - Z)⁻¹ * (1 - t + Q)⁻¹) + 2 * coN L c * L * (r * (L - r)) := by
      rw [← f2]; unfold cA; ring
    rw [this, e1, hW, f1]; field_simp; ring
  have g2 : kT L c (t, r) + kD L c (t, r) =
      W * (1 + t * (1 / r - 5 / (L - r)) + t * (cB L c t r / (X * (1 + X)))) := by
    have : cB L c t r = Z * ((1 - Z)⁻¹ * (1 - t + Q)⁻¹) * (1 - (1 - t) * (5 / r - 1 / (L - r))) +
        fH L c t r := by
      rw [← f2]; unfold cB; ring
    rw [this, e2, hW, f1]
    generalize 1 / r - 5 / (L - r) = b1
    generalize 5 / r - 1 / (L - r) = b2
    field_simp; ring
  rw [vel, g1, g2, neg_div, mul_div_mul_left _ _ hW0.ne']

/-- The bounds of the coefficients. -/
lemma coef_bounds : ∃ Ca C₁ b₀ : ℝ, 0 ≤ Ca ∧ 0 < b₀ ∧ ∀ {t r : ℝ}, Near L t r → t ≤ 1 / 2 →
    0 ≤ cA L c t r ∧ cA L c t r ≤ Ca * r ∧ b₀ ≤ cB L c t r ∧
    ∃ a' b', HasDerivAt (cA L c t) a' r ∧ HasDerivAt (cB L c t) b' r ∧ |a'| ≤ C₁ ∧ |b'| ≤ C₁ := by
  have hN := coN_pos hL hc
  have hL0 : 0 < L := by linarith
  refine ⟨4 * L + 2 * coN L c * L ^ 2, 6 * (4 * L + 2 * coN L c * L ^ 2) + (168 * L +
    (coN L c * L ^ 2 + 80 * L + 2 * coN L c * (2 * L + 2))), coN L c, by positivity, hN,
    fun {t r} h ht2 => ?_⟩
  have hr := h.r_pos
  have hs := h.small
  have hw := h.w_pos hL
  have hw1 := h.w_ge hL
  have ht := h.t_nonneg
  have hm : 0 < 1 - t := by linarith
  have hZ := Z_pos h.mem
  have hZ1 := Z_le h.mem
  have hZr : fZ L (t, r) ≤ L * r ^ 2 := by
    have h2 := h.Z_le_of hL (k := 1) (by norm_num) (by linarith)
    refine abs_le_of_sq_le_sq' (h2.trans ?_) (by positivity) |>.2
    have : 0 < r ^ 4 := by positivity
    have : L * r ^ 4 * 1 ≤ L * r ^ 4 * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hmi : (1 - t)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hm (by norm_num)]; linarith
  have hmi0 : 0 < (1 - t)⁻¹ := inv_pos.2 hm
  set W0 := (1 - t)⁻¹ * (fZ L (t, r) * (1 + fZ L (t, r))) with hW0
  have hW00 : 0 ≤ W0 := by positivity
  have hW01 : W0 ≤ 4 * L * r ^ 2 := by
    calc W0 ≤ 2 * (L * r ^ 2 * (1 + 1)) := by rw [hW0]; gcongr
      _ = _ := by ring
  have mZ1 : Maj (fun r => 1 + fZ L (t, r)) r (1 + fZ L (t, r)) 3 := by
    obtain ⟨f', d1, -, d3⟩ := h.majZ hL
    exact Maj.of_pos (d1.const_add 1) (by linarith) (d3.trans (by linarith))
  have mZ := ((h.majZ hL).mul mZ1).const_mul (k := (1 - t)⁻¹) hmi0.le |>.mono
    (by norm_num : (3 + 3 : ℝ) ≤ 6)
  have mW : Maj (fun r => r * (L - r)) r (r * (L - r)) 6 := by
    refine Maj.of_pos ((hasDerivAt_id r).mul ((hasDerivAt_id r).const_sub L))
      (mul_nonneg hr.le hw.le) ?_
    simp only [id]
    have e : r * (1 * (L - r) + r * -1) = r * (L - 2 * r) := by ring
    rw [e, abs_of_nonneg (mul_nonneg hr.le (by linarith))]
    nlinarith
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hE1 : W0 + 2 * coN L c * L * (r * (L - r)) ≤ (4 * L + 2 * coN L c * L ^ 2) * r := by
    have h1 : 4 * L * r ^ 2 ≤ 4 * L * r := by gcongr
    have h2 : 2 * coN L c * L * (r * (L - r)) ≤ 2 * coN L c * L * (r * L) := by gcongr; linarith
    linarith
  have hCpos : 0 ≤ 168 * L + (coN L c * L ^ 2 + 80 * L + 2 * coN L c * (2 * L + 2)) := by positivity
  have hA : cA L c t r = W0 + 2 * coN L c * L * (r * (L - r)) := by unfold cA; rw [hW0]; ring
  obtain ⟨a', a1, -, a3⟩ := (mZ.add (mW.const_mul (k := 2 * coN L c * L) (by positivity))).congr
    (g := cA L c t) fun x => by unfold cA; ring
  obtain ⟨b1', b1, -, b3⟩ := mZ.mul (h.majB2 hL)
  have b2 := (b1.add (hasDerivAt_H (L := L) (c := c) t r)).congr_of_eventuallyEq
    (f₁ := cB L c t) (Eventually.of_forall fun x => by simp only [cB, Pi.add_apply]; ring)
  refine ⟨by rw [hA]; positivity, by rw [hA]; exact hE1, ?_, a', _, a1, b2, ?_, ?_⟩
  · have hb' := h.b2_le hL
    have hb := h.b2_ge hL
    have hri : 0 < 1 / r := by positivity
    have hb0 : 0 ≤ 5 / r - 1 / (L - r) := by linarith
    have h1 : fZ L (t, r) * (1 + fZ L (t, r)) * (5 / r - 1 / (L - r)) ≤ 10 * L * r := by
      calc _ ≤ L * r ^ 2 * (1 + 1) * (5 * (1 / r)) := by
            gcongr
        _ = _ := by field_simp; norm_num
    have h2 : cB L c t r = W0 - fZ L (t, r) * (1 + fZ L (t, r)) * (5 / r - 1 / (L - r)) +
        fH L c t r := by
      unfold cB; rw [hW0]; field_simp
    have h3 : 80 * (r * (L - r)) + coN L c ≤ fH L c t r := by
      have p1 : 0 ≤ coN L c * (r * (L - r) * L) := by positivity
      have p2 : 0 ≤ 2 * coN L c * (t * r ^ 2) := by positivity
      have p3 : coN L c * 1 ≤ coN L c * (2 * ((1 - t) * (L - r) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hN.le
        have : 1 ≤ (L - r) ^ 2 := one_le_pow₀ (by linarith)
        nlinarith
      unfold fH; linarith
    have h4 : 10 * L * r ≤ 80 * (r * (L - r)) := by nlinarith
    rw [h2]; linarith
  · rw [abs_mul, abs_of_pos hr] at a3
    have : r * |a'| ≤ r * (6 * (4 * L + 2 * coN L c * L ^ 2)) := by
      refine a3.trans ?_; linarith
    have := le_of_mul_le_mul_left this hr
    linarith
  · have q1 : |b1'| ≤ 168 * L := by
      rw [abs_mul, abs_of_pos hr] at b3
      have h1 : W0 * (1 + 5 * ((1 - t) * (1 / r))) ≤ 24 * L * r := by
        calc W0 * (1 + 5 * ((1 - t) * (1 / r))) ≤ 4 * L * r ^ 2 * (1 + 5 * (1 * (1 / r))) := by
              gcongr; linarith
          _ = 4 * L * r ^ 2 + 20 * L * r := by field_simp; ring
          _ ≤ 4 * L * r + 20 * L * r := by gcongr
          _ = _ := by ring
      have : r * |b1'| ≤ r * (168 * L) := by
        refine b3.trans ?_
        linarith
      exact le_of_mul_le_mul_left this hr
    have q2 : |fH' L c t r| ≤ coN L c * L ^ 2 + 80 * L + 2 * coN L c * (2 * L + 2) := by
      have p0 : 0 ≤ L - 2 * r := by linarith
      have p1 : coN L c * ((L - 2 * r) * L) ≤ coN L c * L ^ 2 := by
        rw [pow_two]; gcongr; linarith
      have p1' : 0 ≤ coN L c * ((L - 2 * r) * L) := by positivity
      have p2 : (1 - t) * (L - r) ≤ 1 * L := by gcongr <;> linarith
      have p2' : 0 ≤ (1 - t) * (L - r) := by positivity
      have p3 : t * r ≤ 1 := by nlinarith
      have p3' : 0 ≤ t * r := by positivity
      have p4 : 2 * coN L c * |-(2 * (1 - t) * (L - r)) + 2 * t * r| ≤ 2 * coN L c * (2 * L + 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [abs_le]; constructor <;> linarith
      unfold fH'
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (2 * coN L c), abs_of_pos (by positivity : 0 < 2 * coN L c)]
      refine add_le_add ?_ p4
      rw [abs_of_nonneg (by linarith)]; linarith
    have q3 : 0 ≤ 6 * (4 * L + 2 * coN L c * L ^ 2) := by positivity
    exact (abs_add_le _ _).trans (by linarith)

/-- **Second bound of the derivative of the field.** -/
theorem velR_ge : ∃ C > 0, ∀ {t r : ℝ}, Near L t r → t ≤ 1 / 2 →
    -velR L c (t, r) ≤ 3 / 2 * (2 + vel L c (t, r)) / (2 * t + r) + C := by
  obtain ⟨Ca, C₁, b₀, hCa, hb₀, H⟩ := coef_bounds hL hc
  refine ⟨|C₁ / b₀ + (1 + Ca / b₀) * (C₁ / b₀) + 1 + 5 * (Ca / b₀)| + 1, by positivity,
    fun {t r} h ht2 => ?_⟩
  obtain ⟨hA, hA1, hB, a', b', da, db, ha', hb'⟩ := H h ht2
  have hr := h.r_pos
  have ht := h.t_nonneg
  have hw := h.w_ge hL
  have hX := X_pos h.mem
  have hX1 := X_le h.mem
  have dP : 0 < t + fP L r := dP_pos (z := (t, r)) h.mem
  have hb1 := h.b1_ge hL
  have hb1' := h.b1_le hL
  have hB0 : 0 < cB L c t r := hb₀.trans_le hB
  have hri : 0 < 1 / r := by positivity
  have hs0 : 0 ≤ t * (1 / r - 5 / (L - r)) := mul_nonneg ht (by linarith)
  have dX := hasDerivAt_X_r h.mem
  have ds := hasDerivAt_b1 (L := L) t h.r_ne (h.w_pos hL).ne'
  have hv : (fun x => vel L c (t, x)) =ᶠ[𝓝 r] fun x =>
      -((1 + t * (cA L c t x / (fX L (t, x) * (1 + fX L (t, x))))) /
      (1 + t * (1 / x - 5 / (L - x)) + t * (cB L c t x / (fX L (t, x) * (1 + fX L (t, x)))))) := by
    filter_upwards [Ioo_mem_nhds h.mem.2.1 h.mem.2.2] with x hx
    exact vel_eq hL hc ⟨h.mem.1, hx⟩ ht2
  set X := fX L (t, r) with hXd
  set X' := X * (t / (t + fP L r)) * (1 / r - 5 / (L - r)) / 2 with hX'
  have hY : 0 < X * (1 + X) := by positivity
  have hD : 0 < 1 + t * (1 / r - 5 / (L - r)) + t * (cB L c t r / (X * (1 + X))) := by positivity
  have dY := dX.mul (dX.const_add 1)
  have dn := ((da.div dY hY.ne').const_mul t).const_add 1
  have dD := ds.add ((db.div dY hY.ne').const_mul t)
  have dv := ((dn.div dD hD.ne').neg.congr_of_eventuallyEq hv).unique (hasDerivAt_vel hL hc h.mem)
  have key := abs_ineq (t := t) (r := r) (s := t * (1 / r - 5 / (L - r))) (T := t / (X * (1 + X)))
    (y := (X' * (1 + X) + X * X') / (X * (1 + X))) (a := cA L c t r) (a' := a') (b := cB L c t r)
    (b' := b') (σ := t * (1 / r ^ 2 + 5 / (L - r) ^ 2)) (Ca := Ca) (b₀ := b₀) (C₁ := C₁)
    ht hr (by linarith [h.small]) ?_ (by positivity) ?_ ?_ hA hA1 hb₀ hB ha' hb' hCa ?_ ?_ (by positivity)
  · have e1 : vel L c (t, r) = -((1 + t / (X * (1 + X)) * cA L c t r) /
        (1 + t * (1 / r - 5 / (L - r)) + t / (X * (1 + X)) * cB L c t r)) := by
      rw [vel_eq hL hc h.mem ht2, ← hXd]
      congr 2 <;> ring
    have e2 : -velR L c (t, r) = ((t / (X * (1 + X)) * a' - t / (X * (1 + X)) * cA L c t r *
        ((X' * (1 + X) + X * X') / (X * (1 + X)))) *
          (1 + t * (1 / r - 5 / (L - r)) + t / (X * (1 + X)) * cB L c t r) -
        (1 + t / (X * (1 + X)) * cA L c t r) * (-(t * (1 / r ^ 2 + 5 / (L - r) ^ 2)) +
          t / (X * (1 + X)) * b' - t / (X * (1 + X)) * cB L c t r *
            ((X' * (1 + X) + X * X') / (X * (1 + X))))) /
        (1 + t * (1 / r - 5 / (L - r)) + t / (X * (1 + X)) * cB L c t r) ^ 2 := by
      rw [← dv, neg_neg]
      have r1 : ∀ k : ℝ, t * (k / (X * (1 + X))) = t / (X * (1 + X)) * k := fun k => by ring
      have r2 : ∀ k k' : ℝ, t * ((k' * (X * (1 + X)) - k * (X' * (1 + X) + X * X')) / (X * (1 + X)) ^ 2) =
          t / (X * (1 + X)) * k' - t / (X * (1 + X)) * k *
            ((X' * (1 + X) + X * X') / (X * (1 + X))) := fun k k' => by
        field_simp
      simp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply, ← hXd]
      simp only [r1, r2]
      congr 1
      ring
    rw [e2]
    refine key.trans ?_
    rw [e1]
    have := le_abs_self (C₁ / b₀ + (1 + Ca / b₀) * (C₁ / b₀) + 1 + 5 * (Ca / b₀))
    simp only [← sub_eq_add_neg]
    linarith
  · have := mul_le_mul_of_nonneg_left hb1 ht
    refine le_trans (le_of_eq ?_) this; ring
  · have p1 : 0 ≤ X' := by
      have : 0 ≤ 1 / r - 5 / (L - r) := by linarith
      positivity
    positivity
  · have e3 : (X' * (1 + X) + X * X') / (X * (1 + X)) =
        t / (t + fP L r) * (1 / r - 5 / (L - r)) * ((1 + 2 * X) / (2 * (1 + X))) := by
      rw [hX']; field_simp; ring
    have e4 : (1 + 2 * X) / (2 * (1 + X)) ≤ 3 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hPr := h.P_ge hL
    have hb0 : 0 ≤ 1 / r - 5 / (L - r) := by linarith
    calc _ = t / (t + fP L r) * (1 / r - 5 / (L - r)) * ((1 + 2 * X) / (2 * (1 + X))) := e3
      _ ≤ t / (t + r) * (1 / r) * (3 / 4) := by gcongr
      _ = _ := by ring
  · have q1 : 5 / (L - r) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have q2 : t * (5 / (L - r) ^ 2) ≤ 1 * 1 := by gcongr; linarith
    have q3 : t * (1 / r ^ 2 + 5 / (L - r) ^ 2) = t / r ^ 2 + t * (5 / (L - r) ^ 2) := by ring
    linarith
  · have q1 : 5 / (L - r) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have q2 : 1 ≤ 1 / r ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [h.small]
    have q3 : t * (1 / r ^ 2 + 5 / (L - r) ^ 2) ≤ t * (1 / r ^ 2 + 1 / r ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) ht
    refine q3.trans (le_of_eq ?_); ring

end

end EntropicTime.Jump.Low
