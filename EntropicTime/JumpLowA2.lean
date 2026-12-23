module

public import Mathlib
public import EntropicTime.JumpLowA1

/-!
# The density of Theorem 10.7, complements 2: sharp bounds along the trajectories

The density is a constant times `1 / rat`. Near the null segment, at distance `r`:
* after the time `1/2` it is comparable to `1 + r² (1 - t + r⁵) ^ (-3/2)`;
* before the time `1/2` it is at most `C r₀ ^ (-3/2)`, where `r₀` is the distance at the time `1/2`.
The other side of the null segment is obtained by the point reflection.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump.Low

/-- The size of the density near the end of the null segment. -/
noncomputable def pk (t r : ℝ) : ℝ := r ^ 2 / ((1 - t + r ^ 5) * √(1 - t + r ^ 5))

lemma pk_nonneg {t r : ℝ} (ht : t ≤ 1) (hr : 0 < r) : 0 ≤ pk t r := by
  have : 0 < r ^ 5 := by positivity
  have : 0 < 1 - t + r ^ 5 := by linarith
  unfold pk; positivity

lemma sqrt_pow_five {r : ℝ} (hr : 0 < r) : √(r ^ 5) = r ^ 2 * √r := by
  rw [show r ^ 5 = (r ^ 2) ^ 2 * r by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

section
variable {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
include hL hc

/-- The upper bound of `kT` after the time `1/2`. -/
lemma kT_le_future : ∃ C > 0, ∀ {t r : ℝ}, Near L t r → 1 / 2 ≤ t →
    kT L c (t, r) ≤ C * (√r * (1 + pk t r)) := by
  have hL0 : 0 < L := by linarith
  have hN := (coN_pos hL hc).le
  refine ⟨√(2 * L ^ 5) + √L + coN L c * L ^ 2, by positivity, fun {t r} h ht => ?_⟩
  have hr := h.r_pos
  have hw := h.w_pos hL
  have hP : 0 < fP L r := P_pos (z := (t, r)) h.mem
  have hQ : 0 < fQ L r := Q_pos (z := (t, r)) h.mem
  have dP : 1 / 2 ≤ t + fP L r := by linarith
  have hm := h.m_nonneg
  have hr5 : 0 < r ^ 5 := by positivity
  have dQ : 0 < 1 - t + r ^ 5 := by linarith
  have hX := X_pos h.mem
  have hZ := Z_pos h.mem
  have hX1 := sub_nonneg.2 (X_le h.mem)
  have hZ1 := sub_nonneg.2 (Z_le h.mem)
  have hs1 : √r ≤ 1 := by
    rw [Real.sqrt_le_iff]; constructor <;> linarith [h.small]
  have hs0 : 0 ≤ √r := Real.sqrt_nonneg _
  have hrs : r ≤ √r := by nlinarith [Real.mul_self_sqrt hr.le]
  have hpk := pk_nonneg h.mem.1.2 hr
  have c1 : fX L (t, r) ≤ √(2 * L ^ 5) * √r := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    simp only
    rw [div_le_iff₀ (by linarith)]
    have h1 := h.P_le hL
    have h2 : 0 < L ^ 5 * r := by positivity
    nlinarith
  have c2 : fZ L (t, r) / (2 * (1 - t + fQ L r)) ≤ √L * (√r * pk t r) := by
    have h1 := h.Q_ge hL
    rw [fZ_eq _ _ _ hQ.le]
    calc _ ≤ √(L * r ^ 5) / √(1 - t + r ^ 5) / (1 - t + r ^ 5) := by
          have := h.Q_le
          have : (1 : ℝ) - t + r ^ 5 ≤ 2 * (1 - t + fQ L r) := by linarith
          gcongr
      _ = _ := by
          rw [Real.sqrt_mul hL0.le, sqrt_pow_five hr]; unfold pk
          field_simp
  unfold kT; simp only
  calc _ = (1 - fZ L (t, r)) * fX L (t, r) / (2 * (t + fP L r)) +
        (1 - fX L (t, r)) * (fZ L (t, r) / (2 * (1 - t + fQ L r))) +
        (1 - fX L (t, r)) * (1 - fZ L (t, r)) * (coN L c * (r * (L - r) * L)) := by ring
    _ ≤ 1 * (√(2 * L ^ 5) * √r) / (2 * (1 / 2)) + 1 * (√L * (√r * pk t r)) +
        1 * 1 * (coN L c * (√r * L * L)) := by
        gcongr <;> linarith
    _ = √(2 * L ^ 5) * √r + √L * (√r * pk t r) + coN L c * L ^ 2 * √r := by ring
    _ ≤ (√(2 * L ^ 5) + √L + coN L c * L ^ 2) * (√r * (1 + pk t r)) := by
        have a1 : 0 ≤ √(2 * L ^ 5) * (√r * pk t r) := by positivity
        have a2 : 0 ≤ √L * √r := by positivity
        have a3 : 0 ≤ coN L c * L ^ 2 * (√r * pk t r) := by positivity
        nlinarith

/-- The lower bound of `kT` near the end of the null segment. -/
lemma kT_ge_pk : ∃ k > 0, ∀ {t r : ℝ}, Near L t r → 1 / 2 ≤ t → k * (√r * pk t r) ≤ kT L c (t, r) := by
  have hL0 : 0 < L := by linarith
  have hN := (coN_pos hL hc).le
  set E := 1 + L ^ 5 with hE
  have hE0 : 0 < E := by positivity
  refine ⟨1 / (4 * E) * (1 / (2 * L * √L)), by positivity, fun {t r} h ht => ?_⟩
  have hr := h.r_pos
  have hw := h.w_pos hL
  have hP : 0 < fP L r := P_pos (z := (t, r)) h.mem
  have hQ : 0 < fQ L r := Q_pos (z := (t, r)) h.mem
  have dP : 0 < t + fP L r := dP_pos (z := (t, r)) h.mem
  have hm := h.m_nonneg
  have hr5 : 0 < r ^ 5 := by positivity
  have dQ : 0 < 1 - t + r ^ 5 := by linarith
  have dQ' : 0 < 1 - t + fQ L r := by linarith
  have hX := X_pos h.mem
  have hZ := Z_pos h.mem
  have hX1 := sub_nonneg.2 (X_le h.mem)
  have hZ1 := sub_nonneg.2 (Z_le h.mem)
  have hPE := h.tP_le hL
  have b1 : 1 / (4 * E) ≤ 1 - fX L (t, r) := by
    have h2 : t / (t + fP L r) ≤ 2 * (1 - fX L (t, r)) := one_sub_X_ge (z := (t, r)) h.mem
    have h3 : (1 / 2) / E ≤ t / (t + fP L r) := by apply div_le_div₀ <;> linarith
    have h4 : (1 / 2) / E = 2 * (1 / (4 * E)) := by field_simp; norm_num
    linarith
  have b2 : 1 / (2 * L * √L) * (√r * pk t r) ≤ fZ L (t, r) / (2 * (1 - t + fQ L r)) := by
    have h1 := h.Q_ge hL
    have h2 : 1 - t + fQ L r ≤ L * (1 - t + r ^ 5) := by
      have := h.Q_le
      nlinarith
    rw [fZ_eq _ _ _ hQ.le]
    calc _ = √(r ^ 5) / √(L * (1 - t + r ^ 5)) / (2 * (L * (1 - t + r ^ 5))) := by
          rw [Real.sqrt_mul hL0.le, sqrt_pow_five hr]; unfold pk
          field_simp
      _ ≤ _ := by gcongr
  have hpk := pk_nonneg h.mem.1.2 hr
  calc _ = 1 / (4 * E) * (1 / (2 * L * √L) * (√r * pk t r)) := by ring
    _ ≤ (1 - fX L (t, r)) * (fZ L (t, r) / (2 * (1 - t + fQ L r))) := by gcongr
    _ ≤ _ := by
      have a0 : 0 ≤ (1 - fZ L (t, r)) * fX L (t, r) / (2 * (t + fP L r)) := by positivity
      have a2 : 0 ≤ (1 - fX L (t, r)) * (1 - fZ L (t, r)) * (coN L c * (r * (L - r) * L)) := by positivity
      unfold kT; simp only
      rw [← mul_div_assoc]; linarith

/-- The upper bound of `kT` before the time `1/2`. -/
lemma kT_le_past : ∃ C > 0, ∀ {t r : ℝ}, Near L t r → t ≤ 1 / 2 → kT L c (t, r) ≤ C / r := by
  have hL0 : 0 < L := by linarith
  have hN := (coN_pos hL hc).le
  refine ⟨2 + coN L c * L ^ 2, by positivity, fun {t r} h ht => ?_⟩
  have hr := h.r_pos
  have hr1 : r ≤ 1 := by linarith [h.small]
  have hw := h.w_pos hL
  have hQ : 0 < fQ L r := Q_pos (z := (t, r)) h.mem
  have dP : r ≤ t + fP L r := by linarith [h.P_ge hL, h.t_nonneg]
  have dQ : 1 / 2 ≤ 1 - t + fQ L r := by linarith
  have hX := X_pos h.mem
  have hZ := Z_pos h.mem
  have hX1 := sub_nonneg.2 (X_le h.mem)
  have hZ1 := sub_nonneg.2 (Z_le h.mem)
  have p1 : 1 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
  unfold kT; simp only
  calc _ ≤ 1 * 1 / (1 * r) + 1 * 1 / (2 * (1 / 2)) + 1 * 1 * (coN L c * (1 * L * L)) := by
        gcongr <;> linarith
    _ ≤ 1 / r + 1 / r + coN L c * L ^ 2 * (1 / r) := by
        have : coN L c * L ^ 2 * 1 ≤ coN L c * L ^ 2 * (1 / r) := by gcongr
        simp only [one_mul]; linarith
    _ = _ := by ring

omit hL hc in
lemma rat_inv (R : ℝ → ℝ) (t : ℝ) : (rat L c R t)⁻¹ =
    Real.exp (spr L c R (1 / 2) - spr L c R t) *
      (sp (profT L c) (profR L c) (t, R t) / sp (profT L c) (profR L c) (1 / 2, R (1 / 2))) := by
  rw [rat, mul_inv, ← Real.exp_neg, neg_sub, inv_div]

/-- The variation of the spreading after the time `1/2` is bounded. -/
lemma spr_future : ∃ C > 0, ∀ R, IsSol L (vel L c) 0 1 R → R 0 ≤ 1 / 20 → ∀ t ∈ Icc (1 / 2 : ℝ) 1,
    |spr L c R (1 / 2) - spr L c R t| ≤ C := by
  obtain ⟨C₂, hC₂, H₂⟩ := spr_var hL hc
  obtain ⟨κ, hκ, hκ1, Hκ⟩ := low_curve hL hc (δ := 1 / 2) (by norm_num)
  refine ⟨C₂ * -Real.log κ + 1, ?_, fun R hR h0 t ht => ?_⟩
  · have := Real.log_nonpos hκ.le hκ1
    have : 0 ≤ C₂ * -Real.log κ := mul_nonneg hC₂.le (by linarith)
    linarith
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have r1 := (hR _ hh).1.1
  have r2 := (hR _ ht1).1.1
  have b3 : R t ≤ R (1 / 2) := sol_antitone hL hc le_rfl le_rfl hR hh ht1 ht.1
  refine ((H₂ R hR h0 _ ht1 _ hh).trans ?_).trans (le_add_of_nonneg_right zero_le_one)
  gcongr
  have l1 := Real.log_le_log (by positivity) (Hκ R hR h0 (1 / 2) (by norm_num) t ht)
  rw [Real.log_mul hκ.ne' r1.ne'] at l1
  have l2 := Real.log_le_log r2 b3
  rw [abs_of_nonneg (by linarith)]; linarith

/-- **The upper bound of the density after the time `1/2`**, near the null segment. -/
theorem future_le : ∃ C > 0, ∀ R, IsSol L (vel L c) 0 1 R → R 0 ≤ 1 / 20 → ∀ t ∈ Icc (1 / 2 : ℝ) 1,
    (rat L c R t)⁻¹ ≤ C * (1 + pk t (R t)) := by
  obtain ⟨k₁, h1, k₂, h2, H⟩ := sp_bounds hL hc
  obtain ⟨C₀, hC₀, H₀⟩ := kT_le_future hL hc
  obtain ⟨C₂, hC₂, H₂⟩ := spr_future hL hc
  obtain ⟨k', hk', Hk'⟩ := kT_ge_future hL hc
  refine ⟨Real.exp C₂ * (k₂ * C₀ / (k₁ * k')), by positivity, fun R hR h0 t ht => ?_⟩
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have n1 := near_sol hL hc hR h0 hh
  have n2 := near_sol hL hc hR h0 ht1
  have r1 := n1.r_pos
  have r2 := n2.r_pos
  have b3 : R t ≤ R (1 / 2) := sol_antitone hL hc le_rfl le_rfl hR hh ht1 ht.1
  have a0 : k' * √(R t) ≤ k' * √(R (1 / 2)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt b3) hk'.le
  have a1 : k₁ * (k' * √(R t)) ≤ sp (profT L c) (profR L c) (1 / 2, R (1 / 2)) :=
    (mul_le_mul_of_nonneg_left (a0.trans (Hk' n1 le_rfl)) h1.le).trans (H n1).1
  have a2 : sp (profT L c) (profR L c) (t, R t) ≤ k₂ * (C₀ * (√(R t) * (1 + pk t (R t)))) :=
    (H n2).2.trans (mul_le_mul_of_nonneg_left (H₀ n2 ht.1) h2.le)
  have hp := pk_nonneg ht.2 r2
  have hs2 := ((stripData hL hc).sp_pos n2.mem).le
  have hs1' := (stripData hL hc).sp_pos n1.mem
  have hs0 := Real.sqrt_pos.2 r2
  rw [rat_inv]
  calc _ ≤ Real.exp C₂ * (k₂ * (C₀ * (√(R t) * (1 + pk t (R t)))) / (k₁ * (k' * √(R t)))) := by
        have := (le_abs_self _).trans (H₂ R hR h0 t ht)
        gcongr
    _ = _ := by field_simp

/-- **The lower bound of the density near the end of the null segment.** -/
theorem future_ge : ∃ k > 0, ∀ R, IsSol L (vel L c) 0 1 R → R 0 ≤ 1 / 20 → ∀ t ∈ Icc (1 / 2 : ℝ) 1,
    k * pk t (R t) ≤ (rat L c R t)⁻¹ := by
  obtain ⟨k₁, h1, k₂, h2, H⟩ := sp_bounds hL hc
  obtain ⟨C₀, hC₀, H₀⟩ := kT_le_mid hL hc (δ := 1 / 2) (by norm_num)
  obtain ⟨C₂, hC₂, H₂⟩ := spr_future hL hc
  obtain ⟨k', hk', Hk'⟩ := kT_ge_pk hL hc
  obtain ⟨κ, hκ, hκ1, Hκ⟩ := low_curve hL hc (δ := 1 / 2) (by norm_num)
  refine ⟨Real.exp (-C₂) * (k₁ * k' * √κ / (k₂ * C₀)), by positivity, fun R hR h0 t ht => ?_⟩
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have n1 := near_sol hL hc hR h0 hh
  have n2 := near_sol hL hc hR h0 ht1
  have r1 := n1.r_pos
  have r2 := n2.r_pos
  have b0 := Hκ R hR h0 (1 / 2) (by norm_num) t ht
  have b4 : √κ * √(R (1 / 2)) ≤ √(R t) := by
    rw [← Real.sqrt_mul hκ.le]; exact Real.sqrt_le_sqrt b0
  have hp := pk_nonneg ht.2 r2
  have a1 : k₁ * (k' * (√κ * √(R (1 / 2)) * pk t (R t))) ≤ sp (profT L c) (profR L c) (t, R t) :=
    le_trans (by gcongr) (le_trans (mul_le_mul_of_nonneg_left (Hk' n2 ht.1) h1.le) (H n2).1)
  have a2 : sp (profT L c) (profR L c) (1 / 2, R (1 / 2)) ≤ k₂ * (C₀ * √(R (1 / 2))) :=
    (H n1).2.trans (by gcongr; exact H₀ n1 (by norm_num))
  have hs1 := (stripData hL hc).sp_pos n1.mem
  have hs2 := ((stripData hL hc).sp_pos n2.mem).le
  have hs1' := (stripData hL hc).sp_pos n1.mem
  rw [rat_inv]
  calc _ = Real.exp (-C₂) * (k₁ * (k' * (√κ * √(R (1 / 2)) * pk t (R t))) / (k₂ * (C₀ * √(R (1 / 2))))) := by
        field_simp
    _ ≤ _ := by
        have := (abs_le.1 (H₂ R hR h0 t ht)).1
        gcongr

/-- **The upper bound of the density before the time `1/2`**, near the null segment. -/
theorem past_le : ∃ C > 0, ∀ R, IsSol L (vel L c) 0 1 R → R 0 ≤ 1 / 20 → ∀ t ∈ Icc (0 : ℝ) (1 / 2),
    (rat L c R t)⁻¹ ≤ C / (R (1 / 2) * √(R (1 / 2))) := by
  obtain ⟨k₁, h1, k₂, h2, H⟩ := sp_bounds hL hc
  obtain ⟨C₀, hC₀, H₀⟩ := kT_le_past hL hc
  obtain ⟨C, hC, HC⟩ := velR_le_past hL hc
  obtain ⟨k', hk', Hk'⟩ := kT_ge_future hL hc
  refine ⟨Real.exp C * (k₂ * C₀ / (k₁ * k')), by positivity, fun R hR h0 t ht => ?_⟩
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have n1 := near_sol hL hc hR h0 hh
  have n2 := near_sol hL hc hR h0 ht1
  have r1 := n1.r_pos
  have r2 := n2.r_pos
  have b3 : R (1 / 2) ≤ R t := sol_antitone hL hc le_rfl le_rfl hR ht1 hh ht.2
  have m := mono_of (F := fun t => C * t - spr L c R t) (a := 0) (b := 1 / 2) le_rfl (by norm_num)
    (fun t ht => ((hasDerivWithinAt_id t _).const_mul C).sub (hasDeriv_spr hL hc hR ht)) fun t ht => by
      have := HC (near_sol hL hc hR h0 ⟨ht.1, ht.2.trans (by norm_num)⟩) ht.2
      linarith
  have h3 := m ht (right_mem_Icc.2 (by norm_num)) ht.2
  simp only at h3
  have h4 : spr L c R (1 / 2) - spr L c R t ≤ C := by nlinarith [ht.1]
  have a1 : k₁ * (k' * √(R (1 / 2))) ≤ sp (profT L c) (profR L c) (1 / 2, R (1 / 2)) :=
    le_trans (by gcongr; exact Hk' n1 le_rfl) (H n1).1
  have a2 : sp (profT L c) (profR L c) (t, R t) ≤ k₂ * (C₀ / R (1 / 2)) :=
    (H n2).2.trans (mul_le_mul_of_nonneg_left ((H₀ n2 ht.2).trans (by gcongr)) h2.le)
  have hs2 := ((stripData hL hc).sp_pos n2.mem).le
  have hs1' := (stripData hL hc).sp_pos n1.mem
  rw [rat_inv]
  calc _ ≤ Real.exp C * (k₂ * (C₀ / R (1 / 2)) / (k₁ * (k' * √(R (1 / 2))))) := by gcongr
    _ = _ := by field_simp

/-- **The upper bound of the density on all the trajectories.** -/
theorem all_le : ∃ C > 0, ∀ R, IsSol L (vel L c) 0 1 R → ∀ t ∈ Icc (0 : ℝ) 1,
    (rat L c R t)⁻¹ ≤ C ∨
    (R t ≤ 1 / 20 ∧ (rat L c R t)⁻¹ ≤ C * pk t (R t)) ∨
    (L - R t ≤ 1 / 20 ∧ (rat L c R t)⁻¹ ≤ C * pk (1 - t) (L - R t)) ∨
    (rat L c R t)⁻¹ ≤ C / (R (1 / 2) * √(R (1 / 2))) ∨
    (rat L c R t)⁻¹ ≤ C / ((L - R (1 / 2)) * √(L - R (1 / 2))) := by
  obtain ⟨C₁, hC₁, H₁⟩ := future_le hL hc
  obtain ⟨C₂, hC₂, H₂⟩ := past_le hL hc
  obtain ⟨k, hk, K, hK, HK⟩ := rat_middle hL hc
  refine ⟨2 * C₁ + C₂ + k⁻¹, by positivity, fun R hR t ht => ?_⟩
  have hki : 0 < k⁻¹ := inv_pos.2 hk
  have hC : C₁ + C₁ ≤ 2 * C₁ + C₂ + k⁻¹ := by linarith
  have fut : ∀ R, IsSol L (vel L c) 0 1 R → R 0 ≤ 1 / 20 → ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      (rat L c R t)⁻¹ ≤ 2 * C₁ + C₂ + k⁻¹ ∨
      (R t ≤ 1 / 20 ∧ (rat L c R t)⁻¹ ≤ (2 * C₁ + C₂ + k⁻¹) * pk t (R t)) := fun R hR h0 t ht => by
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have h1 := H₁ R hR h0 t ht
    have hn := near_sol hL hc hR h0 ht1
    have hp := pk_nonneg ht.2 hn.r_pos
    rcases le_total (pk t (R t)) 1 with h | h
    · left
      have : C₁ * pk t (R t) ≤ C₁ * 1 := by gcongr
      linarith
    · right
      refine ⟨hn.small, h1.trans ?_⟩
      have : C₁ * 1 ≤ C₁ * pk t (R t) := by gcongr
      have : (C₁ + C₁) * pk t (R t) ≤ (2 * C₁ + C₂ + k⁻¹) * pk t (R t) := by gcongr
      linarith
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  rcases le_total (R 0) (1 / 20) with h0 | h0
  · rcases le_total t (1 / 2) with h | h
    · right; right; right; left
      have := (hR _ hh).1.1
      refine (H₂ R hR h0 t ⟨ht.1, h⟩).trans ?_
      gcongr; linarith
    · rcases fut R hR h0 t ⟨h, ht.2⟩ with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
  rcases le_total (refl L R 0) (1 / 20) with h1 | h1
  · have hR' := refl_sol hL hc hR
    have e1 : refl L R (1 - t) = L - R t := by unfold refl; rw [sub_sub_cancel]
    have e2 : refl L R (1 / 2) = L - R (1 / 2) := by unfold refl; norm_num
    have e3 := rat_refl hL hc hR ht
    rcases le_total t (1 / 2) with h | h
    · have h2 := fut _ hR' h1 (1 - t) ⟨by linarith, by linarith [ht.1]⟩
      rw [e3, e1] at h2
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inl h2))
    · right; right; right; right
      have h2 := H₂ _ hR' h1 (1 - t) ⟨by linarith [ht.2], by linarith⟩
      rw [e3, e2] at h2
      have := sub_pos.2 (hR _ hh).1.2
      refine h2.trans ?_
      gcongr; linarith
  · left
    have h2 := (HK R hR h0 h1 t ht).1
    have : (rat L c R t)⁻¹ ≤ k⁻¹ := inv_anti₀ hk h2
    linarith

/-- **The lower bound of the density near the end of the null segment**, for all the trajectories. -/
theorem all_ge : ∃ ε > 0, ∃ k > 0, ∀ R, IsSol L (vel L c) 0 1 R → ∀ t ∈ Icc (1 / 2 : ℝ) 1, R t < ε →
    k * pk t (R t) ≤ (rat L c R t)⁻¹ := by
  obtain ⟨k, hk, H⟩ := future_ge hL hc
  obtain ⟨ε, hε, Hε⟩ := barrier_low hL hc (δ := 1 / 20) (by norm_num)
  refine ⟨ε, hε, k, hk, fun R hR t ht hlt => H R hR ?_ t ht⟩
  by_contra h
  exact absurd (Hε 0 t R le_rfl (by linarith [ht.1]) ht.2 (hR.mono le_rfl ht.2) (not_le.1 h).le)
    (not_le.2 hlt)

end

end EntropicTime.Jump.Low
