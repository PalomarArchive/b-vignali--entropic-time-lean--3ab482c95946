module

public import Mathlib
public import EntropicTime.JumpLow4

/-!
# A jump with a density bounded below (Theorem 10.7), part 5: the speed near the null segment

Bounds of the speed `sp` of the profile along the trajectories, and of the logarithm of `q (du)`, in the
region `r ≤ 1/20`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump.Low

section
variable {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))

lemma fX_eq (L t r : ℝ) (hP : 0 ≤ fP L r) : fX L (t, r) = √(fP L r) / √(t + fP L r) :=
  Real.sqrt_div hP _

lemma fZ_eq (L t r : ℝ) (hP : 0 ≤ fQ L r) : fZ L (t, r) = √(fQ L r) / √(1 - t + fQ L r) :=
  Real.sqrt_div hP _

include hL

lemma Near.mQ_le {t r : ℝ} (h : Near L t r) : 1 - t + fQ L r ≤ 1 + L := by
  have h1 := h.Q_le
  have hL0 : 0 < L := by linarith
  have h2 : r ^ 5 ≤ 1 := pow_le_one₀ h.r_pos.le (by linarith [h.small])
  have h3 : L * r ^ 5 ≤ L := mul_le_of_le_one_right hL0.le h2
  linarith [h.t_nonneg]

lemma Near.sqrt_le_X {t r : ℝ} (h : Near L t r) : √r / √(1 + L ^ 5) ≤ fX L (t, r) := by
  have hP : 0 < fP L r := P_pos (z := (t, r)) h.mem
  have dP : 0 < t + fP L r := dP_pos (z := (t, r)) h.mem
  rw [fX_eq _ _ _ hP.le]
  have := h.P_ge hL
  have := h.tP_le hL
  gcongr

include hc

/-- The factor `amp` is bounded above and below. -/
lemma amp_bounds : ∃ k₁ > 0, ∃ k₂ > 0, ∀ {t r : ℝ}, Near L t r → k₁ ≤ amp L c (t, r) ∧ amp L c (t, r) ≤ k₂ := by
  have hL0 : 0 < L := by linarith
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) L) (f := expo L c) contDiff_expo.continuous.continuousOn
  set D := (1 / (4 * (1 + L ^ 5 + L))) * Real.exp (-M) with hD
  have hE0 : 0 < Real.exp (-M) := Real.exp_pos _
  have hD0 : 0 < D := by positivity
  refine ⟨Real.exp (-M) / (Real.exp M + 1) ^ 2, by positivity, Real.exp M / D ^ 2, by positivity,
    fun {t r} h => ?_⟩
  have hG := hM (t, r) ⟨h.mem.1, Ioo_subset_Icc_self h.mem.2⟩
  rw [Real.norm_eq_abs, abs_le] at hG
  have g1 : Real.exp (-M) ≤ Real.exp (expo L c (t, r)) := Real.exp_le_exp.2 hG.1
  have g2 : Real.exp (expo L c (t, r)) ≤ Real.exp M := Real.exp_le_exp.2 hG.2
  have hX := X_pos h.mem
  have hZ := Z_pos h.mem
  have hX1 := sub_nonneg.2 (X_le h.mem)
  have hZ1 := sub_nonneg.2 (Z_le h.mem)
  have hE := Real.exp_pos (expo L c (t, r))
  have hM1 : (1 : ℝ) ≤ Real.exp M := by
    have : 0 ≤ M := by linarith [hG.1, hG.2]
    exact Real.one_le_exp this
  have hEM : Real.exp (-M) ≤ 1 := by
    rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ hM1
  have up : numA L c (t, r) + (1 - fZ L (t, r)) ≤ Real.exp M + 1 := by
    unfold numA
    have : (1 - fX L (t, r)) * Real.exp (expo L c (t, r)) ≤ 1 * Real.exp M := by gcongr; linarith
    linarith
  have dd := den_pos (c := c) hL h.mem
  have lo : D ≤ numA L c (t, r) + (1 - fZ L (t, r)) := by
    rcases le_total t (1 / 2) with ht | ht
    · have h1 : (1 - t) / (1 - t + fQ L r) ≤ 2 * (1 - fZ L (t, r)) := one_sub_Z_ge (z := (t, r)) h.mem
      have dQ : 0 < 1 - t + fQ L r := dQ_pos (z := (t, r)) h.mem
      have h2 : (1 / 2) / (1 + L ^ 5 + L) ≤ (1 - t) / (1 - t + fQ L r) := by
        have := h.mQ_le hL
        have : 0 < L ^ 5 := by positivity
        apply div_le_div₀ <;> linarith
      have h3 : D ≤ 1 / (4 * (1 + L ^ 5 + L)) := mul_le_of_le_one_right (by positivity) hEM
      have h4 : (1 / 2) / (1 + L ^ 5 + L) = 2 * (1 / (4 * (1 + L ^ 5 + L))) := by field_simp; norm_num
      have h5 : 0 ≤ numA L c (t, r) := mul_nonneg hX1 hE.le
      linarith
    · have h1 : t / (t + fP L r) ≤ 2 * (1 - fX L (t, r)) := one_sub_X_ge (z := (t, r)) h.mem
      have dP : 0 < t + fP L r := dP_pos (z := (t, r)) h.mem
      have h2 : (1 / 2) / (1 + L ^ 5 + L) ≤ t / (t + fP L r) := by
        have := h.tP_le hL
        apply div_le_div₀ <;> linarith
      have h4 : (1 / 2) / (1 + L ^ 5 + L) = 2 * (1 / (4 * (1 + L ^ 5 + L))) := by field_simp; norm_num
      have h5 : D ≤ numA L c (t, r) := by
        rw [hD, numA]; gcongr; linarith
      linarith
  unfold amp
  constructor
  · gcongr
  · gcongr

omit hL hc in
lemma sp_eq (z : ℝ × ℝ) (h1 : amp L c z ≠ 0) :
    sp (profT L c) (profR L c) z = 2 * amp L c z * kT L c z * (kD L c z / (kT L c z + kD L c z)) := by
  have e1 : profT L c z - 2 * profR L c z = amp L c z * kD L c z := by unfold profT profR; ring
  have e2 : profT L c z - profR L c z = amp L c z * ((kT L c z + kD L c z) / 2) := by
    unfold profT profR; ring
  rw [sp, e1, e2, profT]
  by_cases h2 : kT L c z + kD L c z = 0
  · simp [h2]
  · field_simp

/-- The speed is comparable to `kT`. -/
lemma sp_bounds : ∃ k₁ > 0, ∃ k₂ > 0, ∀ {t r : ℝ}, Near L t r →
    k₁ * kT L c (t, r) ≤ sp (profT L c) (profR L c) (t, r) ∧
      sp (profT L c) (profR L c) (t, r) ≤ k₂ * kT L c (t, r) := by
  obtain ⟨k₁, h1, k₂, h2, H⟩ := amp_bounds hL hc
  obtain ⟨C, hC, HC⟩ := Near.kT_le_kD hL hc
  refine ⟨2 * k₁ * (1 / (C + 1)), by positivity, 2 * k₂, by positivity, fun {t r} h => ?_⟩
  obtain ⟨a1, a2⟩ := H h
  have hT := kT_pos hL hc h.mem
  have hD := kD_pos hL hc h.mem
  have hS : 0 < kT L c (t, r) + kD L c (t, r) := by linarith
  have ha := amp_pos (c := c) hL h.mem
  have b1 : 1 / (C + 1) ≤ kD L c (t, r) / (kT L c (t, r) + kD L c (t, r)) := by
    rw [div_le_div_iff₀ (by positivity) hS]; linarith [HC h]
  have b2 : kD L c (t, r) / (kT L c (t, r) + kD L c (t, r)) ≤ 1 := by
    rw [div_le_one hS]; linarith
  rw [sp_eq _ ha.ne']
  constructor
  · calc _ = 2 * k₁ * kT L c (t, r) * (1 / (C + 1)) := by ring
      _ ≤ _ := by gcongr
  · calc _ ≤ 2 * k₂ * kT L c (t, r) * 1 := by gcongr
      _ = _ := by ring

/-- The lower bound of `kT` before the time `1/2`. -/
lemma kT_ge_past : ∃ k > 0, ∀ {t r : ℝ}, Near L t r → t ≤ 1 / 2 →
    k * (√r / ((2 * t + r) * √(2 * t + r))) ≤ kT L c (t, r) := by
  have hL0 : 0 < L := by linarith
  have hN := (coN_pos hL hc).le
  refine ⟨1 / (8 * (1 + L)) * (1 / (L ^ 5 * √(L ^ 5))), by positivity, fun {t r} h ht => ?_⟩
  have hr := h.r_pos
  have ht0 := h.t_nonneg
  have hw := h.w_pos hL
  have hP : 0 < fP L r := P_pos (z := (t, r)) h.mem
  have dP : 0 < t + fP L r := dP_pos (z := (t, r)) h.mem
  have dQ : 0 < 1 - t + fQ L r := dQ_pos (z := (t, r)) h.mem
  have hX := X_pos h.mem
  have hZ := Z_pos h.mem
  have hX1 := sub_nonneg.2 (X_le h.mem)
  have hZ1 := sub_nonneg.2 (Z_le h.mem)
  have hm := h.m_nonneg
  have h1 : 1 / (4 * (1 + L)) ≤ 1 - fZ L (t, r) := by
    have h1 : (1 - t) / (1 - t + fQ L r) ≤ 2 * (1 - fZ L (t, r)) := one_sub_Z_ge (z := (t, r)) h.mem
    have h2 : (1 / 2) / (1 + L) ≤ (1 - t) / (1 - t + fQ L r) := by
      have := h.mQ_le hL
      apply div_le_div₀ <;> linarith
    have h4 : (1 / 2) / (1 + L) = 2 * (1 / (4 * (1 + L))) := by field_simp; norm_num
    linarith
  have h2 : t + fP L r ≤ L ^ 5 * (2 * t + r) := by
    have a1 := h.P_le hL
    have a2 : 1 ≤ L ^ 5 := one_le_pow₀ (by linarith)
    nlinarith
  have hv : 0 < 2 * t + r := by linarith
  have h3 : √r / (L ^ 5 * (2 * t + r) * (√(L ^ 5) * √(2 * t + r))) ≤ fX L (t, r) / (t + fP L r) := by
    rw [fX_eq _ _ _ hP.le, div_div, mul_comm (√(t + fP L r)), ← Real.sqrt_mul (by positivity)]
    have := h.P_ge hL
    gcongr
  calc _ = 1 / (4 * (1 + L)) * (√r / (L ^ 5 * (2 * t + r) * (√(L ^ 5) * √(2 * t + r)))) / 2 := by
        field_simp; norm_num
    _ ≤ (1 - fZ L (t, r)) * (fX L (t, r) / (t + fP L r)) / 2 := by gcongr
    _ = (1 - fZ L (t, r)) * fX L (t, r) / (2 * (t + fP L r)) := by field_simp
    _ ≤ _ := by
      have a1 : 0 ≤ (1 - fX L (t, r)) * fZ L (t, r) / (2 * (1 - t + fQ L r)) := by positivity
      have a2 : 0 ≤ (1 - fX L (t, r)) * (1 - fZ L (t, r)) * (coN L c * (r * (L - r) * L)) := by
        positivity
      unfold kT; simp only; linarith

/-- The lower bound of `kT` after the time `1/2`. -/
lemma kT_ge_future : ∃ k > 0, ∀ {t r : ℝ}, Near L t r → 1 / 2 ≤ t → k * √r ≤ kT L c (t, r) := by
  have hL0 : 0 < L := by linarith
  have hN := (coN_pos hL hc).le
  set E := 1 + L ^ 5 with hE
  have hE1 : 1 ≤ E := by have : 0 < L ^ 5 := by positivity
                         linarith
  have hE0 : 0 < E := by linarith
  refine ⟨min (1 / 4 * (1 / √E) / (2 * E)) (1 / (4 * E) * (1 / 2) / (4 * L)), by positivity,
    fun {t r} h ht => ?_⟩
  have hr := h.r_pos
  have ht0 := h.t_nonneg
  have hw := h.w_pos hL
  have hP : 0 < fP L r := P_pos (z := (t, r)) h.mem
  have hQ : 0 < fQ L r := Q_pos (z := (t, r)) h.mem
  have dP : 0 < t + fP L r := dP_pos (z := (t, r)) h.mem
  have dQ : 0 < 1 - t + fQ L r := dQ_pos (z := (t, r)) h.mem
  have hX := X_pos h.mem
  have hZ := Z_pos h.mem
  have hX1 := sub_nonneg.2 (X_le h.mem)
  have hZ1 := sub_nonneg.2 (Z_le h.mem)
  have hm := h.m_nonneg
  have hPE := h.tP_le hL
  have hs1 : √r ≤ 1 := by
    rw [Real.sqrt_le_iff]; constructor <;> linarith [h.small]
  have hs0 : 0 ≤ √r := Real.sqrt_nonneg _
  have a0 : 0 ≤ (1 - fZ L (t, r)) * fX L (t, r) / (2 * (t + fP L r)) := by positivity
  have a1 : 0 ≤ (1 - fX L (t, r)) * fZ L (t, r) / (2 * (1 - t + fQ L r)) := by positivity
  have a2 : 0 ≤ (1 - fX L (t, r)) * (1 - fZ L (t, r)) * (coN L c * (r * (L - r) * L)) := by positivity
  rcases le_total (fQ L r) (1 - t) with h1 | h1
  · have b1 : (1 : ℝ) / 4 ≤ 1 - fZ L (t, r) := by
      have h2 : (1 - t) / (1 - t + fQ L r) ≤ 2 * (1 - fZ L (t, r)) := one_sub_Z_ge (z := (t, r)) h.mem
      have h3 : 1 / 2 ≤ (1 - t) / (1 - t + fQ L r) := by rw [le_div_iff₀ dQ]; linarith
      linarith
    calc _ ≤ 1 / 4 * (1 / √E) / (2 * E) * √r := by gcongr; exact min_le_left _ _
      _ = 1 / 4 * (√r / √E) / (2 * E) := by ring
      _ ≤ (1 - fZ L (t, r)) * fX L (t, r) / (2 * (t + fP L r)) := by
          have := h.sqrt_le_X hL
          gcongr
      _ ≤ _ := by unfold kT; simp only; linarith
  · have b1 : 1 / (4 * E) ≤ 1 - fX L (t, r) := by
      have h2 : t / (t + fP L r) ≤ 2 * (1 - fX L (t, r)) := one_sub_X_ge (z := (t, r)) h.mem
      have h3 : (1 / 2) / E ≤ t / (t + fP L r) := by apply div_le_div₀ <;> linarith
      have h4 : (1 / 2) / E = 2 * (1 / (4 * E)) := by field_simp; norm_num
      linarith
    have b2 : 1 / 2 ≤ fZ L (t, r) := by
      have h2 : fZ L (t, r) ^ 2 = fQ L r / (1 - t + fQ L r) := Z_sq (z := (t, r)) h.mem
      have h3 : 1 / 2 ≤ fQ L r / (1 - t + fQ L r) := by rw [le_div_iff₀ dQ]; linarith
      nlinarith [Z_le h.mem]
    have b3 : 2 * (1 - t + fQ L r) ≤ 4 * L := by
      have := h.Q_le
      have h2 : r ^ 5 ≤ 1 := pow_le_one₀ hr.le (by linarith [h.small])
      have h3 : L * r ^ 5 ≤ L := mul_le_of_le_one_right hL0.le h2
      linarith
    calc _ ≤ 1 / (4 * E) * (1 / 2) / (4 * L) * 1 := by gcongr; exact min_le_right _ _
      _ = 1 / (4 * E) * (1 / 2) / (4 * L) := mul_one _
      _ ≤ (1 - fX L (t, r)) * fZ L (t, r) / (2 * (1 - t + fQ L r)) := by gcongr
      _ ≤ _ := by unfold kT; simp only; linarith

/-- The upper bound of `kT` away from the faces. -/
lemma kT_le_mid {δ : ℝ} (hδ : 0 < δ) : ∃ C > 0, ∀ {t r : ℝ}, Near L t r → t ∈ Icc δ (1 - δ) →
    kT L c (t, r) ≤ C * √r := by
  have hL0 : 0 < L := by linarith
  have hN := (coN_pos hL hc).le
  refine ⟨√(L ^ 5) / √δ / δ + coN L c * L ^ 2, by positivity, fun {t r} h ht => ?_⟩
  have hr := h.r_pos
  have hw := h.w_pos hL
  have hP : 0 < fP L r := P_pos (z := (t, r)) h.mem
  have hQ : 0 < fQ L r := Q_pos (z := (t, r)) h.mem
  have dP : δ ≤ t + fP L r := by linarith [ht.1]
  have dQ : δ ≤ 1 - t + fQ L r := by linarith [ht.2]
  have hX := X_pos h.mem
  have hZ := Z_pos h.mem
  have hX1 := sub_nonneg.2 (X_le h.mem)
  have hZ1 := sub_nonneg.2 (Z_le h.mem)
  have hs1 : √r ≤ 1 := by
    rw [Real.sqrt_le_iff]; constructor <;> linarith [h.small]
  have hs0 : 0 ≤ √r := Real.sqrt_nonneg _
  have hrs : r ≤ √r := by nlinarith [Real.mul_self_sqrt hr.le]
  have c1 : fX L (t, r) ≤ √(L ^ 5) / √δ * √r := by
    rw [fX_eq _ _ _ hP.le]
    calc _ ≤ √(L ^ 5 * r) / √δ := by have := h.P_le hL; gcongr
      _ = _ := by rw [Real.sqrt_mul (by positivity)]; ring
  have c2 : fZ L (t, r) ≤ √(L ^ 5) / √δ * √r := by
    rw [fZ_eq _ _ _ hQ.le]
    have hQ1 : fQ L r ≤ L ^ 5 * r := by
      refine h.Q_le.trans ?_
      have a1 : r ^ 5 ≤ r := by
        calc r ^ 5 = r * r ^ 4 := by ring
          _ ≤ r * 1 := by gcongr; exact pow_le_one₀ hr.le (by linarith [h.small])
          _ = r := mul_one r
      have a2 : L ≤ L ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
      gcongr
    calc _ ≤ √(L ^ 5 * r) / √δ := by gcongr
      _ = _ := by rw [Real.sqrt_mul (by positivity)]; ring
  unfold kT; simp only
  calc _ ≤ 1 * (√(L ^ 5) / √δ * √r) / (2 * δ) + 1 * (√(L ^ 5) / √δ * √r) / (2 * δ) +
        1 * 1 * (coN L c * (√r * L * L)) := by
        gcongr <;> linarith
    _ = _ := by ring

/-- `kT` and `kD` are bounded by a power of `1/r`. -/
lemma k_le : ∃ C > 0, ∀ {t r : ℝ}, Near L t r → kT L c (t, r) ≤ C / r ^ 6 ∧ kD L c (t, r) ≤ C / r ^ 6 := by
  have hL0 : 0 < L := by linarith
  have hN := (coN_pos hL hc).le
  have hκ := (kap_pos hL hc).le
  refine ⟨3 + 5 * coN L c * L ^ 2, by positivity, fun {t r} h => ?_⟩
  have hr := h.r_pos
  have hr1 : r ≤ 1 := by linarith [h.small]
  have hw := h.w_pos hL
  have ht := h.t_nonneg
  have ht1 : t ≤ 1 := h.mem.1.2
  have hm := h.m_nonneg
  have hX := X_pos h.mem
  have hZ := Z_pos h.mem
  have hX1 := sub_nonneg.2 (X_le h.mem)
  have hZ1 := sub_nonneg.2 (Z_le h.mem)
  have dP : r ≤ t + fP L r := by linarith [h.P_ge hL]
  have dQ : r ^ 5 ≤ 1 - t + fQ L r := by linarith [h.Q_ge hL]
  have hr6 : 0 < r ^ 6 := by positivity
  have p1 : 1 ≤ 1 / r ^ 6 := by rw [le_div_iff₀ hr6]; linarith [pow_le_one₀ (n := 6) hr.le hr1]
  have p2 : 1 / r ≤ 1 / r ^ 6 := one_div_le_one_div_of_le hr6 (pow_le_of_le_one hr.le hr1 (by norm_num))
  have p3 : 1 / r ^ 5 ≤ 1 / r ^ 6 :=
    one_div_le_one_div_of_le hr6 (pow_le_pow_of_le_one hr.le hr1 (by norm_num))
  have p4 : 1 / r ^ 2 ≤ 1 / r ^ 6 :=
    one_div_le_one_div_of_le hr6 (pow_le_pow_of_le_one hr.le hr1 (by norm_num))
  have A1 : (1 - fZ L (t, r)) * fX L (t, r) / (t + fP L r) ≤ 1 / r := by
    have : (1 - fZ L (t, r)) * fX L (t, r) ≤ 1 * 1 := mul_le_mul (by linarith) (by linarith) hX.le (by norm_num)
    apply div_le_div₀ <;> linarith
  have A2 : (1 - fX L (t, r)) * fZ L (t, r) / (1 - t + fQ L r) ≤ 1 / r ^ 5 := by
    have : (1 - fX L (t, r)) * fZ L (t, r) ≤ 1 * 1 := mul_le_mul (by linarith) (by linarith) hZ.le (by norm_num)
    apply div_le_div₀ <;> first | linarith | positivity
  have A1' : 0 ≤ (1 - fZ L (t, r)) * fX L (t, r) / (t + fP L r) := div_nonneg (by positivity) (by linarith)
  have A2' : 0 ≤ (1 - fX L (t, r)) * fZ L (t, r) / (1 - t + fQ L r) :=
    div_nonneg (by positivity) (le_trans (by positivity) dQ)
  have A3 : (1 - fX L (t, r)) * (1 - fZ L (t, r)) ≤ 1 * 1 :=
    mul_le_mul (by linarith) (by linarith) hZ1 (by norm_num)
  have A3' : 0 ≤ (1 - fX L (t, r)) * (1 - fZ L (t, r)) := mul_nonneg hX1 hZ1
  have hwL := h.w_le
  have hNL : 0 ≤ coN L c * L ^ 2 := by positivity
  have hfin : 5 * coN L c * L ^ 2 ≤ 5 * coN L c * L ^ 2 * (1 / r ^ 6) := le_mul_of_one_le_right (by positivity) p1
  constructor
  · have e1 : (1 - fZ L (t, r)) * fX L (t, r) / (2 * (t + fP L r)) =
        (1 - fZ L (t, r)) * fX L (t, r) / (t + fP L r) / 2 := by rw [div_div, mul_comm (2 : ℝ)]
    have e2 : (1 - fX L (t, r)) * fZ L (t, r) / (2 * (1 - t + fQ L r)) =
        (1 - fX L (t, r)) * fZ L (t, r) / (1 - t + fQ L r) / 2 := by rw [div_div, mul_comm (2 : ℝ)]
    have e3 : (1 - fX L (t, r)) * (1 - fZ L (t, r)) * (coN L c * (r * (L - r) * L)) ≤ coN L c * L ^ 2 := by
      calc _ ≤ 1 * 1 * (coN L c * (1 * L * L)) := by gcongr
        _ = _ := by ring
    unfold kT; simp only
    have : (3 + 5 * coN L c * L ^ 2) / r ^ 6 = 3 * (1 / r ^ 6) + 5 * coN L c * L ^ 2 * (1 / r ^ 6) := by ring
    rw [e1, e2, this]; linarith
  · have e1 : (1 - fZ L (t, r)) * fX L (t, r) / (t + fP L r) * (1 / 2 + t * (1 / r - 5 / (L - r))) ≤
        1 / r * (1 / 2) + 1 / r ^ 2 := by
      have hb := h.b1_le hL
      have hb' := h.b1_ge hL
      have hri : 0 < 1 / r := by positivity
      have hb0 : 0 ≤ 1 / r - 5 / (L - r) := by linarith
      calc _ ≤ 1 / r * (1 / 2 + 1 * (1 / r)) := by gcongr
        _ = _ := by ring
    have e2 : (1 - fX L (t, r)) * fZ L (t, r) / (1 - t + fQ L r) *
        (1 / 2 - (1 - t) * (5 / r - 1 / (L - r))) ≤ 1 / r ^ 5 * (1 / 2) := by
      have hb := h.b2_ge hL
      have hri : 0 < 1 / r := by positivity
      have hb0 : 0 ≤ (1 - t) * (5 / r - 1 / (L - r)) := mul_nonneg hm (by linarith)
      calc _ ≤ (1 - fX L (t, r)) * fZ L (t, r) / (1 - t + fQ L r) * (1 / 2) := by gcongr; linarith
        _ ≤ _ := by gcongr
    have e3 : (1 - fX L (t, r)) * (1 - fZ L (t, r)) * (coN L c * (r * (L - r) * (L - 4) +
        2 * (1 - t) * (L - r) ^ 2 + 2 * t * r ^ 2) - 2 * kap L c * (r * (L - r))) ≤
          5 * coN L c * L ^ 2 := by
      have q0 : 0 ≤ 2 * kap L c * (r * (L - r)) := by positivity
      have q1 : coN L c * (r * (L - r) * (L - 4) + 2 * (1 - t) * (L - r) ^ 2 + 2 * t * r ^ 2) ≤
          coN L c * (5 * L ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hN
        have s1 : r * (L - r) * (L - 4) ≤ 1 * L * L := by gcongr <;> linarith
        have s2 : 2 * (1 - t) * (L - r) ^ 2 ≤ 2 * 1 * L ^ 2 := by gcongr; linarith
        have s3 : 2 * t * r ^ 2 ≤ 2 * 1 * L ^ 2 := by gcongr; linarith
        linarith
      have q2 : 0 ≤ coN L c * (r * (L - r) * (L - 4) + 2 * (1 - t) * (L - r) ^ 2 + 2 * t * r ^ 2) -
          2 * kap L c * (r * (L - r)) := by
        have := term3 (c := c) hL (t, r)
        simp only at this
        rw [← this]; positivity
      calc _ ≤ 1 * 1 * (coN L c * (r * (L - r) * (L - 4) + 2 * (1 - t) * (L - r) ^ 2 + 2 * t * r ^ 2) -
          2 * kap L c * (r * (L - r))) := mul_le_mul_of_nonneg_right A3 q2
        _ ≤ _ := by linarith
    unfold kD; simp only
    have : (3 + 5 * coN L c * L ^ 2) / r ^ 6 = 3 * (1 / r ^ 6) + 5 * coN L c * L ^ 2 * (1 / r ^ 6) := by ring
    rw [this]; linarith

/-- `log (q (du))` near the null segment. -/
lemma log_le : ∃ C > 0, ∀ {t r : ℝ}, Near L t r →
    |Real.log (profT L c (t, r) * (profT L c (t, r) - 2 * profR L c (t, r)))| ≤ C * r ^ (-(1 / 4) : ℝ) := by
  obtain ⟨k₁, h1, k₂, h2, H⟩ := amp_bounds hL hc
  obtain ⟨K, hK, HK⟩ := Near.kT_le_kD hL hc
  obtain ⟨C, hC, HC⟩ := k_le hL hc
  obtain ⟨k, hk, Hk⟩ := kT_ge_past hL hc
  obtain ⟨k', hk', Hk'⟩ := kT_ge_future hL hc
  set A := k₂ ^ 2 * C ^ 2 with hA
  set B := k₁ ^ 2 * (min (k / 2) k') ^ 2 / K with hB
  have hB0 : 0 < B := by positivity
  have hA0 : 0 < A := by positivity
  refine ⟨|Real.log A| + |Real.log B| + 48, by positivity, fun {t r} h => ?_⟩
  have hr := h.r_pos
  have hr1 : r ≤ 1 := by linarith [h.small]
  have hT := kT_pos hL hc h.mem
  have hD := kD_pos hL hc h.mem
  obtain ⟨a1, a2⟩ := H h
  obtain ⟨c1, c2⟩ := HC h
  have e : profT L c (t, r) * (profT L c (t, r) - 2 * profR L c (t, r)) =
      amp L c (t, r) ^ 2 * (kT L c (t, r) * kD L c (t, r)) := by unfold profT profR; ring
  have ha := amp_pos (c := c) hL h.mem
  have up : amp L c (t, r) ^ 2 * (kT L c (t, r) * kD L c (t, r)) ≤ A / r ^ 12 := by
    calc _ ≤ k₂ ^ 2 * (C / r ^ 6 * (C / r ^ 6)) := by gcongr
      _ = _ := by rw [hA]; field_simp
  have hs : min (k / 2) k' * √r ≤ kT L c (t, r) := by
    rcases le_total t (1 / 2) with ht | ht
    · refine le_trans ?_ (Hk h ht)
      have hv : 0 < 2 * t + r := by linarith [h.t_nonneg]
      have hv2 : 2 * t + r ≤ 5 / 4 := by linarith [h.small]
      have h3 : (2 * t + r) * √(2 * t + r) ≤ 2 := by
        have : √(2 * t + r) ≤ 5 / 4 := by rw [Real.sqrt_le_iff]; constructor <;> linarith
        nlinarith [Real.sqrt_nonneg (2 * t + r)]
      calc _ ≤ k / 2 * √r := by gcongr; exact min_le_left _ _
        _ = k * (√r / 2) := by ring
        _ ≤ _ := by gcongr
    · exact le_trans (by gcongr; exact min_le_right _ _) (Hk' h ht)
  have lo : B * r ≤ amp L c (t, r) ^ 2 * (kT L c (t, r) * kD L c (t, r)) := by
    have h3 : (min (k / 2) k' * √r) ^ 2 / K ≤ kT L c (t, r) * kD L c (t, r) := by
      rw [div_le_iff₀ hK]
      calc _ ≤ kT L c (t, r) ^ 2 := by gcongr
        _ = kT L c (t, r) * kT L c (t, r) := by ring
        _ ≤ kT L c (t, r) * (K * kD L c (t, r)) := by gcongr; exact HK h
        _ = _ := by ring
    calc B * r = k₁ ^ 2 * ((min (k / 2) k' * √r) ^ 2 / K) := by
          rw [mul_pow, Real.sq_sqrt hr.le, hB]; ring
      _ ≤ _ := by gcongr
  rw [e]
  have hq : 0 < amp L c (t, r) ^ 2 * (kT L c (t, r) * kD L c (t, r)) := by positivity
  have l1 := Real.log_le_log hq up
  have l2 := Real.log_le_log (by positivity) lo
  rw [Real.log_div hA0.ne' (by positivity), Real.log_pow] at l1
  rw [Real.log_mul hB0.ne' hr.ne'] at l2
  have hlr : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
  have hp1 : 1 ≤ r ^ (-(1 / 4) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by norm_num)
  have hlog : -Real.log r ≤ 4 * r ^ (-(1 / 4) : ℝ) := by
    have h3 := Real.log_le_rpow_div (x := r⁻¹) (ε := 1 / 4) (by positivity) (by norm_num)
    rw [Real.log_inv, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at h3
    linarith
  have hA2 : |Real.log A| ≤ |Real.log A| * r ^ (-(1 / 4) : ℝ) := le_mul_of_one_le_right (abs_nonneg _) hp1
  have hB2 : |Real.log B| ≤ |Real.log B| * r ^ (-(1 / 4) : ℝ) := le_mul_of_one_le_right (abs_nonneg _) hp1
  have hA3 := abs_nonneg (Real.log A)
  have hB3 := abs_nonneg (Real.log B)
  have hA4 := le_abs_self (Real.log A)
  have hB4 := neg_abs_le (Real.log B)
  push_cast at l1
  rw [abs_le]
  constructor <;> linarith

end

end EntropicTime.Jump.Low
