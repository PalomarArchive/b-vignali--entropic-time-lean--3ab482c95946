module

public import Mathlib
public import EntropicTime.WeakFailLow2

/-!
# A density bounded below: derivatives and estimates in the four sectors
-/

@[expose] public section

open Set Filter Topology

namespace EntropicTime.WeakFail.Low

/-- The weight in the upper bound of the density: `p` for `b < 0`, and `1` for `b ≥ 0`. -/
noncomputable def wt (z : ℝ × ℝ) : ℝ := if z.2 < 0 then z.1 else 1

/-- What is proved at each regular point of the half-cell: the derivatives of `ζ` and of the label, the
characteristic relation, and the estimates with a constant `C`. -/
def Est (C : ℝ) (z : ℝ × ℝ) : Prop := ∃ ζp ζr lp lb : ℝ,
  HasFDerivAt (fun z : ℝ × ℝ => ζ z.1 z.2)
    (ζp • ContinuousLinearMap.fst ℝ ℝ ℝ + (-ζr) • ContinuousLinearMap.snd ℝ ℝ ℝ) z ∧
  HasFDerivAt (fun z : ℝ × ℝ => lab z.1 z.2)
    (lp • ContinuousLinearMap.fst ℝ ℝ ℝ + lb • ContinuousLinearMap.snd ℝ ℝ ℝ) z ∧
  0 < ζp ∧ 0 < ζr ∧ 0 < lp ∧ ζp * lb = ζr * lp ∧
  z.1 ^ 2 ≤ C * ζ z.1 z.2 ∧ ζ z.1 z.2 ≤ C * (ζp * ζr) ∧ ζp ≤ C ∧ ζr ≤ C ∧
  1 ≤ C * (dΦ (ζ z.1 z.2) * (lp * ζr)) ∧ lp * ζr * wt z ≤ C

lemma ζ_pos {z : ℝ × ℝ} (hz : z ∈ K) : 0 < ζ z.1 z.2 := by
  have h := ζ_mono (b := z.2) (by linarith [hz.1, hz.2.2.1]) (mem_Ici.2 le_rfl) (mem_Ici.2 hz.1.le) hz.1
  simpa only [ζ_zero] using h

lemma Est.mono {C C' : ℝ} {z : ℝ × ℝ} (h : C ≤ C') (hz : z ∈ K) (H : Est C z) : Est C' z := by
  obtain ⟨ζp, ζr, lp, lb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := H
  have k1 := ζ_pos hz
  have k2 := dΦ_pos k1
  exact ⟨ζp, ζr, lp, lb, h1, h2, h3, h4, h5, h6, h7.trans (by gcongr), h8.trans (by gcongr),
    h9.trans h, h10.trans h, h11.trans (by gcongr), h12.trans h⟩

lemma dfst {f : ℝ → ℝ} {f' : ℝ} {z : ℝ × ℝ} (h : HasDerivAt f f' z.1) :
    HasFDerivAt (fun w : ℝ × ℝ => f w.1) (f' • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
  HasDerivAt.comp_hasFDerivAt (h₂ := f) z h (hasFDerivAt_fst (𝕜 := ℝ) (p := z))

lemma dsnd {f : ℝ → ℝ} {f' : ℝ} {z : ℝ × ℝ} (h : HasDerivAt f f' z.2) :
    HasFDerivAt (fun w : ℝ × ℝ => f w.2) (f' • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
  HasDerivAt.comp_hasFDerivAt (h₂ := f) z h (hasFDerivAt_snd (𝕜 := ℝ) (p := z))

/-! ## The sector between the fan and `b = 0`, `p > 1` -/

lemma est₄ : ∃ C, ∀ z ∈ K, 1 < z.1 → -gg z.1 < z.2 → z.2 < 0 → Est C z := by
  have hy := ym_pos
  have hc := one_lt_c₁
  refine ⟨36 + 32 * c₁ + 32 * c₁ * ym + 4 * c₁ * 6 / ym, fun z hz h1 h2 h3 => ?_⟩
  obtain ⟨p, b⟩ := z
  obtain ⟨k1, k2, k3, k4⟩ := hz
  simp only at *
  have hz0 : (p, b) ∈ K := ⟨k1, k2, k3, k4⟩
  have e1 := ζ_eq₄ h1.le h2.le h3.le
  obtain ⟨d1, d2⟩ := dgg_bounds p
  have t1 := one_le_dT (gg p - b)
  have t2 := dT_le (gg p - b)
  have g1 := gg_strictMono h1
  rw [gg_one] at g1
  have g2 := gg_lt k1
  have hT1 : 1 ≤ ζ p b := by
    rw [e1, ζ₄, show (1 : ℝ) = T (1 / 2) by rw [T_of_le le_rfl]; norm_num]
    exact T_strictMono.monotone (by linarith)
  have hT2 : ζ p b ≤ 2 * c₁ * 8 := by
    rw [e1, ζ₄]; exact (T_le (by linarith)).trans (by gcongr; linarith)
  have hq1 : 0 ≤ 4 * c₁ * 6 / ym := by positivity
  have hq2 : 0 ≤ 32 * c₁ * ym := by positivity
  have hd := three_le_dΦ (lt_of_lt_of_le one_pos hT1)
  have hloc : ∀ᶠ w : ℝ × ℝ in 𝓝 (p, b), 1 ≤ w.1 ∧ -gg w.1 ≤ w.2 ∧ w.2 ≤ 0 := by
    have hg := continuous_gg
    have c1 : IsOpen {w : ℝ × ℝ | 1 < w.1 ∧ -gg w.1 < w.2 ∧ w.2 < 0} := by
      simp only [ofPred_and]
      repeat' apply IsOpen.inter
      all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
    filter_upwards [c1.mem_nhds ⟨h1, h2, h3⟩] with w hw using ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
  have dg : HasFDerivAt (fun w : ℝ × ℝ => gg w.1) (dgg p • ContinuousLinearMap.fst ℝ ℝ ℝ) (p, b) :=
    dfst (hasDerivAt_gg p)
  have ds := hasFDerivAt_snd (𝕜 := ℝ) (p := (p, b))
  refine ⟨dT (gg p - b) * dgg p, dT (gg p - b), 2 * dgg p / (3 * ym), 2 / (3 * ym), ?_, ?_,
    by positivity, by positivity, by positivity, by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have f1 : HasFDerivAt (fun w : ℝ × ℝ => T (gg w.1 - w.2)) _ (p, b) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := T) (p, b) (hasDerivAt_T (gg p - b)) (dg.sub ds)
    refine (f1.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · refine ContinuousLinearMap.ext fun v => ?_
      simp; ring
    · filter_upwards [hloc] with w hw using ζ_eq₄ hw.1 hw.2.1 hw.2.2
  · have f1 : HasFDerivAt (fun w : ℝ × ℝ => 2 / 3 + 2 * (gg w.1 + w.2) * (3 * ym)⁻¹) _ (p, b) :=
      (((dg.add ds).const_mul 2).mul_const ((3 * ym)⁻¹)).const_add (2 / 3)
    refine (f1.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · refine ContinuousLinearMap.ext fun v => ?_
      simp; ring
    · filter_upwards [hloc] with w hw
      rw [lab_eq₄ hw.1 hw.2.1 hw.2.2, Y₄, div_eq_mul_inv _ (3 * ym)]
  · nlinarith
  · calc ζ p b ≤ 2 * c₁ * 8 := hT2
      _ ≤ (32 * c₁) * (1 * (1 / 2) * 1) := by linarith
      _ ≤ _ := by gcongr; linarith
  · nlinarith
  · linarith
  · have h5 : 1 ≤ 32 * c₁ * ym * (3 * (2 * (1 / 2) / (3 * ym) * 1)) := by
      field_simp; linarith
    refine h5.trans ?_
    gcongr
    linarith
  · have h6 : wt (p, b) = p := ite_eq_left h3
    rw [h6]
    calc 2 * dgg p / (3 * ym) * dT (gg p - b) * p ≤ 2 * 1 / (3 * ym) * (2 * c₁) * 6 := by
          gcongr; linarith
      _ ≤ 4 * c₁ * 6 / ym := by
          rw [show 2 * 1 / (3 * ym) * (2 * c₁) * 6 = (4 * c₁ * 6 / ym) / 3 by field_simp; ring]
          linarith
      _ ≤ _ := by linarith [show 0 ≤ 32 * c₁ by positivity]

/-! ## The sector between the fan and `b = 0`, `p < 1` -/

lemma dζ₃ {p b : ℝ} (hp : 0 < p) : HasFDerivAt (fun w : ℝ × ℝ => ζ₃ w.1 w.2)
    ((Real.exp (Real.arctan (2 * -b / p)) * ((p ^ 2 + 2 * b * p + 4 * b ^ 2) / (p ^ 2 + 4 * b ^ 2))) •
      ContinuousLinearMap.fst ℝ ℝ ℝ + (-(Real.exp (Real.arctan (2 * -b / p)) *
        (2 * p ^ 2 / (p ^ 2 + 4 * b ^ 2)))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, b) := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1⁻¹) (-(p ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (p, b) :=
    dfst (hasDerivAt_inv hp.ne')
  have h2 : HasFDerivAt (fun w : ℝ × ℝ => 2 * -w.2) ((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, b) :=
    dsnd (f := fun b => 2 * -b) (by simpa using ((hasDerivAt_id b).neg.const_mul 2))
  have h3 : HasFDerivAt (fun w : ℝ × ℝ => 2 * -w.2 * w.1⁻¹) _ (p, b) := h2.mul h1
  have h4 : HasFDerivAt (fun w : ℝ × ℝ => Real.exp (Real.arctan (2 * -w.2 * w.1⁻¹))) _ (p, b) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t => Real.exp (Real.arctan t)) (p, b)
      ((Real.hasDerivAt_arctan _).exp) h3
  have h5 : HasFDerivAt (fun w : ℝ × ℝ => w.1 * Real.exp (Real.arctan (2 * -w.2 * w.1⁻¹))) _ (p, b) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (p, b))).mul h4
  refine h5.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have h6 : p ^ 2 + 4 * b ^ 2 ≠ 0 := by positivity
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ← div_eq_mul_inv]
  generalize Real.exp (Real.arctan (2 * -b / p)) = E
  have h7 : 1 + (2 * -b / p) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

lemma dY₃ {p b : ℝ} (hp : 0 < p) (hD : 0 < p - (p + 2 * b) * Real.log p) :
    HasFDerivAt (fun w : ℝ × ℝ => Y₃ w.1 w.2)
    (((-(2 * b) + (p + 2 * b) ^ 2 / p) / (p - (p + 2 * b) * Real.log p) ^ 2) •
      ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p / (p - (p + 2 * b) * Real.log p) ^ 2) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) (p, b) := by
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (p := (p, b))
  have h2 : HasFDerivAt (fun w : ℝ × ℝ => w.1 + 2 * w.2) _ (p, b) :=
    h1.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := (p, b))).const_mul 2)
  have h3 : HasFDerivAt (fun w : ℝ × ℝ => Real.log w.1) (p⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (p, b) :=
    dfst (Real.hasDerivAt_log hp.ne')
  have h4 : HasFDerivAt (fun w : ℝ × ℝ => w.1 - (w.1 + 2 * w.2) * Real.log w.1) _ (p, b) :=
    h1.sub (h2.mul h3)
  have h5 : HasFDerivAt (fun w : ℝ × ℝ => (w.1 - (w.1 + 2 * w.2) * Real.log w.1)⁻¹) _ (p, b) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t => t⁻¹) (p, b) (hasDerivAt_inv hD.ne') h4
  have h6 : HasFDerivAt (fun w : ℝ × ℝ =>
    (w.1 + 2 * w.2) * (w.1 - (w.1 + 2 * w.2) * Real.log w.1)⁻¹) _ (p, b) := h2.mul h5
  refine (h6.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => by
    simp only [Y₃, div_eq_mul_inv])
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have h7 := hD.ne'
  generalize hL : Real.log p = L at *
  generalize hd : p - (p + 2 * b) * L = D at *
  field_simp
  rw [← hd]
  ring

set_option maxHeartbeats 400000 in
lemma est₃ : ∃ C, ∀ z ∈ K, z.1 < 1 → -gg z.1 < z.2 → z.2 < 0 → Est C z := by
  have hy := ym_pos
  have hc := one_lt_c₁
  refine ⟨1 + 4 * c₁ + 12 * ym + c₁ / ym, fun z hz h1 h2 h3 => ?_⟩
  obtain ⟨p, b⟩ := z
  obtain ⟨k1, k2, k3, k4⟩ := hz
  simp only at *
  have hz0 : (p, b) ∈ K := ⟨k1, k2, k3, k4⟩
  have e1 := ζ_eq₃ k1.le h1.le h2.le h3.le
  have h2' := h2
  rw [gg_of_le h1.le] at h2'
  have hDp := Y₃_den k1 h1.le h2.le
  have hloc : ∀ᶠ w : ℝ × ℝ in 𝓝 (p, b), 0 < w.1 ∧ w.1 ≤ 1 ∧ -gg w.1 ≤ w.2 ∧ w.2 ≤ 0 := by
    have hg := continuous_gg
    have c1 : IsOpen {w : ℝ × ℝ | 0 < w.1 ∧ w.1 < 1 ∧ -gg w.1 < w.2 ∧ w.2 < 0} := by
      simp only [ofPred_and]
      repeat' apply IsOpen.inter
      all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
    filter_upwards [c1.mem_nhds ⟨k1, h1, h2, h3⟩] with w hw
      using ⟨hw.1, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
  have hq : 0 < c₁ / ym := by positivity
  -- the exponential factor
  have ha0 : 0 ≤ Real.arctan (2 * -b / p) := Real.arctan_nonneg.2 (div_nonneg (by linarith) k1.le)
  have ha1 : Real.arctan (2 * -b / p) ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono.monotone ((div_le_one k1).2 (by linarith))
  have hE1 : 1 ≤ Real.exp (Real.arctan (2 * -b / p)) := Real.one_le_exp ha0
  have hE2 : Real.exp (Real.arctan (2 * -b / p)) ≤ c₁ := Real.exp_le_exp.2 ha1
  have hlog : Real.log (ζ p b) = Real.log p + Real.arctan (2 * -b / p) := by
    rw [e1, ζ₃, Real.log_mul k1.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hζ : ζ p b = p * Real.exp (Real.arctan (2 * -b / p)) := e1
  have hd1 := dζ₃ (b := b) k1
  have hd2 := dY₃ (b := b) k1 (k1.trans_le hDp)
  have hz1 := ζ_pos hz0
  simp only at hz1
  have hpi : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
  have hl := Real.log_neg k1 h1
  generalize Real.exp (Real.arctan (2 * -b / p)) = E at *
  generalize Real.arctan (2 * -b / p) = a at *
  -- the two rational factors
  have r1 : 3 / 8 ≤ (p ^ 2 + 2 * b * p + 4 * b ^ 2) / (p ^ 2 + 4 * b ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (p + 4 * b), sq_nonneg (p + 2 * b)]
  have r2 : (p ^ 2 + 2 * b * p + 4 * b ^ 2) / (p ^ 2 + 4 * b ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have r3 : 1 ≤ 2 * p ^ 2 / (p ^ 2 + 4 * b ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have r4 : 2 * p ^ 2 / (p ^ 2 + 4 * b ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg b]
  -- the numerator of the derivative of the label
  have n1 : p / 2 ≤ -(2 * b) + (p + 2 * b) ^ 2 / p := by
    have : -(2 * b) + (p + 2 * b) ^ 2 / p = (p ^ 2 + 2 * b * p + 4 * b ^ 2) / p := by field_simp; ring
    rw [this, le_div_iff₀ k1]; nlinarith [sq_nonneg (p + 4 * b)]
  have n2 : -(2 * b) + (p + 2 * b) ^ 2 / p ≤ p := by
    have : -(2 * b) + (p + 2 * b) ^ 2 / p = (p ^ 2 + 2 * b * p + 4 * b ^ 2) / p := by field_simp; ring
    rw [this, div_le_iff₀ k1]; nlinarith
  have hn : (-(2 * b) + (p + 2 * b) ^ 2 / p) = (p ^ 2 + 2 * b * p + 4 * b ^ 2) / p := by
    field_simp; ring
  have hD2 : p - (p + 2 * b) * Real.log p ≤ p * (1 - Real.log p) := by nlinarith
  have hdΦ : (1 - Real.log p) ^ 2 / 2 ≤ dΦ (ζ p b) := by
    unfold dΦ
    split_ifs with h5
    · rw [hlog]
      have h6 := Real.log_nonpos hz1.le h5
      rw [hlog] at h6
      nlinarith
    · have h6 := Real.log_pos (not_le.1 h5)
      rw [hlog] at h6
      nlinarith
  set D := p - (p + 2 * b) * Real.log p with hDdef
  set n := -(2 * b) + (p + 2 * b) ^ 2 / p with hndef
  have hD0 : 0 < D := k1.trans_le hDp
  have hn0 : 0 < n := by linarith
  have hr1 : 0 < (p ^ 2 + 2 * b * p + 4 * b ^ 2) / (p ^ 2 + 4 * b ^ 2) := by linarith
  have hr2 : 0 < 2 * p ^ 2 / (p ^ 2 + 4 * b ^ 2) := by linarith
  have hE0 : 0 < E := by linarith
  refine ⟨E * ((p ^ 2 + 2 * b * p + 4 * b ^ 2) / (p ^ 2 + 4 * b ^ 2)), E * (2 * p ^ 2 / (p ^ 2 + 4 * b ^ 2)),
    n / D ^ 2 / (3 * ym), 2 * p / D ^ 2 / (3 * ym), ?_, ?_, by positivity, by positivity, by positivity,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hd1.congr_of_eventuallyEq ?_
    filter_upwards [hloc] with w hw using ζ_eq₃ hw.1.le hw.2.1 hw.2.2.1 hw.2.2.2
  · have f1 : HasFDerivAt (fun w : ℝ × ℝ => 2 / 3 + Y₃ w.1 w.2 * (3 * ym)⁻¹) _ (p, b) :=
      (hd2.mul_const ((3 * ym)⁻¹)).const_add (2 / 3)
    refine (f1.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · refine ContinuousLinearMap.ext fun v => ?_
      simp; ring
    · filter_upwards [hloc] with w hw
      rw [lab_eq₃ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2, div_eq_mul_inv _ (3 * ym)]
  · rw [hn]; field_simp
  · have : p ^ 2 ≤ 1 * ζ p b := by rw [hζ]; nlinarith
    refine this.trans ?_
    gcongr; linarith [show 0 < 4 * c₁ by positivity, show 0 < 12 * ym by positivity]
  · calc ζ p b ≤ c₁ := by rw [hζ]; nlinarith
      _ ≤ (4 * c₁) * (1 * (3 / 8) * (1 * 1)) := by linarith
      _ ≤ _ := by gcongr; linarith
  · calc E * ((p ^ 2 + 2 * b * p + 4 * b ^ 2) / (p ^ 2 + 4 * b ^ 2)) ≤ c₁ * 1 := by gcongr
      _ ≤ _ := by linarith
  · calc E * (2 * p ^ 2 / (p ^ 2 + 4 * b ^ 2)) ≤ c₁ * 2 := by gcongr
      _ ≤ _ := by linarith
  · have hl1 : 0 < 1 - Real.log p := by linarith
    have k5 : 1 ≤ 12 * ym * ((1 - Real.log p) ^ 2 / 2 * (p / 2 / (p * (1 - Real.log p)) ^ 2 / (3 * ym)
        * (1 * 1))) := by
      have : 12 * ym * ((1 - Real.log p) ^ 2 / 2 * (p / 2 / (p * (1 - Real.log p)) ^ 2 / (3 * ym)
        * (1 * 1))) = 1 / p := by field_simp; norm_num
      rw [this, le_div_iff₀ k1]; linarith
    refine k5.trans ?_
    have := dΦ_pos hz1
    gcongr
    linarith
  · have h6 : wt (p, b) = p := ite_eq_left h3
    rw [h6]
    calc n / D ^ 2 / (3 * ym) * (E * (2 * p ^ 2 / (p ^ 2 + 4 * b ^ 2))) * p
        ≤ p / p ^ 2 / (3 * ym) * (c₁ * 2) * p := by gcongr
      _ = 2 / 3 * (c₁ / ym) := by field_simp
      _ ≤ _ := by linarith

end EntropicTime.WeakFail.Low
