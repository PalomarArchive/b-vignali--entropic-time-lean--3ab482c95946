module

public import Mathlib
public import EntropicTime.WeakFailLow3

/-!
# A density bounded below: derivatives and estimates in the fan and for `b > 0`
-/

@[expose] public section

open Set Filter Topology

namespace EntropicTime.WeakFail.Low

lemma H_le {x : ℝ} (_h : 0 ≤ x) : H x ≤ x := by
  have := le_G (H x); rwa [G_H] at this

lemma le_H {x M : ℝ} (h : 0 ≤ x) (h' : x ≤ M) (hM : 1 ≤ M) : x / M ≤ H x := by
  rw [div_le_iff₀ (by linarith)]
  rcases le_total x 1 with h1 | h1
  · rw [H_of_le h1]; nlinarith
  · nlinarith [one_le_H h1]

lemma G_le_E {p : ℝ} (h : p ≤ 8) : G p ≤ Real.exp 7 := by
  rw [← G_eight]; exact G_strictMono.monotone h

lemma one_le_E : 1 ≤ Real.exp 7 := Real.one_le_exp (by norm_num)

lemma dG_le_E {p : ℝ} (h : p ≤ 8) : dG p ≤ Real.exp 7 := max_le one_le_E (G_le_E h)

lemma dG_neg (b : ℝ) : HasDerivAt (fun b => G (-b)) (-dG (-b)) b := by
  have h : HasDerivAt (fun b => G (-b)) (dG (-b) * -1) b := (hasDerivAt_G (-b)).comp b (hasDerivAt_neg b)
  rwa [mul_neg_one] at h

lemma dG_eight_sub (b : ℝ) : HasDerivAt (fun b => G (8 - b)) (-dG (8 - b)) b := by
  have h : HasDerivAt (fun b => G (8 - b)) (dG (8 - b) * -1) b :=
    (hasDerivAt_G (8 - b)).comp b ((hasDerivAt_id b).const_sub 8)
  rwa [mul_neg_one] at h

/-! ## The fan -/

lemma dζ₂ {p b : ℝ} (hp : 0 < p) (hb : b < 0) :
    HasFDerivAt (fun w : ℝ × ℝ => 2 * c₁ * H √(G w.1 / 2 * G (-w.2)))
      ((2 * c₁ * ((max 1 √(G p / 2 * G (-b)))⁻¹ * (dG p / 2 * G (-b) / (2 * √(G p / 2 * G (-b)))))) •
        ContinuousLinearMap.fst ℝ ℝ ℝ + (-(2 * c₁ * ((max 1 √(G p / 2 * G (-b)))⁻¹ *
          (G p / 2 * dG (-b) / (2 * √(G p / 2 * G (-b))))))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, b) := by
  have hP := G_pos hp
  have hR := G_pos (show 0 < -b by linarith)
  have g1 : HasFDerivAt (fun w : ℝ × ℝ => G w.1) (dG p • ContinuousLinearMap.fst ℝ ℝ ℝ) (p, b) :=
    dfst (hasDerivAt_G p)
  have g2 : HasFDerivAt (fun w : ℝ × ℝ => G (-w.2)) (-dG (-b) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, b) :=
    dsnd (f := fun b => G (-b)) (dG_neg b)
  have hX0 : 0 < G p / 2 * G (-b) := by positivity
  have g0 : HasFDerivAt (fun w : ℝ × ℝ => G w.1 / 2) ((dG p / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) (p, b) :=
    dfst (f := fun p => G p / 2) ((hasDerivAt_G p).div_const 2)
  have g3 : HasFDerivAt (fun w : ℝ × ℝ => G w.1 / 2 * G (-w.2)) _ (p, b) := g0.mul g2
  have f0 : HasDerivAt (fun t => H √t) _ (G p / 2 * G (-b)) :=
    (hasDerivAt_H _).comp (G p / 2 * G (-b)) (Real.hasDerivAt_sqrt hX0.ne')
  have f2 : HasFDerivAt (fun w : ℝ × ℝ => H √(G w.1 / 2 * G (-w.2))) _ (p, b) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t => H √t) (p, b) f0 g3
  have f1 := f2.const_mul (2 * c₁)
  rw [dG_H] at f1
  refine f1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp; ring

lemma dl₂ {p b : ℝ} (hp : 0 < p) (hb : b < 0) (κ : ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => (Real.log (G w.1) - Real.log (G (-w.2))) * κ)
      ((dG p / G p * κ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (dG (-b) / G (-b) * κ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, b) := by
  have hP := G_pos hp
  have hR := G_pos (show 0 < -b by linarith)
  have g1 : HasFDerivAt (fun w : ℝ × ℝ => G w.1) (dG p • ContinuousLinearMap.fst ℝ ℝ ℝ) (p, b) :=
    dfst (hasDerivAt_G p)
  have g2 : HasFDerivAt (fun w : ℝ × ℝ => G (-w.2)) (-dG (-b) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, b) :=
    dsnd (f := fun b => G (-b)) (dG_neg b)
  have f2 : HasFDerivAt (fun w : ℝ × ℝ => (Real.log (G w.1) - Real.log (G (-w.2))) * κ) _ (p, b) :=
    ((HasDerivAt.comp_hasFDerivAt (h₂ := Real.log) (p, b) (Real.hasDerivAt_log hP.ne') g1).sub
      (HasDerivAt.comp_hasFDerivAt (h₂ := Real.log) (p, b) (Real.hasDerivAt_log hR.ne') g2)).mul_const κ
  refine f2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp; ring

set_option maxHeartbeats 400000 in
lemma est₂ : ∃ C, ∀ z ∈ K, z.2 < -gg z.1 → Est C z := by
  have hc := one_lt_c₁
  have hlt := log_two_bounds
  set κ := 2 / (3 * Real.log 2) with hκ
  have hκ0 : 0 < κ := by have := hlt.1; positivity
  set E := Real.exp 7 with hE
  have hE1 : 1 ≤ E := one_le_E
  refine ⟨8 * E + 4 * c₁ * E ^ 3 + c₁ * E + E ^ 2 / κ + κ * c₁ * E ^ 2, fun z hz h2 => ?_⟩
  obtain ⟨p, b⟩ := z
  obtain ⟨k1, k2, k3, k4⟩ := hz
  simp only at *
  have hz0 : (p, b) ∈ K := ⟨k1, k2, k3, k4⟩
  have h3 := gg_pos k1
  have hr : 0 < -b := by linarith
  have e1 := ζ_eq₂ k1.le h2.le
  have hz1 := ζ_pos hz0
  simp only at hz1
  have hloc : ∀ᶠ w : ℝ × ℝ in 𝓝 (p, b), 0 < w.1 ∧ w.2 ≤ -gg w.1 := by
    have hg := continuous_gg
    have c1 : IsOpen {w : ℝ × ℝ | 0 < w.1 ∧ w.2 < -gg w.1} := by
      simp only [ofPred_and]
      repeat' apply IsOpen.inter
      all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
    filter_upwards [c1.mem_nhds ⟨k1, h2⟩] with w hw using ⟨hw.1, hw.2.le⟩
  have hP := G_pos k1
  have hR := G_pos hr
  have hX0 : 0 < G p / 2 * G (-b) := by positivity
  have f1 := dζ₂ k1 (by linarith : b < 0)
  have f2 := dl₂ k1 (by linarith : b < 0) κ
  have hRP : G (-b) ≤ G p := G_strictMono.monotone (by linarith)
  have hPR : G p / 2 ≤ G (-b) := by rw [← G_gg]; exact G_strictMono.monotone (by linarith)
  have hpP := le_G p
  have hPE : G p ≤ E := G_le_E (by linarith)
  have hA1 := one_le_dG p
  have hB1 := one_le_dG (-b)
  have hA2 : dG p ≤ E := dG_le_E (by linarith)
  have hB2 : dG (-b) ≤ E := dG_le_E (by linarith)
  have hζ : ζ p b = 2 * c₁ * H √(G p / 2 * G (-b)) := e1
  have hXsq : √(G p / 2 * G (-b)) ^ 2 = G p / 2 * G (-b) := Real.sq_sqrt hX0.le
  have hXpos : 0 < √(G p / 2 * G (-b)) := Real.sqrt_pos.2 hX0
  have hlab := l₂_border k1
  generalize √(G p / 2 * G (-b)) = X at *
  generalize dG p = A at *
  generalize dG (-b) = B at *
  have hloc2 : ∀ w : ℝ × ℝ, l₂ w.1 w.2 = (Real.log (G w.1) - Real.log (G (-w.2))) * κ := fun w => rfl
  generalize G p = P at *
  generalize G (-b) = R at *
  have hX1 : P ≤ 2 * X := by nlinarith
  have hX2 : R ≤ 2 * X := by linarith
  have hX3 : X ≤ E := by nlinarith
  have hm0 : 0 < (max 1 X)⁻¹ := inv_pos.2 (lt_max_of_lt_left one_pos)
  have hm1 : (max 1 X)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  have hm2 : 1 / E ≤ (max 1 X)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (lt_max_of_lt_left one_pos) (max_le hE1 hX3)
  generalize (max 1 X)⁻¹ = m at *
  have hHX := le_H hXpos.le hX3 hE1
  have hHX2 := H_le hXpos.le
  have hE0 : 0 < E := by linarith
  have q1 : 0 < 4 * c₁ * E ^ 3 := by positivity
  have q2 : 0 < c₁ * E := by positivity
  have q3 : 0 < E ^ 2 / κ := by positivity
  have q4 : 0 < κ * c₁ * E ^ 2 := by positivity
  have hc0 : 0 < c₁ := c₁_pos
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  refine ⟨2 * c₁ * (m * (A / 2 * R / (2 * X))), 2 * c₁ * (m * (P / 2 * B / (2 * X))),
    A / P * κ, B / R * κ, ?_, ?_, by positivity, by positivity, by positivity, by field_simp,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine f1.congr_of_eventuallyEq ?_
    · filter_upwards [hloc] with w hw using ζ_eq₂ hw.1.le hw.2
  · refine f2.congr_of_eventuallyEq ?_
    · filter_upwards [hloc] with w hw
      rw [lab_eq₂ hw.1 hw.2, hloc2]
  · have hp4 : p ≤ 4 := by linarith
    calc p ^ 2 ≤ 4 * p := by nlinarith
      _ ≤ 8 * E * (1 * (X / E)) := by field_simp; linarith
      _ ≤ 8 * E * (2 * c₁ * H X) := by gcongr; linarith
      _ ≤ _ := by rw [hζ]; gcongr <;> first | positivity | linarith
  · have : 2 * c₁ * (m * (A / 2 * R / (2 * X))) * (2 * c₁ * (m * (P / 2 * B / (2 * X)))) =
        c₁ * c₁ * (m * m) * (A * B) / 2 := by
      have hh : P * R = 2 * X ^ 2 := by linarith
      field_simp
      linear_combination hh
    rw [this, hζ]
    calc 2 * c₁ * H X ≤ 2 * c₁ * E := by gcongr; linarith
      _ = 4 * c₁ * E ^ 3 * (1 * 1 * (1 / E * (1 / E)) * (1 * 1) / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr; linarith
  · calc 2 * c₁ * (m * (A / 2 * R / (2 * X))) ≤ 2 * c₁ * (1 * (E / 2 * (2 * X) / (2 * X))) := by gcongr
      _ = c₁ * E := by field_simp
      _ ≤ _ := by linarith
  · calc 2 * c₁ * (m * (P / 2 * B / (2 * X))) ≤ 2 * c₁ * (1 * (2 * X / 2 * E / (2 * X))) := by gcongr
      _ = c₁ * E := by field_simp
      _ ≤ _ := by linarith
  · have h5 : A / P * κ * (2 * c₁ * (m * (P / 2 * B / (2 * X)))) = κ * c₁ * m * (A * B) / (2 * X) := by
      field_simp
    rw [h5]
    have h6 : 1 ≤ E ^ 2 / κ * (3 * (κ * 1 * (1 / E) * (1 * 1) / (2 * E))) := by
      field_simp; norm_num
    refine h6.trans ?_
    have := three_le_dΦ hz1
    gcongr
    linarith
  · have h6 : wt (p, b) = p := ite_eq_left (show b < 0 by linarith)
    have h5 : A / P * κ * (2 * c₁ * (m * (P / 2 * B / (2 * X)))) = κ * c₁ * m * (A * B) / (2 * X) := by
      field_simp
    rw [h6, h5]
    calc κ * c₁ * m * (A * B) / (2 * X) * p ≤ κ * c₁ * 1 * (E * E) / (2 * X) * (2 * X) := by
          gcongr; linarith
      _ = κ * c₁ * E ^ 2 := by field_simp
      _ ≤ _ := by linarith

/-! ## The sector `b > 0` -/

lemma dζ₁ (p b : ℝ) : HasFDerivAt (fun w : ℝ × ℝ => T (H (Real.exp (-7) / 2 * G w.1 * G (8 - w.2))))
    ((dT (H (Real.exp (-7) / 2 * G p * G (8 - b))) * ((max 1 (Real.exp (-7) / 2 * G p * G (8 - b)))⁻¹ *
      (Real.exp (-7) / 2 * dG p * G (8 - b)))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-(dT (H (Real.exp (-7) / 2 * G p * G (8 - b))) * ((max 1 (Real.exp (-7) / 2 * G p * G (8 - b)))⁻¹ *
      (Real.exp (-7) / 2 * G p * dG (8 - b))))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, b) := by
  have g1 : HasFDerivAt (fun w : ℝ × ℝ => G w.1) (dG p • ContinuousLinearMap.fst ℝ ℝ ℝ) (p, b) :=
    dfst (hasDerivAt_G p)
  have g2 : HasFDerivAt (fun w : ℝ × ℝ => G (8 - w.2)) (-dG (8 - b) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, b) :=
    dsnd (f := fun b => G (8 - b)) (dG_eight_sub b)
  have g3 : HasFDerivAt (fun w : ℝ × ℝ => Real.exp (-7) / 2 * G w.1 * G (8 - w.2)) _ (p, b) :=
    (g1.const_mul (Real.exp (-7) / 2)).mul g2
  have f1 : HasFDerivAt (fun w : ℝ × ℝ => T (H (Real.exp (-7) / 2 * G w.1 * G (8 - w.2)))) _ (p, b) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t => T (H t)) (p, b)
      ((hasDerivAt_T _).comp (Real.exp (-7) / 2 * G p * G (8 - b)) (hasDerivAt_H _)) g3
  rw [dG_H] at f1
  refine f1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp; ring

lemma dl₁ {p b : ℝ} (hp : 0 < p) (hb : b < 8) (κ : ℝ) : HasFDerivAt (fun w : ℝ × ℝ => 2 / 3 +
      σ (H (Real.exp 7 / 2 * G w.1 * (G (8 - w.2))⁻¹)) * κ)
    ((dσ (H (Real.exp 7 / 2 * G p * (G (8 - b))⁻¹)) * ((max 1 (Real.exp 7 / 2 * G p * (G (8 - b))⁻¹))⁻¹ *
      (Real.exp 7 / 2 * dG p * (G (8 - b))⁻¹)) * κ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (dσ (H (Real.exp 7 / 2 * G p * (G (8 - b))⁻¹)) * ((max 1 (Real.exp 7 / 2 * G p * (G (8 - b))⁻¹))⁻¹ *
      (Real.exp 7 / 2 * G p * (dG (8 - b) * (G (8 - b) ^ 2)⁻¹))) * κ) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) (p, b) := by
  have hQ := G_pos (show 0 < 8 - b by linarith)
  have g1 : HasFDerivAt (fun w : ℝ × ℝ => G w.1) (dG p • ContinuousLinearMap.fst ℝ ℝ ℝ) (p, b) :=
    dfst (hasDerivAt_G p)
  have g2 : HasFDerivAt (fun w : ℝ × ℝ => G (8 - w.2)) (-dG (8 - b) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, b) :=
    dsnd (f := fun b => G (8 - b)) (dG_eight_sub b)
  have g3 : HasFDerivAt (fun w : ℝ × ℝ => (G (8 - w.2))⁻¹) _ (p, b) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t => t⁻¹) (p, b) (hasDerivAt_inv hQ.ne') g2
  have g4 : HasFDerivAt (fun w : ℝ × ℝ => Real.exp 7 / 2 * G w.1 * (G (8 - w.2))⁻¹) _ (p, b) :=
    (g1.const_mul (Real.exp 7 / 2)).mul g3
  have hη := η_pos hp hb
  rw [div_eq_mul_inv _ (G (8 - b))] at hη
  have f0 : HasDerivAt (fun t => σ (H t)) _ (Real.exp 7 / 2 * G p * (G (8 - b))⁻¹) :=
    (hasDerivAt_σ hη).comp (Real.exp 7 / 2 * G p * (G (8 - b))⁻¹) (hasDerivAt_H _)
  have f2 : HasFDerivAt (fun w : ℝ × ℝ => 2 / 3 +
      σ (H (Real.exp 7 / 2 * G w.1 * (G (8 - w.2))⁻¹)) * κ) _ (p, b) :=
    ((HasDerivAt.comp_hasFDerivAt (h₂ := fun t => σ (H t)) (p, b) f0 g4).mul_const κ).const_add (2 / 3)
  rw [dG_H] at f2
  refine f2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp; ring

set_option maxHeartbeats 400000 in
lemma est₁ : ∃ C, ∀ z ∈ K, 0 < z.2 → Est C z := by
  have hc := one_lt_c₁
  have hy := ym_pos
  set E := Real.exp 7 with hE
  have hE1 : 1 ≤ E := one_le_E
  have hEi : Real.exp (-7) = E⁻¹ := Real.exp_neg 7
  refine ⟨2 * E ^ 2 + 4 * c₁ * E ^ 3 + c₁ * E + 6 * ym * E ^ 2 + c₁ * E / ym, fun z hz h2 => ?_⟩
  obtain ⟨p, b⟩ := z
  obtain ⟨k1, k2, k3, k4⟩ := hz
  simp only at *
  have hz0 : (p, b) ∈ K := ⟨k1, k2, k3, k4⟩
  have hz1 := ζ_pos hz0
  simp only at hz1
  have hq0 : 0 < 8 - b := by linarith
  have hloc : ∀ᶠ w : ℝ × ℝ in 𝓝 (p, b), 0 ≤ w.2 := by
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_snd (X := ℝ))).mem_nhds
      h2] with w hw using le_of_lt hw
  have hP := G_pos k1
  have hQ := G_pos hq0
  have hη := η_pos k1 (by linarith : b < 8)
  rw [div_eq_mul_inv _ (G (8 - b))] at hη
  have f1 := dζ₁ p b
  have f2 := dl₁ k1 (by linarith : b < 8) ((3 * ym)⁻¹)
  have hζ : ζ p b = T (H (Real.exp (-7) / 2 * G p * G (8 - b))) := ζ_eq₁ h2.le
  have hpP := le_G p
  have hqQ := le_G (8 - b)
  have hPE : G p ≤ E := G_le_E (by linarith)
  have hQE : G (8 - b) ≤ E := G_le_E (by linarith)
  have hA1 := one_le_dG p
  have hB1 := one_le_dG (8 - b)
  have hA2 : dG p ≤ E := dG_le_E (by linarith)
  have hB2 : dG (8 - b) ≤ E := dG_le_E (by linarith)
  have hE0 : 0 < E := by linarith
  have hc0 : 0 < c₁ := c₁_pos
  rw [hEi] at f1 hζ
  rw [← hE] at f2 hη
  generalize dG p = A at *
  generalize dG (8 - b) = B at *
  have hloc1 : ∀ w : ℝ × ℝ, ζ₁ w.1 w.2 = T (H (E⁻¹ / 2 * G w.1 * G (8 - w.2))) := fun w => by
    rw [ζ₁, hEi]
  have hloc2 : ∀ w : ℝ × ℝ, 2 / 3 + Y₁ w.1 w.2 / (3 * ym) =
      2 / 3 + σ (H (E / 2 * G w.1 * (G (8 - w.2))⁻¹)) * (3 * ym)⁻¹ := fun w => by
    rw [Y₁, div_eq_mul_inv _ (3 * ym), div_eq_mul_inv _ (G (8 - w.2))]
  generalize G p = P at *
  generalize G (8 - b) = Q at *
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hx0 : 0 < E⁻¹ / 2 * P * Q := by positivity
  have hx0' : 0 < E / 2 * P * Q⁻¹ := by positivity
  have hxx : E⁻¹ / 2 * P * Q ≤ E / 2 * P * Q⁻¹ := by
    have : E⁻¹ * Q ≤ E * Q⁻¹ := by
      rw [← div_eq_mul_inv, inv_mul_eq_div, div_le_div_iff₀ hE0 hQ]; nlinarith
    nlinarith
  have hxE : E⁻¹ / 2 * P * Q ≤ E := by
    calc E⁻¹ / 2 * P * Q ≤ E⁻¹ / 2 * E * E := by gcongr
      _ = E / 2 := by field_simp
      _ ≤ E := by linarith
  have hxp : p ^ 2 / (2 * E) ≤ E⁻¹ / 2 * P * Q := by
    have h5 : p * p ≤ P * Q := by gcongr; linarith
    calc p ^ 2 / (2 * E) = E⁻¹ / 2 * (p * p) := by field_simp
      _ ≤ E⁻¹ / 2 * (P * Q) := by gcongr
      _ = _ := by ring
  -- the key inequality between the time and the label
  have hkey : 1 ≤ dΦ (ζ p b) * (dσ (H (E / 2 * P * Q⁻¹)) * ((max 1 (E / 2 * P * Q⁻¹))⁻¹ * (E / 2 * P * Q⁻¹))) ∧
      dσ (H (E / 2 * P * Q⁻¹)) * ((max 1 (E / 2 * P * Q⁻¹))⁻¹ * (E / 2 * P * Q⁻¹)) ≤ 2 := by
    have hvη := H_strictMono.monotone hxx
    rw [← hζ.symm] at *
    generalize E⁻¹ / 2 * P * Q = x at *
    generalize E / 2 * P * Q⁻¹ = x' at *
    have hmax : 0 < max 1 x' := lt_max_of_lt_left one_pos
    by_cases h5 : H x' ≤ 1 / 2
    · have h6 : x' ≤ 1 := by
        by_contra h7
        linarith [one_le_H (not_le.1 h7).le]
      rw [H_of_le h6] at h5 hvη ⊢
      have h7 := log_nonpos_of hx0' h5
      have h8 : 0 < 1 - Real.log (2 * x') := by linarith
      rw [max_eq_left h6, dσ, ite_eq_left h5]
      have h9 : x'⁻¹ * ((1 - Real.log (2 * x')) ^ 2)⁻¹ * (1⁻¹ * x') = ((1 - Real.log (2 * x')) ^ 2)⁻¹ := by
        field_simp
      rw [h9]
      constructor
      · have h10 : T (H x) = 2 * H x := T_of_le (hvη.trans h5)
        have h11 : 0 < H x := H_pos hx0
        have h12 : Real.log (T (H x)) ≤ Real.log (2 * x') := by
          rw [h10]; exact Real.log_le_log (by linarith) (by linarith)
        rw [dΦ, ite_eq_left (by rw [h10]; linarith), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith
      · refine (inv_le_one_of_one_le₀ ?_).trans one_le_two
        nlinarith
    · have h6 : 1 / 2 < x' := by linarith [H_le hx0'.le]
      have h7 : 1 / 2 ≤ (max 1 x')⁻¹ * x' := by
        rw [inv_mul_eq_div, le_div_iff₀ hmax]
        rcases le_total 1 x' with h8 | h8
        · rw [max_eq_right h8]; linarith
        · rw [max_eq_left h8]; linarith
      have h8 : (max 1 x')⁻¹ * x' ≤ 1 := by
        rw [inv_mul_eq_div, div_le_one hmax]; exact le_max_right _ _
      rw [dσ, ite_eq_right h5]
      have h9 := three_le_dΦ (T_pos (H_pos hx0))
      constructor
      · nlinarith
      · linarith
  have ht1 := one_le_dT (H (E⁻¹ / 2 * P * Q))
  have ht2 := dT_le (H (E⁻¹ / 2 * P * Q))
  have hs0 := dσ_pos hη
  have hT1 := (le_T (H_pos hx0).le)
  have hT2 := (T_le (H_pos hx0).le)
  have hH1 := le_H hx0.le hxE hE1
  have hH2 := H_le hx0.le
  have hm0 : 0 < (max 1 (E⁻¹ / 2 * P * Q))⁻¹ := inv_pos.2 (lt_max_of_lt_left one_pos)
  have hm1 : (max 1 (E⁻¹ / 2 * P * Q))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  have hm2 : 1 / E ≤ (max 1 (E⁻¹ / 2 * P * Q))⁻¹ := by
    rw [one_div]; exact inv_anti₀ (lt_max_of_lt_left one_pos) (max_le hE1 hxE)
  have hm0' : 0 < (max 1 (E / 2 * P * Q⁻¹))⁻¹ := inv_pos.2 (lt_max_of_lt_left one_pos)
  rw [← hζ] at hT1 hT2
  generalize (max 1 (E⁻¹ / 2 * P * Q))⁻¹ = m at *
  generalize (max 1 (E / 2 * P * Q⁻¹))⁻¹ = m' at *
  generalize dT (H (E⁻¹ / 2 * P * Q)) = t at *
  generalize dσ (H (E / 2 * P * Q⁻¹)) = s at *
  have ht0 : 0 < t := by linarith
  have q1 : 0 < 4 * c₁ * E ^ 3 := by positivity
  have q2 : 0 < c₁ * E := by positivity
  have q3 : 0 < 6 * ym * E ^ 2 := by positivity
  have q4 : 0 < c₁ * E / ym := by positivity
  have q5 : 0 < 2 * E ^ 2 := by positivity
  have hprod : s * (m' * (E / 2 * A * Q⁻¹)) * (3 * ym)⁻¹ * (t * (m * (E⁻¹ / 2 * P * B))) =
      s * (m' * (E / 2 * P * Q⁻¹)) * (t * m * (E⁻¹ / 2) * (A * B) * (3 * ym)⁻¹) := by ring
  refine ⟨t * (m * (E⁻¹ / 2 * A * Q)), t * (m * (E⁻¹ / 2 * P * B)),
    s * (m' * (E / 2 * A * Q⁻¹)) * (3 * ym)⁻¹, s * (m' * (E / 2 * P * (B * (Q ^ 2)⁻¹))) * (3 * ym)⁻¹,
    ?_, ?_, by positivity, by positivity, by positivity, by field_simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine f1.congr_of_eventuallyEq ?_
    · filter_upwards [hloc] with w hw
      rw [ζ_eq₁ hw, hloc1]
  · refine f2.congr_of_eventuallyEq ?_
    · filter_upwards [hloc] with w hw
      rw [lab_eq₁ hw, hloc2]
  · calc p ^ 2 = 2 * E ^ 2 * (p ^ 2 / (2 * E) / E) := by field_simp
      _ ≤ 2 * E ^ 2 * ζ p b := by
          gcongr
          exact (div_le_div_of_nonneg_right hxp hE0.le).trans (hH1.trans hT1)
      _ ≤ _ := by gcongr; linarith
  · have h5 : t * (m * (E⁻¹ / 2 * A * Q)) * (t * (m * (E⁻¹ / 2 * P * B))) =
        t * t * (m * m) * (A * B) * (E⁻¹ / 2) * (E⁻¹ / 2 * P * Q) := by ring
    rw [h5]
    calc ζ p b ≤ 2 * c₁ * (E⁻¹ / 2 * P * Q) := hT2.trans (by gcongr)
      _ = 4 * c₁ * E ^ 3 * (1 * 1 * (1 / E * (1 / E)) * (1 * 1) * (E⁻¹ / 2) * (E⁻¹ / 2 * P * Q)) := by
          field_simp; norm_num
      _ ≤ _ := by gcongr; linarith
  · calc t * (m * (E⁻¹ / 2 * A * Q)) ≤ 2 * c₁ * (1 * (E⁻¹ / 2 * E * E)) := by gcongr
      _ = c₁ * E := by field_simp
      _ ≤ _ := by linarith
  · calc t * (m * (E⁻¹ / 2 * P * B)) ≤ 2 * c₁ * (1 * (E⁻¹ / 2 * E * E)) := by gcongr
      _ = c₁ * E := by field_simp
      _ ≤ _ := by linarith
  · rw [hprod, ← mul_assoc (dΦ (ζ p b))]
    have h6 : 1 ≤ 6 * ym * E ^ 2 * (1 * (1 * (1 / E) * (E⁻¹ / 2) * (1 * 1) * (3 * ym)⁻¹)) := by
      field_simp; norm_num
    refine h6.trans ?_
    have := dΦ_pos hz1
    gcongr
    · linarith
    · exact hkey.1
  · have h6 : wt (p, b) = 1 := ite_eq_right (show ¬ b < 0 by linarith)
    rw [h6, mul_one, hprod]
    calc s * (m' * (E / 2 * P * Q⁻¹)) * (t * m * (E⁻¹ / 2) * (A * B) * (3 * ym)⁻¹)
        ≤ 2 * (2 * c₁ * 1 * (E⁻¹ / 2) * (E * E) * (3 * ym)⁻¹) := by gcongr; exact hkey.2
      _ = 2 / 3 * (c₁ * E / ym) := by field_simp
      _ ≤ _ := by linarith

end EntropicTime.WeakFail.Low
