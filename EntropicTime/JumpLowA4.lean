module

public import Mathlib
public import EntropicTime.JumpLowA3

/-!
# The density of Theorem 10.7, complements 4: continuity at the middle of the null segment

The density tends to its value at the time `1/2` when the point tends to the middle `(1/2, 1/2)` of the null
segment `Γ`, from the two sides. So, with this value on `Γ`, it is continuous at the middle of `Γ`, where the
entropic time jumps.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump.Low

/-! ### The speed divided by `√r` -/

/-- `fX / √r`. -/
noncomputable def hX (L : ℝ) (z : ℝ × ℝ) : ℝ := √((L - z.2) ^ 5 / (z.1 + fP L z.2))

/-- `fZ / √r`. -/
noncomputable def hZ (L : ℝ) (z : ℝ × ℝ) : ℝ := z.2 ^ 2 * √((L - z.2) / (1 - z.1 + fQ L z.2))

/-- `kT / √r`. -/
noncomputable def hT (L c : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 - fZ L z) * hX L z / (2 * (z.1 + fP L z.2)) + (1 - fX L z) * hZ L z / (2 * (1 - z.1 + fQ L z.2)) +
    (1 - fX L z) * (1 - fZ L z) * (coN L c * (√z.2 * (L - z.2) * L))

/-- `kD √r`. -/
noncomputable def hD (L c : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 - fZ L z) * hX L z / (z.1 + fP L z.2) * (z.2 / 2 + z.1 * (1 - 5 * z.2 / (L - z.2))) +
    (1 - fX L z) * hZ L z / (1 - z.1 + fQ L z.2) *
      (z.2 / 2 - (1 - z.1) * (5 - z.2 / (L - z.2))) +
    √z.2 * ((1 - fX L z) * (1 - fZ L z) * (coN L c * (z.2 * (L - z.2) * (L - 4) +
      2 * (1 - z.1) * (L - z.2) ^ 2 + 2 * z.1 * z.2 ^ 2) - 2 * kap L c * (z.2 * (L - z.2))))

/-- `sp / √r`. -/
noncomputable def hS (L c : ℝ) (z : ℝ × ℝ) : ℝ :=
  2 * amp L c z * hT L c z * (hD L c z / (z.2 * hT L c z + hD L c z))

section
variable {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
include hL hc

omit hc in
lemma fX_hX {z : ℝ × ℝ} (hz : z ∈ strip L) : fX L z = √z.2 * hX L z := by
  rw [fX, hX, ← Real.sqrt_mul hz.2.1.le, fP]
  congr 1; ring

omit hc in
lemma fZ_hZ {z : ℝ × ℝ} (hz : z ∈ strip L) : fZ L z = √z.2 * hZ L z := by
  have h0 := hz.2.1
  have h1 := sub_pos.2 hz.2.2
  have h2 := dQ_pos hz
  have e : fQ L z.2 / (1 - z.1 + fQ L z.2) = (z.2 ^ 2) ^ 2 * (z.2 * ((L - z.2) / (1 - z.1 + fQ L z.2))) := by
    nth_rewrite 1 [fQ]; ring
  rw [fZ, e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul h0.le, hZ]; ring

lemma kT_hT {z : ℝ × ℝ} (hz : z ∈ strip L) : kT L c z = √z.2 * hT L c z := by
  have h0 := hz.2.1
  have e : z.2 * (L - z.2) * L = √z.2 * (√z.2 * (L - z.2) * L) := by
    rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt h0.le]
  unfold kT hT
  linear_combination (1 - fZ L z) / (2 * (z.1 + fP L z.2)) * fX_hX hL hz +
    (1 - fX L z) / (2 * (1 - z.1 + fQ L z.2)) * fZ_hZ hL hz + (1 - fX L z) * (1 - fZ L z) * coN L c * e

lemma kD_hD {z : ℝ × ℝ} (hz : z ∈ strip L) : √z.2 * kD L c z = hD L c z := by
  have h0 := hz.2.1
  have h1 := sub_pos.2 hz.2.2
  have hs : √z.2 * √z.2 = z.2 := Real.mul_self_sqrt h0.le
  have h3 := dP_pos hz
  have h4 := dQ_pos hz
  have e1 : z.2 * (1 / 2 + z.1 * (1 / z.2 - 5 / (L - z.2))) = z.2 / 2 + z.1 * (1 - 5 * z.2 / (L - z.2)) := by
    field_simp
  have e2 : z.2 * (1 / 2 - (1 - z.1) * (5 / z.2 - 1 / (L - z.2))) =
      z.2 / 2 - (1 - z.1) * (5 - z.2 / (L - z.2)) := by field_simp
  unfold kD hD
  rw [← e1, ← e2]
  generalize 1 / 2 + z.1 * (1 / z.2 - 5 / (L - z.2)) = A1
  generalize 1 / 2 - (1 - z.1) * (5 / z.2 - 1 / (L - z.2)) = A2
  linear_combination (1 - fZ L z) / (z.1 + fP L z.2) * A1 * √z.2 * fX_hX hL hz +
    (1 - fX L z) / (1 - z.1 + fQ L z.2) * A2 * √z.2 * fZ_hZ hL hz + ((1 - fZ L z) * hX L z / (z.1 + fP L z.2) * A1 +
    (1 - fX L z) * hZ L z / (1 - z.1 + fQ L z.2) * A2) * hs

lemma sp_hS {z : ℝ × ℝ} (hz : z ∈ strip L) :
    sp (profT L c) (profR L c) z = √z.2 * hS L c z := by
  have h0 := Real.sqrt_pos.2 hz.2.1
  have hs : √z.2 * √z.2 = z.2 := Real.mul_self_sqrt hz.2.1.le
  have hS' : 0 < kT L c z + kD L c z := add_pos (kT_pos hL hc hz) (kD_pos hL hc hz)
  have e : hD L c z / (z.2 * hT L c z + hD L c z) = kD L c z / (kT L c z + kD L c z) := by
    have : z.2 * hT L c z + hD L c z = √z.2 * (kT L c z + kD L c z) := by
      rw [← kD_hD hL hc hz, kT_hT hL hc hz]
      nth_rewrite 1 [← hs]; ring
    rw [this, ← kD_hD hL hc hz, mul_div_mul_left _ _ h0.ne']
  rw [sp_eq z (amp_pos hL hz).ne', hS, e, kT_hT hL hc hz]; ring

/-- `sp / √r` has a positive limit at the middle of the null segment. -/
lemma hS_cont : ContinuousAt (hS L c) (1 / 2, 0) ∧ 0 < hS L c (1 / 2, 0) := by
  have hL0 : 0 < L := by linarith
  have p1 : ((1 / 2 : ℝ), (0 : ℝ)).1 + fP L ((1 / 2 : ℝ), (0 : ℝ)).2 ≠ 0 := by simp [fP]
  have p2 : 1 - ((1 / 2 : ℝ), (0 : ℝ)).1 + fQ L ((1 / 2 : ℝ), (0 : ℝ)).2 ≠ 0 := by simp [fQ]; norm_num
  have p3 : L - ((1 / 2 : ℝ), (0 : ℝ)).2 ≠ 0 := by simpa using hL0.ne'
  have cP : Continuous fun z : ℝ × ℝ => z.1 + fP L z.2 := by unfold fP; fun_prop
  have cQ : Continuous fun z : ℝ × ℝ => 1 - z.1 + fQ L z.2 := by unfold fQ; fun_prop
  have cP' : Continuous fun z : ℝ × ℝ => fP L z.2 := by unfold fP; fun_prop
  have cQ' : Continuous fun z : ℝ × ℝ => fQ L z.2 := by unfold fQ; fun_prop
  have cw : Continuous fun z : ℝ × ℝ => L - z.2 := by fun_prop
  have x1 : ContinuousAt (fX L) (1 / 2, 0) := (cP'.continuousAt.div cP.continuousAt p1).sqrt
  have x2 : ContinuousAt (fZ L) (1 / 2, 0) := (cQ'.continuousAt.div cQ.continuousAt p2).sqrt
  have x3 : ContinuousAt (hX L) (1 / 2, 0) := ((cw.pow 5).continuousAt.div cP.continuousAt p1).sqrt
  have x4 : ContinuousAt (hZ L) (1 / 2, 0) :=
    (continuous_snd.pow 2).continuousAt.mul (cw.continuousAt.div cQ.continuousAt p2).sqrt
  have cs : ContinuousAt (fun z : ℝ × ℝ => √z.2) (1 / 2, 0) := continuous_snd.sqrt.continuousAt
  have o1 : ContinuousAt (fun z => 1 - fX L z) (1 / 2, 0) := continuousAt_const.sub x1
  have o2 : ContinuousAt (fun z => 1 - fZ L z) (1 / 2, 0) := continuousAt_const.sub x2
  have v1 : fX L (1 / 2, 0) = 0 := by simp [fX, fP]
  have v2 : fZ L (1 / 2, 0) = 0 := by simp [fZ, fQ]
  have v3 : 0 < hX L (1 / 2, 0) := by
    unfold hX; refine Real.sqrt_pos.2 (div_pos ?_ ?_) <;> simp [fP]; positivity
  have v4 : hZ L (1 / 2, 0) = 0 := by simp [hZ]
  have cT : ContinuousAt (hT L c) (1 / 2, 0) := by
    refine ((((o2.mul x3).div (continuousAt_const.mul cP.continuousAt) (mul_ne_zero two_ne_zero p1))).add
      ((o1.mul x4).div (continuousAt_const.mul cQ.continuousAt) (mul_ne_zero two_ne_zero p2))).add
      ((o1.mul o2).mul (continuousAt_const.mul ((cs.mul cw.continuousAt).mul continuousAt_const)))
  have cD : ContinuousAt (hD L c) (1 / 2, 0) := by
    have d1 : ContinuousAt (fun z : ℝ × ℝ => z.2 / 2 + z.1 * (1 - 5 * z.2 / (L - z.2))) (1 / 2, 0) :=
      (by fun_prop : Continuous fun z : ℝ × ℝ => z.2 / 2).continuousAt.add
        (continuousAt_fst.mul (continuousAt_const.sub
          ((by fun_prop : Continuous fun z : ℝ × ℝ => 5 * z.2).continuousAt.div cw.continuousAt p3)))
    have d2 : ContinuousAt (fun z : ℝ × ℝ => z.2 / 2 - (1 - z.1) * (5 - z.2 / (L - z.2))) (1 / 2, 0) :=
      (by fun_prop : Continuous fun z : ℝ × ℝ => z.2 / 2).continuousAt.sub
        ((by fun_prop : Continuous fun z : ℝ × ℝ => 1 - z.1).continuousAt.mul (continuousAt_const.sub
          (continuousAt_snd.div cw.continuousAt p3)))
    have d3 : Continuous fun z : ℝ × ℝ => coN L c * (z.2 * (L - z.2) * (L - 4) +
      2 * (1 - z.1) * (L - z.2) ^ 2 + 2 * z.1 * z.2 ^ 2) - 2 * kap L c * (z.2 * (L - z.2)) := by fun_prop
    exact ((((o2.mul x3).div cP.continuousAt p1).mul d1).add
      (((o1.mul x4).div cQ.continuousAt p2).mul d2)).add (cs.mul ((o1.mul o2).mul d3.continuousAt))
  have cN : ContinuousAt (numA L c) (1 / 2, 0) :=
    o1.mul (contDiff_expo (L := L) (c := c)).continuous.continuousAt.rexp
  have vN : 0 < numA L c (1 / 2, 0) + (1 - fZ L (1 / 2, 0)) := by
    unfold numA; rw [v1, v2]; have := Real.exp_pos (expo L c (1 / 2, 0)); linarith
  have cA : ContinuousAt (amp L c) (1 / 2, 0) :=
    ((contDiff_expo (L := L) (c := c)).continuous.continuousAt.rexp).div ((cN.add o2).pow 2) (pow_pos vN 2).ne'
  have vA : 0 < amp L c (1 / 2, 0) := div_pos (Real.exp_pos _) (pow_pos vN 2)
  have vT : hT L c (1 / 2, 0) = hX L (1 / 2, 0) := by
    unfold hT; rw [v1, v2, v4]; simp [fP]
  have vD : hD L c (1 / 2, 0) = hX L (1 / 2, 0) := by
    unfold hD; rw [v1, v2, v4]; simp [fP]
  have vS : ((1 / 2 : ℝ), (0 : ℝ)).2 * hT L c (1 / 2, 0) + hD L c (1 / 2, 0) ≠ 0 := by
    rw [vD]; simpa using v3.ne'
  refine ⟨((continuousAt_const.mul cA).mul cT).mul (cD.div ((continuousAt_snd.mul cT).add cD) vS), ?_⟩
  unfold hS
  rw [vT, vD]
  have : (0 : ℝ) < ((1 / 2 : ℝ), (0 : ℝ)).2 * hX L (1 / 2, 0) + hX L (1 / 2, 0) := by simpa using v3
  positivity

/-- Near the time `1/2` and the null segment, the trajectories and their spreading vary slowly. -/
lemma slow : ∃ C > 0, ∀ R, IsSol L (vel L c) 0 1 R → R 0 ≤ 1 / 20 → ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4),
    |spr L c R (1 / 2) - spr L c R t| ≤ C * |t - 1 / 2| ∧
      |Real.log (R t) - Real.log (R (1 / 2))| ≤ C * |t - 1 / 2| := by
  obtain ⟨C₁, hC₁, H₁⟩ := Near.vel_ge hL hc (δ := 1 / 2) (by norm_num)
  obtain ⟨C₂, hC₂, H₂⟩ := velR_le hL hc
  refine ⟨C₂ * C₁ + C₁, by positivity, fun R hR h0 t ht => ?_⟩
  have hsub : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hh : (1 / 2 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by norm_num
  have hv : ∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4), 0 < R s ∧ |vel L c (s, R s)| ≤ C₁ * R s := fun s hs => by
    have hn := near_sol hL hc hR h0 (hsub hs)
    refine ⟨hn.r_pos, ?_⟩
    rw [abs_of_neg (vel_neg hL hc hn.mem)]
    have := H₁ hn (by linarith [hs.2, hn.small]) (by linarith [hs.1, hn.r_pos])
    linarith
  have a1 := (convex_Icc (1 / 4 : ℝ) (3 / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C₂ * C₁)
    (fun s hs => (hasDeriv_spr hL hc hR (hsub hs)).mono hsub) (fun s hs => by
      obtain ⟨h1, h2⟩ := hv s hs
      have h3 := H₂ (near_sol hL hc hR h0 (hsub hs))
      rw [Real.norm_eq_abs]
      refine le_of_mul_le_mul_left (h3.trans ?_) h1
      calc C₂ * |vel L c (s, R s)| ≤ C₂ * (C₁ * R s) := by gcongr
        _ = _ := by ring) hh ht
  have a2 := (convex_Icc (1 / 4 : ℝ) (3 / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C₁)
    (f := fun s => Real.log (R s)) (f' := fun s => vel L c (s, R s) / R s)
    (fun s hs => ((hR s (hsub hs)).2.log (hv s hs).1.ne').mono hsub) (fun s hs => by
      obtain ⟨h1, h2⟩ := hv s hs
      rw [Real.norm_eq_abs, abs_div, abs_of_pos h1, div_le_iff₀ h1]; exact h2) hh ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at a1 a2
  have hp := abs_nonneg (t - 1 / 2)
  constructor
  · rw [abs_sub_comm]; refine a1.trans ?_; gcongr; linarith
  · refine a2.trans ?_; gcongr; exact le_add_of_nonneg_left (by positivity)

/-- **The density tends to its value at the time `1/2`**, at the middle of the null segment. -/
theorem rat_tendsto {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ R, IsSol L (vel L c) 0 1 R → ∀ t,
    |t - 1 / 2| < δ → R t < δ → |(rat L c R t)⁻¹ - 1| < η := by
  obtain ⟨hcS, hpS⟩ := hS_cont hL hc
  obtain ⟨C, hC, H⟩ := slow hL hc
  obtain ⟨ε, hε, Hε⟩ := barrier_low hL hc (δ := 1 / 20) (by norm_num)
  set s0 := hS L c (1 / 2, 0)
  -- a continuous function of the four quantities
  have hΦ : ContinuousAt (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (w.1.1 + 1 / 2 * w.1.2) * (w.2.1 / w.2.2))
      ((0, 0), (s0, s0)) :=
    (by fun_prop : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (w.1.1 + 1 / 2 * w.1.2)).continuousAt.mul
      ((by fun_prop : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.2.1).continuousAt.div
        (by fun_prop : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.2.2).continuousAt hpS.ne')
  obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.continuousAt_iff.1 hΦ η hη
  obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.continuousAt_iff.1 hcS δ₁ hδ₁
  have hE : 0 < Real.exp (-C) := Real.exp_pos _
  refine ⟨min (min (1 / 4) (δ₁ / C)) (min ε (δ₂ * Real.exp (-C))), by positivity, fun R hR t ht hlt => ?_⟩
  have t1 : |t - 1 / 2| < 1 / 4 := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have t2 : |t - 1 / 2| < δ₁ / C := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have t3 : R t < ε := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have t4 : R t < δ₂ * Real.exp (-C) := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have t5 : |t - 1 / 2| < δ₂ * Real.exp (-C) := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hE1 : Real.exp (-C) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hδE : δ₂ * Real.exp (-C) ≤ δ₂ := mul_le_of_le_one_right hδ₂.le hE1
  rw [abs_lt] at t1
  have htI : t ∈ Icc (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [t1.1], by linarith [t1.2]⟩
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [htI.1], by linarith [htI.2]⟩
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h0 : R 0 ≤ 1 / 20 := by
    by_contra h
    exact absurd (Hε 0 t R le_rfl ht1.1 ht1.2 (hR.mono le_rfl ht1.2) (not_le.1 h).le) (not_le.2 t3)
  obtain ⟨a1, a2⟩ := H R hR h0 t htI
  have r1 := (hR _ hh).1.1
  have r2 := (hR _ ht1).1.1
  have z1 := sol_strip hR ht1
  have z2 := sol_strip hR hh
  have b1 : C * |t - 1 / 2| < δ₁ := by rw [lt_div_iff₀ hC] at t2; linarith
  -- the position at the time `1/2`
  have b2 : R (1 / 2) < δ₂ := by
    have h1 : Real.log (R (1 / 2)) ≤ Real.log (R t) + C := by
      have h2 := (abs_le.1 a2).1
      have h3 : C * |t - 1 / 2| ≤ C * 1 := by gcongr; rw [abs_le]; constructor <;> linarith [t1.1, t1.2]
      linarith
    have h2 := Real.exp_le_exp.2 h1
    rw [Real.exp_add, Real.exp_log r1, Real.exp_log r2] at h2
    calc _ ≤ R t * Real.exp C := h2
      _ < δ₂ * Real.exp (-C) * Real.exp C := by gcongr
      _ = δ₂ := by rw [mul_assoc, ← Real.exp_add]; simp
  have c1 : dist (hS L c (t, R t)) s0 < δ₁ := H₂ (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt (t5.trans_le hδE) ?_
    rw [sub_zero, abs_of_pos r2]; exact t4.trans_le hδE)
  have c2 : dist (hS L c (1 / 2, R (1 / 2))) s0 < δ₁ := H₂ (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt (by simpa using hδ₂) ?_
    rw [sub_zero, abs_of_pos r1]; exact b2)
  have h1 := H₁ (x := ((spr L c R (1 / 2) - spr L c R t, Real.log (R t) - Real.log (R (1 / 2))),
    (hS L c (t, R t), hS L c (1 / 2, R (1 / 2))))) (by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    refine max_lt (max_lt ?_ ?_) (max_lt c1 c2)
    · rw [Real.dist_eq, sub_zero]; exact a1.trans_lt b1
    · rw [Real.dist_eq, sub_zero]; exact a2.trans_lt b1)
  have e1 : (rat L c R t)⁻¹ = Real.exp ((spr L c R (1 / 2) - spr L c R t) +
      1 / 2 * (Real.log (R t) - Real.log (R (1 / 2)))) *
        (hS L c (t, R t) / hS L c (1 / 2, R (1 / 2))) := by
    have e2 : Real.exp (1 / 2 * (Real.log (R t) - Real.log (R (1 / 2)))) = √(R t) / √(R (1 / 2)) := by
      rw [mul_sub, Real.exp_sub, ← Real.exp_log (Real.sqrt_pos.2 r2), ← Real.exp_log (Real.sqrt_pos.2 r1),
        Real.log_sqrt r2.le, Real.log_sqrt r1.le]
      congr 2 <;> ring
    rw [rat_inv, sp_hS hL hc z1, sp_hS hL hc z2, Real.exp_add, e2]
    simp only
    rw [mul_div_mul_comm]; ring
  have e3 : Real.exp ((0 : ℝ) + 1 / 2 * 0) * (s0 / s0) = 1 := by rw [div_self hpS.ne']; simp
  simp only [e3, Real.dist_eq] at h1
  rw [e1]; exact h1

/-- **The density of Theorem 10.7 is continuous at the middle of the null segment**, if its value on the
null segment is its (constant) value at the time `1/2`. -/
theorem continuousAt_middle {x : Fin (1 + 1) → ℝ} (hx : x ∈ nullSeg L) (hx2 : x 0 = 1 / 2) :
    ContinuousWithinAt (rhoJ (jumpData hL hc).toStripData (wn hL hc) (tot hL hc).toReal⁻¹) (slab 1) x := by
  have hJ := jumpData hL hc
  have hw := isWeight hL hc
  have hL0 : 0 < L := by linarith
  have hk := inv_pos.2 (totR_pos hL hc)
  set T := (tot hL hc).toReal⁻¹
  rw [Metric.continuousWithinAt_iff, rhoJ_null hJ hw T hx]
  intro η hη
  obtain ⟨δ, hδ, H⟩ := rat_tendsto hL hc (η := η / T) (by positivity)
  obtain ⟨-, n, hn⟩ := hx
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  refine ⟨δ' / 2, by positivity, fun y hy hd => ?_⟩
  by_cases hyn : y ∈ nullSeg L
  · rw [rhoJ_null hJ hw T hyn, dist_self]; exact hη
  have d0 := (dist_le_pi_dist y x 0).trans_lt hd
  have d1 := (dist_le_pi_dist y x 1).trans_lt hd
  rw [Real.dist_eq, abs_lt] at d0 d1
  obtain ⟨m, hm⟩ := exists_open_strip hL0 hy hyn
  have hz := loc_mem hy hm
  have er : (loc L m y).2 = y 1 - y 0 - m * L := rfl
  have et : (loc L m y).1 = y 0 := rfl
  have ht : |(loc L m y).1 - 1 / 2| < δ := by
    rw [et, ← hx2, abs_lt]
    have := min_le_left δ 1
    constructor <;> linarith [d0.1, d0.2]
  obtain ⟨R, hR, e1, -, e3⟩ := ds_eq hL hc hz
  have e4 : rhoJ hJ.toStripData (wn hL hc) T y = T * (rat L c R (loc L m y).1)⁻¹ :=
    (rhoJ_eq hJ hw T hy hm).trans e3
  have fin : |(rat L c R (loc L m y).1)⁻¹ - 1| < η / T → dist (rhoJ hJ.toStripData (wn hL hc) T y) T < η := by
    intro h
    rw [e4, Real.dist_eq, show T * (rat L c R (loc L m y).1)⁻¹ - T = T * ((rat L c R (loc L m y).1)⁻¹ - 1) by ring,
      abs_mul, abs_of_pos hk]
    rwa [lt_div_iff₀' hk] at h
  -- the point is near one side or near the other
  have k1 : ((n - m : ℤ) : ℝ) * L = (loc L m y).2 - ((y 1 - y 0) - (x 1 - x 0)) := by
    rw [er, hn]; push_cast; ring
  have k2 : (-1 : ℝ) < ((n - m : ℤ) : ℝ) := by
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) hL0.le
    linarith [hz.2.1, d0.1, d0.2, d1.1, d1.2]
  have k3 : ((n - m : ℤ) : ℝ) < 2 := by
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) hL0.le
    linarith [hz.2.2, d0.1, d0.2, d1.1, d1.2]
  have k4 : -1 < n - m := by exact_mod_cast k2
  have k5 : n - m < 2 := by exact_mod_cast k3
  have hδ1 := min_le_left δ 1
  rcases (by omega : n - m = 0 ∨ n - m = 1) with h | h
  · rw [h] at k1
    push_cast at k1
    refine fin (H R hR _ ht ?_)
    rw [e1]; linarith [d0.1, d0.2, d1.1, d1.2]
  · rw [h] at k1
    push_cast at k1
    have h1 := H _ (refl_sol hL hc hR) (1 - (loc L m y).1) (by
      rw [abs_sub_comm] at ht
      rwa [show 1 - (loc L m y).1 - 1 / 2 = 1 / 2 - (loc L m y).1 by ring]) (by
      unfold refl; rw [sub_sub_cancel, e1]; linarith [d0.1, d0.2, d1.1, d1.2])
    rw [rat_refl hL hc hR hz.1] at h1
    exact fin h1

end

end EntropicTime.Jump.Low
