module

public import EntropicTime.Defs
public import Mathlib

/-!
# Pointwise duality, deficit and calibration for the entropic time functional

Minkowski space is `ℝ × V`, with `V` a real inner product space and the quadratic form
`q (a, b) = a ^ 2 - ‖b‖ ^ 2`. The functional is `F p = ½ log (q p)` on future timelike covectors, and
`F p = -∞` elsewhere.

* Part 1: the pointwise duality `F p ≤ p Y - 1 - log |Y|`, its equality case and the infimum over `Y`.
* Part 2: the pointwise deficit identity, with the hyperbolic angle.
* Part 3: the first variation inequality is equivalent to maximality on a convex class, implies
  uniqueness, and controls the integral of `log (cosh θ)`.
* Part 4: a slab of Minkowski space with toric sections: a classical solution of the Euler-Lagrange
  equation is the unique maximizer among isotone functions of class `C¹`, and conversely a maximizer
  with timelike differential solves the equation. Explicit examples show that the statement is not
  empty.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace Pointwise

set_option linter.unusedSectionVars false

namespace EntropicTime

/-! ## Part 1: pointwise duality -/

section Pointwise
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Minkowski scalar product, of signature `(+, -, …, -)`, on vectors or on covectors. -/
def mink (x y : ℝ × V) : ℝ := x.1 * y.1 - ⟪x.2, y.2⟫

/-- The Lorentzian length `|Y| = √(q Y)`. -/
noncomputable def len (Y : ℝ × V) : ℝ := √(q Y)

lemma F_of_timelike {p : ℝ × V} (hp : Timelike p) : F p = ((1 / 2 * log (q p) : ℝ) : EReal) := by
  simp [F, hp]

lemma F_of_not_timelike {p : ℝ × V} (hp : ¬ Timelike p) : F p = ⊥ := by simp [F, hp]

lemma Timelike.causal {p : ℝ × V} (hp : Timelike p) : Causal p := le_of_lt hp

lemma Timelike.fst_pos {p : ℝ × V} (hp : Timelike p) : 0 < p.1 := (norm_nonneg _).trans_lt hp

lemma Timelike.q_pos {p : ℝ × V} (hp : Timelike p) : 0 < q p := by
  have h1 := hp.fst_pos
  have h2 := norm_nonneg p.2
  unfold Timelike at hp
  unfold q
  nlinarith

lemma Causal.fst_nonneg {p : ℝ × V} (hp : Causal p) : 0 ≤ p.1 := (norm_nonneg _).trans hp

lemma Causal.timelike_iff {p : ℝ × V} (hp : Causal p) : Timelike p ↔ 0 < q p := by
  refine ⟨Timelike.q_pos, fun h => ?_⟩
  have h2 := norm_nonneg p.2
  unfold Causal at hp
  unfold q at h
  unfold Timelike
  by_contra hc
  nlinarith

lemma pair_sharp (p p' : ℝ × V) : pair p (sharp p') = mink p p' := by
  simp [pair, sharp, mink, inner_neg_right, sub_eq_add_neg]

lemma mink_self (p : ℝ × V) : mink p p = q p := by
  simp [mink, q, pow_two]

lemma mink_comm (p p' : ℝ × V) : mink p p' = mink p' p := by
  simp [mink, mul_comm, real_inner_comm]

lemma pair_smul_right (p Y : ℝ × V) (c : ℝ) : pair p (c • Y) = c * pair p Y := by
  simp [pair, inner_smul_right]; ring

lemma pair_smul_left (p Y : ℝ × V) (c : ℝ) : pair (c • p) Y = c * pair p Y := by
  simp [pair, inner_smul_left]; ring

lemma pair_add_left (p p' Y : ℝ × V) : pair (p + p') Y = pair p Y + pair p' Y := by
  simp [pair, inner_add_left]; ring

lemma pair_A (p p' : ℝ × V) : pair p' (A p) = mink p p' / q p := by
  rw [A, pair_smul_right, pair_sharp, mink_comm]; ring

lemma pair_A_self {p : ℝ × V} (hp : Timelike p) : pair p (A p) = 1 := by
  rw [pair_A, mink_self, div_self hp.q_pos.ne']

lemma q_smul (c : ℝ) (p : ℝ × V) : q (c • p) = c ^ 2 * q p := by
  simp [q, norm_smul, mul_pow]; ring

lemma q_sharp (p : ℝ × V) : q (sharp p) = q p := by simp [q, sharp]

lemma q_A {p : ℝ × V} (hp : Timelike p) : q (A p) = (q p)⁻¹ := by
  have := hp.q_pos.ne'
  rw [A, q_smul, q_sharp]; field_simp

lemma timelike_A {p : ℝ × V} (hp : Timelike p) : Timelike (A p) := by
  have h := inv_pos.2 hp.q_pos
  simp only [Timelike, A, sharp, Prod.smul_mk, norm_smul, norm_neg, smul_eq_mul, Real.norm_eq_abs,
    abs_of_pos h]
  exact mul_lt_mul_of_pos_left hp h

lemma log_len {Y : ℝ × V} (hY : Timelike Y) : log (len Y) = 1 / 2 * log (q Y) := by
  rw [len, Real.log_sqrt hY.q_pos.le]; ring

lemma len_pos {Y : ℝ × V} (hY : Timelike Y) : 0 < len Y := Real.sqrt_pos.2 hY.q_pos

lemma len_A {p : ℝ × V} (hp : Timelike p) : len (A p) = (len p)⁻¹ := by
  rw [len, q_A hp, Real.sqrt_inv, len]

lemma A_injective {p p' : ℝ × V} (hp : Timelike p) (hp' : Timelike p') (h : A p = A p') :
    p = p' := by
  have h1 : q p = q p' := by
    have := congrArg q h
    rwa [q_A hp, q_A hp', inv_inj] at this
  have h2 : (q p)⁻¹ ≠ 0 := (inv_pos.2 hp.q_pos).ne'
  rw [A, A, ← h1] at h
  have h3 := smul_right_injective (ℝ × V) h2 h
  simp only [sharp, Prod.mk.injEq, neg_inj] at h3
  exact Prod.ext h3.1 h3.2

/-- A causal covector is non-negative on causal vectors. -/
lemma pair_nonneg {p Y : ℝ × V} (hp : Causal p) (hY : Causal Y) : 0 ≤ pair p Y := by
  have h1 := neg_le_of_abs_le (abs_real_inner_le_norm p.2 Y.2)
  have h2 : ‖p.2‖ * ‖Y.2‖ ≤ p.1 * Y.1 :=
    mul_le_mul hp hY (norm_nonneg _) hp.fst_nonneg
  unfold pair; linarith

/-- **Reverse Cauchy-Schwarz inequality**, as a value of a covector on a vector. -/
theorem reverse_cauchySchwarz {p Y : ℝ × V} (hp : Causal p) (hY : Causal Y) :
    len p * len Y ≤ pair p Y := by
  rw [len, len, ← Real.sqrt_mul (by
    have := norm_nonneg p.2
    unfold Causal at hp; unfold q; nlinarith)]
  refine Real.sqrt_le_iff.2 ⟨pair_nonneg hp hY, ?_⟩
  have h1 := neg_le_of_abs_le (abs_real_inner_le_norm p.2 Y.2)
  have h2 : ‖p.2‖ * ‖Y.2‖ ≤ p.1 * Y.1 :=
    mul_le_mul hp hY (norm_nonneg _) hp.fst_nonneg
  have h3 : (p.1 * Y.1 - ‖p.2‖ * ‖Y.2‖) ^ 2 ≤ pair p Y ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by unfold pair; linarith) 2
  refine le_trans ?_ h3
  unfold q
  nlinarith [sq_nonneg (p.1 * ‖Y.2‖ - ‖p.2‖ * Y.1)]

/-- A non-spacelike vector on which a timelike covector vanishes is zero. -/
lemma eq_zero_of_pair_eq_zero {p W : ℝ × V} (hp : Timelike p) (h : pair p W = 0) (hq : 0 ≤ q W) :
    W = 0 := by
  have h1 := abs_real_inner_le_norm p.2 W.2
  have h0 := hp.fst_pos
  have h2 : p.1 * |W.1| ≤ ‖p.2‖ * ‖W.2‖ := by
    rw [← abs_of_pos h0, ← abs_mul, show p.1 * W.1 = -⟪p.2, W.2⟫ by unfold pair at h; linarith,
      abs_neg]
    exact h1
  have h3 : ‖W.2‖ ≤ |W.1| := by
    rw [← abs_of_nonneg (norm_nonneg W.2)]
    exact sq_le_sq.1 (by unfold q at hq; linarith)
  have h4 : ‖p.2‖ * ‖W.2‖ ≤ ‖p.2‖ * |W.1| := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  have h5 : |W.1| = 0 := by
    by_contra hne
    have := lt_of_le_of_ne (abs_nonneg W.1) (Ne.symm hne)
    unfold Timelike at hp
    nlinarith
  have h6 : W.2 = 0 := by
    rw [h5] at h3
    exact norm_eq_zero.1 (le_antisymm h3 (norm_nonneg _))
  exact Prod.ext (abs_eq_zero.1 h5) h6

lemma q_sub (x y : ℝ × V) : q (x - y) = q x - 2 * mink x y + q y := by
  simp only [q, mink, Prod.fst_sub, Prod.snd_sub, norm_sub_sq_real]; ring

/-- The equality case of the pointwise duality, in terms of real numbers. -/
lemma eq_A_iff {p Y : ℝ × V} (hp : Timelike p) (hY : Timelike Y) :
    pair p Y = 1 ∧ q p * q Y = 1 ↔ Y = A p := by
  constructor
  · rintro ⟨h1, h2⟩
    have h0 := hp.q_pos.ne'
    have h3 : q (Y - A p) = 0 := by
      have h4 : mink Y (A p) = (q p)⁻¹ := by
        have : mink Y (A p) = (q p)⁻¹ * pair p Y := by
          simp [mink, A, sharp, pair, inner_smul_right, real_inner_comm]; ring
        rw [this, h1, mul_one]
      rw [q_sub, h4, q_A hp, eq_inv_of_mul_eq_one_right h2]; ring
    have h5 : pair p (Y - A p) = 0 := by
      have : pair p (Y - A p) = pair p Y - pair p (A p) := by
        simp [pair, inner_sub_right]; ring
      rw [this, h1, pair_A_self hp, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_pair_eq_zero hp h5 h3.ge)
  · rintro rfl
    exact ⟨pair_A_self hp, by rw [q_A hp, mul_inv_cancel₀ hp.q_pos.ne']⟩

/-- **Pointwise duality for timelike covectors**, with real values. -/
theorem log_q_le {p Y : ℝ × V} (hp : Timelike p) (hY : Timelike Y) :
    1 / 2 * log (q p) ≤ pair p Y - 1 - log (len Y) := by
  have h1 := reverse_cauchySchwarz hp.causal hY.causal
  have h2 : 0 < len p * len Y := mul_pos (len_pos hp) (len_pos hY)
  have h3 := Real.log_le_sub_one_of_pos (h2.trans_le h1)
  have h4 := Real.log_le_log h2 h1
  rw [Real.log_mul (len_pos hp).ne' (len_pos hY).ne', log_len hp] at h4
  linarith

/-- The equality case of the pointwise duality for timelike covectors, with real values. -/
theorem log_q_eq_iff {p Y : ℝ × V} (hp : Timelike p) (hY : Timelike Y) :
    1 / 2 * log (q p) = pair p Y - 1 - log (len Y) ↔ Y = A p := by
  rw [← eq_A_iff hp hY]
  have h1 := reverse_cauchySchwarz hp.causal hY.causal
  have h2 : 0 < len p * len Y := mul_pos (len_pos hp) (len_pos hY)
  have h4 := Real.log_le_log h2 h1
  rw [Real.log_mul (len_pos hp).ne' (len_pos hY).ne', log_len hp] at h4
  constructor
  · intro h
    have h5 : pair p Y = 1 := by
      by_contra hne
      have := Real.log_lt_sub_one_of_pos (h2.trans_le h1) hne
      linarith
    refine ⟨h5, ?_⟩
    rw [h5, log_len hY] at h
    have : log (q p * q Y) = 0 := by
      rw [Real.log_mul hp.q_pos.ne' hY.q_pos.ne']; linarith
    exact Real.eq_one_of_pos_of_log_eq_zero (mul_pos hp.q_pos hY.q_pos) this
  · rintro ⟨h5, h6⟩
    have := congrArg log h6
    rw [Real.log_mul hp.q_pos.ne' hY.q_pos.ne', Real.log_one] at this
    rw [h5, log_len hY]; linarith

/-- **Pointwise duality** ((2.2)). For `p` in the closed future cone and `Y` future timelike,
`F p ≤ p Y - 1 - log |Y|`, with equality if and only if `p` is timelike and `Y = A p`. -/
theorem pointwise_duality {p Y : ℝ × V} (_hp : Causal p) (hY : Timelike Y) :
    F p ≤ ((pair p Y - 1 - log (len Y) : ℝ) : EReal) ∧
      (F p = ((pair p Y - 1 - log (len Y) : ℝ) : EReal) ↔ Timelike p ∧ Y = A p) := by
  by_cases h : Timelike p
  · rw [F_of_timelike h, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff, log_q_eq_iff h hY]
    exact ⟨log_q_le h hY, by simp [h]⟩
  · rw [F_of_not_timelike h]
    exact ⟨bot_le, by simp only [h, false_and, iff_false]; exact (EReal.coe_ne_bot _).symm⟩

/-- On the boundary of the cone, the right side of the duality is unbounded below. -/
theorem unbounded_below_of_boundary {p : ℝ × V} (hp : Causal p) (hb : ¬ Timelike p) (M : ℝ) :
    ∃ Y : ℝ × V, Timelike Y ∧ pair p Y - 1 - log (len Y) < M := by
  have hn : ‖p.2‖ = p.1 := le_antisymm hp (not_lt.1 hb)
  rcases hp.fst_nonneg.eq_or_lt with h0 | h0
  · -- `p = 0`
    have h2 : p.2 = 0 := norm_eq_zero.1 (hn.trans h0.symm)
    refine ⟨(exp (-M), 0), by simp [Timelike, exp_pos], ?_⟩
    have : len ((exp (-M), 0) : ℝ × V) = exp (-M) := by
      simp [len, q, Real.sqrt_sq (exp_pos _).le]
    rw [this, Real.log_exp]
    simp [pair, h2, ← h0]
  · -- `p` is null
    have key : ∀ s : ℝ, 0 ≤ s → ∃ Y : ℝ × V, Timelike Y ∧
        pair p Y - 1 - log (len Y) ≤ p.1 - 1 - s / 2 := by
      intro s hs
      let n : V := (p.1)⁻¹ • p.2
      have hnn : ‖n‖ = 1 := by
        rw [norm_smul, hn, Real.norm_eq_abs, abs_inv, abs_of_pos h0, inv_mul_cancel₀ h0.ne']
      let Y : ℝ × V := exp (s / 2) • (cosh s, -(sinh s) • n)
      have hc : |sinh s| < cosh s := by
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.2 hs)]; exact Real.sinh_lt_cosh s
      have hY : Timelike Y := by
        simp only [Timelike, Y, Prod.smul_mk, norm_smul, hnn, smul_eq_mul, Real.norm_eq_abs,
          abs_neg, mul_one, abs_of_pos (exp_pos _)]
        exact mul_lt_mul_of_pos_left hc (exp_pos _)
      have hq : q Y = exp s := by
        have h1 : q ((cosh s, -(sinh s) • n) : ℝ × V) = 1 := by
          simp only [q, norm_smul, hnn, mul_one, Real.norm_eq_abs, abs_neg, sq_abs]
          linarith [Real.cosh_sq s]
        rw [show Y = exp (s / 2) • (cosh s, -(sinh s) • n) from rfl, q_smul, h1, mul_one,
          ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      have hp2 : pair p Y = p.1 * exp (-(s / 2)) := by
        have h1 : pair p ((cosh s, -(sinh s) • n) : ℝ × V) = p.1 * exp (-s) := by
          simp only [pair, n, inner_smul_right, real_inner_self_eq_norm_sq, hn, ← Real.cosh_sub_sinh]
          field_simp
          ring
        rw [show Y = exp (s / 2) • (cosh s, -(sinh s) • n) from rfl, pair_smul_right, h1,
          show -(s / 2) = s / 2 + -s by ring, Real.exp_add]
        ring
      refine ⟨Y, hY, ?_⟩
      rw [hp2, log_len hY, hq, Real.log_exp]
      have : exp (-(s / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
    obtain ⟨Y, hY, h⟩ := key (2 * (|p.1 - M| + 0)) (by positivity)
    exact ⟨Y, hY, by linarith [le_abs_self (p.1 - M)]⟩

/-- **The infimum in the pointwise duality** ((2.2)): for every `p` in the closed future
cone, `inf_Y (p Y - 1 - log |Y|) = F p`, the infimum over future timelike `Y`. The value is `-∞`
if `p` is null or zero. -/
theorem iInf_duality {p : ℝ × V} (hp : Causal p) :
    ⨅ Y : {Y : ℝ × V // Timelike Y}, ((pair p Y - 1 - log (len (Y : ℝ × V)) : ℝ) : EReal) = F p := by
  refine le_antisymm ?_ (le_iInf fun Y => (pointwise_duality hp Y.2).1)
  by_cases h : Timelike p
  · refine (iInf_le _ ⟨A p, timelike_A h⟩).trans ?_
    exact (((pointwise_duality hp (timelike_A h)).2).2 ⟨h, rfl⟩).ge
  · rw [F_of_not_timelike h, le_bot_iff]
    refine (EReal.eq_bot_iff_forall_lt _).2 fun M => ?_
    obtain ⟨Y, hY, hlt⟩ := unbounded_below_of_boundary hp h M
    exact iInf_lt_iff.2 ⟨⟨Y, hY⟩, EReal.coe_lt_coe_iff.2 hlt⟩

/-! ## Part 2: the pointwise deficit identity -/

/-- The hyperbolic cosine of the angle of two future timelike covectors, `⟨p, p'⟩ / (|p| |p'|)`. -/
noncomputable def coshAngle (p p' : ℝ × V) : ℝ := mink p p' / (len p * len p')

/-- The hyperbolic angle `θ ≥ 0` of two future timelike covectors. -/
noncomputable def angle (p p' : ℝ × V) : ℝ := arcosh (coshAngle p p')

lemma one_le_coshAngle {p p' : ℝ × V} (hp : Timelike p) (hp' : Timelike p') :
    1 ≤ coshAngle p p' := by
  rw [coshAngle, one_le_div (mul_pos (len_pos hp) (len_pos hp')), ← pair_sharp]
  have h := reverse_cauchySchwarz (Y := sharp p') hp.causal (by
    simpa [Causal, sharp] using hp'.causal)
  rwa [len, len, q_sharp] at h

/-- The angle is well defined: its hyperbolic cosine is `⟨p, p'⟩ / (|p| |p'|)`. -/
theorem cosh_angle {p p' : ℝ × V} (hp : Timelike p) (hp' : Timelike p') :
    cosh (angle p p') = mink p p' / (len p * len p') :=
  Real.cosh_arcosh (one_le_coshAngle hp hp')

/-- `ln (cosh θ) ≥ 0`. -/
lemma log_cosh_nonneg (x : ℝ) : 0 ≤ log (cosh x) := Real.log_nonneg (Real.one_le_cosh x)

/-- The function `φ z = z - 1 - log z`, non-negative for `z > 0` and zero only at `z = 1`. -/
noncomputable def φ (z : ℝ) : ℝ := z - 1 - log z

lemma φ_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ φ z := by
  have := Real.log_le_sub_one_of_pos hz; unfold φ; linarith

lemma φ_eq_zero_iff {z : ℝ} (hz : 0 < z) : φ z = 0 ↔ z = 1 := by
  constructor
  · intro h
    by_contra hne
    have := Real.log_lt_sub_one_of_pos hz hne
    unfold φ at h; linarith
  · rintro rfl; simp [φ]

lemma pair_A_pos {p p' : ℝ × V} (hp : Timelike p) (hp' : Timelike p') : 0 < pair p' (A p) :=
  lt_of_lt_of_le (mul_pos (len_pos hp') (len_pos (timelike_A hp)))
    (reverse_cauchySchwarz hp'.causal (timelike_A hp).causal)

/-- **The logarithmic identity** (proof of Theorem 7.11): with `z = p' (A p)`,
`log z = F p' - F p + log (cosh θ)`. -/
theorem log_pair_A {p p' : ℝ × V} (hp : Timelike p) (hp' : Timelike p') :
    log (pair p' (A p)) =
      1 / 2 * log (q p') - 1 / 2 * log (q p) + log (cosh (angle p p')) := by
  have h1 := len_pos hp
  have h2 := len_pos hp'
  have h3 : pair p' (A p) = cosh (angle p p') * (len p' / len p) := by
    rw [cosh_angle hp hp', pair_A, show q p = len p * len p from
      (Real.mul_self_sqrt hp.q_pos.le).symm]
    field_simp
  rw [h3, Real.log_mul (Real.cosh_pos _).ne' (div_pos h2 h1).ne', Real.log_div h2.ne' h1.ne',
    log_len hp, log_len hp']
  ring

/-- **Pointwise deficit identity.** For future timelike covectors `p`, `p'`,
`p' (A p) - 1 - (F p' - F p) = φ (p' (A p)) + log (cosh θ)` with `φ z = z - 1 - log z`: the deficit in
the pointwise duality is the sum of a term of scale and a term of direction, both `≥ 0`. -/
theorem pointwise_deficit {p p' : ℝ × V} (hp : Timelike p) (hp' : Timelike p') :
    pair p' (A p) - 1 - (1 / 2 * log (q p') - 1 / 2 * log (q p)) =
      φ (pair p' (A p)) + log (cosh (angle p p')) := by
  rw [φ, log_pair_A hp hp']; ring

/-- The deficit vanishes only at `p' = p`. -/
theorem deficit_eq_zero_iff {p p' : ℝ × V} (hp : Timelike p) (hp' : Timelike p') :
    φ (pair p' (A p)) + log (cosh (angle p p')) = 0 ↔ p' = p := by
  rw [← pointwise_deficit hp hp']
  have h := log_q_eq_iff hp' (timelike_A hp)
  rw [log_len (timelike_A hp), q_A hp, Real.log_inv] at h
  constructor
  · intro h0
    exact (A_injective hp hp' (h.1 (by linarith))).symm
  · rintro rfl
    linarith [h.2 rfl]

lemma q_add (x y : ℝ × V) : q (x + y) = q x + 2 * mink x y + q y := by
  simp only [q, mink, Prod.fst_add, Prod.snd_add, norm_add_sq_real]; ring

lemma mink_smul_right (x y : ℝ × V) (c : ℝ) : mink x (c • y) = c * mink x y := by
  simp [mink, inner_smul_right]; ring

/-- `A p` is the differential of `F` at `p`: the derivative of `F` in the direction `w` is
`w (A p)`. -/
theorem hasDerivAt_F {p : ℝ × V} (hp : Timelike p) (w : ℝ × V) :
    HasDerivAt (fun t : ℝ => 1 / 2 * log (q (p + t • w))) (pair w (A p)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => q p + 2 * (t * mink p w) + t ^ 2 * q w)
      (2 * (1 * mink p w) + (2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1 * q w) 0 := by
    have ha := ((hasDerivAt_id (0 : ℝ)).mul_const (mink p w)).const_mul 2
    have hb := ((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const (q w)
    exact (ha.const_add (q p)).add hb
  have h2 : (fun t : ℝ => 1 / 2 * log (q (p + t • w))) =
      fun t : ℝ => 1 / 2 * log (q p + 2 * (t * mink p w) + t ^ 2 * q w) := by
    funext t
    rw [q_add, mink_smul_right, q_smul]
  rw [h2]
  have h3 := (h1.log (by simpa using hp.q_pos.ne')).const_mul (1 / 2)
  convert h3 using 1
  rw [pair_A]
  simp
  ring

lemma mink_nonneg {p w : ℝ × V} (hp : Causal p) (hw : Causal w) : 0 ≤ mink p w := by
  rw [← pair_sharp]
  exact pair_nonneg hp (by simpa [Causal, sharp] using hw)

lemma Causal.q_nonneg {p : ℝ × V} (hp : Causal p) : 0 ≤ q p := by
  have := norm_nonneg p.2
  unfold Causal at hp; unfold q; nlinarith

/-- The convex combination of a timelike and a causal covector: it is timelike, and `F` decreases
at most by `log (1 - t)`. -/
lemma combo_lower {p p' : ℝ × V} (hp : Timelike p) (hp' : Causal p') {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t < 1) : Timelike ((1 - t) • p + t • p') ∧
      1 / 2 * log (q p) + log (1 - t) ≤ 1 / 2 * log (q ((1 - t) • p + t • p')) := by
  have ht : 0 < 1 - t := by linarith
  have hw : Causal (t • p') := by
    simp only [Causal, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0,
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hp' h0
  have hP : Timelike ((1 - t) • p) := by
    simp only [Timelike, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      smul_eq_mul]
    exact mul_lt_mul_of_pos_left hp ht
  constructor
  · unfold Timelike at hP ⊢
    unfold Causal at hw
    rw [Prod.fst_add, Prod.snd_add]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · have h2 : (1 - t) ^ 2 * q p ≤ q ((1 - t) • p + t • p') := by
      rw [q_add, q_smul]
      linarith [mink_nonneg hP.causal hw, hw.q_nonneg]
    have h3 : 0 < (1 - t) ^ 2 := by positivity
    have h4 := Real.log_le_log (mul_pos h3 hp.q_pos) h2
    rw [Real.log_mul h3.ne' hp.q_pos.ne', Real.log_pow] at h4
    push_cast at h4
    linarith

end Pointwise

/-! ## Part 3: calibration, uniqueness and first variation -/

section Global
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The integral `∫ p' (A p) dμ` of the first variation, as an element of `[0, ∞]` (the integrand is
non-negative when `p` is timelike and `p'` is causal). -/
noncomputable def firstVar (μ : Measure Ω) (p p' : Ω → ℝ × V) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (pair (p' x) (A (p x))) ∂μ

lemma continuous_q : Continuous (q : ℝ × V → ℝ) := by unfold q; fun_prop

lemma aesm_q {p : Ω → ℝ × V} (hp : AEStronglyMeasurable p μ) :
    AEMeasurable (fun x => q (p x)) μ := (continuous_q.comp_aestronglyMeasurable hp).aemeasurable

lemma aem_logq {p : Ω → ℝ × V} (hp : AEStronglyMeasurable p μ) :
    AEMeasurable (fun x => 1 / 2 * log (q (p x))) μ :=
  (Real.measurable_log.comp_aemeasurable (aesm_q hp)).const_mul _

lemma aem_mink {p p' : Ω → ℝ × V} (hp : AEStronglyMeasurable p μ)
    (hp' : AEStronglyMeasurable p' μ) : AEMeasurable (fun x => mink (p x) (p' x)) μ := by
  have h : Continuous fun z : (ℝ × V) × (ℝ × V) => mink z.1 z.2 := by unfold mink; fun_prop
  exact (h.comp_aestronglyMeasurable (hp.prodMk hp')).aemeasurable

lemma aem_pair_A {p p' : Ω → ℝ × V} (hp : AEStronglyMeasurable p μ)
    (hp' : AEStronglyMeasurable p' μ) : AEMeasurable (fun x => pair (p' x) (A (p x))) μ := by
  simp only [pair_A]
  exact (aem_mink hp hp').div (aesm_q hp)

lemma aem_F {p : Ω → ℝ × V} (hp : AEStronglyMeasurable p μ) :
    AEMeasurable (fun x => F (p x)) μ := by
  classical
  refine ⟨fun x => F (hp.mk p x), ?_, hp.ae_eq_mk.mono fun x hx => by simp only [hx]⟩
  have hm := hp.stronglyMeasurable_mk
  have h1 : MeasurableSet {x | Timelike (hp.mk p x)} :=
    measurableSet_lt (continuous_snd.norm.comp_stronglyMeasurable hm).measurable
      (continuous_fst.comp_stronglyMeasurable hm).measurable
  have h2 : Measurable fun x => ((1 / 2 * log (q (hp.mk p x)) : ℝ) : EReal) :=
    ((Real.measurable_log.comp
      (continuous_q.comp_stronglyMeasurable hm).measurable).const_mul _).coe_real_ereal
  unfold F
  exact Measurable.ite h1 h2 measurable_const

/-- For a timelike field with `log (q p)` integrable, the entropy is the usual integral. -/
theorem entropy_eq_integral {p : Ω → ℝ × V} (hp : ∀ᵐ x ∂μ, Timelike (p x))
    (hi : Integrable (fun x => 1 / 2 * log (q (p x))) μ) :
    entropy μ p = ((∫ x, 1 / 2 * log (q (p x)) ∂μ : ℝ) : EReal) := by
  have h1 : ∫⁻ x, (F (p x)).toENNReal ∂μ = ∫⁻ x, ENNReal.ofReal (1 / 2 * log (q (p x))) ∂μ :=
    lintegral_congr_ae (hp.mono fun x hx => by
      simp only [F_of_timelike hx, EReal.real_coe_toENNReal])
  have h2 : ∫⁻ x, (-F (p x)).toENNReal ∂μ =
      ∫⁻ x, ENNReal.ofReal (-(1 / 2 * log (q (p x)))) ∂μ :=
    lintegral_congr_ae (hp.mono fun x hx => by
      simp only [F_of_timelike hx, ← EReal.coe_neg, EReal.real_coe_toENNReal])
  have h3 : ∫⁻ x, ENNReal.ofReal (1 / 2 * log (q (p x))) ∂μ ≠ ⊤ :=
    (hi.lintegral_lt_top).ne
  have h4 : ∫⁻ x, ENNReal.ofReal (-(1 / 2 * log (q (p x)))) ∂μ ≠ ⊤ :=
    (hi.neg.lintegral_lt_top).ne
  rw [entropy, eintegral, h1, h2, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    EReal.coe_sub, EReal.coe_ennreal_toReal h3, EReal.coe_ennreal_toReal h4]

lemma integrable_of_parts {p : Ω → ℝ × V} (hpm : AEStronglyMeasurable p μ)
    (hpos : ∫⁻ x, (F (p x)).toENNReal ∂μ ≠ ⊤) (hneg : ∫⁻ x, (-F (p x)).toENNReal ∂μ ≠ ⊤) :
    (∀ᵐ x ∂μ, Timelike (p x)) ∧ Integrable (fun x => 1 / 2 * log (q (p x))) μ := by
  have hT : ∀ᵐ x ∂μ, Timelike (p x) := by
    filter_upwards [ae_lt_top' (aem_F hpm).neg.ereal_toENNReal hneg] with x hx
    by_contra hc
    simp [F_of_not_timelike hc] at hx
  refine ⟨hT, (aem_logq hpm).aestronglyMeasurable, ?_⟩
  have h1 : ∀ᵐ x ∂μ, ‖1 / 2 * log (q (p x))‖ₑ =
      (F (p x)).toENNReal + (-F (p x)).toENNReal := by
    filter_upwards [hT] with x hx
    simp only [F_of_timelike hx, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    rw [Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 (1 / 2 * log (q (p x))) with h0 | h0
    · rw [abs_of_nonneg h0, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h0), add_zero]
    · rw [abs_of_nonpos h0, ENNReal.ofReal_of_nonpos h0, zero_add]
  rw [HasFiniteIntegral, lintegral_congr_ae h1,
    lintegral_add_left' (aem_F hpm).ereal_toENNReal]
  exact ENNReal.add_lt_top.2 ⟨hpos.lt_top, hneg.lt_top⟩

/-- A field whose positive part is integrable and whose entropy is not `-∞` is timelike almost
everywhere, with `log (q p)` integrable. -/
theorem of_entropy_ne_bot {p : Ω → ℝ × V} (hpm : AEStronglyMeasurable p μ)
    (hpos : ∫⁻ x, (F (p x)).toENNReal ∂μ ≠ ⊤) (h : entropy μ p ≠ ⊥) :
    (∀ᵐ x ∂μ, Timelike (p x)) ∧ Integrable (fun x => 1 / 2 * log (q (p x))) μ := by
  have hneg : ∫⁻ x, (-F (p x)).toENNReal ∂μ ≠ ⊤ := by
    intro htop
    apply h
    rw [entropy, eintegral, htop]
    simp
  exact integrable_of_parts hpm hpos hneg

lemma pair_nonneg_ae {p p' : Ω → ℝ × V} (hp : ∀ᵐ x ∂μ, Timelike (p x))
    (hc : ∀ᵐ x ∂μ, Causal (p' x)) : ∀ᵐ x ∂μ, 0 ≤ pair (p' x) (A (p x)) := by
  filter_upwards [hp, hc] with x h1 h2
  exact pair_nonneg h2 (timelike_A h1).causal

lemma integrable_pair {p p' : Ω → ℝ × V} (hpm : AEStronglyMeasurable p μ)
    (hpm' : AEStronglyMeasurable p' μ) (hp : ∀ᵐ x ∂μ, Timelike (p x))
    (hc : ∀ᵐ x ∂μ, Causal (p' x)) (hv : firstVar μ p p' ≠ ⊤) :
    Integrable (fun x => pair (p' x) (A (p x))) μ := by
  refine ⟨(aem_pair_A hpm hpm').aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (pair_nonneg_ae hp hc)]
  exact hv.lt_top

lemma ofReal_integral_pair {p p' : Ω → ℝ × V} (hpm : AEStronglyMeasurable p μ)
    (hpm' : AEStronglyMeasurable p' μ) (hp : ∀ᵐ x ∂μ, Timelike (p x))
    (hc : ∀ᵐ x ∂μ, Causal (p' x)) (hv : firstVar μ p p' ≠ ⊤) :
    ENNReal.ofReal (∫ x, pair (p' x) (A (p x)) ∂μ) = firstVar μ p p' :=
  ofReal_integral_eq_lintegral_ofReal (integrable_pair hpm hpm' hp hc hv) (pair_nonneg_ae hp hc)

/-- **Integrated deficit identity.** Let `p` be a timelike field with `F p` integrable for a
probability `μ`, and `p'` a causal field with `𝓕(p') > -∞` and `z = p' (A p)` integrable. Then `p'` is
timelike almost everywhere, all terms are integrable, and
`𝓕(p) - 𝓕(p') = ∫ φ z dμ + ∫ log (cosh θ) dμ + (1 - ∫ z dμ)`, with `φ z = z - 1 - log z ≥ 0`.
This is the form of Theorem 7.11 and Theorem 7.12 before the term `-∫ log z dμ` is read along the
trajectories: indeed `φ z + (1 - z) = -log z`. That reading is not treated here. -/
theorem deficit_identity [IsProbabilityMeasure μ] {p p' : Ω → ℝ × V}
    (hpm : AEStronglyMeasurable p μ) (hpm' : AEStronglyMeasurable p' μ)
    (hp : ∀ᵐ x ∂μ, Timelike (p x)) (hpi : Integrable (fun x => 1 / 2 * log (q (p x))) μ)
    (hc : ∀ᵐ x ∂μ, Causal (p' x)) (hv : firstVar μ p p' ≠ ⊤) (hne : entropy μ p' ≠ ⊥) :
    (∀ᵐ x ∂μ, Timelike (p' x)) ∧ Integrable (fun x => 1 / 2 * log (q (p' x))) μ ∧
    Integrable (fun x => pair (p' x) (A (p x))) μ ∧
    Integrable (fun x => φ (pair (p' x) (A (p x)))) μ ∧
    Integrable (fun x => log (cosh (angle (p x) (p' x)))) μ ∧
    ∫ x, 1 / 2 * log (q (p x)) ∂μ - ∫ x, 1 / 2 * log (q (p' x)) ∂μ =
      ∫ x, φ (pair (p' x) (A (p x))) ∂μ + ∫ x, log (cosh (angle (p x) (p' x))) ∂μ +
        (1 - ∫ x, pair (p' x) (A (p x)) ∂μ) := by
  have hz := integrable_pair hpm hpm' hp hc hv
  have hpos : ∫⁻ x, (F (p' x)).toENNReal ∂μ ≠ ⊤ := by
    have h1 : ∫⁻ x, (F (p' x)).toENNReal ∂μ ≤ ∫⁻ x, (‖1 / 2 * log (q (p x))‖ₑ +
        ENNReal.ofReal (pair (p' x) (A (p x)))) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hp, hc, pair_nonneg_ae hp hc] with x h1 h2 h3
      by_cases h4 : Timelike (p' x)
      · rw [F_of_timelike h4, EReal.real_coe_toENNReal, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_add (abs_nonneg _) h3]
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 := log_q_le h4 (timelike_A h1)
        rw [log_len (timelike_A h1), q_A h1, Real.log_inv] at h5
        linarith [le_abs_self (1 / 2 * log (q (p x)))]
      · simp [F_of_not_timelike h4]
    refine ne_top_of_le_ne_top ?_ h1
    rw [lintegral_add_left' (aem_logq hpm).eNorm]
    exact ENNReal.add_ne_top.2 ⟨hpi.2.ne, hv⟩
  obtain ⟨hT, hi⟩ := of_entropy_ne_bot hpm' hpos hne
  have hsum : Integrable (fun x => pair (p' x) (A (p x)) - 1 -
      (1 / 2 * log (q (p' x)) - 1 / 2 * log (q (p x)))) μ :=
    (hz.sub (integrable_const 1)).sub (hi.sub hpi)
  have hlog : AEMeasurable (fun x => log (cosh (angle (p x) (p' x)))) μ := by
    refine ((Real.measurable_log.comp_aemeasurable (aem_pair_A hpm hpm')).sub
      ((aem_logq hpm').sub (aem_logq hpm))).congr ?_
    filter_upwards [hp, hT] with x h1 h2
    have := log_pair_A h1 h2
    simp only [Pi.sub_apply, Function.comp]
    linarith
  have hφm : AEMeasurable (fun x => φ (pair (p' x) (A (p x)))) μ :=
    ((aem_pair_A hpm hpm').sub_const 1).sub
      (Real.measurable_log.comp_aemeasurable (aem_pair_A hpm hpm'))
  have hφi : Integrable (fun x => φ (pair (p' x) (A (p x)))) μ := by
    refine hsum.mono' hφm.aestronglyMeasurable ?_
    filter_upwards [hp, hT] with x h1 h2
    rw [pointwise_deficit h1 h2, Real.norm_eq_abs, abs_of_nonneg (φ_nonneg (pair_A_pos h1 h2))]
    linarith [log_cosh_nonneg (angle (p x) (p' x))]
  have hli : Integrable (fun x => log (cosh (angle (p x) (p' x)))) μ := by
    refine hsum.mono' hlog.aestronglyMeasurable ?_
    filter_upwards [hp, hT] with x h1 h2
    rw [pointwise_deficit h1 h2, Real.norm_eq_abs, abs_of_nonneg (log_cosh_nonneg _)]
    linarith [φ_nonneg (pair_A_pos h1 h2)]
  refine ⟨hT, hi, hz, hφi, hli, ?_⟩
  have h1 := integral_congr_ae (μ := μ) (f := fun x => pair (p' x) (A (p x)) - 1 -
      (1 / 2 * log (q (p' x)) - 1 / 2 * log (q (p x))))
    (g := fun x => φ (pair (p' x) (A (p x))) + log (cosh (angle (p x) (p' x)))) (by
      filter_upwards [hp, hT] with x h1 h2
      exact pointwise_deficit h1 h2)
  have e1 := integral_sub (hz.sub (integrable_const (1 : ℝ))) (hi.sub hpi)
  simp only [Pi.sub_apply] at e1
  rw [integral_add hφi hli, e1, integral_sub hz (integrable_const 1), integral_sub hi hpi] at h1
  simp only [MeasureTheory.integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  linarith

lemma entropy_congr {p p' : Ω → ℝ × V} (h : p' =ᵐ[μ] p) : entropy μ p' = entropy μ p := by
  have h1 := lintegral_congr_ae (h.mono fun x hx =>
    (congrArg (fun y => (F y).toENNReal) hx : (F (p' x)).toENNReal = (F (p x)).toENNReal))
  have h2 := lintegral_congr_ae (h.mono fun x hx =>
    (congrArg (fun y => (-F y).toENNReal) hx : (-F (p' x)).toENNReal = (-F (p x)).toENNReal))
  rw [entropy, entropy, eintegral, eintegral, h1, h2]

/-- **Calibration, with the control of the directions** (Proposition 2.4, and the
angular part of Theorem 7.12). If the first
variation satisfies `∫ p' (A p) dμ ≤ 1`, then `𝓕(p') + ∫ log (cosh θ) dμ ≤ 𝓕(p)`, `θ` being the
hyperbolic angle of `p` and `p'`. If `𝓕(p') = -∞` this says nothing. -/
theorem entropy_add_angle_le [IsProbabilityMeasure μ] {p p' : Ω → ℝ × V}
    (hpm : AEStronglyMeasurable p μ) (hpm' : AEStronglyMeasurable p' μ)
    (hp : ∀ᵐ x ∂μ, Timelike (p x)) (hpi : Integrable (fun x => 1 / 2 * log (q (p x))) μ)
    (hc : ∀ᵐ x ∂μ, Causal (p' x)) (hv : firstVar μ p p' ≤ 1) :
    entropy μ p' + ((∫⁻ x, ENNReal.ofReal (log (cosh (angle (p x) (p' x)))) ∂μ : ℝ≥0∞) : EReal) ≤
      entropy μ p := by
  by_cases hne : entropy μ p' = ⊥
  · rw [hne, EReal.bot_add]; exact bot_le
  have hvt : firstVar μ p p' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hv
  obtain ⟨hT, hi, hz, hφi, hli, h⟩ := deficit_identity hpm hpm' hp hpi hc hvt hne
  have h1 : ∫ x, pair (p' x) (A (p x)) ∂μ ≤ 1 := by
    rw [← ofReal_integral_pair hpm hpm' hp hc hvt] at hv
    exact ENNReal.ofReal_le_one.1 hv
  have h2 : 0 ≤ ∫ x, φ (pair (p' x) (A (p x))) ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hp, hT] with x h1 h2
    exact φ_nonneg (pair_A_pos h1 h2)
  rw [← ofReal_integral_eq_lintegral_ofReal hli (ae_of_all _ fun x => log_cosh_nonneg _),
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg fun x => log_cosh_nonneg _),
    entropy_eq_integral hp hpi, entropy_eq_integral hT hi, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **Calibration and uniqueness** (last step of Proposition 2.4). Let `p` be a timelike
field with `F p` integrable for the probability `μ`. Every causal field `p'` that satisfies
`∫ p' (A p) dμ ≤ 1 = ∫ p (A p) dμ` has `𝓕(p') ≤ 𝓕(p)`, with equality if and only if `p' = p` almost
everywhere. The article obtains the inequality `∫ p' (A p) dμ ≤ 1` from the divergence theorem or
from the maximality of `p`; it is a hypothesis here, and it is proved in Part 4 for `C¹` functions
on a slab. The uniqueness is that of the differential, `μ`-almost everywhere; the existence of a maximizer
and the uniqueness of the function are in the files `Sobolev*.lean` and `ComplementUnique.lean`. -/
theorem calibration [IsProbabilityMeasure μ] {p p' : Ω → ℝ × V}
    (hpm : AEStronglyMeasurable p μ) (hpm' : AEStronglyMeasurable p' μ)
    (hp : ∀ᵐ x ∂μ, Timelike (p x)) (hpi : Integrable (fun x => 1 / 2 * log (q (p x))) μ)
    (hc : ∀ᵐ x ∂μ, Causal (p' x)) (hv : firstVar μ p p' ≤ 1) :
    entropy μ p' ≤ entropy μ p ∧ (entropy μ p' = entropy μ p ↔ p' =ᵐ[μ] p) := by
  constructor
  · refine le_trans ?_ (entropy_add_angle_le hpm hpm' hp hpi hc hv)
    exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
  constructor
  · intro heq
    have hne : entropy μ p' ≠ ⊥ := by
      rw [heq, entropy_eq_integral hp hpi]; exact EReal.coe_ne_bot _
    have hvt : firstVar μ p p' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hv
    obtain ⟨hT, hi, hz, hφi, hli, h⟩ := deficit_identity hpm hpm' hp hpi hc hvt hne
    have h1 : ∫ x, pair (p' x) (A (p x)) ∂μ ≤ 1 := by
      rw [← ofReal_integral_pair hpm hpm' hp hc hvt] at hv
      exact ENNReal.ofReal_le_one.1 hv
    rw [entropy_eq_integral hp hpi, entropy_eq_integral hT hi, EReal.coe_eq_coe_iff] at heq
    have h2 : 0 ≤ᵐ[μ] fun x => φ (pair (p' x) (A (p x))) + log (cosh (angle (p x) (p' x))) := by
      filter_upwards [hp, hT] with x h1 h2
      exact add_nonneg (φ_nonneg (pair_A_pos h1 h2)) (log_cosh_nonneg _)
    have h3 : ∫ x, (φ (pair (p' x) (A (p x))) + log (cosh (angle (p x) (p' x)))) ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae h2)
      rw [integral_add hφi hli]; linarith
    filter_upwards [hp, hT, (integral_eq_zero_iff_of_nonneg_ae h2 (hφi.add hli)).1 h3]
      with x h4 h5 h6
    exact (deficit_eq_zero_iff h4 h5).1 h6
  · exact entropy_congr

/-- **First variation** (Lemma 7.3). Let `p` be a timelike field with `F p` integrable for the
probability `μ` and `p'` a causal field. If `𝓕((1-t) p + t p') ≤ 𝓕(p)` for all `t ∈ (0, 1)`, then
`∫ p' (A p) dμ ≤ 1`. -/
theorem first_variation [IsProbabilityMeasure μ] {p p' : Ω → ℝ × V}
    (hpm : AEStronglyMeasurable p μ) (hpm' : AEStronglyMeasurable p' μ)
    (hp : ∀ᵐ x ∂μ, Timelike (p x)) (hpi : Integrable (fun x => 1 / 2 * log (q (p x))) μ)
    (hc : ∀ᵐ x ∂μ, Causal (p' x))
    (hmax : ∀ t ∈ Ioo (0 : ℝ) 1, entropy μ (fun x => (1 - t) • p x + t • p' x) ≤ entropy μ p) :
    firstVar μ p p' ≤ 1 := by
  -- the difference quotients, shifted to be non-negative
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have ht0 : ∀ n, 0 < t n := fun n => by positivity
  have ht1 : ∀ n, t n < 1 := fun n => by
    simp only [t]; rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htl : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (ht0 n).ne'⟩
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact h1.inv_tendsto_atTop.congr fun n => by simp [t]
  let r : ℕ → Ω → ℝ × V := fun n x => (1 - t n) • p x + t n • p' x
  let g : ℕ → Ω → ℝ := fun n x =>
    (t n)⁻¹ * (1 / 2 * log (q (r n x)) - 1 / 2 * log (q (p x))) - (t n)⁻¹ * log (1 - t n)
  have hlogl : Tendsto (fun n => (t n)⁻¹ * log (1 - t n)) atTop (𝓝 (-1)) := by
    have h1 : HasDerivAt (fun s : ℝ => log (1 - s)) (-1) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by simp)
      simpa using this
    have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).comp htl
    simpa [Function.comp_def] using h2
  have hrm : ∀ n, AEStronglyMeasurable (r n) μ := fun n =>
    (hpm.const_smul (1 - t n)).add (hpm'.const_smul (t n))
  have hgm : ∀ n, AEMeasurable (g n) μ := fun n =>
    (((aem_logq (hrm n)).sub (aem_logq hpm)).const_mul _).sub_const _
  have hg0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ g n x := fun n => by
    filter_upwards [hp, hc] with x h1 h2
    have h3 := (combo_lower h1 h2 (ht0 n).le (ht1 n)).2
    have h4 := inv_pos.2 (ht0 n)
    simp only [g, r]
    rw [← mul_sub]
    exact mul_nonneg h4.le (by linarith)
  -- pointwise limit
  have hglim : ∀ᵐ x ∂μ, Tendsto (fun n => ENNReal.ofReal (g n x)) atTop
      (𝓝 (ENNReal.ofReal (pair (p' x) (A (p x))))) := by
    filter_upwards [hp] with x h1
    refine ENNReal.tendsto_ofReal ?_
    have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_F h1 (p' x - p x))).comp htl
    have h3 := h2.sub hlogl
    have h4 : pair (p' x - p x) (A (p x)) - -1 = pair (p' x) (A (p x)) := by
      rw [sub_eq_add_neg (p' x), pair_add_left, show -p x = (-1 : ℝ) • p x by simp,
        pair_smul_left, pair_A_self h1]
      ring
    rw [h4] at h3
    refine h3.congr fun n => ?_
    have h5 : p x + t n • (p' x - p x) = r n x := by
      simp only [r]; module
    simp [g, h5]
  -- the integrals
  have hgint : ∀ n, ∫⁻ x, ENNReal.ofReal (g n x) ∂μ ≤
      ENNReal.ofReal (-((t n)⁻¹ * log (1 - t n))) := fun n => by
    have hrT : ∀ᵐ x ∂μ, Timelike (r n x) := by
      filter_upwards [hp, hc] with x h1 h2
      exact (combo_lower h1 h2 (ht0 n).le (ht1 n)).1
    have hle := hmax (t n) ⟨ht0 n, ht1 n⟩
    have hri : Integrable (fun x => 1 / 2 * log (q (r n x))) μ := by
      have hneg : ∫⁻ x, (-F (r n x)).toENNReal ∂μ ≠ ⊤ := by
        have h1 : ∫⁻ x, (-F (r n x)).toENNReal ∂μ ≤ ∫⁻ x, (‖1 / 2 * log (q (p x))‖ₑ +
            ENNReal.ofReal (|log (1 - t n)|)) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hp, hc, hrT] with x h1 h2 h3
          have h4 := (combo_lower h1 h2 (ht0 n).le (ht1 n)).2
          rw [F_of_timelike h3, ← EReal.coe_neg, EReal.real_coe_toENNReal,
            Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          change _ ≤ 1 / 2 * log (q (r n x)) at h4
          linarith [neg_abs_le (1 / 2 * log (q (p x))), neg_abs_le (log (1 - t n))]
        refine ne_top_of_le_ne_top ?_ h1
        rw [lintegral_add_left' (aem_logq hpm).eNorm]
        refine ENNReal.add_ne_top.2 ⟨hpi.2.ne, ?_⟩
        simp
      refine (integrable_of_parts (hrm n) (fun htop => ?_) hneg).2
      change entropy μ (r n) ≤ _ at hle
      rw [entropy, eintegral, htop, entropy_eq_integral hp hpi, ← EReal.coe_ennreal_toReal hneg]
        at hle
      simp at hle
    have hgi : Integrable (g n) μ := ((hri.sub hpi).const_mul _).sub (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (hg0 n)]
    refine ENNReal.ofReal_le_ofReal ?_
    change entropy μ (r n) ≤ _ at hle
    rw [entropy_eq_integral hrT hri, entropy_eq_integral hp hpi, EReal.coe_le_coe_iff] at hle
    have hsub : Integrable (fun x => 1 / 2 * log (q (r n x)) - 1 / 2 * log (q (p x))) μ :=
      hri.sub hpi
    simp only [g]
    rw [integral_sub (hsub.const_mul _) (integrable_const _),
      MeasureTheory.integral_const_mul, integral_sub hri hpi]
    simp only [MeasureTheory.integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h4 := inv_pos.2 (ht0 n)
    nlinarith
  calc firstVar μ p p' = ∫⁻ x, liminf (fun n => ENNReal.ofReal (g n x)) atTop ∂μ :=
        lintegral_congr_ae (hglim.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) atTop :=
        lintegral_liminf_le' fun n => (hgm n).ennreal_ofReal
    _ ≤ liminf (fun n => ENNReal.ofReal (-((t n)⁻¹ * log (1 - t n)))) atTop :=
        liminf_le_liminf (Eventually.of_forall hgint)
    _ ≤ 1 := by
        have h1 := (ENNReal.tendsto_ofReal hlogl.neg).liminf_eq
        simp only [neg_neg, ENNReal.ofReal_one] at h1
        exact h1.le

/-- **Maximality on a convex class is equivalent to the first variation inequality**, and the
maximizer is unique. Let `K` be a convex set of measurable causal fields, and `p ∈ K` a timelike
field with `F p` integrable for the probability `μ`. Then `p` maximizes `𝓕` on `K` if and only if
`∫ p' (A p) dμ ≤ 1` for all `p' ∈ K`; in this case every other maximizer is equal to `p` almost
everywhere. In the article `K` is the set of the gradients `∇U` of the competitors. -/
theorem maximizer_iff_first_variation [IsProbabilityMeasure μ] {K : Set (Ω → ℝ × V)}
    (hK : Convex ℝ K) (hKm : ∀ p' ∈ K, AEStronglyMeasurable p' μ)
    (hKc : ∀ p' ∈ K, ∀ᵐ x ∂μ, Causal (p' x)) {p : Ω → ℝ × V} (hpK : p ∈ K)
    (hp : ∀ᵐ x ∂μ, Timelike (p x)) (hpi : Integrable (fun x => 1 / 2 * log (q (p x))) μ) :
    ((∀ p' ∈ K, entropy μ p' ≤ entropy μ p) ↔ ∀ p' ∈ K, firstVar μ p p' ≤ 1) ∧
    ((∀ p' ∈ K, entropy μ p' ≤ entropy μ p) →
      ∀ p' ∈ K, entropy μ p' = entropy μ p → p' =ᵐ[μ] p) := by
  have h1 : (∀ p' ∈ K, entropy μ p' ≤ entropy μ p) → ∀ p' ∈ K, firstVar μ p p' ≤ 1 := by
    intro h p' hp'
    refine first_variation (hKm p hpK) (hKm p' hp') hp hpi (hKc p' hp') fun t ht => ?_
    exact h _ (hK hpK hp' (by linarith [ht.2]) ht.1.le (by ring))
  refine ⟨⟨h1, fun h p' hp' => ?_⟩, fun h p' hp' heq => ?_⟩
  · exact (calibration (hKm p hpK) (hKm p' hp') hp hpi (hKc p' hp') (h p' hp')).1
  · exact (calibration (hKm p hpK) (hKm p' hp') hp hpi (hKc p' hp') (h1 h p' hp')).2.1 heq

end Global
/-! ## Part 4: a slab of Minkowski space with toric sections

Points are `x : Fin (d + 1) → ℝ`, `x 0` being the time. The region is the slab `0 ≤ x 0 ≤ 1` modulo
the translations by `ℤ ^ d` in space; functions on it are the periodic functions on the slab, and
integrals are taken over the fundamental domain `[0, 1] ^ (d + 1)`. -/

section Slab
variable {d : ℕ}

/-- The competitors: functions `[0, 1] × ℝ ^ d / ℤ ^ d → [0, 1]` of class `C¹` up to the faces and
isotone for the causal order. No boundary value is prescribed. (The class `𝓜_D` of the article
contains all isotone functions; the regularity `C¹` is the restriction made here.) -/
structure IsCompetitor (σ : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 σ (slab d)
  periodic : Periodic σ
  mem_Icc : ∀ x ∈ slab d, σ x ∈ Icc (0 : ℝ) 1
  isotone : ∀ x ∈ slab d, ∀ y ∈ slab d, CausalLE x y → σ x ≤ σ y

lemma convex_slab : Convex ℝ (slab d) :=
  (convex_Icc (0 : ℝ) 1).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0)

lemma isOpen_openSlab : IsOpen {x : Fin (d + 1) → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} :=
  isOpen_Ioo.preimage (continuous_apply 0)

lemma slab_mem_nhds {x : Fin (d + 1) → ℝ} (hx : x 0 ∈ Ioo (0 : ℝ) 1) : slab d ∈ 𝓝 x :=
  mem_of_superset (isOpen_openSlab.mem_nhds hx) fun _ hy => ⟨hy.1.le, hy.2.le⟩

lemma uniqueDiffOn_slab : UniqueDiffOn ℝ (slab d) := by
  refine uniqueDiffOn_convex convex_slab ⟨fun _ => 1 / 2, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  exact slab_mem_nhds (by constructor <;> norm_num)

lemma box_subset_slab : box d ⊆ slab d := fun _ hx => ⟨hx.1 0, hx.2 0⟩

lemma isCompact_box : IsCompact (box d) := isCompact_Icc

lemma measurableSet_box : MeasurableSet (box d) := measurableSet_Icc

lemma ae_box_interior : ∀ᵐ x ∂(volume.restrict (box d)), x ∈ box d ∧ x 0 ∈ Ioo (0 : ℝ) 1 := by
  have h1 : (Set.pi univ fun i => Ioo ((0 : Fin (d + 1) → ℝ) i) ((1 : Fin (d + 1) → ℝ) i))
      =ᵐ[volume] box d := Measure.univ_pi_Ioo_ae_eq_Icc
  have h2 := (ae_restrict_iff' measurableSet_box).2 (h1.mem_iff.mono fun x hx => hx.2)
  filter_upwards [h2, ae_restrict_mem measurableSet_box] with x hx hx'
  exact ⟨hx', hx 0 (mem_univ _)⟩

/-- The value of the differential on a vector, by components. -/
lemma fderivWithin_eq_pair (f : (Fin (d + 1) → ℝ) → ℝ) (x v : Fin (d + 1) → ℝ) :
    fderivWithin ℝ f (slab d) x v = pair (grad f x) (split v) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  have h : ∀ i, (Pi.single i (v i) : Fin (d + 1) → ℝ) = v i • Pi.single i (1 : ℝ) := fun i => by
    rw [← Pi.single_smul]; simp
  simp only [h, map_sum, map_smul]
  simp [Fin.sum_univ_succ, pair, grad, split, PiLp.inner_apply, mul_comm]

lemma split_unsplit (Y : ℝ × EuclideanSpace ℝ (Fin d)) : split (unsplit Y) = Y := by
  ext <;> simp [split, unsplit]

lemma split_smul (c : ℝ) (v : Fin (d + 1) → ℝ) : split (c • v) = c • split v := by
  ext <;> simp [split]

lemma fderivWithin_current (f ρ u : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) :
    fderivWithin ℝ f (slab d) x (current ρ u x) = ρ x * pair (grad f x) (A (grad u x)) := by
  rw [fderivWithin_eq_pair, current, split_smul, split_unsplit, pair_smul_right]

lemma continuousOn_grad {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiffOn ℝ 1 f (slab d)) :
    ContinuousOn (grad f) (slab d) := by
  have h := hf.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl
  have h1 : ∀ v, ContinuousOn (fun x => fderivWithin ℝ f (slab d) x v) (slab d) := fun v =>
    h.clm_apply continuousOn_const
  refine (h1 _).prodMk ?_
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => h1 _)

lemma continuousOn_A {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiffOn ℝ 1 f (slab d))
    (ht : ∀ x ∈ slab d, Timelike (grad f x)) : ContinuousOn (fun x => A (grad f x)) (slab d) := by
  have h := continuousOn_grad hf
  have h1 : Continuous (sharp : ℝ × EuclideanSpace ℝ (Fin d) → _) := by unfold sharp; fun_prop
  exact ((continuous_q.comp_continuousOn h).inv₀ fun x hx => (ht x hx).q_pos.ne').smul
    (h1.comp_continuousOn h)

lemma continuousOn_current {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρ : ContinuousOn ρ (slab d))
    (hu : ContDiffOn ℝ 1 u (slab d)) (ht : ∀ x ∈ slab d, Timelike (grad u x)) :
    ContinuousOn (current ρ u) (slab d) := by
  have h1 : Continuous (unsplit : ℝ × EuclideanSpace ℝ (Fin d) → _) := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [unsplit, Fin.cons_zero]; fun_prop
    · simp only [unsplit, Fin.cons_succ]; fun_prop
  exact hρ.smul (h1.comp_continuousOn (continuousOn_A hu ht))

/-- The differential of an isotone function lies in the closed future cone. -/
lemma causal_grad {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsCompetitor σ) {x : Fin (d + 1) → ℝ}
    (hx : x 0 ∈ Ioo (0 : ℝ) 1) : Causal (grad σ x) := by
  have hxs : x ∈ slab d := ⟨hx.1.le, hx.2.le⟩
  -- the differential is non-negative on causal vectors
  have key : ∀ Y : ℝ × EuclideanSpace ℝ (Fin d), Causal Y → 0 ≤ pair (grad σ x) Y := by
    intro Y hY
    have hd : HasFDerivAt σ (fderivWithin ℝ σ (slab d) x) x :=
      ((hσ.smooth.differentiableOn one_ne_zero x hxs).hasFDerivWithinAt).hasFDerivAt
        (slab_mem_nhds hx)
    have hl : HasDerivAt (fun s : ℝ => x + s • unsplit Y) (unsplit Y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unsplit Y)).const_add x
    have h1 : HasDerivAt (fun s : ℝ => σ (x + s • unsplit Y)) (pair (grad σ x) Y) 0 := by
      have hd' : HasFDerivAt σ (fderivWithin ℝ σ (slab d) x) (x + (0 : ℝ) • unsplit Y) := by
        simpa using hd
      have := hd'.comp_hasDerivAt (0 : ℝ) hl
      rwa [fderivWithin_eq_pair, split_unsplit] at this
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ s⁻¹ • (σ (x + (0 + s) • unsplit Y) -
        σ (x + (0 : ℝ) • unsplit Y)) := by
      have hc : ContinuousAt (fun s : ℝ => x + s • unsplit Y) 0 := hl.continuousAt
      have h2 := hc.preimage_mem_nhds (by simpa using slab_mem_nhds hx)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with s hs hs'
      have hs0 : (0 : ℝ) < s := hs
      refine smul_nonneg (inv_pos.2 hs0).le (sub_nonneg.2 ?_)
      rw [zero_add, zero_smul, add_zero]
      refine hσ.isotone x hxs _ hs' ?_
      rw [CausalLE, add_sub_cancel_left, split_smul, split_unsplit]
      simp only [Causal, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hs0,
        smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hY hs0.le
    exact ge_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left
      (nhdsWithin_mono _ fun s hs => ne_of_gt hs)) hev
  by_cases h0 : (grad σ x).2 = 0
  · have := key (1, 0) (by simp [Causal])
    simpa [Causal, h0, pair] using this
  · have hn : 0 < ‖(grad σ x).2‖ := norm_pos_iff.2 h0
    have := key (1, -(‖(grad σ x).2‖⁻¹ • (grad σ x).2)) (by
      simp [Causal, norm_smul, hn.ne'])
    simp only [pair, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at this
    have h2 : ‖(grad σ x).2‖⁻¹ * ‖(grad σ x).2‖ ^ 2 = ‖(grad σ x).2‖ := by field_simp
    rw [h2] at this
    unfold Causal; linarith

/-- A function of class `C¹` with timelike differential and values `0` and `1` on the faces is a
competitor. -/
lemma isCompetitor_of_timelike {u : (Fin (d + 1) → ℝ) → ℝ} (hsm : ContDiffOn ℝ 1 u (slab d))
    (hper : Periodic u) (ht : ∀ x ∈ slab d, Timelike (grad u x))
    (hb : ∀ x : Fin (d + 1) → ℝ, x 0 = 0 → u x = 0)
    (htop : ∀ x : Fin (d + 1) → ℝ, x 0 = 1 → u x = 1) : IsCompetitor u := by
  have hmono : ∀ x ∈ slab d, ∀ y ∈ slab d, CausalLE x y → u x ≤ u y := by
    intro x hx y hy hxy
    let l : ℝ → (Fin (d + 1) → ℝ) := fun s => x + s • (y - x)
    have hlm : MapsTo l (Icc 0 1) (slab d) := fun s hs => by
      have h := convex_slab hx hy (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s) hs.1 (by ring)
      have : l s = (1 - s) • x + s • y := by simp only [l]; module
      rwa [this]
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (u ∘ l)
        (pair (grad u (l s)) (split (y - x))) (Icc 0 1) s := by
      intro s hs
      have h1 : HasDerivWithinAt l (y - x) (Icc 0 1) s := by
        have := (((hasDerivAt_id s).smul_const (y - x)).const_add x).hasDerivWithinAt
          (s := Icc (0 : ℝ) 1)
        rwa [one_smul] at this
      have h2 := (hsm.differentiableOn one_ne_zero (l s) (hlm hs)).hasFDerivWithinAt
      have h3 := h2.comp_hasDerivWithinAt s h1 hlm
      rwa [fderivWithin_eq_pair] at h3
    have hm : MonotoneOn (u ∘ l) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s hs => (hd s hs).continuousWithinAt) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs ⊢
        exact ((hd s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
        rw [((hd s hs').hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
        exact pair_nonneg (ht _ (hlm hs')).causal hxy
    have := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    simpa [l] using this
  refine ⟨hsm, hper, fun x hx => ⟨?_, ?_⟩, hmono⟩
  · let z : Fin (d + 1) → ℝ := Function.update x 0 0
    have h0 : z 0 = 0 := by simp [z]
    rw [← hb z h0]
    refine hmono z (by simp [slab, h0]) x hx ?_
    have : split (x - z) = (x 0, 0) := by ext <;> simp [split, z]
    rw [CausalLE, this]; simpa [Causal] using hx.1
  · let z : Fin (d + 1) → ℝ := Function.update x 0 1
    have h0 : z 0 = 1 := by simp [z]
    rw [← htop z h0]
    refine hmono x hx z (by simp [slab, h0]) ?_
    have : split (z - x) = (1 - x 0, 0) := by ext <;> simp [split, z]
    rw [CausalLE, this]; simpa [Causal] using hx.2

/-- A temporal solution is a competitor. -/
lemma IsTemporalSolution.isCompetitor {ρ u : (Fin (d + 1) → ℝ) → ℝ}
    (hu : IsTemporalSolution ρ u) : IsCompetitor u :=
  isCompetitor_of_timelike hu.smooth hu.periodic hu.timelike hu.bottom hu.top

/-! ### The flux inequality -/

/-- The cut-off functions `1 - (1 - 2 t) ^ (2 n + 2)`, which vanish at `t = 0` and `t = 1`. -/
noncomputable def cut (n : ℕ) (t : ℝ) : ℝ := 1 - (1 - 2 * t) ^ (2 * n + 2)

lemma cut_mem {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cut n t ∈ Icc (0 : ℝ) 1 := by
  have h1 : (1 - 2 * t) ^ (2 * n + 2) = ((1 - 2 * t) ^ 2) ^ (n + 1) := by rw [← pow_mul]; ring_nf
  have h2 : (1 - 2 * t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have h3 := pow_le_one₀ (n := n + 1) (sq_nonneg (1 - 2 * t)) h2
  have h4 := pow_nonneg (sq_nonneg (1 - 2 * t)) (n + 1)
  constructor <;> (unfold cut; rw [h1]; linarith)

/-- The derivative of `cut n`. -/
noncomputable def cut' (n : ℕ) (t : ℝ) : ℝ := 2 * ((2 * n + 2) * (1 - 2 * t) ^ (2 * n + 1))

lemma hasDerivAt_cut (n : ℕ) (t : ℝ) : HasDerivAt (cut n) (cut' n t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-(2 * 1)) t :=
    ((hasDerivAt_id t).const_mul 2).const_sub 1
  have h2 := (h1.fun_pow (2 * n + 2)).const_sub 1
  refine h2.congr_deriv ?_
  simp only [cut', show 2 * n + 2 - 1 = 2 * n + 1 by omega]
  push_cast
  ring

/-- The bound `(1 - s) m s ^ (m - 1) ≤ 1`. -/
lemma mul_pow_le_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (m : ℕ) :
    (1 - s) * ((m + 1) * s ^ m) ≤ 1 := by
  have h2 : ((m : ℝ) + 1) * s ^ m ≤ ∑ k ∈ Finset.range (m + 1), s ^ k := by
    have := Finset.card_nsmul_le_sum (Finset.range (m + 1)) (fun k => s ^ k) (s ^ m) fun k hk =>
      pow_le_pow_of_le_one h0 h1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    simpa using this
  have h3 : (1 - s) * ∑ k ∈ Finset.range (m + 1), s ^ k = 1 - s ^ (m + 1) :=
    mul_neg_geom_sum s (m + 1)
  calc _ ≤ (1 - s) * ∑ k ∈ Finset.range (m + 1), s ^ k :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ ≤ 1 := by rw [h3]; linarith [pow_nonneg h0 (m + 1)]

/-- If `-L t ≤ w ≤ L (1 - t)`, then `-w cut'(t) ≤ L`, uniformly in `n`. -/
lemma neg_mul_cut'_le {n : ℕ} {t w L : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L)
    (h1 : -(L * t) ≤ w) (h2 : w ≤ L * (1 - t)) : -w * cut' n t ≤ L := by
  rcases le_total t (1 / 2) with h | h
  · have h3 := mul_pow_le_one (s := 1 - 2 * t) (by linarith) (by linarith [ht.1]) (2 * n + 1)
    have h4 : 0 ≤ cut' n t := by
      have : (0 : ℝ) ≤ 1 - 2 * t := by linarith
      unfold cut'; positivity
    have h5 : -w * cut' n t ≤ (L * t) * cut' n t := mul_le_mul_of_nonneg_right (by linarith) h4
    have h6 : (L * t) * cut' n t =
        L * ((1 - (1 - 2 * t)) * (((2 * n + 1 : ℕ) + 1 : ℝ) * (1 - 2 * t) ^ (2 * n + 1))) := by
      unfold cut'; push_cast; ring
    rw [h6] at h5
    exact h5.trans (mul_le_of_le_one_right hL h3)
  · have h3 := mul_pow_le_one (s := 2 * t - 1) (by linarith) (by linarith [ht.2]) (2 * n + 1)
    have h7 : (1 - 2 * t) ^ (2 * n + 1) = -(2 * t - 1) ^ (2 * n + 1) := by
      rw [← Odd.neg_pow ⟨n, rfl⟩]; congr 1; ring
    have h4 : 0 ≤ -cut' n t := by
      have : (0 : ℝ) ≤ 2 * t - 1 := by linarith
      have h8 : -cut' n t = 2 * ((2 * n + 2) * (2 * t - 1) ^ (2 * n + 1)) := by
        rw [cut', h7]; ring
      rw [h8]; positivity
    have h5 : w * -cut' n t ≤ (L * (1 - t)) * -cut' n t := mul_le_mul_of_nonneg_right h2 h4
    have h6 : (L * (1 - t)) * -cut' n t =
        L * ((1 - (2 * t - 1)) * (((2 * n + 1 : ℕ) + 1 : ℝ) * (2 * t - 1) ^ (2 * n + 1))) := by
      rw [cut', h7]; push_cast; ring
    rw [h6] at h5
    calc -w * cut' n t = w * -cut' n t := by ring
      _ ≤ _ := h5.trans (mul_le_of_le_one_right hL h3)

lemma tendsto_cut {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => cut n t) atTop (𝓝 1) := by
  have h : |1 - 2 * t| < 1 := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have h1 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h).comp
    (tendsto_atTop_mono (fun n : ℕ => (by simp only [id]; omega : id n ≤ 2 * n + 2)) tendsto_id)
  simpa [cut, Function.comp_def] using h1.const_sub 1

lemma tendsto_cut' {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => cut' n t) atTop (𝓝 0) := by
  have h : |1 - 2 * t| < 1 := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hc : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => (by simp only [id]; omega : id n ≤ 2 * n + 1)) tendsto_id
  have h1 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h).comp hc
  have h2 := (tendsto_self_mul_const_pow_of_abs_lt_one h).comp hc
  have h3 := (h2.add h1).const_mul 2
  simp only [add_zero, mul_zero] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp, cut']; push_cast; ring

/-- **The flux inequality.** For a temporal solution `u` and a competitor `σ`,
`∫ dσ (ρ A(du)) dx ≤ ∫ du (ρ A(du)) dx`. -/
theorem flux_le {ρ u σ : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    (hσ : IsCompetitor σ) :
    ∫ x in box d, fderivWithin ℝ σ (slab d) x (current ρ u x) ≤
      ∫ x in box d, fderivWithin ℝ u (slab d) x (current ρ u x) := by
  let X := current ρ u
  let D : ((Fin (d + 1) → ℝ) → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
    fun f x => fderivWithin ℝ f (slab d) x
  have hXc : ContinuousOn X (slab d) := continuousOn_current hρ.continuousOn hu.smooth hu.timelike
  have hDc : ∀ f, ContDiffOn ℝ 1 f (slab d) → ContinuousOn (fun x => D f x (X x)) (slab d) :=
    fun f hf => (hf.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).clm_apply hXc
  have hint : ∀ {f : (Fin (d + 1) → ℝ) → ℝ}, ContinuousOn f (slab d) → IntegrableOn f (box d) :=
    fun hf => (hf.mono box_subset_slab).integrableOn_compact isCompact_box
  -- bounds
  obtain ⟨L, hL⟩ := isCompact_box.exists_bound_of_continuousOn
    ((hu.smooth.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).mono (box_subset_slab (d := d)))
  obtain ⟨M, hM⟩ := isCompact_box.exists_bound_of_continuousOn (hXc.mono (box_subset_slab (d := d)))
  have h0box : (0 : Fin (d + 1) → ℝ) ∈ box d := left_mem_Icc.2 zero_le_one
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 h0box)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0box)
  have hlip : ∀ x ∈ box d, ∀ y ∈ box d, |u y - u x| ≤ L * ‖y - x‖ := fun x hx y hy =>
    (convex_Icc (0 : Fin (d + 1) → ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => ((hu.smooth.differentiableOn one_ne_zero z
        (box_subset_slab hz)).hasFDerivWithinAt).mono box_subset_slab) hL hx hy
  have hub : ∀ x ∈ box d, u x ≤ L * x 0 ∧ 1 - u x ≤ L * (1 - x 0) := by
    intro x hx
    have hz : ∀ c ∈ Icc (0 : ℝ) 1, Function.update x 0 c ∈ box d := by
      intro c hc
      constructor <;> intro i <;> rcases eq_or_ne i 0 with rfl | hi
      · simpa using hc.1
      · simpa [hi] using hx.1 i
      · simpa using hc.2
      · simpa [hi] using hx.2 i
    have hn : ∀ c : ℝ, ‖Function.update x 0 c - x‖ ≤ |c - x 0| := by
      intro c
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
      rcases eq_or_ne i 0 with rfl | hi
      · simp
      · simp [hi]
    constructor
    · have h1 := hlip x hx _ (hz 0 (by simp))
      rw [hu.bottom _ (by simp)] at h1
      have h2 := hn 0
      rw [zero_sub, abs_neg, abs_of_nonneg (hx.1 0)] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hL0
      rw [zero_sub, abs_neg] at h1
      exact (le_abs_self _).trans (h1.trans h3)
    · have h1 := hlip x hx _ (hz 1 (by simp))
      rw [hu.top _ (by simp)] at h1
      have h2 := hn 1
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 - x 0 from sub_nonneg.2 (hx.2 0))] at h2
      exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 hL0))
  have hX0 : ∀ x ∈ box d, 0 ≤ X x 0 ∧ X x 0 ≤ M := by
    intro x hx
    have hx' := box_subset_slab hx
    constructor
    · have h1 := (timelike_A (hu.timelike x hx')).fst_pos
      have h2 : X x 0 = ρ x * (A (grad u x)).1 := by simp [X, current, unsplit]
      rw [h2]; exact mul_nonneg (hρ.pos x hx').le h1.le
    · exact (le_abs_self _).trans ((norm_le_pi_norm (X x) 0).trans (hM x hx))
  -- the test functions
  let w : (Fin (d + 1) → ℝ) → ℝ := fun x => σ x - u x
  have hw : ContDiffOn ℝ 1 w (slab d) := hσ.smooth.sub hu.smooth
  have hcutd : ∀ n (x : Fin (d + 1) → ℝ), HasFDerivAt (fun y : Fin (d + 1) → ℝ => cut n (y 0))
      (cut' n (x 0) • (ContinuousLinearMap.proj 0 : (Fin (d + 1) → ℝ) →L[ℝ] ℝ)) x := fun n x => by
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).hasFDerivAt
      (x := x)
    exact HasDerivAt.comp_hasFDerivAt (h₂ := cut n) x (hasDerivAt_cut n (x 0)) h1
  have htest : ∀ n, ∫ x in box d, (cut n (x 0) * D w x (X x) + w x * (cut' n (x 0) * X x 0)) = 0 := by
    intro n
    have hφ : ContDiffOn ℝ 1 (fun x => cut n (x 0) * w x) (slab d) := by
      refine ContDiffOn.mul ?_ hw
      unfold cut
      exact ContDiff.contDiffOn (by fun_prop)
    have h := hu.weak_eq (fun x => cut n (x 0) * w x) hφ ?_ ?_
    · rw [← h]
      refine setIntegral_congr_fun measurableSet_box fun x hx => ?_
      have hx' := box_subset_slab hx
      have h1 := (hcutd n x).hasFDerivWithinAt (s := slab d)
      have h2 := (hw.differentiableOn one_ne_zero x hx').hasFDerivWithinAt
      have h3 := (h1.mul h2).fderivWithin (uniqueDiffOn_slab x hx')
      change _ = fderivWithin ℝ (fun x => cut n (x 0) * w x) (slab d) x (X x)
      rw [show (fun x => cut n (x 0) * w x) =
        ((fun y : Fin (d + 1) → ℝ => cut n (y 0)) * w) from rfl, h3]
      simp [D]
    · intro x hx k
      have hs : (x + shift k) 0 = x 0 := by simp [shift]
      simp only [w, hs, hσ.periodic x hx k, hu.periodic x hx k]
    · rintro x (hx | hx) <;> simp only [hx, cut] <;> norm_num
      left
      rw [show (2 * n + 2) = 2 * (n + 1) by ring, pow_mul]; simp
  -- the limit
  have hcutc : ∀ n, Continuous fun x : Fin (d + 1) → ℝ => cut n (x 0) := fun n => by
    unfold cut; fun_prop
  have hcut'c : ∀ n, Continuous fun x : Fin (d + 1) → ℝ => cut' n (x 0) := fun n => by
    unfold cut'; fun_prop
  have hX0c : ContinuousOn (fun x => X x 0) (slab d) := (continuous_apply 0).comp_continuousOn hXc
  have hlim1 : Tendsto (fun n => ∫ x in box d, cut n (x 0) * D w x (X x)) atTop
      (𝓝 (∫ x in box d, D w x (X x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |D w x (X x)|)
      (fun n => (hint ((hcutc n).continuousOn.mul (hDc w hw))).aestronglyMeasurable)
      (hint (hDc w hw)).abs (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_box] with x hx
      have h1 := cut_mem (n := n) (box_subset_slab hx)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h1.1]
      exact mul_le_of_le_one_left (norm_nonneg _) h1.2
    · filter_upwards [ae_box_interior] with x hx
      simpa using (tendsto_cut hx.2).mul_const (D w x (X x))
  -- upper bound of the boundary terms
  let b : ℕ → (Fin (d + 1) → ℝ) → ℝ := fun n x => -w x * cut' n (x 0) * X x 0
  have hbi : ∀ n, IntegrableOn (b n) (box d) := fun n =>
    hint ((hw.continuousOn.neg.mul (hcut'c n).continuousOn).mul hX0c)
  have hble : ∀ n, ∀ x ∈ box d, b n x ≤ L * M := by
    intro n x hx
    have hx' := box_subset_slab hx
    have hs := hσ.mem_Icc x hx'
    have h1 := neg_mul_cut'_le (n := n) (w := w x) hx' hL0 (by
      simp only [w]; linarith [(hub x hx).1, hs.1]) (by simp only [w]; linarith [(hub x hx).2, hs.2])
    calc b n x ≤ L * X x 0 := mul_le_mul_of_nonneg_right h1 (hX0 x hx).1
      _ ≤ L * M := mul_le_mul_of_nonneg_left (hX0 x hx).2 hL0
  have hlim2 : Tendsto (fun n => ∫ x in box d, max (b n x) 0) atTop (𝓝 0) := by
    suffices h : Tendsto (fun n => ∫ x in box d, max (b n x) 0) atTop
        (𝓝 (∫ x in box d, (fun _ => (0 : ℝ)) x)) by simpa using h
    refine tendsto_integral_of_dominated_convergence (fun _ => L * M)
      (fun n => (hbi n).pos_part.aestronglyMeasurable) (hint continuousOn_const) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_box] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (hble n x hx) (mul_nonneg hL0 hM0)
    · filter_upwards [ae_box_interior] with x hx
      have h1 := ((tendsto_cut' hx.2).const_mul (-w x)).mul_const (X x 0)
      have h2 := h1.max (tendsto_const_nhds (x := (0 : ℝ)))
      simp only [mul_zero, zero_mul, max_self] at h2
      exact h2
  have hle : ∀ n, ∫ x in box d, cut n (x 0) * D w x (X x) ≤ ∫ x in box d, max (b n x) 0 := by
    intro n
    have h1 := htest n
    have h2 : IntegrableOn (fun x => cut n (x 0) * D w x (X x)) (box d) :=
      hint ((hcutc n).continuousOn.mul (hDc w hw))
    have h3 : IntegrableOn (fun x => w x * (cut' n (x 0) * X x 0)) (box d) :=
      hint (hw.continuousOn.mul ((hcut'c n).continuousOn.mul hX0c))
    rw [integral_add h2 h3] at h1
    have h4 : ∫ x in box d, b n x = -∫ x in box d, w x * (cut' n (x 0) * X x 0) := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [b]; ring)
    have h5 : ∫ x in box d, b n x ≤ ∫ x in box d, max (b n x) 0 :=
      integral_mono (hbi n) (hbi n).pos_part fun x => le_max_left _ _
    linarith
  have hfin : ∫ x in box d, D w x (X x) ≤ 0 := le_of_tendsto_of_tendsto' hlim1 hlim2 hle
  have h1 : ∫ x in box d, D w x (X x) =
      (∫ x in box d, D σ x (X x)) - ∫ x in box d, D u x (X x) := by
    have e : ∫ x in box d, (D σ x (X x) - D u x (X x)) =
        (∫ x in box d, D σ x (X x)) - ∫ x in box d, D u x (X x) :=
      integral_sub (hint (hDc σ hσ.smooth)) (hint (hDc u hu.smooth))
    rw [← e]
    refine setIntegral_congr_fun measurableSet_box fun x hx => ?_
    have hx' := box_subset_slab hx
    have e2 := fderivWithin_fun_sub (uniqueDiffOn_slab x hx')
      (hσ.smooth.differentiableOn one_ne_zero x hx') (hu.smooth.differentiableOn one_ne_zero x hx')
    exact congrArg (fun T => T (X x)) e2
  rw [h1] at hfin
  exact sub_nonpos.1 hfin

/-! ### The calibration theorem on the slab -/

lemma isProbabilityMeasure_mass {ρ : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ) :
    IsProbabilityMeasure (mass ρ) := by
  refine ⟨?_⟩
  have h1 : IntegrableOn ρ (box d) :=
    (hρ.continuousOn.mono box_subset_slab).integrableOn_compact isCompact_box
  rw [mass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h1, hρ.integral_eq_one, ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem measurableSet_box] with x hx
  exact (hρ.pos x (box_subset_slab hx)).le

lemma aemeasurable_density {ρ : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ) :
    AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (volume.restrict (box d)) :=
  ((hρ.continuousOn.mono box_subset_slab).aemeasurable measurableSet_box).ennreal_ofReal

lemma mass_ac (ρ : (Fin (d + 1) → ℝ) → ℝ) : mass ρ ≪ volume.restrict (box d) :=
  withDensity_absolutelyContinuous _ _

lemma ae_of_ae_mass {ρ : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ) {P : (Fin (d + 1) → ℝ) → Prop}
    (h : ∀ᵐ x ∂(mass ρ), P x) : ∀ᵐ x ∂(volume.restrict (box d)), P x := by
  rw [mass, ae_withDensity_iff' (aemeasurable_density hρ)] at h
  filter_upwards [h, ae_restrict_mem measurableSet_box] with x hx hx'
  exact hx (ENNReal.ofReal_pos.2 (hρ.pos x (box_subset_slab hx'))).ne'

lemma aesm_grad (ρ : (Fin (d + 1) → ℝ) → ℝ) {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 1 f (slab d)) : AEStronglyMeasurable (grad f) (mass ρ) :=
  (((continuousOn_grad hf).mono box_subset_slab).aestronglyMeasurable measurableSet_box).mono_ac
    (mass_ac ρ)

/-- The first variation is the flux integral of the current. -/
lemma firstVar_eq {ρ u σ : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hs : ContDiffOn ℝ 1 u (slab d)) (ht : ∀ x ∈ slab d, Timelike (grad u x))
    (hσ : IsCompetitor σ) : firstVar (mass ρ) (grad u) (grad σ) =
      ENNReal.ofReal (∫ x in box d, fderivWithin ℝ σ (slab d) x (current ρ u x)) := by
  have hXc := continuousOn_current hρ.continuousOn hs ht
  have hcont : ContinuousOn (fun x => fderivWithin ℝ σ (slab d) x (current ρ u x)) (slab d) :=
    (hσ.smooth.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).clm_apply hXc
  have hci : IntegrableOn (fun x => fderivWithin ℝ σ (slab d) x (current ρ u x)) (box d) :=
    (hcont.mono box_subset_slab).integrableOn_compact isCompact_box
  have hpm : AEMeasurable (fun x => ENNReal.ofReal (pair (grad σ x) (A (grad u x))))
      (volume.restrict (box d)) := by
    have h1 : Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) =>
        pair z.1 z.2 := by unfold pair; fun_prop
    exact (((h1.comp_continuousOn ((continuousOn_grad hσ.smooth).prodMk
      (continuousOn_A hs ht))).mono
        box_subset_slab).aemeasurable measurableSet_box).ennreal_ofReal
  rw [firstVar, mass, lintegral_withDensity_eq_lintegral_mul₀ (aemeasurable_density hρ) hpm,
    ofReal_integral_eq_lintegral_ofReal hci]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_box] with x hx
    rw [fderivWithin_current, ENNReal.ofReal_mul (hρ.pos x (box_subset_slab hx)).le]
    rfl
  · filter_upwards [ae_box_interior] with x hx
    have hx' := box_subset_slab hx.1
    rw [fderivWithin_current]
    exact mul_nonneg (hρ.pos x hx').le
      (pair_nonneg (causal_grad hσ hx.2) (timelike_A (ht x hx')).causal)

/-- The flux integral of `u` itself is `1`, because `du (A(du)) = 1`. -/
lemma integral_current_self {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (ht : ∀ x ∈ slab d, Timelike (grad u x)) :
    ∫ x in box d, fderivWithin ℝ u (slab d) x (current ρ u x) = 1 := by
  rw [← hρ.integral_eq_one]
  refine setIntegral_congr_fun measurableSet_box fun x hx => ?_
  simp only [fderivWithin_current, pair_A_self (ht x (box_subset_slab hx)), mul_one]

/-- The first variation inequality for a temporal solution, proved by the divergence argument. -/
theorem firstVar_le_one {ρ u σ : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hu : IsTemporalSolution ρ u) (hσ : IsCompetitor σ) :
    firstVar (mass ρ) (grad u) (grad σ) ≤ 1 := by
  rw [firstVar_eq hρ hu.smooth hu.timelike hσ, ENNReal.ofReal_le_one,
    ← integral_current_self hρ hu.timelike]
  exact flux_le hρ hu hσ

lemma integrable_logq_grad {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hs : ContDiffOn ℝ 1 u (slab d)) (ht : ∀ x ∈ slab d, Timelike (grad u x)) :
    Integrable (fun x => 1 / 2 * log (q (grad u x))) (mass ρ) := by
  have := isProbabilityMeasure_mass hρ
  have hc : ContinuousOn (fun x => 1 / 2 * log (q (grad u x))) (slab d) :=
    continuousOn_const.mul ((continuous_q.comp_continuousOn (continuousOn_grad hs)).log
      fun x hx => (ht x hx).q_pos.ne')
  obtain ⟨C, hC⟩ := isCompact_box.exists_bound_of_continuousOn (hc.mono (box_subset_slab (d := d)))
  refine Integrable.of_bound (aem_logq (aesm_grad ρ hs)).aestronglyMeasurable C ?_
  exact (mass_ac ρ).ae_le ((ae_restrict_mem measurableSet_box).mono fun x hx => hC x hx)

/-- Every point of the slab has a translate in the fundamental domain. -/
lemma exists_shift_mem_box {x : Fin (d + 1) → ℝ} (hx : x ∈ slab d) :
    ∃ k : Fin d → ℤ, x + shift k ∈ box d := by
  refine ⟨fun i => -⌊x i.succ⌋, ?_⟩
  constructor <;> intro i <;> refine Fin.cases ?_ (fun j => ?_) i
  · simpa [shift] using hx.1
  · simp [shift, Int.floor_le]
  · simpa [shift] using hx.2
  · have := Int.lt_floor_add_one (x j.succ)
    simp only [shift, Pi.add_apply, Fin.cons_succ, Int.cast_neg, Pi.one_apply]
    linarith

/-- A competitor with the same differential as a temporal solution is equal to it. -/
lemma eqOn_of_grad_ae_eq {ρ u σ : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hu : IsTemporalSolution ρ u) (hσ : IsCompetitor σ) (h : grad σ =ᵐ[mass ρ] grad u) :
    EqOn σ u (slab d) := by
  have h1 : grad σ =ᵐ[volume.restrict (box d)] grad u := ae_of_ae_mass hρ h
  have hconv : Convex ℝ (box d) := convex_Icc _ _
  have hint : (interior (box d)).Nonempty := by
    refine ⟨fun _ => 1 / 2, ?_⟩
    rw [mem_interior_iff_mem_nhds, box, ← pi_univ_Icc]
    refine set_pi_mem_nhds finite_univ fun i _ => Icc_mem_nhds ?_ ?_ <;>
      simp only [Pi.zero_apply, Pi.one_apply] <;> norm_num
  have hcl : box d ⊆ closure (interior (box d)) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]; exact subset_closure
  have h2 : EqOn (grad σ) (grad u) (box d) :=
    Measure.eqOn_of_ae_eq h1 ((continuousOn_grad hσ.smooth).mono box_subset_slab)
      ((continuousOn_grad hu.smooth).mono box_subset_slab) hcl
  -- the difference is constant on the box
  have hd : ∀ x ∈ box d, HasFDerivWithinAt (fun x => σ x - u x)
      (0 : (Fin (d + 1) → ℝ) →L[ℝ] ℝ) (box d) x := by
    intro x hx
    have hx' := box_subset_slab hx
    have h3 := ((hσ.smooth.differentiableOn one_ne_zero x hx').hasFDerivWithinAt.fun_sub
      (hu.smooth.differentiableOn one_ne_zero x hx').hasFDerivWithinAt).mono
        (box_subset_slab (d := d))
    convert h3 using 1
    ext v
    simp only [_root_.zero_apply, _root_.sub_apply, fderivWithin_eq_pair, h2 hx, sub_self]
  have hconst : ∀ x ∈ box d, ∀ y ∈ box d, σ x - u x = σ y - u y := by
    intro x hx y hy
    have h3 := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hd
      (C := 0) (fun _ _ => by simp) hy hx
    rw [zero_mul] at h3
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h3 (norm_nonneg _)))
  have h0 : (0 : Fin (d + 1) → ℝ) ∈ box d := left_mem_Icc.2 zero_le_one
  have h01 : (1 : Fin (d + 1) → ℝ) ∈ box d := right_mem_Icc.2 zero_le_one
  have hbox : ∀ x ∈ box d, σ x = u x := by
    intro x hx
    have e0 := hconst x hx 0 h0
    have e1 := hconst x hx 1 h01
    rw [hu.bottom 0 rfl] at e0
    rw [hu.top 1 rfl] at e1
    linarith [(hσ.mem_Icc 0 (box_subset_slab h0)).1, (hσ.mem_Icc 1 (box_subset_slab h01)).2]
  -- periodicity
  intro x hx
  obtain ⟨k, hy⟩ := exists_shift_mem_box hx
  rw [← hσ.periodic x hx k, ← hu.periodic x hx k]
  exact hbox _ hy

/-- **Calibration on a slab of Minkowski space with toric sections** (Proposition 2.4, Theorem 2.6 (b)).
Let `ρ` be a continuous positive periodic density of integral one on `[0, 1] × ℝ ^ d / ℤ ^ d`, and `u` a
solution of class `C¹` of `div (ρ A(du)) = 0` in the weak sense, with `du` future timelike up to the
faces, `u = 0` on the lower face and `u = 1` on the upper face. Then `u` is a competitor, its entropy
is finite, and for every isotone function `σ` of class `C¹` with values in `[0, 1]`:

* `∫ F(dσ) ρ dx + ∫ log (cosh θ) ρ dx ≤ ∫ F(du) ρ dx`, `θ` being the angle of `dσ` and `du`;
* in particular `∫ F(dσ) ρ dx ≤ ∫ F(du) ρ dx`;
* equality holds if and only if `σ = u` on the slab.

The functional `𝓢_ρ` of the article differs from `∫ F(dσ) ρ dx` by the constant
`-(1 / (d + 1)) ∫ ρ log ρ dx`, independent of `σ`. Nothing is assumed on the values of `σ` on the
faces. The article allows all isotone `σ` (of bounded variation); only `C¹` ones are treated here. -/
theorem slab_calibration {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hu : IsTemporalSolution ρ u) :
    IsCompetitor u ∧
    entropy (mass ρ) (grad u) = ((∫ x, 1 / 2 * log (q (grad u x)) ∂(mass ρ) : ℝ) : EReal) ∧
    ∀ σ, IsCompetitor σ →
      entropy (mass ρ) (grad σ) +
          ((∫⁻ x, ENNReal.ofReal (log (cosh (angle (grad u x) (grad σ x)))) ∂(mass ρ) : ℝ≥0∞) : EReal)
        ≤ entropy (mass ρ) (grad u) ∧
      entropy (mass ρ) (grad σ) ≤ entropy (mass ρ) (grad u) ∧
      (entropy (mass ρ) (grad σ) = entropy (mass ρ) (grad u) ↔ EqOn σ u (slab d)) := by
  have := isProbabilityMeasure_mass hρ
  have hp : ∀ᵐ x ∂(mass ρ), Timelike (grad u x) := (mass_ac ρ).ae_le
    ((ae_restrict_mem measurableSet_box).mono fun x hx => hu.timelike x (box_subset_slab hx))
  have hpi := integrable_logq_grad hρ hu.smooth hu.timelike
  refine ⟨hu.isCompetitor, entropy_eq_integral hp hpi, fun σ hσ => ?_⟩
  have hc : ∀ᵐ x ∂(mass ρ), Causal (grad σ x) := (mass_ac ρ).ae_le
    (ae_box_interior.mono fun x hx => causal_grad hσ hx.2)
  have hv := firstVar_le_one hρ hu hσ
  have hcal := calibration (aesm_grad ρ hu.smooth) (aesm_grad ρ hσ.smooth) hp hpi hc hv
  refine ⟨entropy_add_angle_le (aesm_grad ρ hu.smooth) (aesm_grad ρ hσ.smooth) hp hpi hc hv,
    hcal.1, fun h => eqOn_of_grad_ae_eq hρ hu hσ (hcal.2.1 h), fun h => hcal.2.2 ?_⟩
  refine (mass_ac ρ).ae_le ((ae_restrict_mem measurableSet_box).mono fun x hx => ?_)
  have h1 : fderivWithin ℝ σ (slab d) x = fderivWithin ℝ u (slab d) x :=
    fderivWithin_congr h (h (box_subset_slab hx))
  simp only [grad, h1]

/-! ### The converse: a maximizer solves the equation -/

lemma shift_mem {x : Fin (d + 1) → ℝ} (hx : x ∈ slab d) (k : Fin d → ℤ) : x + shift k ∈ slab d := by
  simpa [slab, shift] using hx

lemma fderivWithin_periodic {f : (Fin (d + 1) → ℝ) → ℝ} (hf : Periodic f) {x : Fin (d + 1) → ℝ}
    (hx : x ∈ slab d) (k : Fin d → ℤ) :
    fderivWithin ℝ f (slab d) (x + shift k) = fderivWithin ℝ f (slab d) x := by
  have h1 : shift k +ᵥ slab d = slab d := by
    ext y
    rw [mem_vadd_set_iff_neg_vadd_mem]
    simp [slab, shift]
  have h2 := fderivWithin_comp_add_right (𝕜 := ℝ) (f := f) (s := slab d) (x := x) (shift k)
  rw [h1] at h2
  rw [← h2]
  exact fderivWithin_congr (fun y hy => hf y hy k) (hf x hx k)

lemma grad_periodic {f : (Fin (d + 1) → ℝ) → ℝ} (hf : Periodic f) {x : Fin (d + 1) → ℝ}
    (hx : x ∈ slab d) (k : Fin d → ℤ) : grad f (x + shift k) = grad f x := by
  simp only [grad, fderivWithin_periodic hf hx k]

lemma grad_add_smul {u φ : (Fin (d + 1) → ℝ) → ℝ} (hu : ContDiffOn ℝ 1 u (slab d))
    (hφ : ContDiffOn ℝ 1 φ (slab d)) (ε : ℝ) {x : Fin (d + 1) → ℝ} (hx : x ∈ slab d) :
    grad (fun y => u y + ε * φ y) x = grad u x + ε • grad φ x := by
  have h1 := ((hu.differentiableOn one_ne_zero x hx).hasFDerivWithinAt.fun_add
    ((hφ.differentiableOn one_ne_zero x hx).hasFDerivWithinAt.const_mul ε)).fderivWithin
      (uniqueDiffOn_slab x hx)
  ext <;> simp [grad, h1]

/-- Small perturbations of a timelike function that keep the boundary values are competitors. -/
lemma exists_perturbation {u φ : (Fin (d + 1) → ℝ) → ℝ} (hs : ContDiffOn ℝ 1 u (slab d))
    (hper : Periodic u) (ht : ∀ x ∈ slab d, Timelike (grad u x))
    (hb : ∀ x : Fin (d + 1) → ℝ, x 0 = 0 → u x = 0)
    (htop : ∀ x : Fin (d + 1) → ℝ, x 0 = 1 → u x = 1)
    (hφ : ContDiffOn ℝ 1 φ (slab d)) (hφp : Periodic φ)
    (hφ0 : ∀ x : Fin (d + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) :
    ∃ ε₀ > 0, ∀ ε, |ε| ≤ ε₀ → IsCompetitor fun y => u y + ε * φ y := by
  have h0box : (0 : Fin (d + 1) → ℝ) ∈ box d := left_mem_Icc.2 zero_le_one
  have hgu := (continuousOn_grad hs).mono (box_subset_slab (d := d))
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_box.exists_isMinOn ⟨0, h0box⟩
    ((continuous_fst.comp_continuousOn hgu).sub (continuous_snd.norm.comp_continuousOn hgu))
  obtain ⟨B, hB⟩ := isCompact_box.exists_bound_of_continuousOn
    ((continuousOn_grad hφ).mono (box_subset_slab (d := d)))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0box)
  set m := (grad u x₀).1 - ‖(grad u x₀).2‖ with hm
  have hm0 : 0 < m := sub_pos.2 (ht x₀ (box_subset_slab hx₀))
  refine ⟨m / (2 * B + 1), by positivity, fun ε hε => ?_⟩
  have hsm : ContDiffOn ℝ 1 (fun y => u y + ε * φ y) (slab d) :=
    hs.add (contDiffOn_const.mul hφ)
  have hpe : Periodic fun y => u y + ε * φ y := fun x hx k => by
    simp only [hper x hx k, hφp x hx k]
  refine isCompetitor_of_timelike hsm hpe ?_ ?_ ?_
  · intro x hx
    obtain ⟨k, hk⟩ := exists_shift_mem_box hx
    rw [← grad_periodic hpe hx k]
    have hz := box_subset_slab hk
    set z := x + shift k
    rw [grad_add_smul hs hφ ε hz]
    have h1 : m ≤ (grad u z).1 - ‖(grad u z).2‖ := hmin hk
    have h2 := hB z hk
    have h3 : |ε| * B * 2 < m := by
      have h4 : |ε| * (2 * B + 1) ≤ m := (le_div_iff₀ (by positivity)).1 hε
      rcases (abs_nonneg ε).eq_or_lt with h5 | h5
      · rw [← h5]; simpa using hm0
      · nlinarith
    have h5 : |ε * (grad φ z).1| ≤ |ε| * B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans h2) (abs_nonneg _)
    have h6 : ‖ε • (grad φ z).2‖ ≤ |ε| * B := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans h2) (abs_nonneg _)
    simp only [Timelike, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h7 := norm_add_le (grad u z).2 (ε • (grad φ z).2)
    linarith [neg_le_of_abs_le h5]
  · intro x hx; simp [hb x hx, hφ0 x (Or.inl hx)]
  · intro x hx; simp [htop x hx, hφ0 x (Or.inr hx)]

/-- **The Euler-Lagrange equation characterizes the maximizer.** Let `u` be a periodic function of
class `C¹` on the slab with future timelike differential up to the faces, `u = 0` on the lower face and
`u = 1` on the upper face. Then `u` maximizes `∫ F(dσ) ρ dx` among the competitors if and only if
`div (ρ A(du)) = 0` in the weak sense. By `slab_calibration` it is then the only maximizer. -/
theorem maximizer_iff_weak_equation {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hs : ContDiffOn ℝ 1 u (slab d)) (hper : Periodic u)
    (ht : ∀ x ∈ slab d, Timelike (grad u x))
    (hb : ∀ x : Fin (d + 1) → ℝ, x 0 = 0 → u x = 0)
    (htop : ∀ x : Fin (d + 1) → ℝ, x 0 = 1 → u x = 1) :
    (∀ σ, IsCompetitor σ → entropy (mass ρ) (grad σ) ≤ entropy (mass ρ) (grad u)) ↔
      ∀ φ : (Fin (d + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab d) → Periodic φ →
        (∀ x : Fin (d + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) →
        ∫ x in box d, fderivWithin ℝ φ (slab d) x (current ρ u x) = 0 := by
  constructor
  swap
  · intro h σ hσ
    exact ((slab_calibration hρ ⟨hs, hper, ht, hb, htop, h⟩).2.2 σ hσ).2.1
  intro hmax φ hφ hφp hφ0
  have hprob := isProbabilityMeasure_mass hρ
  have hp : ∀ᵐ x ∂(mass ρ), Timelike (grad u x) := (mass_ac ρ).ae_le
    ((ae_restrict_mem measurableSet_box).mono fun x hx => ht x (box_subset_slab hx))
  have hpi := integrable_logq_grad hρ hs ht
  have hXc := continuousOn_current hρ.continuousOn hs ht
  have hint : ∀ f : (Fin (d + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 f (slab d) →
      IntegrableOn (fun x => fderivWithin ℝ f (slab d) x (current ρ u x)) (box d) := fun f hf =>
    (((hf.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).clm_apply hXc).mono
      box_subset_slab).integrableOn_compact isCompact_box
  obtain ⟨ε₀, hε₀, hcomp⟩ := exists_perturbation hs hper ht hb htop hφ hφp hφ0
  -- one-sided inequality for both signs
  have key : ∀ ε, |ε| ≤ ε₀ →
      ε * ∫ x in box d, fderivWithin ℝ φ (slab d) x (current ρ u x) ≤ 0 := by
    intro ε hε
    have hv : firstVar (mass ρ) (grad u) (grad fun y => u y + ε * φ y) ≤ 1 := by
      refine first_variation (aesm_grad ρ hs) (aesm_grad ρ (hcomp ε hε).smooth) hp hpi
        ((mass_ac ρ).ae_le (ae_box_interior.mono fun x hx => causal_grad (hcomp ε hε) hx.2)) ?_
      intro t ht'
      have h1 : |t * ε| ≤ ε₀ := by
        rw [abs_mul, abs_of_pos ht'.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht'.2.le).trans hε
      refine le_of_eq_of_le ?_ (hmax _ (hcomp (t * ε) h1))
      refine entropy_congr ((mass_ac ρ).ae_le ((ae_restrict_mem measurableSet_box).mono fun x hx => ?_))
      have hx' := box_subset_slab hx
      simp only [grad_add_smul hs hφ _ hx']
      module
    rw [firstVar_eq hρ hs ht (hcomp ε hε), ENNReal.ofReal_le_one] at hv
    have h2 : ∫ x in box d, fderivWithin ℝ (fun y => u y + ε * φ y) (slab d) x (current ρ u x) =
        (∫ x in box d, fderivWithin ℝ u (slab d) x (current ρ u x)) +
          ε * ∫ x in box d, fderivWithin ℝ φ (slab d) x (current ρ u x) := by
      rw [← MeasureTheory.integral_const_mul, ← integral_add (hint u hs) ((hint φ hφ).const_mul ε)]
      refine setIntegral_congr_fun measurableSet_box fun x hx => ?_
      have hx' := box_subset_slab hx
      simp only [fderivWithin_current, grad_add_smul hs hφ ε hx', pair_add_left, pair_smul_left]
      ring
    rw [h2, integral_current_self hρ ht] at hv
    linarith
  have h1 := key ε₀ (by rw [abs_of_pos hε₀])
  have h2 := key (-ε₀) (by rw [abs_neg, abs_of_pos hε₀])
  exact le_antisymm (nonpos_of_mul_nonpos_right h1 hε₀) (by nlinarith)

/-! ### Classical solutions and explicit examples -/

/-- If the current `ρ A(du)` is differentiable in the open slab with divergence zero, then the
equation holds in the weak sense. -/
theorem weak_of_classical {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hs : ContDiffOn ℝ 1 u (slab d)) (hper : Periodic u)
    (ht : ∀ x ∈ slab d, Timelike (grad u x))
    (hd : ∀ x : Fin (d + 1) → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℝ (current ρ u) x)
    (hdiv : ∀ x : Fin (d + 1) → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 →
      ∑ i, fderiv ℝ (current ρ u) x (Pi.single i 1) i = 0)
    (φ : (Fin (d + 1) → ℝ) → ℝ) (hφ : ContDiffOn ℝ 1 φ (slab d)) (hφp : Periodic φ)
    (hφ0 : ∀ x : Fin (d + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) :
    ∫ x in box d, fderivWithin ℝ φ (slab d) x (current ρ u x) = 0 := by
  let X := current ρ u
  have hXc : ContinuousOn X (slab d) := continuousOn_current hρ.continuousOn hs ht
  let f' : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) := fun x =>
    φ x • fderiv ℝ X x + (fderivWithin ℝ φ (slab d) x).smulRight (X x)
  have hsum : ∀ x : Fin (d + 1) → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 →
      ∑ i, f' x (Pi.single i 1) i = fderivWithin ℝ φ (slab d) x (X x) := by
    intro x hx
    have h1 : ∑ i, f' x (Pi.single i 1) i = φ x * ∑ i, fderiv ℝ X x (Pi.single i 1) i +
        ∑ i, fderivWithin ℝ φ (slab d) x (Pi.single i 1) * X x i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rfl
    rw [h1, hdiv x hx, mul_zero, zero_add]
    conv_rhs => rw [← Finset.univ_sum_single (X x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (X x i) : Fin (d + 1) → ℝ) = X x i • Pi.single i (1 : ℝ) by
      rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]
  have hae : ∀ᵐ x ∂(volume.restrict (box d)),
      ∑ i, f' x (Pi.single i 1) i = fderivWithin ℝ φ (slab d) x (X x) :=
    ae_box_interior.mono fun x hx => hsum x hx.2
  have hi : IntegrableOn (fun x => fderivWithin ℝ φ (slab d) x (X x)) (box d) :=
    (((hφ.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).clm_apply hXc).mono
      box_subset_slab).integrableOn_compact isCompact_box
  have key := integral_divergence_of_hasFDerivAt_off_countable (0 : Fin (d + 1) → ℝ) 1 zero_le_one
    (fun x => φ x • X x) f' ∅ countable_empty
    ((hφ.continuousOn.smul hXc).mono box_subset_slab) (by
      intro x hx
      have hx0 : x 0 ∈ Ioo (0 : ℝ) 1 := hx.1 0 (mem_univ _)
      have h1 := ((hφ.differentiableOn one_ne_zero x
        ⟨hx0.1.le, hx0.2.le⟩).hasFDerivWithinAt).hasFDerivAt (slab_mem_nhds hx0)
      exact h1.smul (hd x hx0).hasFDerivAt)
    (hi.congr (hae.mono fun x hx => hx.symm))
  have h2 : ∫ x in box d, fderivWithin ℝ φ (slab d) x (X x) =
      ∫ x in Icc (0 : Fin (d + 1) → ℝ) 1, ∑ i, f' x (Pi.single i 1) i :=
    integral_congr_ae (hae.mono fun x hx => hx.symm)
  rw [h2, key]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine sub_eq_zero.2 (setIntegral_congr_fun measurableSet_Icc fun x hx => ?_)
  -- the contributions of opposite faces cancel by periodicity, those of `t = 0, 1` vanish
  revert x
  refine Fin.cases ?_ (fun j => ?_) i
  · intro x _
    have e0 := hφ0 (Fin.insertNth 0 ((0 : Fin (d + 1) → ℝ) 0) x) (Or.inl (by simp))
    have e1 := hφ0 (Fin.insertNth 0 ((1 : Fin (d + 1) → ℝ) 0) x) (Or.inr (by simp))
    simp only [e0, e1, zero_smul]
  · intro x hx
    have hz : (Fin.insertNth j.succ ((0 : Fin (d + 1) → ℝ) j.succ) x : Fin (d + 1) → ℝ) ∈ slab d := by
      have h3 : j.succ.succAbove (⟨0, j.pos⟩ : Fin d) = 0 := by
        ext; simp [Fin.succAbove, Fin.lt_def]
      have h4 : (Fin.insertNth j.succ ((0 : Fin (d + 1) → ℝ) j.succ) x : Fin (d + 1) → ℝ) 0 =
          x ⟨0, j.pos⟩ := by
        conv_lhs => rw [← h3]
        exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) _ _ _ _
      change (_ : ℝ) ∈ Icc (0 : ℝ) 1
      rw [h4]
      exact ⟨hx.1 _, hx.2 _⟩
    have h5 : (Fin.insertNth j.succ ((1 : Fin (d + 1) → ℝ) j.succ) x : Fin (d + 1) → ℝ) =
        Fin.insertNth j.succ ((0 : Fin (d + 1) → ℝ) j.succ) x + shift (Pi.single j 1) := by
      funext i
      refine Fin.succAboveCases j.succ ?_ (fun k => ?_) i
      · simp [shift]
      · have h7 : shift (Pi.single j (1 : ℤ)) (j.succ.succAbove k) = 0 := by
          have hne : j.succ.succAbove k ≠ j.succ := Fin.succAbove_ne _ _
          generalize j.succ.succAbove k = l at hne
          revert hne
          refine Fin.cases (fun _ => by simp [shift]) (fun m hm => ?_) l
          have : m ≠ j := fun h => hm (by rw [h])
          simp [shift, this]
        rw [Pi.add_apply, h7]
        simp
    have h6 : X (Fin.insertNth j.succ ((1 : Fin (d + 1) → ℝ) j.succ) x) =
        X (Fin.insertNth j.succ ((0 : Fin (d + 1) → ℝ) j.succ) x) := by
      rw [h5]; simp only [X, current, hρ.periodic _ hz, grad_periodic hper hz]
    simp only [h6]
    rw [h5, hφp _ hz]

lemma hasDerivAt_primitive {r : ℝ → ℝ} (hr : Continuous r) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, r s) (r t) t :=
  intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable _ _)
    (hr.stronglyMeasurableAtFilter _ _) hr.continuousAt

lemma grad_primitive {r : ℝ → ℝ} (hr : Continuous r) {x : Fin (d + 1) → ℝ} (hx : x ∈ slab d) :
    grad (fun x : Fin (d + 1) → ℝ => ∫ t in (0 : ℝ)..(x 0), r t) x = (r (x 0), 0) := by
  have hder := hasDerivAt_primitive hr
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).hasFDerivAt
    (x := x)
  have h2 := (HasDerivAt.comp_hasFDerivAt (h₂ := fun t => ∫ s in (0 : ℝ)..t, r s) x
    (hder (x 0)) h1).hasFDerivWithinAt (s := slab d)
  have h3 := h2.fderivWithin (uniqueDiffOn_slab x hx)
  have h4 : fderivWithin ℝ (fun x : Fin (d + 1) → ℝ => ∫ t in (0 : ℝ)..(x 0), r t) (slab d) x =
    r (x 0) • ContinuousLinearMap.proj 0 := h3
  ext <;> simp [grad, h4]

lemma integral_box_time (r : ℝ → ℝ) : ∫ x in box d, r (x 0) = ∫ t in (0 : ℝ)..1, r t := by
  have h1 : volume.restrict (box d) =
      Measure.pi fun _ : Fin (d + 1) => (volume : Measure ℝ).restrict (Icc 0 1) := by
    rw [box, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    rfl
  let f : Fin (d + 1) → ℝ → ℝ := Fin.cons r fun _ _ => 1
  have h2 : ∀ x : Fin (d + 1) → ℝ, r (x 0) = ∏ i, f i (x i) := fun x => by
    simp [Fin.prod_univ_succ, f]
  simp_rw [h1, h2]
  rw [integral_fintype_prod_eq_prod, Fin.prod_univ_succ,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  simp [f]

/-- **Densities that depend on time only.** Let `r > 0` be continuous with `∫₀¹ r = 1`. For the
density `ρ x = r (x 0)`, the function `u x = ∫₀^{x 0} r` is a temporal solution, whatever the number
`d` of space dimensions. So the hypotheses of `slab_calibration` can be satisfied, and `u` is the unique
maximizer. -/
theorem isTemporalSolution_of_time_density {r : ℝ → ℝ} (hr : Continuous r) (hr0 : ∀ t, 0 < r t)
    (hr1 : ∫ t in (0 : ℝ)..1, r t = 1) :
    IsDensity (fun x : Fin (d + 1) → ℝ => r (x 0)) ∧
    IsTemporalSolution (fun x : Fin (d + 1) → ℝ => r (x 0))
      (fun x : Fin (d + 1) → ℝ => ∫ t in (0 : ℝ)..(x 0), r t) := by
  have hder := hasDerivAt_primitive hr
  have hprim : ContDiff ℝ 1 (fun t => ∫ s in (0 : ℝ)..t, r s) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hder t).differentiableAt, ?_⟩
    rwa [show deriv (fun t => ∫ s in (0 : ℝ)..t, r s) = r from funext fun t => (hder t).deriv]
  have hs : ContDiffOn ℝ 1 (fun x : Fin (d + 1) → ℝ => ∫ t in (0 : ℝ)..(x 0), r t) (slab d) :=
    (hprim.comp (by fun_prop : ContDiff ℝ 1 fun x : Fin (d + 1) → ℝ => x 0)).contDiffOn
  have hper : Periodic (fun x : Fin (d + 1) → ℝ => ∫ t in (0 : ℝ)..(x 0), r t) := fun x _ k => by
    simp [shift]
  have hgrad : ∀ x ∈ slab d,
      grad (fun x : Fin (d + 1) → ℝ => ∫ t in (0 : ℝ)..(x 0), r t) x = (r (x 0), 0) :=
    fun x hx => grad_primitive hr hx
  have ht : ∀ x ∈ slab d,
      Timelike (grad (fun x : Fin (d + 1) → ℝ => ∫ t in (0 : ℝ)..(x 0), r t) x) := fun x hx => by
    rw [hgrad x hx]; simpa [Timelike] using hr0 (x 0)
  have hden : IsDensity (fun x : Fin (d + 1) → ℝ => r (x 0)) := by
    refine ⟨(hr.comp (continuous_apply 0)).continuousOn, fun x _ k => by simp [shift],
      fun x _ => hr0 _, ?_⟩
    rw [integral_box_time, hr1]
  have hcur : ∀ x ∈ slab d, current (fun x : Fin (d + 1) → ℝ => r (x 0))
      (fun x : Fin (d + 1) → ℝ => ∫ t in (0 : ℝ)..(x 0), r t) x = Pi.single 0 1 := by
    intro x hx
    have hne := (hr0 (x 0)).ne'
    rw [current, hgrad x hx]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unsplit, A, sharp, q]; field_simp
    · simp [unsplit, A, sharp, q]
  have hev : ∀ x : Fin (d + 1) → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 →
      HasFDerivAt (current (fun x : Fin (d + 1) → ℝ => r (x 0))
        (fun x : Fin (d + 1) → ℝ => ∫ t in (0 : ℝ)..(x 0), r t))
        (0 : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) x := fun x hx =>
    (hasFDerivAt_const (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ) x).congr_of_eventuallyEq
      (mem_of_superset (slab_mem_nhds hx) hcur)
  refine ⟨hden, hs, hper, ht, fun x hx => by simp [hx], fun x hx => by simp [hx, hr1], ?_⟩
  exact weak_of_classical hden hs hper ht (fun x hx => (hev x hx).differentiableAt)
    fun x hx => by simp [(hev x hx).fderiv]

/-- **The uniform density.** Among the isotone functions `σ` of class `C¹` on
`[0, 1] × ℝ ^ d / ℤ ^ d` with values in `[0, 1]`, `∫ ½ log (q (dσ)) dx ≤ 0`, with equality if and only
if `σ` is the time coordinate. -/
theorem uniform_density (σ : (Fin (d + 1) → ℝ) → ℝ) (hσ : IsCompetitor σ) :
    entropy (volume.restrict (box d)) (grad σ) ≤ 0 ∧
      (entropy (volume.restrict (box d)) (grad σ) = 0 ↔ ∀ x ∈ slab d, σ x = x 0) := by
  obtain ⟨h1, h2⟩ := isTemporalSolution_of_time_density (d := d) (r := fun _ => (1 : ℝ))
    continuous_const (fun _ => one_pos) (by simp)
  have hm : mass (fun _ : Fin (d + 1) → ℝ => (1 : ℝ)) = volume.restrict (box d) := by
    simp [mass]
  obtain ⟨h3, h4, h5⟩ := slab_calibration h1 h2
  have h6 := h5 σ hσ
  rw [hm] at h4 h6
  have h7 : ∫ x in box d, 1 / 2 * log (q (grad
      (fun x : Fin (d + 1) → ℝ => ∫ _ in (0 : ℝ)..(x 0), (1 : ℝ)) x)) = 0 := by
    refine integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_box).mono fun x hx => ?_)
    have h8 : grad (fun x : Fin (d + 1) → ℝ => ∫ _ in (0 : ℝ)..(x 0), (1 : ℝ)) x = (1, 0) :=
      grad_primitive (r := fun _ => (1 : ℝ)) continuous_const (box_subset_slab hx)
    change 1 / 2 * log (q (grad
      (fun x : Fin (d + 1) → ℝ => ∫ _ in (0 : ℝ)..(x 0), (1 : ℝ)) x)) = 0
    rw [h8]
    simp [q]
  rw [h7, EReal.coe_zero] at h4
  rw [h4] at h6
  refine ⟨h6.2.1, h6.2.2.trans ⟨fun h x hx => ?_, fun h x hx => ?_⟩⟩
  · simpa using h hx
  · simpa using h x hx

end Slab
end EntropicTime
