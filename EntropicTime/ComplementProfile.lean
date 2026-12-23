module

public import Mathlib
public import EntropicTime.Trajectories

/-!
# Complements: the stability profile in one dimension

For a non-decreasing `g : (0, 1) → [0, 1]` with `g' > 0` almost everywhere, let `I₁(g) = -∫ log g'` and
`W(g) = ∫ |g x - x| dx`. This file proves the inequalities used in Theorem 7.12:

* `two_mul_sq_le` : `2 |g h - h|² ≤ I₁(g)` for every `h`;
* `J0_le` : `J₀(W(g)) ≤ I₁(g)`, where `J₀` is the Legendre transform of `c(a) = log (sinh (a/2) / (a/2))`
  (Lemma C.1 of Article A);
* `six_mul_sq_le_J0` : `6 d² ≤ J₀(d)`;
* `gExp_eq` : equality for the functions `g_a`, and `exists_gExp` : they reach every value of `W` in
  `(0, 1/2)`.

The proof of `J0_le` is different from the one of Article A. It is a verification argument: the value
function of the control problem "minimize `∫ (-log g' - a |g - x|)`" is explicit, and it is monotone along
every non-decreasing `g`, jumps included. No rearrangement and no duality for the transport distance are
needed.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.Complement

/-- `c(a) = log (sinh (a/2) / (a/2))`, with `c(0) = 0`. -/
noncomputable def logSinhc (a : ℝ) : ℝ := Real.log (Real.sinh (a / 2) / (a / 2))

/-- `J₀`, the Legendre transform of `c`, with values in `[0, +∞]`. -/
noncomputable def J0 (d : ℝ) : EReal := ⨆ a : ℝ, ((a * d - logSinhc a : ℝ) : EReal)

@[simp] lemma logSinhc_zero : logSinhc 0 = 0 := by simp [logSinhc]

lemma logSinhc_neg (a : ℝ) : logSinhc (-a) = logSinhc a := by
  simp only [logSinhc, neg_div, Real.sinh_neg, div_neg, neg_neg]

lemma logSinhc_abs (a : ℝ) : logSinhc |a| = logSinhc a := by
  rcases abs_choice a with h | h <;> rw [h]
  exact logSinhc_neg a

lemma sinh_le {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.exp (x ^ 2 / 6) := by
  have h1 := Real.hasSum_sinh x
  have h2 : HasSum (fun n : ℕ => x * ((x ^ 2 / 6) ^ n / n.factorial)) (x * Real.exp (x ^ 2 / 6)) := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / 6)).mul_left x
  refine hasSum_le (fun n => ?_) h1 h2
  have h3 : ((6 ^ n * n.factorial : ℕ) : ℝ) ≤ ((2 * n + 1).factorial : ℕ) := by
    norm_cast
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, Nat.factorial_succ (2 * n + 1 + 1),
        Nat.factorial_succ (2 * n + 1), Nat.factorial_succ n, pow_succ]
      calc 6 ^ n * 6 * ((n + 1) * n.factorial) = (6 * (n + 1)) * (6 ^ n * n.factorial) := by ring
        _ ≤ ((2 * n + 1 + 1 + 1) * (2 * n + 1 + 1)) * (2 * n + 1).factorial :=
          Nat.mul_le_mul (by nlinarith) ih
        _ = _ := by ring
  have h4 : x * ((x ^ 2 / 6) ^ n / n.factorial) = x ^ (2 * n + 1) / ((6 ^ n * n.factorial : ℕ) : ℝ) := by
    push_cast; rw [div_pow, pow_succ x (2 * n), pow_mul]; field_simp
  rw [h4]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h3

lemma logSinhc_nonneg (a : ℝ) : 0 ≤ logSinhc a := by
  rw [← logSinhc_abs]
  rcases (abs_nonneg a).eq_or_lt with h | h
  · rw [← h]; simp
  · refine Real.log_nonneg ((one_le_div (by positivity)).2 (Real.self_le_sinh_iff.2 (by positivity)))

lemma logSinhc_le (a : ℝ) : logSinhc a ≤ a ^ 2 / 24 := by
  rw [← logSinhc_abs, ← sq_abs]
  rcases (abs_nonneg a).eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 : 0 < |a| / 2 := by positivity
    have h2 := sinh_le h1.le
    rw [logSinhc, Real.log_le_iff_le_exp (div_pos (Real.sinh_pos_iff.2 h1) h1), div_le_iff₀ h1]
    refine h2.trans (le_of_eq ?_)
    rw [mul_comm]; congr 2; ring

/-- `6 d² ≤ J₀(d)`. -/
theorem six_mul_sq_le_J0 (d : ℝ) : ((6 * d ^ 2 : ℝ) : EReal) ≤ J0 d := by
  refine le_trans ?_ (le_iSup (fun a : ℝ => ((a * d - logSinhc a : ℝ) : EReal)) (12 * d))
  rw [EReal.coe_le_coe_iff]
  have := logSinhc_le (12 * d)
  nlinarith

/-! ### The value function -/

/-- `κ_a(y) = a / (e^a - e^{a y})`. -/
noncomputable def kap (a y : ℝ) : ℝ := a / (Real.exp a - Real.exp (a * y))

/-- The value function of the control problem. -/
noncomputable def val (a x y : ℝ) : ℝ := (1 - x) * (Real.log ((1 - x) * kap a y) + a * (1 + x) / 2)

lemma kap_pos {a y : ℝ} (ha : a ≠ 0) (hy : y < 1) : 0 < kap a y := by
  rcases lt_or_gt_of_ne ha with h | h
  · refine div_pos_of_neg_of_neg h (sub_neg.2 (Real.exp_lt_exp.2 (by nlinarith)))
  · exact div_pos h (sub_pos.2 (Real.exp_lt_exp.2 (by nlinarith)))

lemma kap_mono {a y z : ℝ} (ha : a ≠ 0) (hz : z < 1) (hyz : y ≤ z) : kap a y ≤ kap a z := by
  have h1 := kap_pos ha hz
  have h2 := kap_pos ha (hyz.trans_lt hz)
  have e1 : (kap a y)⁻¹ = (Real.exp a - Real.exp (a * y)) / a := by rw [kap, inv_div]
  have e2 : (kap a z)⁻¹ = (Real.exp a - Real.exp (a * z)) / a := by rw [kap, inv_div]
  rw [← inv_le_inv₀ h1 h2, e1, e2]
  rcases lt_or_gt_of_ne ha with h | h
  · refine div_le_div_of_nonpos_of_le h.le (sub_le_sub_left (Real.exp_le_exp.2 (by nlinarith)) _)
  · exact div_le_div_of_nonneg_right (sub_le_sub_left (Real.exp_le_exp.2 (by nlinarith)) _) h.le

lemma val_mono_right {a x y z : ℝ} (ha : a ≠ 0) (hx : x < 1) (hz : z < 1) (hyz : y ≤ z) :
    val a x y ≤ val a x z := by
  have h1 : 0 < 1 - x := sub_pos.2 hx
  refine mul_le_mul_of_nonneg_left (add_le_add_left (Real.log_le_log
    (mul_pos h1 (kap_pos ha (hyz.trans_lt hz))) (mul_le_mul_of_nonneg_left (kap_mono ha hz hyz) h1.le)) _) h1.le

lemma val_neg {a x y : ℝ} (ha : a ≠ 0) (hx : x < 1) (hy : y < 1) :
    val (-a) x y = val a x y + a * (1 - x) * (y - x) := by
  have h1 : 0 < 1 - x := sub_pos.2 hx
  have h2 : kap (-a) y = kap a y * Real.exp (a + a * y) := by
    have h3 : Real.exp a - Real.exp (a * y) ≠ 0 := by
      rw [sub_ne_zero]; intro h
      have := mul_left_cancel₀ ha ((mul_one a).trans (Real.exp_injective h))
      linarith
    have h4 : Real.exp (-a) - Real.exp (-a * y) = -(Real.exp a - Real.exp (a * y)) *
        Real.exp (-(a + a * y)) := by
      rw [neg_mul (Real.exp a - _), sub_mul, ← Real.exp_add, ← Real.exp_add]
      rw [show a + -(a + a * y) = -a * y by ring, show a * y + -(a + a * y) = -a by ring]; ring
    rw [kap, kap, h4, Real.exp_neg]
    field_simp
  rw [val, val, h2, ← mul_assoc, Real.log_mul (mul_pos h1 (kap_pos ha hy)).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  ring

/-- The value function increases enough along every curve. -/
lemma hasDerivAt_val {a x v : ℝ} {g : ℝ → ℝ} (ha : a ≠ 0) (hx : x < 1) (hy : g x < 1)
    (hg : HasDerivAt g v x) (hv : 0 < v) :
    ∃ D, HasDerivAt (fun s => val a s (g s)) D x ∧ Real.log v + a * (g x - x) ≤ D := by
  have h1 : 0 < 1 - x := sub_pos.2 hx
  have hk := kap_pos ha hy
  have hden : Real.exp a - Real.exp (a * g x) ≠ 0 := by
    intro h; rw [kap, h, div_zero] at hk; exact lt_irrefl _ hk
  have h2 : HasDerivAt (fun s => 1 - s) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have h3 : HasDerivAt (fun s => kap a (g s)) (kap a (g x) ^ 2 * Real.exp (a * g x) * v) x := by
    have h := ((hg.const_mul a).exp.const_sub (Real.exp a)).inv hden |>.const_mul a
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · rw [kap]; field_simp
    · simp [kap, div_eq_mul_inv]
  have h4 := (h2.mul h3).log (mul_pos h1 hk).ne'
  have h5 : HasDerivAt (fun s => a * (1 + s) / 2) (a / 2) x := by
    simpa using (((hasDerivAt_id x).const_add 1).const_mul a).div_const 2
  have h6 := h2.mul (h4.add h5)
  refine ⟨_, h6, ?_⟩
  have h7 : 0 < (1 - x) * kap a (g x) := mul_pos h1 hk
  have h8 := Real.log_le_sub_one_of_pos (mul_pos (mul_pos h7 (Real.exp_pos (a * g x))) hv)
  rw [Real.log_mul (mul_pos h7 (Real.exp_pos _)).ne' hv.ne', Real.log_mul h7.ne' (Real.exp_pos _).ne',
    Real.log_exp] at h8
  have h9 : (1 - x) * ((-1 * kap a (g x) + (1 - x) * (kap a (g x) ^ 2 * Real.exp (a * g x) * v)) /
      ((1 - x) * kap a (g x))) = -1 + (1 - x) * kap a (g x) * Real.exp (a * g x) * v := by
    field_simp
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [mul_add (1 - x) (_ / _), h9]
  nlinarith

lemma val_add_mono {a y C : ℝ} (ha : a ≠ 0) (hy : y < 1) (hC : Real.log (kap a y) + |a| + 1 ≤ C)
    {x x' : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hx' : x' ∈ Ico (0 : ℝ) 1) (h : x ≤ x') :
    val a x y + C * x ≤ val a x' y + C * x' := by
  have hk := kap_pos ha hy
  have hd : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivAt (fun s => val a s y + C * s)
      (-Real.log ((1 - s) * kap a y) - a * s - 1 + C) s := by
    intro s hs
    have h1 : 0 < 1 - s := sub_pos.2 hs.2
    have h2 : HasDerivAt (fun s => 1 - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    have h4 := (h2.mul_const (kap a y)).log (mul_pos h1 hk).ne'
    have h5 : HasDerivAt (fun s => a * (1 + s) / 2) (a / 2) s := by
      simpa using (((hasDerivAt_id s).const_add 1).const_mul a).div_const 2
    have h6 := (h2.mul (h4.add h5)).add ((hasDerivAt_id s).const_mul C)
    refine h6.congr_deriv ?_
    simp only [Pi.add_apply]
    field_simp; ring
  have hm : MonotoneOn (fun s => val a s y + C * s) (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs := interior_subset hs
    rw [(hd s hs).deriv]
    have h1 : Real.log ((1 - s) * kap a y) ≤ Real.log (kap a y) :=
      Real.log_le_log (mul_pos (sub_pos.2 hs.2) hk) (by nlinarith [hs.1])
    have h2 : a * s ≤ |a| := (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg hs.1]; exact mul_le_of_le_one_right (abs_nonneg a) hs.2.le)
    linarith
  exact hm hx hx' h

lemma val_zero {a : ℝ} (ha : a ≠ 0) : val a 0 0 = -logSinhc a := by
  have h1 : Real.sinh (a / 2) = (Real.exp a - 1) * Real.exp (-(a / 2)) / 2 := by
    rw [Real.sinh_eq, sub_mul, ← Real.exp_add]; ring_nf
  have h2 := kap_pos ha (show (0 : ℝ) < 1 by norm_num)
  have h3 : Real.exp a - 1 ≠ 0 := by
    intro h; rw [kap, mul_zero, Real.exp_zero, h, div_zero] at h2; exact lt_irrefl _ h2
  have h4 : Real.sinh (a / 2) / (a / 2) = (kap a 0)⁻¹ * Real.exp (-(a / 2)) := by
    rw [h1, kap, mul_zero, Real.exp_zero]; field_simp
  rw [logSinhc, h4, Real.log_mul (inv_pos.2 h2).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_inv, val]
  simp; ring

/-! ### The inequality -/

/-- The inequality for a function that stays below `1 - δ`. -/
lemma profile_aux {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) {g g' : ℝ → ℝ} (hg : MonotoneOn g (Ioo 0 1))
    (h01 : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∈ Icc (0 : ℝ) (1 - δ))
    (hd : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), HasDerivAt g (g' s) s ∧ 0 < g' s)
    (hi : IntegrableOn (fun s => Real.log (g' s)) (Ioo 0 1)) (hj : IntegrableOn (fun s => |g s - s|) (Ioo 0 1)) :
    ∫ s in Ioo (0 : ℝ) 1, (Real.log (g' s) + a * |g s - s|) ≤ logSinhc a := by
  have ha' : a ≠ 0 := ha.ne'
  have hna : -a ≠ 0 := neg_ne_zero.2 ha'
  have hz : 1 - δ < 1 := by linarith
  set C := max (Real.log (kap a (1 - δ)) + |a| + 1) (Real.log (kap (-a) (1 - δ)) + |-a| + 1) with hC
  set m : ℝ → ℝ := fun s => min (val a s (g s)) (val (-a) s (g s)) with hm
  have hlt : ∀ s ∈ Ioo (0 : ℝ) 1, g s < 1 := fun s hs => (h01 s hs).2.trans_lt hz
  have hmono : ∀ b : ℝ, b ≠ 0 → Real.log (kap b (1 - δ)) + |b| + 1 ≤ C →
      MonotoneOn (fun s => val b s (g s) + C * s) (Ioo 0 1) := by
    intro b hb hbC s hs t ht hst
    have h1 := val_mono_right hb hs.2 (hlt t ht) (hg hs ht hst)
    have h2 := val_add_mono (C := C) hb (hlt t ht) ((by
      have := Real.log_le_log (kap_pos hb (hlt t ht)) (kap_mono hb hz (h01 t ht).2)
      linarith)) ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩ hst
    simp only; linarith
  have hM : MonotoneOn (fun s => m s + C * s) (Ioo 0 1) := by
    intro s hs t ht hst
    have h1 := hmono a ha' (le_max_left _ _) hs ht hst
    have h2 := hmono (-a) hna (le_max_right _ _) hs ht hst
    simp only [hm] at h1 h2 ⊢
    rw [← min_add_add_right, ← min_add_add_right]
    exact min_le_min h1 h2
  -- the derivative of `m`
  have hder : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Real.log (g' s) + a * |g s - s| + C ≤ deriv (fun s => m s + C * s) s := by
    have h1 := hM.ae_differentiableWithinAt_of_mem
    filter_upwards [hd, ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae h1] with s h2 hs h3
    have h4 : HasDerivAt (fun s => m s + C * s) (deriv (fun s => m s + C * s) s) s :=
      ((h3 hs).differentiableAt (Ioo_mem_nhds hs.1 hs.2)).hasDerivAt
    obtain ⟨D1, e1, f1⟩ := hasDerivAt_val ha' hs.2 (hlt s hs) h2.1 h2.2
    obtain ⟨D2, e2, f2⟩ := hasDerivAt_val hna hs.2 (hlt s hs) h2.1 h2.2
    have hC' : HasDerivAt (fun s : ℝ => C * s) C s := by simpa using (hasDerivAt_id s).const_mul C
    have h1s : 0 < 1 - s := sub_pos.2 hs.2
    have hvn := val_neg ha' hs.2 (hlt s hs)
    rcases le_total s (g s) with h | h
    · have h5 : m s = val a s (g s) := min_eq_left (by
        rw [hvn]; linarith [mul_nonneg (mul_nonneg ha.le h1s.le) (sub_nonneg.2 h)])
      have h6 := (e1.add hC').sub h4
      have h7 : IsLocalMin ((fun s => val a s (g s)) + (fun s => C * s) - fun s => m s + C * s) s :=
        Eventually.of_forall fun t => by
          simp only [Pi.sub_apply, Pi.add_apply, h5]
          have : m t ≤ val a t (g t) := min_le_left _ _
          linarith
      have h8 := h7.hasDerivAt_eq_zero h6
      rw [abs_of_nonneg (sub_nonneg.2 h)]; linarith
    · have h5 : m s = val (-a) s (g s) := min_eq_right (by
        rw [hvn]; nlinarith [mul_nonneg (mul_nonneg ha.le h1s.le) (sub_nonneg.2 h)])
      have h6 := (e2.add hC').sub h4
      have h7 : IsLocalMin ((fun s => val (-a) s (g s)) + (fun s => C * s) - fun s => m s + C * s) s :=
        Eventually.of_forall fun t => by
          simp only [Pi.sub_apply, Pi.add_apply, h5]
          have : m t ≤ val (-a) t (g t) := min_le_right _ _
          linarith
      have h8 := h7.hasDerivAt_eq_zero h6
      rw [abs_of_nonpos (sub_nonpos.2 h)]; linarith
  have hint : IntegrableOn (fun s => Real.log (g' s) + a * |g s - s|) (Ioo 0 1) := hi.add (hj.const_mul a)
  -- on `[e, 1 - e]`
  have key : ∀ e ∈ Ioo (0 : ℝ) (1 / 2), ∫ s in e..(1 - e), (Real.log (g' s) + a * |g s - s|) ≤
      val a (1 - e) (1 - δ) - min (val a e 0) (val (-a) e 0) := by
    intro e he
    have h1 : e ∈ Ioo (0 : ℝ) 1 := ⟨he.1, by linarith [he.2]⟩
    have h2 : 1 - e ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [he.2], by linarith [he.1]⟩
    have h3 : e ≤ 1 - e := by linarith [he.2]
    have hsub : uIcc e (1 - e) ⊆ Ioo (0 : ℝ) 1 := by
      rw [uIcc_of_le h3]; exact fun x hx => ⟨h1.1.trans_le hx.1, hx.2.trans_lt h2.2⟩
    have hsub' : Ioc e (1 - e) ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨h1.1.trans hx.1, hx.2.trans_lt h2.2⟩
    have h4 := (hM.mono hsub).intervalIntegral_deriv_mem_uIcc.2
    rw [max_eq_right (sub_nonneg.2 (hM h1 h2 h3))] at h4
    have h5 : IntervalIntegrable (fun s => Real.log (g' s) + a * |g s - s|) volume e (1 - e) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h3).2 (hint.mono_set hsub')
    have h6 : ∫ s in e..(1 - e), (Real.log (g' s) + a * |g s - s| + C) ≤
        ∫ s in e..(1 - e), deriv (fun s => m s + C * s) s := by
      refine intervalIntegral.integral_mono_ae_restrict h3 (h5.add intervalIntegrable_const)
        (hM.mono hsub).intervalIntegrable_deriv ?_
      have : ∀ᵐ s ∂(volume.restrict (Icc e (1 - e))), Real.log (g' s) + a * |g s - s| + C ≤
          deriv (fun s => m s + C * s) s :=
        ae_restrict_of_ae_restrict_of_subset (uIcc_of_le h3 ▸ hsub) hder
      exact this
    rw [intervalIntegral.integral_add h5 intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul] at h6
    have h7 : m (1 - e) ≤ val a (1 - e) (1 - δ) :=
      (min_le_left _ _).trans (val_mono_right ha' h2.2 hz (h01 _ h2).2)
    have h8 : min (val a e 0) (val (-a) e 0) ≤ m e :=
      min_le_min (val_mono_right ha' h1.2 (hlt e h1) (h01 _ h1).1)
        (val_mono_right hna h1.2 (hlt e h1) (h01 _ h1).1)
    linarith
  -- the limit
  have hcont : ∀ b : ℝ, b ≠ 0 → Tendsto (fun e => val b e 0) (𝓝[>] 0) (𝓝 (val b 0 0)) := by
    intro b hb
    have hk := kap_pos hb (show (0 : ℝ) < 1 by norm_num)
    have : ContinuousAt (fun e => val b e 0) 0 := by
      unfold val
      have e1 : ContinuousAt (fun e : ℝ => (1 - e) * kap b 0) 0 := by fun_prop
      have e2 : ContinuousAt (fun e : ℝ => 1 - e) 0 := by fun_prop
      have e3 : ContinuousAt (fun e : ℝ => b * (1 + e) / 2) 0 := by fun_prop
      exact e2.mul ((e1.log (by simpa using hk.ne')).add e3)
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have hk := kap_pos ha' hz
  have h1 : Tendsto (fun e => val a (1 - e) (1 - δ)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : (fun e => val a (1 - e) (1 - δ)) = fun e => (kap a (1 - δ))⁻¹ *
        ((e * kap a (1 - δ)) * Real.log (e * kap a (1 - δ))) + e * (a * (2 - e) / 2) := by
      ext e; simp only [val, sub_sub_cancel]; field_simp; ring
    have h3 : Continuous fun e => (kap a (1 - δ))⁻¹ *
        ((e * kap a (1 - δ)) * Real.log (e * kap a (1 - δ))) + e * (a * (2 - e) / 2) :=
      (continuous_const.mul (Real.continuous_mul_log.comp (continuous_id.mul continuous_const))).add
        (by fun_prop)
    rw [h2]
    have h4 := h3.tendsto 0
    simp only [zero_mul, mul_zero, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have h2 := h1.sub ((hcont a ha').min (hcont (-a) hna))
  rw [val_zero ha', val_zero hna, logSinhc_neg, min_self, zero_sub, neg_neg] at h2
  have hid : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h3 : AECover (volume.restrict (Ioo (0 : ℝ) 1)) (𝓝[>] 0) fun e : ℝ => Ioc e (1 - e) :=
    aecover_Ioo_of_Ioc hid (by simpa using hid.const_sub 1)
  have h4 := h3.integral_tendsto_of_countably_generated hint
  refine le_of_tendsto_of_tendsto h4 h2 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with e he
  have h5 := key e he
  have h6 : e ≤ 1 - e := by linarith [he.2]
  have h7 : Ioc e (1 - e) ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨he.1.trans hx.1, hx.2.trans_lt (by linarith [he.1])⟩
  rw [intervalIntegral.integral_of_le h6] at h5
  rwa [Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left h7]

/-- A profile: a non-decreasing `g : (0, 1) → [0, 1]`, possibly with jumps, with the derivative `g' > 0`
almost everywhere, and `log g'` integrable. -/
structure IsProfile (g g' : ℝ → ℝ) : Prop where
  mono : MonotoneOn g (Ioo 0 1)
  mem : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∈ Icc (0 : ℝ) 1
  deriv : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), HasDerivAt g (g' s) s ∧ 0 < g' s
  log : IntegrableOn (fun s => Real.log (g' s)) (Ioo 0 1)

lemma integrableOn_abs {g : ℝ → ℝ} (hg : MonotoneOn g (Ioo 0 1))
    (h01 : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∈ Icc (0 : ℝ) 1) : IntegrableOn (fun s => |g s - s|) (Ioo 0 1) := by
  refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
    (((aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hg).sub aemeasurable_id).abs).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have := h01 s hs
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_le.2 ⟨by linarith [this.1, hs.2], by linarith [this.2, hs.1]⟩

lemma IsProfile.integral_deriv_le {g g' : ℝ → ℝ} (h : IsProfile g g') {a b A B : ℝ}
    (hsub : Ioo a b ⊆ Ioo 0 1) (hm : ∀ s ∈ Ioo a b, g s ∈ Icc A B) (hAB : A ≤ B) :
    IntegrableOn g' (Ioo a b) ∧ ∫ s in Ioo a b, g' s ≤ B - A := by
  have hd : ∀ᵐ s ∂(volume.restrict (Ioo a b)), HasDerivAt g (g' s) s ∧ 0 < g' s :=
    ae_restrict_of_ae_restrict_of_subset hsub h.deriv
  have hdm : AEMeasurable g' (volume.restrict (Ioo a b)) :=
    (measurable_deriv g).aemeasurable.congr (hd.mono fun s hs => hs.1.deriv)
  have h1 : ∫⁻ s in Ioo a b, ENNReal.ofReal (g' s) ≤ ENNReal.ofReal (B - A) := by
    set S := Ioo a b ∩ {s | DifferentiableAt ℝ g s} with hS
    have hSm : MeasurableSet S := measurableSet_Ioo.inter (measurableSet_of_differentiableAt ℝ g)
    have hSe : (S : Set ℝ) =ᵐ[volume] Ioo a b := by
      have := (ae_restrict_iff' measurableSet_Ioo).1 hd
      filter_upwards [this] with s hs
      exact Iff.intro (fun h => h.1) fun h => ⟨h, (hs h).1.differentiableAt⟩
    rw [lintegral_congr_ae (hd.mono fun s hs => by rw [← hs.1.deriv]), ← Measure.restrict_congr_set hSe,
      lintegral_deriv_eq_volume_image_of_monotoneOn hSm
      (fun s hs => hs.2.hasDerivAt.hasDerivWithinAt) (h.mono.mono (inter_subset_left.trans hsub))]
    calc volume (g '' S) ≤ volume (Icc A B) := measure_mono (by
          rintro _ ⟨s, hs, rfl⟩; exact hm s hs.1)
      _ = _ := by simp
  have h0 : 0 ≤ᵐ[volume.restrict (Ioo a b)] g' := hd.mono fun s hs => hs.2.le
  have h2 : IntegrableOn g' (Ioo a b) := ⟨hdm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal h0]; exact h1.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨h2, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h2 h0] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hAB)).1 h1

/-- **The profile inequality**: `a W(g) - c(a) ≤ I₁(g)` for every real `a`. -/
theorem profile_ineq {g g' : ℝ → ℝ} (h : IsProfile g g') (a : ℝ) :
    a * (∫ s in Ioo (0 : ℝ) 1, |g s - s|) - logSinhc a ≤ -∫ s in Ioo (0 : ℝ) 1, Real.log (g' s) := by
  have hj := integrableOn_abs h.mono h.mem
  have hW : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, |g s - s| := integral_nonneg fun s => abs_nonneg _
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain ⟨h1, h2⟩ := h.integral_deriv_le le_rfl h.mem zero_le_one
    have h3 : ∫ s in Ioo (0 : ℝ) 1, Real.log (g' s) ≤ ∫ s in Ioo (0 : ℝ) 1, (g' s - 1) :=
      integral_mono_ae h.log (h1.sub (integrableOn_const (by simp)))
        (h.deriv.mono fun s hs => Real.log_le_sub_one_of_pos hs.2)
    rw [integral_sub h1 (integrableOn_const (by simp))] at h3
    simp at h3 ⊢; linarith
  -- reduction to `a > 0`
  suffices H : ∀ b : ℝ, 0 < b → b * (∫ s in Ioo (0 : ℝ) 1, |g s - s|) - logSinhc b ≤
      -∫ s in Ioo (0 : ℝ) 1, Real.log (g' s) by
    have h1 := H |a| (abs_pos.2 ha0)
    rw [logSinhc_abs] at h1
    linarith [mul_le_mul_of_nonneg_right (le_abs_self a) hW]
  intro b hb
  -- contraction by `1 - δ`
  have key : ∀ δ ∈ Ioo (0 : ℝ) 1, b * ((∫ s in Ioo (0 : ℝ) 1, |g s - s|) - δ) - logSinhc b +
      Real.log (1 - δ) ≤ -∫ s in Ioo (0 : ℝ) 1, Real.log (g' s) := by
    intro δ hδ
    have hd0 : 0 < 1 - δ := sub_pos.2 hδ.2
    have h1 : MonotoneOn (fun s => (1 - δ) * g s) (Ioo 0 1) := fun s hs t ht hst =>
      mul_le_mul_of_nonneg_left (h.mono hs ht hst) hd0.le
    have h2 : ∀ s ∈ Ioo (0 : ℝ) 1, (1 - δ) * g s ∈ Icc (0 : ℝ) (1 - δ) := fun s hs =>
      ⟨mul_nonneg hd0.le (h.mem s hs).1, mul_le_of_le_one_right hd0.le (h.mem s hs).2⟩
    have h2' : ∀ s ∈ Ioo (0 : ℝ) 1, (1 - δ) * g s ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨(h2 s hs).1, (h2 s hs).2.trans (by linarith [hδ.1])⟩
    have h3 : (fun s => Real.log ((1 - δ) * g' s)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun s => Real.log (1 - δ) + Real.log (g' s) :=
      h.deriv.mono fun s hs => Real.log_mul hd0.ne' hs.2.ne'
    have hc : IntegrableOn (fun _ : ℝ => Real.log (1 - δ)) (Ioo 0 1) := integrableOn_const (by simp)
    have h4 : IntegrableOn (fun s => Real.log ((1 - δ) * g' s)) (Ioo 0 1) :=
      (hc.add h.log).congr h3.symm
    have hj' := integrableOn_abs h1 h2'
    have h5 := profile_aux hb hδ.1 h1 h2
      (h.deriv.mono fun s hs => ⟨hs.1.const_mul (1 - δ), mul_pos hd0 hs.2⟩) h4 hj'
    rw [integral_add h4 (hj'.const_mul b), integral_congr_ae h3, integral_add hc h.log,
      MeasureTheory.integral_const_mul] at h5
    simp only [MeasureTheory.integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
      Real.volume_real_Ioo_of_le zero_le_one, sub_zero, smul_eq_mul, one_mul] at h5
    have h6 : (∫ s in Ioo (0 : ℝ) 1, |g s - s|) - δ ≤ ∫ s in Ioo (0 : ℝ) 1, |(1 - δ) * g s - s| := by
      have h7 : ∫ s in Ioo (0 : ℝ) 1, (|g s - s| - δ) ≤ ∫ s in Ioo (0 : ℝ) 1, |(1 - δ) * g s - s| := by
        refine setIntegral_mono_on (hj.sub (integrableOn_const (by simp))) hj' measurableSet_Ioo fun s hs => ?_
        have h8 := abs_sub_abs_le_abs_sub (g s - s) ((1 - δ) * g s - s)
        have h9 : |(g s - s) - ((1 - δ) * g s - s)| ≤ δ := by
          rw [show (g s - s) - ((1 - δ) * g s - s) = δ * g s by ring, abs_of_nonneg
            (mul_nonneg hδ.1.le (h.mem s hs).1)]
          exact mul_le_of_le_one_right hδ.1.le (h.mem s hs).2
        linarith
      rw [integral_sub hj (integrableOn_const (by simp))] at h7
      simpa using h7
    linarith [mul_le_mul_of_nonneg_left h6 hb.le]
  have hlim : Tendsto (fun δ : ℝ => b * ((∫ s in Ioo (0 : ℝ) 1, |g s - s|) - δ) - logSinhc b +
      Real.log (1 - δ)) (𝓝[>] 0) (𝓝 (b * (∫ s in Ioo (0 : ℝ) 1, |g s - s|) - logSinhc b)) := by
    have : ContinuousAt (fun δ : ℝ => b * ((∫ s in Ioo (0 : ℝ) 1, |g s - s|) - δ) - logSinhc b +
      Real.log (1 - δ)) 0 := by
      generalize (∫ s in Ioo (0 : ℝ) 1, |g s - s|) = W
      generalize logSinhc b = c
      have e1 : ContinuousAt (fun δ : ℝ => b * (W - δ) - c) 0 := by fun_prop
      have e2 : ContinuousAt (fun δ : ℝ => 1 - δ) 0 := by fun_prop
      exact e1.add (e2.log (by norm_num))
    have h1 := this.tendsto
    simp only [sub_zero, Real.log_one, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ using key δ hδ)

/-- **Lemma C.1 of Article A**: `J₀(W(g)) ≤ I₁(g)`. -/
theorem J0_le {g g' : ℝ → ℝ} (h : IsProfile g g') :
    J0 (∫ s in Ioo (0 : ℝ) 1, |g s - s|) ≤ ((-∫ s in Ioo (0 : ℝ) 1, Real.log (g' s) : ℝ) : EReal) :=
  iSup_le fun a => EReal.coe_le_coe_iff.2 (profile_ineq h a)

/-! ### Pinsker's inequality along the curve -/

/-- Pinsker's inequality for two points. -/
lemma pinsker_two {h q : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    2 * (h - q) ^ 2 ≤ h * Real.log (h / q) + (1 - h) * Real.log ((1 - h) / (1 - q)) := by
  let F : ℝ → ℝ := fun q => -(h * Real.log q) - (1 - h) * Real.log (1 - q) - 2 * (h - q) ^ 2
  have hF : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt F ((q - h) * (1 / (q * (1 - q)) - 4)) q := by
    intro q hq
    have h1 : q ≠ 0 := hq.1.ne'
    have h2 : 1 - q ≠ 0 := (sub_pos.2 hq.2).ne'
    have h3 : HasDerivAt (fun s : ℝ => 1 - s) (-1) q := by simpa using (hasDerivAt_id q).const_sub 1
    have h4 : HasDerivAt (fun s : ℝ => h - s) (-1) q := by simpa using (hasDerivAt_id q).const_sub h
    have h5 := (((Real.hasDerivAt_log h1).const_mul h).neg.sub ((h3.log h2).const_mul (1 - h))).sub
      ((h4.pow 2).const_mul 2)
    refine h5.congr_deriv ?_
    field_simp; ring
  have hsgn : ∀ q ∈ Ioo (0 : ℝ) 1, 0 ≤ 1 / (q * (1 - q)) - 4 := by
    intro q hq
    have : 0 < q * (1 - q) := mul_pos hq.1 (sub_pos.2 hq.2)
    rw [sub_nonneg, le_div_iff₀ this]
    nlinarith [sq_nonneg (2 * q - 1)]
  have hmin : F h ≤ F q := by
    rcases le_total h q with hle | hle
    · have hs : Icc h q ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨hh.1.trans_le hx.1, hx.2.trans_lt hq.2⟩
      refine monotoneOn_of_deriv_nonneg (convex_Icc h q)
        (fun x hx => (hF x (hs hx)).continuousAt.continuousWithinAt)
        (fun x hx => (hF x (hs (interior_subset hx))).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_) (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle
      have hx' := interior_subset hx
      rw [(hF x (hs hx')).deriv]
      exact mul_nonneg (sub_nonneg.2 hx'.1) (hsgn x (hs hx'))
    · have hs : Icc q h ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨hq.1.trans_le hx.1, hx.2.trans_lt hh.2⟩
      refine antitoneOn_of_deriv_nonpos (convex_Icc q h)
        (fun x hx => (hF x (hs hx)).continuousAt.continuousWithinAt)
        (fun x hx => (hF x (hs (interior_subset hx))).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_) (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle
      have hx' := interior_subset hx
      rw [(hF x (hs hx')).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx'.2) (hsgn x (hs hx'))
  rw [Real.log_div hh.1.ne' hq.1.ne', Real.log_div (sub_pos.2 hh.2).ne' (sub_pos.2 hq.2).ne']
  simp only [F, sub_self] at hmin
  nlinarith

/-- `log t ≤ c t - 1 - log c`. -/
lemma log_le_tangent {t c : ℝ} (ht : 0 < t) (hc : 0 < c) : Real.log t ≤ c * t - 1 - Real.log c := by
  have := Real.log_le_sub_one_of_pos (mul_pos hc ht)
  rw [Real.log_mul hc.ne' ht.ne'] at this; linarith

/-- **`2 |g h - h|² ≤ I₁(g)` for every `h`** (Theorem 7.12(a), on one curve). -/
theorem two_mul_sq_le {g g' : ℝ → ℝ} (h : IsProfile g g') {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    2 * |g s - s| ^ 2 ≤ -∫ t in Ioo (0 : ℝ) 1, Real.log (g' t) := by
  have hs1 : Ioo 0 s ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hs.2.le
  have hs2 : Ioo s 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hs.1.le
  obtain ⟨i1, l1⟩ := h.integral_deriv_le (A := 0) (B := g s) hs1
    (fun t ht => ⟨(h.mem t (hs1 ht)).1, h.mono (hs1 ht) hs ht.2.le⟩) (h.mem s hs).1
  obtain ⟨i2, l2⟩ := h.integral_deriv_le (A := g s) (B := 1) hs2
    (fun t ht => ⟨h.mono hs (hs2 ht) ht.1.le, (h.mem t (hs2 ht)).2⟩) (h.mem s hs).2
  -- `g s` is not `0` or `1`
  have hpos : ∀ {a b : ℝ}, a < b → Ioo a b ⊆ Ioo (0 : ℝ) 1 → IntegrableOn g' (Ioo a b) →
      0 < ∫ t in Ioo a b, g' t := by
    intro a b hab hsub hint
    have hd := ae_restrict_of_ae_restrict_of_subset hsub h.deriv
    rw [integral_pos_iff_support_of_nonneg_ae (hd.mono fun t ht => ht.2.le) hint]
    have : (volume.restrict (Ioo a b)) (Function.support g')ᶜ = 0 := by
      have h5 : ∀ᵐ t ∂(volume.restrict (Ioo a b)), t ∈ Function.support g' := hd.mono fun t ht => ht.2.ne'
      exact h5
    have h1 : 0 < (volume.restrict (Ioo a b)) univ := by simp [hab]
    by_contra h2
    have h3 := measure_union_le (μ := volume.restrict (Ioo a b)) (Function.support g') (Function.support g')ᶜ
    rw [union_compl_self, this, nonpos_iff_eq_zero.1 (not_lt.1 h2), add_zero] at h3
    exact absurd h1 (not_lt.2 h3)
  have hq : g s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hpos hs.1 hs1 i1], by linarith [hpos hs.2 hs2 i2]⟩
  have hq2 : 0 < 1 - g s := sub_pos.2 hq.2
  have hs3 : 0 < 1 - s := sub_pos.2 hs.2
  have hpart : ∀ {a b c : ℝ}, a ≤ b → 0 < c → Ioo a b ⊆ Ioo (0 : ℝ) 1 → IntegrableOn g' (Ioo a b) →
      ∫ t in Ioo a b, Real.log (g' t) ≤ c * (∫ t in Ioo a b, g' t) - (b - a) * (1 + Real.log c) := by
    intro a b c hab hc hsub hint
    have h1 : ∫ t in Ioo a b, Real.log (g' t) ≤ ∫ t in Ioo a b, (c * g' t - (1 + Real.log c)) :=
      integral_mono_ae (h.log.mono_set hsub) ((hint.const_mul c).sub (integrableOn_const (by simp)))
        ((ae_restrict_of_ae_restrict_of_subset hsub h.deriv).mono fun t ht => by
          have := log_le_tangent ht.2 hc
          change Real.log (g' t) ≤ c * g' t - (1 + Real.log c)
          linarith)
    rw [integral_sub (hint.const_mul c) (integrableOn_const (by simp)), MeasureTheory.integral_const_mul] at h1
    simpa [Real.volume_real_Ioo_of_le hab] using h1
  have p1 := hpart hs.1.le (div_pos hs.1 hq.1) hs1 i1
  have p2 := hpart hs.2.le (div_pos hs3 hq2) hs2 i2
  have hsplit : ∫ t in Ioo (0 : ℝ) 1, Real.log (g' t) =
      (∫ t in Ioo 0 s, Real.log (g' t)) + ∫ t in Ioo s 1, Real.log (g' t) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hs.1.le,
      ← intervalIntegral.integral_of_le hs.2.le]
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).2 (h.log.mono_set hs1)
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).2 (h.log.mono_set hs2)
  have q1 : s / g s * (∫ t in Ioo 0 s, g' t) ≤ s := by
    refine (mul_le_mul_of_nonneg_left l1 (div_pos hs.1 hq.1).le).trans (le_of_eq ?_)
    have := hq.1.ne'; field_simp; ring
  have q2 : (1 - s) / (1 - g s) * (∫ t in Ioo s 1, g' t) ≤ 1 - s := by
    refine (mul_le_mul_of_nonneg_left l2 (div_pos hs3 hq2).le).trans (le_of_eq ?_)
    have := hq2.ne'; field_simp
  have h3 := pinsker_two hs hq
  have h4 : (g s - s) ^ 2 = (s - g s) ^ 2 := by ring
  rw [sq_abs, hsplit, h4]
  rw [sub_zero] at p1
  linarith

/-! ### The extremal profiles -/

/-- `g_a(x) = log (1 + (e^a - 1) x) / a`. The function `1 - g_a(1 - x)` of the article is `g_{-a}`. -/
noncomputable def gExp (a x : ℝ) : ℝ := Real.log (1 + (Real.exp a - 1) * x) / a

noncomputable def gExp' (a x : ℝ) : ℝ := (Real.exp a - 1) / a / (1 + (Real.exp a - 1) * x)

section
variable {a : ℝ}

lemma gExp_arg_pos (a : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < 1 + (Real.exp a - 1) * x := by
  nlinarith [mul_nonneg (Real.exp_pos a).le hx.1, hx.2, Real.exp_pos a, hx.1]

lemma gExp_const_pos (ha : a ≠ 0) : 0 < (Real.exp a - 1) / a := by
  rcases lt_or_gt_of_ne ha with h | h
  · exact div_pos_of_neg_of_neg (by linarith [(show Real.exp a < 1 by simpa using Real.exp_lt_exp.2 h)]) h
  · exact div_pos (by linarith [Real.one_lt_exp_iff.2 h]) h

lemma gExp_zero (a : ℝ) : gExp a 0 = 0 := by simp [gExp]

lemma gExp_one (ha : a ≠ 0) : gExp a 1 = 1 := by
  rw [gExp, mul_one, add_sub_cancel, Real.log_exp, div_self ha]

lemma one_sub_gExp (ha : a ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 - gExp a (1 - x) = gExp (-a) x := by
  have h1 := gExp_arg_pos (-a) hx
  have h2 : 1 + (Real.exp a - 1) * (1 - x) = Real.exp a * (1 + (Real.exp (-a) - 1) * x) := by
    have : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (-x) * this
  rw [gExp, gExp, h2, Real.log_mul (Real.exp_pos a).ne' h1.ne', Real.log_exp]
  field_simp; ring

lemma hasDerivAt_gExp {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivAt (gExp a) (gExp' a x) x := by
  have h1 := ((((hasDerivAt_id x).const_mul (Real.exp a - 1)).const_add 1).log
    (gExp_arg_pos a hx).ne').div_const a
  refine h1.congr_deriv ?_
  simp only [gExp', id]; ring

lemma gExp'_pos (ha : a ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < gExp' a x :=
  div_pos (gExp_const_pos ha) (gExp_arg_pos a hx)

lemma log_gExp' (ha : a ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.log (gExp' a x) = Real.log ((Real.exp a - 1) / a) - a * gExp a x := by
  rw [gExp', Real.log_div (gExp_const_pos ha).ne' (gExp_arg_pos a hx).ne', gExp]; field_simp

lemma gExp_mono (ha : a ≠ 0) : MonotoneOn (gExp a) (Icc 0 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun x hx => (hasDerivAt_gExp hx).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_gExp (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => by
      rw [(hasDerivAt_gExp (interior_subset hx)).deriv]; exact (gExp'_pos ha (interior_subset hx)).le

lemma gExp_mem (ha : a ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : gExp a x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← gExp_zero a]; exact gExp_mono ha (by simp) hx hx.1
  · rw [← gExp_one ha]; exact gExp_mono ha hx (by simp) hx.2

lemma continuousOn_gExp : ContinuousOn (gExp a) (Icc 0 1) := fun _ hx =>
  (hasDerivAt_gExp hx).continuousAt.continuousWithinAt

lemma isProfile_gExp (ha : a ≠ 0) : IsProfile (gExp a) (gExp' a) where
  mono := (gExp_mono ha).mono Ioo_subset_Icc_self
  mem s hs := gExp_mem ha (Ioo_subset_Icc_self hs)
  deriv := (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
    ⟨hasDerivAt_gExp (Ioo_subset_Icc_self hs), gExp'_pos ha (Ioo_subset_Icc_self hs)⟩
  log := by
    have h : ContinuousOn (fun s => Real.log ((Real.exp a - 1) / a) - a * gExp a s) (Icc 0 1) :=
      continuousOn_const.sub (continuousOn_const.mul continuousOn_gExp)
    refine ((h.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun (fun s hs => ?_)
      measurableSet_Ioo
    exact (log_gExp' ha (Ioo_subset_Icc_self hs)).symm

/-- `g_a` is above the diagonal for `a > 0` and below it for `a < 0`. -/
lemma gExp_side (ha : a ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |a| * |gExp a x - x| = a * (gExp a x - x) := by
  rw [← abs_mul, abs_of_nonneg]
  have h1 := convexOn_exp.2 (mem_univ 0) (mem_univ a) (sub_nonneg.2 hx.2) hx.1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h1
  have h2 : x * a ≤ Real.log (1 + (Real.exp a - 1) * x) := by
    rw [Real.le_log_iff_exp_le (gExp_arg_pos a hx)]; linarith
  have h3 : a * gExp a x = Real.log (1 + (Real.exp a - 1) * x) := by rw [gExp]; field_simp
  rw [mul_sub, h3]; linarith

lemma log_const (ha : a ≠ 0) : Real.log ((Real.exp a - 1) / a) = a / 2 + logSinhc a := by
  have h1 := val_zero ha
  have h2 : kap a 0 = ((Real.exp a - 1) / a)⁻¹ := by rw [kap, mul_zero, Real.exp_zero, inv_div]
  rw [val, h2] at h1
  simp only [sub_zero, one_mul, add_zero, mul_one, Real.log_inv] at h1
  linarith

/-- **The profiles `g_a` give equality**: `I₁(g_a) = |a| W(g_a) - c(a)`. -/
theorem gExp_eq' (ha : a ≠ 0) : -∫ s in Ioo (0 : ℝ) 1, Real.log (gExp' a s) =
    |a| * (∫ s in Ioo (0 : ℝ) 1, |gExp a s - s|) - logSinhc |a| := by
  have hg : IntegrableOn (gExp a) (Ioo 0 1) :=
    (continuousOn_gExp.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hx : IntegrableOn (fun x : ℝ => x) (Ioo 0 1) :=
    (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h0 : ∫ x in Ioo (0 : ℝ) 1, x = 1 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
  rw [setIntegral_congr_fun measurableSet_Ioo (fun s hs => log_gExp' ha (Ioo_subset_Icc_self hs)),
    integral_sub (integrableOn_const (by simp)) (hg.const_mul a), ← MeasureTheory.integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioo (fun s hs => gExp_side ha (Ioo_subset_Icc_self hs)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, integral_sub hg hx, h0,
    log_const ha, logSinhc_abs]
  simp only [MeasureTheory.integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    Real.volume_real_Ioo_of_le zero_le_one, sub_zero, smul_eq_mul, one_mul]
  ring

/-- **Equality in `J₀(W(g)) ≤ I₁(g)` for the profiles `g_a`**, `a ≠ 0` (Theorem 7.12(c)). -/
theorem gExp_eq (ha : a ≠ 0) : ((-∫ s in Ioo (0 : ℝ) 1, Real.log (gExp' a s) : ℝ) : EReal) =
    J0 (∫ s in Ioo (0 : ℝ) 1, |gExp a s - s|) := by
  refine le_antisymm ?_ (J0_le (isProfile_gExp ha))
  rw [gExp_eq' ha]
  exact le_iSup (fun b : ℝ => ((b * (∫ s in Ioo (0 : ℝ) 1, |gExp a s - s|) - logSinhc b : ℝ) : EReal)) |a|

/-- `W(g_a) = e^a / (e^a - 1) - 1 / a - 1 / 2 = c'(a)` for `a > 0`. -/
lemma integral_gExp_sub (ha : 0 < a) : ∫ s in Ioo (0 : ℝ) 1, |gExp a s - s| =
    Real.exp a / (Real.exp a - 1) - 1 / a - 1 / 2 := by
  have hk : 0 < Real.exp a - 1 := by linarith [Real.one_lt_exp_iff.2 ha]
  have h1 : ∀ s ∈ Ioo (0 : ℝ) 1, |gExp a s - s| = gExp a s - s := fun s hs => by
    have h := gExp_side ha.ne' (Ioo_subset_Icc_self hs)
    rw [abs_of_pos ha] at h; exact mul_left_cancel₀ ha.ne' h
  rw [setIntegral_congr_fun measurableSet_Ioo h1, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  let G : ℝ → ℝ := fun s => ((1 + (Real.exp a - 1) * s) * Real.log (1 + (Real.exp a - 1) * s) -
    (Real.exp a - 1) * s) / (Real.exp a - 1) / a - s ^ 2 / 2
  have hG : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt G (gExp a s - s) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hp := gExp_arg_pos a hs
    have e1 : HasDerivAt (fun s => 1 + (Real.exp a - 1) * s) (Real.exp a - 1) s := by
      simpa using ((hasDerivAt_id s).const_mul (Real.exp a - 1)).const_add 1
    have e2 : HasDerivAt (fun s => (Real.exp a - 1) * s) (Real.exp a - 1) s := by
      simpa using (hasDerivAt_id s).const_mul (Real.exp a - 1)
    have e3 := ((((e1.mul (e1.log hp.ne')).sub e2).div_const (Real.exp a - 1)).div_const a).sub
      ((hasDerivAt_pow 2 s).div_const 2)
    refine e3.congr_deriv ?_
    rw [gExp]
    have hk' := hk.ne'
    have hp' := hp.ne'
    field_simp; simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((continuousOn_gExp.sub continuousOn_id).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable]
  have hk' := hk.ne'
  simp only [G, mul_one, add_sub_cancel, Real.log_exp, mul_zero, add_zero, Real.log_one, sub_zero]
  field_simp; ring

/-- Every value in `(0, 1/2)` is reached by `W(g_a)`, with `a > 0`. -/
theorem exists_gExp {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ a : ℝ, 0 < a ∧ ∫ s in Ioo (0 : ℝ) 1, |gExp a s - s| = κ := by
  have h0 : 0 < 6 * κ := by linarith [hκ.1]
  have h1 : 0 < 1 / 2 - κ := sub_pos.2 hκ.2
  have h2 : 6 * κ ≤ 1 / (1 / 2 - κ) := by
    rw [le_div_iff₀ h1]; nlinarith [sq_nonneg (κ - 1 / 4)]
  have hc : ContinuousOn (fun a : ℝ => Real.exp a / (Real.exp a - 1) - 1 / a - 1 / 2)
      (Icc (6 * κ) (1 / (1 / 2 - κ))) := by
    have hp : ∀ a ∈ Icc (6 * κ) (1 / (1 / 2 - κ)), 0 < a := fun a ha => h0.trans_le ha.1
    refine ((Real.continuous_exp.continuousOn.div (by fun_prop) fun a ha => ?_).sub
      (continuousOn_const.div continuousOn_id fun a ha => (hp a ha).ne')).sub continuousOn_const
    linarith [Real.one_lt_exp_iff.2 (hp a ha)]
  have e1 : Real.exp (6 * κ) / (Real.exp (6 * κ) - 1) - 1 / (6 * κ) - 1 / 2 ≤ κ := by
    rw [← integral_gExp_sub h0]
    set W := ∫ s in Ioo (0 : ℝ) 1, |gExp (6 * κ) s - s| with hW
    have hW0 : 0 ≤ W := integral_nonneg fun s => abs_nonneg _
    have h3 := (six_mul_sq_le_J0 W).trans (gExp_eq h0.ne').ge
    rw [EReal.coe_le_coe_iff, gExp_eq' h0.ne', abs_of_pos h0] at h3
    have h4 := logSinhc_nonneg (6 * κ)
    by_contra h5
    nlinarith [mul_pos (hκ.1.trans (not_le.1 h5)) (sub_pos.2 (not_le.1 h5))]
  have e2 : κ ≤ Real.exp (1 / (1 / 2 - κ)) / (Real.exp (1 / (1 / 2 - κ)) - 1) - 1 / (1 / (1 / 2 - κ)) - 1 / 2 := by
    have h3 : 0 < Real.exp (1 / (1 / 2 - κ)) - 1 := by linarith [Real.one_lt_exp_iff.2 (one_div_pos.2 h1)]
    have h4 : 1 ≤ Real.exp (1 / (1 / 2 - κ)) / (Real.exp (1 / (1 / 2 - κ)) - 1) := by
      rw [one_le_div h3]; linarith
    rw [one_div_one_div]; linarith
  obtain ⟨a, ha, hae⟩ := intermediate_value_Icc h2 hc ⟨e1, e2⟩
  exact ⟨a, h0.trans_le ha.1, (integral_gExp_sub (h0.trans_le ha.1)).trans hae⟩

end

end EntropicTime.Complement
