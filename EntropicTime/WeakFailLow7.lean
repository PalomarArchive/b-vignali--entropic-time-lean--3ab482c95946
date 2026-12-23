module

public import Mathlib
public import EntropicTime.WeakFailLow6

/-!
# The weak Euler-Lagrange equation can fail: a density bounded below (Theorem 10.1, first density)

`weak_equation_can_fail_low`: in dimension `1 + 1` there are a density `ρ`, bounded below by a positive
constant and in `L^p` for every `p < 2`, and a continuous isotone function `u`, with a weak differential in
every `L^r`, `r < ∞`, which is the unique maximizer of the entropy among all isotone functions, and for which
`div (ρ A(du)) = (1/3) (δ_Q - δ_P)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.WeakFail.Low

/-! ## Absolute continuity on the vertical lines -/

/-- A line `p + b = c` meets the border of the fan at most once, if `c ≠ log 2`. -/
lemma border_unique {c : ℝ} (hc : c ≠ Real.log 2) : {p : ℝ | p - gg p = c}.Subsingleton := by
  have hd : ∀ p, HasDerivAt (fun p => p - gg p) (1 - dgg p) p := fun p =>
    (hasDerivAt_id p).sub (hasDerivAt_gg p)
  have hmono : StrictMonoOn (fun p => p - gg p) (Iic (1 + Real.log 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic _)
      (fun p _ => (hd p).continuousAt.continuousWithinAt) fun p hp => ?_
    rw [interior_Iic] at hp
    have hp : p < 1 + Real.log 2 := hp
    have h1 : G p < 2 := by
      rcases le_total p 1 with h | h
      · rw [G_of_le h]; linarith
      · rw [G_of_ge h, ← Real.lt_log_iff_exp_lt two_pos]; linarith
    rw [(hd p).deriv, dgg, max_eq_left (by linarith), inv_one, one_mul, dG]
    have : max 1 (G p) < 2 := max_lt one_lt_two h1
    linarith
  have hlt : ∀ p, p - gg p = c → p < 1 + Real.log 2 := by
    intro p hp
    by_contra h
    have h := not_lt.1 h
    have h1 : 2 ≤ Real.exp (p - 1) := by
      rw [← Real.log_le_iff_le_exp two_pos]; linarith
    refine hc ?_
    rw [← hp, gg, G_of_ge (by linarith [log_two_bounds.1]), H_of_ge (by linarith),
      Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
    ring
  intro p hp p' hp'
  exact hmono.injOn (hlt p hp).le (hlt p' hp').le (hp.trans hp'.symm)

lemma mem_Reg_of {z : ℝ × ℝ} (h : z ∈ K) (h1 : z.2 ≠ 0) (h2 : z.1 ≠ 1) (h3 : z.1 - gg z.1 ≠ z.1 + z.2) :
    z ∈ Reg lab :=
  ⟨h, h1, h2, fun h4 => h3 (by rw [lab_border h.1 (by linarith [h.1, h.2.2.1]) h4]; ring)⟩

lemma diff_low {z : ℝ × ℝ} (h : z ∈ Reg lab) : DifferentiableAt ℝ A₀.low z := by
  obtain ⟨C, -, hb⟩ := low_deriv one_pos
  obtain ⟨_, _, hL, -⟩ := hb z h
  exact hL.differentiableAt

lemma countable_affine {s : Set ℝ} (hs : s.Subsingleton) (α β : ℝ) (hα : α ≠ 0) :
    {t : ℝ | α * t + β ∈ s}.Countable := by
  refine Set.Subsingleton.countable fun t ht t' ht' => ?_
  have := hs ht ht'
  exact mul_left_cancel₀ hα (by linarith)

/-- On a vertical line, `u` is differentiable outside a countable set of times. -/
lemma diff_line {x : ℝ} (h0 : 0 < dist0 x) (h1 : dist0 x < 1 / 2) (h2 : 16 * dist0 x ≠ Real.log 2)
    (h3 : 8 - 16 * dist0 x ≠ Real.log 2) : ∃ s : Set ℝ, s.Countable ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ s → DifferentiableAt ℝ (fun t => A₀.u ![t, x]) t := by
  set Y := dist0 x with hY
  have eP : ∀ t, nullP ![t, x] = 2 - 8 * t + 8 * Y := fun t => by simp [nullP, hY]
  have eB : ∀ t, nullB ![t, x] = 8 * t + 8 * Y - 2 := fun t => by simp [nullB, hY]
  have sing : ∀ c : ℝ, ({c} : Set ℝ).Subsingleton := fun c => subsingleton_singleton
  refine ⟨{t | 8 * t + (8 * Y - 2) ∈ ({0} : Set ℝ)} ∪ ({t | -8 * t + (2 + 8 * Y) ∈ ({1} : Set ℝ)} ∪
    ({t | -8 * t + (2 + 8 * Y) ∈ {p : ℝ | p - gg p = 16 * Y}} ∪
    ({t | -8 * t + (2 + 8 * Y) ∈ ({0} : Set ℝ)} ∪
    ({t | -8 * t + (10 - 8 * Y) ∈ ({0} : Set ℝ)} ∪ ({t | 8 * t + (-2 - 8 * Y) ∈ ({1} : Set ℝ)} ∪
    {t | 8 * t + (-2 - 8 * Y) ∈ {p : ℝ | p - gg p = 8 - 16 * Y}}))))), ?_, fun t ht hs => ?_⟩
  · exact (countable_affine (sing _) _ _ (by norm_num)).union
      ((countable_affine (sing _) _ _ (by norm_num)).union
      ((countable_affine (border_unique h2) _ _ (by norm_num)).union
      ((countable_affine (sing _) _ _ (by norm_num)).union
      ((countable_affine (sing _) _ _ (by norm_num)).union
      ((countable_affine (sing _) _ _ (by norm_num)).union
      (countable_affine (border_unique h3) _ _ (by norm_num)))))))
  · simp only [mem_union, mem_ofPred_eq, mem_singleton_iff, not_or] at hs
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hs
    rcases lt_or_gt_of_ne n4 with h | h
    · -- above the front
      have hK : ((8 * t + (-2 - 8 * Y), -8 * t + (10 - 8 * Y)) : ℝ × ℝ) ∈ K :=
        ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith, by
          simp only; linarith [ht.2]⟩
      have hR := mem_Reg_of hK n5 n6 (by
        simp only; intro h'; exact n7 (by rw [h']; ring))
      have hd := diff_low hR
      have hl : DifferentiableAt ℝ (fun t : ℝ => ((8 * t + (-2 - 8 * Y), -8 * t + (10 - 8 * Y)) : ℝ × ℝ)) t := by
        fun_prop
      have hc := (hd.comp (f := fun t : ℝ => ((8 * t + (-2 - 8 * Y), -8 * t + (10 - 8 * Y)) : ℝ × ℝ))
        t hl).const_sub 1
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (f := fun t : ℝ => -8 * t + (2 + 8 * Y)) (g := fun _ => 0) (by fun_prop)
        (by fun_prop)).mem_nhds h] with r hr
      have hr : -8 * r + (2 + 8 * Y) < 0 := hr
      rw [A₀.u_upper (by rw [eP]; linarith), eP, eB]
      simp only [Function.comp]
      congr 2; ext <;> simp only <;> ring
    · -- below the front
      have hK : ((-8 * t + (2 + 8 * Y), 8 * t + (8 * Y - 2)) : ℝ × ℝ) ∈ K :=
        ⟨h, by simp only; linarith, by simp only; linarith, by simp only; linarith [ht.1]⟩
      have hR := mem_Reg_of hK n1 n2 (by
        simp only; intro h'; exact n3 (by rw [h']; ring))
      have hd := diff_low hR
      have hl : DifferentiableAt ℝ (fun t : ℝ => ((-8 * t + (2 + 8 * Y), 8 * t + (8 * Y - 2)) : ℝ × ℝ)) t := by
        fun_prop
      have hc := hd.comp (f := fun t : ℝ => ((-8 * t + (2 + 8 * Y), 8 * t + (8 * Y - 2)) : ℝ × ℝ)) t hl
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (f := fun _ : ℝ => (0 : ℝ)) (g := fun t => -8 * t + (2 + 8 * Y)) (by fun_prop)
        (by fun_prop)).mem_nhds h] with r hr
      have hr : 0 < -8 * r + (2 + 8 * Y) := hr
      rw [A₀.u_lower (by rw [eP]; linarith), eP, eB]
      simp only [Function.comp]
      congr 1; ext <;> simp only <;> ring

lemma countable_dist0 (c : ℝ) : {x : ℝ | dist0 x = c}.Countable := by
  refine ((countable_range fun n : ℤ => (n : ℝ) + c).union
    (countable_range fun n : ℤ => (n : ℝ) - c)).mono fun x hx => ?_
  have hx : |x - round x| = c := hx
  rcases abs_choice (x - round x) with h | h
  · exact Or.inl ⟨round x, by simp only; linarith⟩
  · exact Or.inr ⟨round x, by simp only; linarith⟩

/-- `u` is absolutely continuous on almost every vertical line, with the values `0` and `1` at the ends. -/
theorem isAbsContOnLines : Sobolev.IsAbsContOnLines (d := 1) A₀.u := by
  have h1 : ∀ᵐ y : Fin 1 → ℝ, dist0 (y 0) ≠ 0 ∧ dist0 (y 0) ≠ 1 / 2 ∧ dist0 (y 0) ≠ Real.log 2 / 16 ∧
      dist0 (y 0) ≠ (8 - Real.log 2) / 16 := by
    have h2 : ∀ᵐ x : ℝ, dist0 x ≠ 0 ∧ dist0 x ≠ 1 / 2 ∧ dist0 x ≠ Real.log 2 / 16 ∧
        dist0 x ≠ (8 - Real.log 2) / 16 := by
      filter_upwards [(countable_dist0 0).ae_notMem volume, (countable_dist0 (1 / 2)).ae_notMem volume,
        (countable_dist0 (Real.log 2 / 16)).ae_notMem volume,
        (countable_dist0 ((8 - Real.log 2) / 16)).ae_notMem volume] with x a b c d using ⟨a, b, c, d⟩
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 1 => (volume : Measure ℝ)) 0).ae h2
  filter_upwards [h1, Sobolev.ae_fiber_of_ae (Sobolev.ae_differentiableAt_of_isotone A₀.u_isIsotone)]
    with y hy hyd
  obtain ⟨a1, a2, a3, a4⟩ := hy
  set g : ℝ → ℝ := fun t => A₀.u ![t, y 0] with hg
  have e : ∀ t, Sobolev.pt t y = ![t, y 0] := fun t => by
    funext i; fin_cases i <;> rfl
  have e' : ∀ t, A₀.u (Sobolev.pt t y) = g t := fun t => by rw [e]
  have hg0 : g 0 = 0 := A₀.u_bottom (by simp)
  have hg1 : g 1 = 1 := A₀.u_top (by simp)
  have hgc : Continuous g := by
    have : Continuous fun t : ℝ => (![t, y 0] : Fin 2 → ℝ) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_id
      · exact continuous_const
    exact A₀.continuous_u.comp this
  have hgm : MonotoneOn g (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro s hs t ht hst
    refine A₀.u_isIsotone.isotone _ (show (![s, y 0] : Fin 2 → ℝ) ∈ slab 1 from by simpa [slab] using hs) _
      (show (![t, y 0] : Fin 2 → ℝ) ∈ slab 1 from by simpa [slab] using ht) (causalLE_iff.2 ?_)
    simpa using hst
  have hint := hgm.intervalIntegrable_deriv
  obtain ⟨s, hs, hsd⟩ := diff_line (lt_of_le_of_ne (dist0_nonneg _) (Ne.symm a1))
    (lt_of_le_of_ne (dist0_le _) a2) (fun h => a3 (by linarith)) (fun h => a4 (by linarith))
  have hd : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), deriv g t = (grad A₀.u (Sobolev.pt t y)).1 := by
    have h01 : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [h01, ae_restrict_of_ae hyd] with t ht htd
    have h3 := (htd ht).hasFDerivAt.comp_hasDerivAt t (Sobolev.hasDerivAt_pt t y)
    have h4 : (fun t => A₀.u (Sobolev.pt t y)) = g := funext e'
    have h5 : HasDerivAt g (fderiv ℝ A₀.u (Sobolev.pt t y) (Sobolev.e₀ 1)) t := by rw [← h4]; exact h3
    rw [h5.deriv]
    show _ = fderivWithin ℝ A₀.u (slab 1) (Sobolev.pt t y) (Pi.single 0 1)
    rw [fderivWithin_of_mem_nhds (slab_mem_nhds ht)]; rfl
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1, ∫ r in (0 : ℝ)..t, (grad A₀.u (Sobolev.pt r y)).1 = g t := by
    intro t ht
    have h3 := integral_eq_of_hasDerivAt_off_countable_of_le g (deriv g) ht.1 hs hgc.continuousOn
      (fun r hr => (hsd r ⟨hr.1.1, hr.1.2.trans_le ht.2⟩ hr.2).hasDerivAt)
      (hint.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2))
    rw [hg0, sub_zero] at h3
    rw [← h3]
    refine intervalIntegral.integral_congr_ae ?_
    have h4 := (ae_restrict_iff' measurableSet_Icc).1 hd
    filter_upwards [h4] with r hr hrt
    rw [uIoc_of_le ht.1] at hrt
    exact (hr ⟨hrt.1.le, hrt.2.trans ht.2⟩).symm
  refine ⟨((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hint).congr hd,
    fun t ht => ?_, ?_⟩
  · rw [hsub t ⟨ht.1.le, ht.2.le⟩]; exact e' t
  · rw [hsub 1 (by simp), hg1]

/-- The pointwise differential of `u` is its weak differential: there is no singular part. -/
theorem hasWeakGrad : Sobolev.HasWeakGrad (d := 1) A₀.u :=
  Sobolev.hasWeakGrad_of_absCont A₀.u_isIsotone isAbsContOnLines

/-! ## The theorem -/

/-- **The weak Euler-Lagrange equation can fail (Theorem 10.1, first density), in dimension `1 + 1`.**
On the slab `[0, 1] × ℝ / ℤ` with the flat metric `dt² - dx²` there are `ρ` and `u` such that:

* `ρ` is a probability density with `ρ ≥ c > 0` almost everywhere, and `ρ ∈ L^p` for `1 ≤ p < 2`;
* `u` is continuous, isotone, equal to `0` and `1` on the faces; its pointwise differential is its
  distributional differential (`HasWeakGrad`: `D^s u = 0`), and is in `L^r` for every finite `r`: thus
  `u ∈ C⁰ ∩ W^{1, r}` for every `r < ∞`;
* `u` maximizes the entropy among **all** isotone functions, the maximum is finite, and `u` is the only
  maximizer (on the fundamental domain `box 1`);
* for every periodic `φ` of class `C¹` that vanishes on the faces, `dφ (ρ A(du))` is integrable and
  `∫ dφ (ρ A(du)) = (1/3) (φ P - φ Q)`, with `P = (1/4, 0)` and `Q = (3/4, 1/2)`. As
  `⟨div j, φ⟩ = - ∫ dφ (j)`, this is `div (ρ A(du)) = (1/3) (δ_Q - δ_P)`;
* in particular the weak equation is false, already for a smooth periodic test function supported in the
  interior of the slab.

Differences with the article: the slab has height `1` instead of `3` (the points `P` and `Q` are related in the
same way: `Q - P = (1/2, 1/2)`), there is no collar, and the explicit formulas are other ones outside the
sector `p ≤ 1`, `-gg p ≤ b ≤ 0`, which is sector II of the article. That the exponent `2` is sharp for this `ρ`
is not proved here. -/
theorem weak_equation_can_fail_low :
    ∃ (ρ u : (Fin 2 → ℝ) → ℝ) (c : ℝ), 0 < c ∧
      (Measurable ρ ∧ Periodic (d := 1) ρ ∧ (∀ x, 0 ≤ ρ x) ∧
        (∀ᵐ x ∂(volume.restrict (slab 1)), c ≤ ρ x) ∧
        (∀ p : ℝ, 1 ≤ p → p < 2 → MemLp ρ (ENNReal.ofReal p) (volume.restrict (box 1))) ∧
        ∫ x in box 1, ρ x = 1) ∧
      (Continuous u ∧ Periodic (d := 1) u ∧ IsIsotone (d := 1) u ∧
        (∀ x, x 0 = 0 → u x = 0) ∧ (∀ x, x 0 = 1 → u x = 1) ∧
        Sobolev.HasWeakGrad (d := 1) u ∧
        (∀ r : ℝ, 1 ≤ r → MemLp (Sobolev.normGrad (d := 1) u) (ENNReal.ofReal r)
          (volume.restrict (box 1)))) ∧
      (entropy (mass (d := 1) ρ) (grad (d := 1) u) ≠ ⊥ ∧
        entropy (mass (d := 1) ρ) (grad (d := 1) u) ≠ ⊤ ∧
        ∀ σ, IsIsotone (d := 1) σ →
          entropy (mass (d := 1) ρ) (grad (d := 1) σ) ≤ entropy (mass (d := 1) ρ) (grad (d := 1) u) ∧
          (entropy (mass (d := 1) ρ) (grad (d := 1) σ) = entropy (mass (d := 1) ρ) (grad (d := 1) u) ↔
            EqOn σ u (box 1))) ∧
      (∀ φ : (Fin 2 → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → Periodic (d := 1) φ →
        (∀ x, x 0 = 0 ∨ x 0 = 1 → φ x = 0) →
        IntegrableOn (fun x => fderivWithin ℝ φ (slab 1) x (current (d := 1) ρ u x)) (box 1) ∧
        ∫ x in box 1, fderivWithin ℝ φ (slab 1) x (current (d := 1) ρ u x) =
          1 / 3 * (φ ![1 / 4, 0] - φ ![3 / 4, 1 / 2])) ∧
      (∃ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x (k : ℤ), φ (x + ![0, (k : ℝ)]) = φ x) ∧
        (∀ x, φ x ≠ 0 → x 0 ∈ Icc (1 / 8 : ℝ) (3 / 8)) ∧
        ∫ x in box 1, fderivWithin ℝ φ (slab 1) x (current (d := 1) ρ u x) ≠ 0) := by
  have hc : 0 < 64 / (C₀ * Φ ζ₀) := by
    have := Φ₀_pos
    have := one_le_C₀
    have : 0 < C₀ := by linarith
    positivity
  refine ⟨A₀.ρ, A₀.u, 64 / (C₀ * Φ ζ₀), hc, ⟨A₀.measurable_ρ, A₀.ρ_periodic, A₀.ρ_nonneg,
    ae_slab_of_box A₀.ρ_periodic ρ_lower_box, fun p h1 h2 => memLp_ρ h1 h2, A₀.integral_ρ⟩,
    ⟨A₀.continuous_u, A₀.u_periodic, A₀.u_isIsotone, fun x => A₀.u_bottom, fun x => A₀.u_top,
      hasWeakGrad, fun r => memLp_grad⟩, ⟨?_, ?_, fun σ hσ => A₀.maximizer hσ⟩,
    fun φ h1 h2 h3 => A₀.defect h1 h2 h3, ?_⟩
  · rw [← entropy_congr A₀.du_ae, entropy_eq_integral A₀.timelike_du A₀.integrable_log_q]
    exact EReal.coe_ne_bot _
  · rw [← entropy_congr A₀.du_ae, entropy_eq_integral A₀.timelike_du A₀.integrable_log_q]
    exact EReal.coe_ne_top _
  · let b : ContDiffBump (1 / 4 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
    have hb : ∀ t, b t ≠ 0 → |t - 1 / 4| < 1 / 8 := fun t ht => by
      have : t ∈ Function.support b := ht
      rw [b.support_eq] at this
      exact this
    have hsm : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin 2 → ℝ => b (x 0) := b.contDiff.comp (by fun_prop)
    have h0 : ∀ t : ℝ, 1 / 8 ≤ |t - 1 / 4| → b t = 0 := fun t ht => by
      by_contra h; exact absurd (hb t h) (not_lt.2 ht)
    refine ⟨fun x => b (x 0), hsm, fun x k => by simp, fun x hx => ?_, ?_⟩
    · have := abs_lt.1 (hb _ hx)
      constructor <;> linarith [this.1, this.2]
    · rw [(A₀.defect (φ := fun x => b (x 0)) (hsm.of_le (by simp)).contDiffOn
        (fun x _ k => by simp [shift]) ?_).2]
      · have h1 : b (P 0) = 1 := b.one_of_mem_closedBall (by simp [P]; exact b.rIn_pos.le)
        simp only [h1]
        rw [show b (WeakFail.Q 0) = 0 from h0 _ (by simp [WeakFail.Q]; norm_num [abs_of_pos])]; norm_num
      · rintro x (h | h) <;> refine h0 _ ?_ <;> rw [h] <;> norm_num [abs_of_pos, abs_of_neg]

end EntropicTime.WeakFail.Low
