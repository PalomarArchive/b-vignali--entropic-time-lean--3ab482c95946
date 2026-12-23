module

public import Mathlib
public import EntropicTime.JumpLow7

/-!
# A jump with a density bounded below: the main theorem (Theorem 10.7)

The region, the null segment and the vocabulary are those of `JumpMain.lean`. The labels are weighted so
that the density is constant at the time `1/2`; the bounds of parts 6 and 7 then say that the density is
bounded below up to the faces, and bounded above away from them.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump.Low

section
variable {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
include hL hc

/-- The flow of the profile. -/
noncomputable def fl (t y : ℝ) : ℝ := flow (flowData hL hc) t y

/-- The weight of the labels, before normalization. -/
noncomputable def wt (y : ℝ) : ℝ :=
  jac (flowData hL hc) (1 / 2) y / sp (profT L c) (profR L c) (1 / 2, fl hL hc (1 / 2) y)

lemma hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num

lemma fl_sol {y : ℝ} (hy : y ∈ Ioo 0 L) : IsSol L (vel L c) 0 1 (fun t => fl hL hc t y) :=
  flow_isSol (flowData hL hc) hy

lemma wt_pos {y : ℝ} (hy : y ∈ Ioo 0 L) : 0 < wt hL hc y :=
  div_pos (jac_pos _ _ _) ((stripData hL hc).sp_pos ((stripData hL hc).mem_strip (hh hL hc) hy))

lemma cont_wt : ContinuousOn (wt hL hc) (Ioo 0 L) := by
  have hs := stripData hL hc
  have h1 : ContinuousOn (fun y => jac (flowData hL hc) (1 / 2) y) (Ioo 0 L) :=
    (continuousOn_jac (flowData hL hc)).comp (f := fun y => ((1 / 2 : ℝ), y)) (by fun_prop)
      fun y hy => ⟨hh hL hc, hy⟩
  have h2 : ContinuousOn (fun y => ((1 / 2 : ℝ), fl hL hc (1 / 2) y)) (Ioo 0 L) :=
    continuousOn_const.prodMk ((continuousOn_flow (flowData hL hc)).comp
      (f := fun y => ((1 / 2 : ℝ), y)) (by fun_prop) fun y hy => ⟨hh hL hc, hy⟩)
  exact h1.div (hs.cont_sp.comp h2 fun y hy => hs.mem_strip (hh hL hc) hy)
    fun y hy => (hs.sp_pos (hs.mem_strip (hh hL hc) hy)).ne'

/-- **The density along a trajectory** is the inverse of `rat`. -/
lemma dens_wt {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo 0 L) :
    dens (stripData hL hc) (wt hL hc) (t, fl hL hc t y) = (rat L c (fun t => fl hL hc t y) t)⁻¹ := by
  have hs := stripData hL hc
  have h1 := (hs.sp_pos (hs.mem_strip (hh hL hc) hy)).ne'
  have h2 := (hs.sp_pos (hs.mem_strip ht hy)).ne'
  have h3 : lab (flowData hL hc) t (fl hL hc t y) = y := lab_flow (flowData hL hc) ht hy
  have h4 : ∀ t, jac (flowData hL hc) t y = Real.exp (spr L c (fun t => fl hL hc t y) t) := fun t => rfl
  have e := Real.exp_pos (spr L c (fun t => fl hL hc t y) (1 / 2))
  have e' := Real.exp_pos (spr L c (fun t => fl hL hc t y) t)
  change sp (profT L c) (profR L c) (1 / 2, fl hL hc (1 / 2) y) ≠ 0 at h1
  change sp (profT L c) (profR L c) (t, fl hL hc t y) ≠ 0 at h2
  unfold dens
  simp only
  rw [h3, h4, wt, h4, rat, Real.exp_sub]
  field_simp

/-- The change of variables from the label to the position at the time `1/2`. -/
lemma lintegral_wt {h : ℝ → ℝ} :
    ∫⁻ y in Ioo 0 L, ENNReal.ofReal (wt hL hc y * h (fl hL hc (1 / 2) y)) =
      ∫⁻ r in Ioo 0 L, ENNReal.ofReal ((sp (profT L c) (profR L c) (1 / 2, r))⁻¹ * h r) := by
  have him : (fun y => fl hL hc (1 / 2) y) '' Ioo 0 L = Ioo 0 L :=
    Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact flow_mem _ (hh hL hc) hy)
      (flow_surjOn (flowData hL hc) (hh hL hc))
  conv_rhs => rw [← him]
  unfold fl
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun y hy => (hasDerivAt_flow (flowData hL hc) (hh hL hc) hy).hasDerivWithinAt)
    (flow_strictMono (flowData hL hc) (hh hL hc)).injOn]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  rw [abs_of_pos (jac_pos _ _ _), ← ENNReal.ofReal_mul (jac_pos _ _ _).le]
  congr 1
  unfold wt fl; ring

/-- The weight is integrable, even multiplied by the bound of `log (q (du))`. -/
lemma lintegral_wt_lt (C : ℝ) (hC : 0 ≤ C) :
    ∫⁻ y in Ioo 0 L, ENNReal.ofReal (wt hL hc y * (C * (fl hL hc (1 / 2) y ^ (-(1 / 4) : ℝ) +
      (L - fl hL hc (1 / 2) y) ^ (-(1 / 4) : ℝ)))) < ⊤ := by
  obtain ⟨K, hK, H⟩ := inv_sp hL hc
  have hL0 : 0 < L := by linarith
  rw [lintegral_wt hL hc (h := fun r => C * (r ^ (-(1 / 4) : ℝ) + (L - r) ^ (-(1 / 4) : ℝ)))]
  have hi1 : IntegrableOn (fun r : ℝ => r ^ (-(3 / 4) : ℝ)) (Ioo 0 L) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L) (r := -(3 / 4))
      (by norm_num)).1
    exact this.mono_set Ioo_subset_Ioc_self
  have hi2 : IntegrableOn (fun r : ℝ => (L - r) ^ (-(3 / 4) : ℝ)) (Ioo 0 L) := by
    have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L) (r := -(3 / 4))
      (by norm_num)).comp_sub_left L
    simp only [sub_zero, sub_self] at h1
    exact h1.symm.1.mono_set Ioo_subset_Ioc_self
  have hi := ((hi1.add hi2).const_mul (K * C * 2))
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun r hr => ENNReal.ofReal_le_ofReal ?_)
    hi.lintegral_lt_top
  have r1 := hr.1
  have r2 := sub_pos.2 hr.2
  have e : ∀ x : ℝ, 0 < x → x ^ (-(1 / 2) : ℝ) = (x ^ (-(1 / 4) : ℝ)) ^ 2 ∧
      x ^ (-(3 / 4) : ℝ) = (x ^ (-(1 / 4) : ℝ)) ^ 3 := fun x hx => by
    constructor <;> rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le] <;> norm_num
  have h1 := H r hr
  rw [(e r r1).1, (e _ r2).1] at h1
  simp only [Pi.add_apply]
  rw [(e r r1).2, (e _ r2).2]
  have p1 : 0 < r ^ (-(1 / 4) : ℝ) := by positivity
  have p2 : 0 < (L - r) ^ (-(1 / 4) : ℝ) := by positivity
  generalize r ^ (-(1 / 4) : ℝ) = a at *
  generalize (L - r) ^ (-(1 / 4) : ℝ) = b at *
  calc _ ≤ K * (a ^ 2 + b ^ 2) * (C * (a + b)) := by gcongr
    _ = K * C * ((a ^ 2 + b ^ 2) * (a + b)) := by ring
    _ ≤ K * C * (2 * (a ^ 3 + b ^ 3)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_nonneg (add_pos p1 p2).le (sq_nonneg (a - b))]
    _ = _ := by ring

/-- The total weight. -/
noncomputable def tot : ℝ≥0∞ := ∫⁻ y in Ioo 0 L, ENNReal.ofReal (wt hL hc y)

lemma tot_lt : tot hL hc < ⊤ := by
  have hL0 : 0 < L := by linarith
  have p : 0 < L ^ (-(1 / 4) : ℝ) := by positivity
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun y hy => ENNReal.ofReal_le_ofReal ?_)
    (lintegral_wt_lt hL hc (L ^ (-(1 / 4) : ℝ))⁻¹ (by positivity))
  have hm : fl hL hc (1 / 2) y ∈ Ioo 0 L := flow_mem _ (hh hL hc) hy
  have h1 : L ^ (-(1 / 4) : ℝ) ≤ fl hL hc (1 / 2) y ^ (-(1 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hm.1 hm.2.le (by norm_num)
  have h2 : 0 ≤ (L - fl hL hc (1 / 2) y) ^ (-(1 / 4) : ℝ) := by
    have := sub_pos.2 hm.2
    positivity
  refine le_mul_of_one_le_right (wt_pos hL hc hy).le ?_
  rw [inv_mul_eq_div, le_div_iff₀ p]; linarith

lemma tot_pos : 0 < tot hL hc := by
  have hL0 : 0 < L := by linarith
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have hm : AEMeasurable (fun y => ENNReal.ofReal (wt hL hc y)) (volume.restrict (Ioo 0 L)) :=
    ((cont_wt hL hc).aemeasurable measurableSet_Ioo).ennreal_ofReal
  have h1 := (lintegral_eq_zero_iff' hm).1 h0
  have h2 : ∀ᵐ y ∂(volume.restrict (Ioo 0 L)), False := by
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with y h3 h4
    exact (ENNReal.ofReal_pos.2 (wt_pos hL hc h4)).ne' h3
  have h3 : volume.restrict (Ioo 0 L) = 0 :=
    ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h2)
  rw [Measure.restrict_eq_zero, Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h3
  linarith

/-- The normalized weight. -/
noncomputable def wn (y : ℝ) : ℝ := (tot hL hc).toReal⁻¹ * wt hL hc y

lemma totR_pos : 0 < (tot hL hc).toReal := ENNReal.toReal_pos (tot_pos hL hc).ne' (tot_lt hL hc).ne

lemma dens_wn (z : ℝ × ℝ) : dens (stripData hL hc) (wn hL hc) z =
    (tot hL hc).toReal⁻¹ * dens (stripData hL hc) (wt hL hc) z := by unfold dens wn; ring

/-- The normalized weight satisfies the hypotheses of the general construction. -/
theorem isWeight : IsWeight (jumpData hL hc).toStripData (wn hL hc) where
  cont := continuousOn_const.mul (cont_wt hL hc)
  pos y hy := mul_pos (inv_pos.2 (totR_pos hL hc)) (wt_pos hL hc hy)
  int := by
    have h1 := totR_pos hL hc
    simp only [wn, ENNReal.ofReal_mul (inv_pos.2 h1).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos h1,
      ENNReal.ofReal_toReal (tot_lt hL hc).ne]
    exact ENNReal.inv_mul_cancel (tot_pos hL hc).ne' (tot_lt hL hc).ne
  log := by
    classical
    have h := (jumpData hL hc).toStripData
    have hk := totR_pos hL hc
    have hcont : ContinuousOn (wn hL hc) (Ioo 0 L) := continuousOn_const.mul (cont_wt hL hc)
    have hpos : ∀ y ∈ Ioo 0 L, 0 < wn hL hc y := fun y hy =>
      mul_pos (inv_pos.2 hk) (wt_pos hL hc hy)
    obtain ⟨C, hC, H⟩ := log_all hL hc
    -- a measurable version of the logarithm
    set l : (Fin (1 + 1) → ℝ) → ℝ := (cutSlab L).piecewise (fun x => Real.log (qd L c (toS x))) 0 with hl
    have hlm : Measurable l := by
      refine ContinuousOn.measurable_piecewise ?_ continuousOn_const isOpen_cutSlab.measurableSet
      have h1 : ContinuousOn (qd L c) (strip L) :=
        h.contT.mul (h.contT.sub (continuousOn_const.mul h.contR))
      refine ContinuousOn.log (h1.comp (Continuous.continuousOn (by unfold toS; fun_prop))
        fun x hx => toS_mem_strip hx) fun x hx => ?_
      exact (mul_pos (h.posT _ (toS_mem_strip hx)) (h.posU _ (toS_mem_strip hx))).ne'
    have h2 := lintegral_traj h hcont hpos (f := fun x => ‖l x‖ₑ) hlm.eNorm
    have h3 : ∫⁻ x in cutSlab L, ENNReal.ofReal (dens h (wn hL hc) (toS x)) *
        ‖Real.log (profT L c (toS x) * (profT L c (toS x) - 2 * profR L c (toS x)))‖ₑ =
        ∫⁻ x in cutSlab L, ENNReal.ofReal (dens h (wn hL hc) (toS x)) * ‖l x‖ₑ := by
      refine setLIntegral_congr_fun isOpen_cutSlab.measurableSet fun x hx => ?_
      simp only [hl, piecewise_eq_of_mem _ _ _ hx]; rfl
    refine lt_of_le_of_lt (h3.trans h2.symm).le ?_
    refine lt_of_le_of_lt (setLIntegral_mono' (g := fun y => ENNReal.ofReal (wt hL hc y *
      ((tot hL hc).toReal⁻¹ * C * (fl hL hc (1 / 2) y ^ (-(1 / 4) : ℝ) +
        (L - fl hL hc (1 / 2) y) ^ (-(1 / 4) : ℝ))))) measurableSet_Ioo fun y hy => ?_)
      (lintegral_wt_lt hL hc ((tot hL hc).toReal⁻¹ * C) (by positivity))
    have hm : fl hL hc (1 / 2) y ∈ Ioo 0 L := flow_mem _ (hh hL hc) hy
    have q1 : 0 ≤ C * (fl hL hc (1 / 2) y ^ (-(1 / 4) : ℝ) + (L - fl hL hc (1 / 2) y) ^ (-(1 / 4) : ℝ)) := by
      have := sub_pos.2 hm.2
      have := hm.1
      positivity
    have h4 : ∫⁻ s in Ioo (0 : ℝ) 1, ‖l (traj h (y, s))‖ₑ ≤
        ENNReal.ofReal (C * (fl hL hc (1 / 2) y ^ (-(1 / 4) : ℝ) +
          (L - fl hL hc (1 / 2) y) ^ (-(1 / 4) : ℝ))) := by
      calc _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (C * (fl hL hc (1 / 2) y ^ (-(1 / 4) : ℝ) +
          (L - fl hL hc (1 / 2) y) ^ (-(1 / 4) : ℝ))) := by
            refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
            have ht := h.tim_mem hy hs
            have hmem : traj h (y, s) ∈ cutSlab L := by
              rw [traj_of_mem h hy hs, vec_mem_cutSlab]
              exact ⟨ht, (h.mem_strip (Ioo_subset_Icc_self ht) hy).2⟩
            rw [hl, piecewise_eq_of_mem _ _ _ hmem, traj_of_mem h hy hs, toS_vec,
              Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (H _ (fl_sol hL hc hy) _ (Ioo_subset_Icc_self ht))
        _ = _ := by rw [setLIntegral_const]; simp
    calc _ ≤ ENNReal.ofReal (wn hL hc y) * ENNReal.ofReal (C * (fl hL hc (1 / 2) y ^ (-(1 / 4) : ℝ) +
          (L - fl hL hc (1 / 2) y) ^ (-(1 / 4) : ℝ))) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (hpos y hy).le]
        congr 1; unfold wn; ring

end

/-- **A jump with a density bounded below** (Theorem 10.7). In the setting of
`EntropicTime.Jump.jump_without_defect` (flat cylinder `[0, 1] × ℝ / L ℤ`, `L > 4`, null segment
`Γ = {x = t}`, `0 < c < 1/2`), there are a density `ρ` and a function `u` such that:

1. `ρ` is a probability density, `ρ ≥ m > 0` everywhere on the closed cylinder, continuous outside `Γ`,
  and bounded on `{δ ≤ t ≤ 1 - δ}` for every `δ > 0`, hence on every compact subset of the open cylinder;
2. `u` is isotone, with values in `[0, 1]`, equal to `0` and `1` on the two faces, of class `C^∞` up to
  the faces and with future timelike differential outside `Γ`;
3. the entropy `∫ F(du) ρ` is finite, and `u` maximizes the entropy among *all* the isotone functions
  `σ` on the cylinder with values in `[0, 1]`; every maximizer is equal to `u` at every point of the
  closed cylinder outside `Γ`;
4. `u` jumps across `Γ`: at every interior point of `Γ` its limit is `c` from the past side and `1 - c`
  from the future side;
5. the current `ρ A(du)` has no defect: it transports a probability of the bottom face to a probability of
  the top face; in particular (6.) `div (ρ A(du)) = 0` in the weak sense.

Differences with the article: there `L ≥ 8`, `ρ` is of class `C^∞` outside `Γ`, it is in `L^p` if and only
if `p < 8/5`, and it is given by `κ (t+x)^(-1/2)` and `κ (2-t-x)^(-1/2)` near the interior points of `Γ`.
Here another explicit profile is used (square roots instead of fourth roots), `ρ` is only shown to be
continuous outside `Γ`, and neither the exact range of `L^p` nor the formula near `Γ` is stated. As for
Theorem 10.6, that `ρ A(du)` is the only optimal current is not stated. The integrability of `ρ |log ρ|`, asked by the
article for an admissible density, is not stated either. -/
theorem jump_low {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ ρ u : (Fin (1 + 1) → ℝ) → ℝ,
      -- 1. the density
      (ContinuousOn ρ (slab 1 \ nullSeg L) ∧ PeriodicL L ρ ∧ (∃ m > 0, ∀ x ∈ slab 1, m ≤ ρ x) ∧
        (∀ δ > 0, ∃ M, ∀ x : Fin (1 + 1) → ℝ, x 0 ∈ Icc δ (1 - δ) → ρ x ≤ M) ∧
        ∫ x in cell L, ρ x = 1) ∧
      -- 2. the function `u`
      (IsIsotone (d := 1) u ∧ PeriodicL L u ∧
        (∀ x : Fin (1 + 1) → ℝ, x 0 = 0 → u x = 0) ∧ (∀ x : Fin (1 + 1) → ℝ, x 0 = 1 → u x = 1) ∧
        ContDiffOn ℝ ∞ u (slab 1 \ nullSeg L) ∧
        ∀ x ∈ slab 1, x ∉ nullSeg L → Timelike (grad u x)) ∧
      -- 3. `u` is the unique maximizer
      ((∃ E : ℝ, entropy (massL L ρ) (grad u) = (E : EReal)) ∧
        ∀ σ, IsIsotone (d := 1) σ → PeriodicL L σ →
          entropy (massL L ρ) (grad σ) ≤ entropy (massL L ρ) (grad u) ∧
          (entropy (massL L ρ) (grad σ) = entropy (massL L ρ) (grad u) ↔
            ∀ x ∈ slab 1, x ∉ nullSeg L → σ x = u x)) ∧
      -- 4. the jump
      (∀ x ∈ nullSeg L, x 0 ∈ Ioo (0 : ℝ) 1 →
        Tendsto u (𝓝[{y | x 1 - x 0 < y 1 - y 0}] x) (𝓝 c) ∧
        Tendsto u (𝓝[{y | y 1 - y 0 < x 1 - x 0}] x) (𝓝 (1 - c))) ∧
      -- 5. the current is the flux of a probability from the bottom face to the top face
      (∃ π₀ π₁ : Measure ℝ, IsProbabilityMeasure π₀ ∧ IsProbabilityMeasure π₁ ∧
        ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
          ∫ x in cell L, fderivWithin ℝ φ (slab 1) x (current ρ u x) =
            ∫ s, φ ![1, s] ∂π₁ - ∫ s, φ ![0, s] ∂π₀) ∧
      -- 6. the weak equation
      (∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
        (∀ x : Fin (1 + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) →
        ∫ x in cell L, fderivWithin ℝ φ (slab 1) x (current ρ u x) = 0) := by
  have hJ := jumpData hL hc
  have hw := isWeight hL hc
  have hk := totR_pos hL hc
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := core hJ hw 1
  refine ⟨rhoJ hJ.toStripData (wn hL hc) 1, uJ L (prof L c),
    ⟨fun x hx => (continuousWithinAt_rhoJ hJ hw 1 hx.1 hx.2).mono sdiff_subset, h1, ?_, fun δ hδ => ?_, h4⟩, h5⟩
  all_goals
    -- the density at a point of the strip
    have key : ∀ x ∈ slab 1, x ∉ nullSeg L → ∃ y ∈ Ioo 0 L, rhoJ hJ.toStripData (wn hL hc) 1 x =
        (tot hL hc).toReal⁻¹ * (rat L c (fun t => fl hL hc t y) (x 0))⁻¹ := by
      intro x hx hn
      obtain ⟨n, hn1⟩ := exists_open_strip hJ.pos hx hn
      have hz := loc_mem hx hn1
      have hy := lab_mem (flowData hL hc) hz.1 hz.2
      refine ⟨_, hy, ?_⟩
      have e1 : fl hL hc (loc L n x).1 (lab (flowData hL hc) (loc L n x).1 (loc L n x).2) =
        (loc L n x).2 := flow_lab (flowData hL hc) hz.1 hz.2
      have e2 := dens_wt hL hc hz.1 hy
      rw [e1] at e2
      rw [rhoJ_eq hJ hw 1 hx hn1]
      exact (dens_wn hL hc _).trans (congrArg _ e2)
  · obtain ⟨C, hC, H⟩ := rat_le_all hL hc
    refine ⟨min 1 ((tot hL hc).toReal⁻¹ * C⁻¹), by positivity, fun x hx => ?_⟩
    by_cases hn : x ∈ nullSeg L
    · rw [h2 x hn]; exact min_le_left _ _
    · obtain ⟨y, hy, e⟩ := key x hx hn
      rw [e]
      refine (min_le_right _ _).trans ?_
      have hp : 0 < rat L c (fun t => fl hL hc t y) (x 0) :=
        mul_pos (Real.exp_pos _) (div_pos (hJ.sp_pos (sol_strip (fl_sol hL hc hy) (hh hL hc)))
          (hJ.sp_pos (sol_strip (fl_sol hL hc hy) hx)))
      gcongr
      exact H _ (fl_sol hL hc hy) _ hx
  · rcases le_or_gt δ (1 / 2) with hδ2 | hδ2
    · obtain ⟨k, hk1, H⟩ := le_rat_all hL hc hδ hδ2
      refine ⟨max 1 ((tot hL hc).toReal⁻¹ * k⁻¹), fun x hx => ?_⟩
      have hxs : x ∈ slab 1 := ⟨hδ.le.trans hx.1, by linarith [hx.2]⟩
      by_cases hn : x ∈ nullSeg L
      · rw [h2 x hn]; exact le_max_left _ _
      · obtain ⟨y, hy, e⟩ := key x hxs hn
        rw [e]
        refine le_trans ?_ (le_max_right _ _)
        gcongr
        exact H _ (fl_sol hL hc hy) _ hx
    · exact ⟨0, fun x hx => by linarith [hx.1, hx.2]⟩

end EntropicTime.Jump.Low
