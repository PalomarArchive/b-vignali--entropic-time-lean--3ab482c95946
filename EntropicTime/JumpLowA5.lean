module

public import Mathlib
public import EntropicTime.JumpLowA4
public import EntropicTime.ComplementJumpMain
public import EntropicTime.ArticleEntropy

/-!
# A jump with a density bounded below: the complete statement (Theorem 10.7)

`jump_low` of `JumpLowMain.lean`, for the same density and the same function (only the value of the density on
the null segment, a set of measure zero, is changed), with: the regularity of the density, the exact range of
`L^p`, the integrability of `ρ log ρ` and of the current, the continuity of the density at the middle of the null
segment, the derivative of the entropic time in the sense of distributions, and the uniqueness of the
optimal current, without singular part.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump.Low
open EntropicTime.Sobolev EntropicTime.Complement EntropicTime.ArticleEntropy

/-! ### The value on the null segment does not matter -/

section
variable {L c : ℝ} {U Ut Ur g gr : ℝ × ℝ → ℝ}
variable (hJ : JumpData L c U Ut Ur g gr) {a : ℝ → ℝ} (hw : IsWeight hJ.toStripData a) (e : ℝ)
include hJ hw

lemma rhoJ_ae : rhoJ hJ.toStripData a e =ᵐ[volume.restrict (cell L)] rhoJ hJ.toStripData a 0 := by
  filter_upwards [ae_restrict_mem measurableSet_cell,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (volume_nullSeg hJ.pos))] with x hx hn
  obtain ⟨n, h1⟩ := exists_open_strip hJ.pos hx.1 hn
  rw [rhoJ_eq hJ hw e hx.1 h1, rhoJ_eq hJ hw 0 hx.1 h1]

lemma massL_rhoJ : massL L (rhoJ hJ.toStripData a e) = massL L (rhoJ hJ.toStripData a 0) :=
  withDensity_congr_ae ((rhoJ_ae hJ hw e).mono fun x hx => by simp only [hx])

/-- The density is of class `C^∞` off the null segment, if the weight of the labels is. -/
lemma contDiffOn_rhoJ (ha : ContDiffOn ℝ ∞ a (Ioo 0 L)) :
    ContDiffOn ℝ ∞ (rhoJ hJ.toStripData a e) (slab 1 \ nullSeg L) := by
  rintro x ⟨hx, hn⟩
  obtain ⟨n, h1⟩ := exists_open_strip hJ.pos hx hn
  have h2 : ContDiffOn ℝ ∞ (fun y => dens hJ.toStripData a (loc L n y)) (slab 1 ∩ stripN L n) :=
    (contDiffOn_dens hJ.toStripData hJ.smooth ha).comp (contDiff_loc L n).contDiffOn
      fun y hy => loc_mem hy.1 hy.2
  have h3 : ContDiffWithinAt ℝ ∞ (rhoJ hJ.toStripData a e) (slab 1 ∩ stripN L n) x :=
    (h2 x ⟨hx, h1⟩).congr (fun y hy => rhoJ_eq hJ hw e hy.1 hy.2) (rhoJ_eq hJ hw e hx h1)
  exact (h3.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((isOpen_stripN L n).mem_nhds h1)))).mono sdiff_subset
end

section
variable {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
include hL hc

/-- The weight of the labels is of class `C^∞`. -/
lemma contDiffOn_wn : ContDiffOn ℝ ∞ (wn hL hc) (Ioo 0 L) := by
  have hJ := jumpData hL hc
  have h := hJ.toStripData
  obtain ⟨h1, h2⟩ := contDiffOn_partials h hJ.smooth
  obtain ⟨hf, hj⟩ := contDiffOn_flow (flowData hL hc) (contDiffOn_field h hJ.smooth)
  have hs : ContDiffOn ℝ ∞ (sp (profT L c) (profR L c)) (strip L) :=
    (h1.mul (h1.sub (contDiffOn_const.mul h2))).div (h1.sub h2) fun z hz => (h.posS hz).ne'
  have i : ContDiffOn ℝ ∞ (fun y : ℝ => ((1 / 2 : ℝ), y)) (Ioo 0 L) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hi : MapsTo (fun y : ℝ => ((1 / 2 : ℝ), y)) (Ioo 0 L) (strip L) := fun y hy => ⟨hh hL hc, hy⟩
  have h3 : ContDiffOn ℝ ∞ (fun y => fl hL hc (1 / 2) y) (Ioo 0 L) :=
    ContDiffOn.comp (g := fun z : ℝ × ℝ => flow (flowData hL hc) z.1 z.2) (t := strip L)
      (f := fun y : ℝ => ((1 / 2 : ℝ), y)) hf i hi
  have h4 : ContDiffOn ℝ ∞ (fun y => jac (flowData hL hc) (1 / 2) y) (Ioo 0 L) :=
    ContDiffOn.comp (g := fun z : ℝ × ℝ => jac (flowData hL hc) z.1 z.2) (t := strip L)
      (f := fun y : ℝ => ((1 / 2 : ℝ), y)) hj i hi
  have h5 : ContDiffOn ℝ ∞ (fun y => sp (profT L c) (profR L c) (1 / 2, fl hL hc (1 / 2) y)) (Ioo 0 L) :=
    ContDiffOn.comp (g := sp (profT L c) (profR L c)) (t := strip L)
      (f := fun y : ℝ => ((1 / 2 : ℝ), fl hL hc (1 / 2) y)) hs (contDiffOn_const.prodMk h3) fun y hy => h.mem_strip (hh hL hc) hy
  exact contDiffOn_const.mul (h4.div h5 fun y hy => (h.sp_pos (h.mem_strip (hh hL hc) hy)).ne')

/-- The density of the theorem. -/
noncomputable def rh : (Fin (1 + 1) → ℝ) → ℝ :=
  rhoJ (jumpData hL hc).toStripData (wn hL hc) (tot hL hc).toReal⁻¹

lemma rh_nonneg {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) : 0 ≤ rh hL hc x := by
  by_cases hn : x ∈ nullSeg L
  · exact (rhoJ_null (jumpData hL hc) (isWeight hL hc) _ hn).ge.trans' (inv_pos.2 (totR_pos hL hc)).le
  · exact (rhoJ_pos (jumpData hL hc) (isWeight hL hc) _ hx hn).le

lemma aem_rh : AEMeasurable (rh hL hc) (volume.restrict (cell L)) :=
  aemeasurable_rhoJ (jumpData hL hc) (isWeight hL hc) _ measurableSet_cell fun _ hx => hx.1

lemma volume_cell_lt : volume (cell L) < ⊤ :=
  (measure_mono cell_subset).trans_lt (isCompact_Icc (a := ![(0 : ℝ), 0]) (b := ![1, L])).measure_lt_top

lemma lintegral_rh (p : ℝ) : ∫⁻ x in cell L, ENNReal.ofReal (rh hL hc x ^ p) =
    ∫⁻ x in cutSlab L, ENNReal.ofReal (ds hL hc (toS x) ^ p) := by
  have hJ := jumpData hL hc
  have hw := isWeight hL hc
  rw [lintegral_cell hJ.pos fun x hx n => by
    rw [rh, rhoJ_periodic hJ hw _ x ⟨hx.1.le, hx.2.le⟩ n]]
  refine setLIntegral_congr_fun isOpen_cutSlab.measurableSet fun x hx => ?_
  rw [rh, rhoJ_cut hJ hw _ hx]; rfl

lemma memLp_rh_iff {p : ℝ} (h1 : 1 ≤ p) : MemLp (rh hL hc) (ENNReal.ofReal p) (volume.restrict (cell L)) ↔
    ∫⁻ x in cutSlab L, ENNReal.ofReal (ds hL hc (toS x) ^ p) < ⊤ := by
  have hp : 0 < p := by linarith
  rw [← lintegral_rh hL hc p, MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top (aem_rh hL hc).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  rw [setLIntegral_congr_fun measurableSet_cell fun x hx => ?_]
  have h2 := rh_nonneg hL hc hx.1
  rw [Real.eNorm_of_nonneg h2, ENNReal.ofReal_rpow_of_nonneg h2 hp.le]

/-- **The density is in `L^p` if and only if `p < 12 / 11`**, for `0 ≤ p ≤ ∞`. -/
theorem memLp_rh (p : ℝ≥0∞) : MemLp (rh hL hc) p (volume.restrict (cell L)) ↔ p < 12 / 11 := by
  have : IsFiniteMeasure (volume.restrict (cell L)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact volume_cell_lt hL hc⟩
  have e : (12 / 11 : ℝ≥0∞) = ENNReal.ofReal (12 / 11) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  constructor
  · intro h
    by_contra hp
    have h1 := h.mono_exponent (not_lt.1 hp)
    rw [e, memLp_rh_iff hL hc (by norm_num), lintegral_ds_top hL hc le_rfl] at h1
    exact lt_irrefl _ h1
  · intro h
    have h1 : max p 1 < 12 / 11 := max_lt h (by rw [e, ENNReal.one_lt_ofReal]; norm_num)
    have hq : max p 1 ≠ ⊤ := h1.ne_top
    have h2 : max p 1 = ENNReal.ofReal (max p 1).toReal := (ENNReal.ofReal_toReal hq).symm
    have h3 : 1 ≤ (max p 1).toReal := by
      have := ENNReal.toReal_mono hq (le_max_right p 1); simpa using this
    have h4 : (max p 1).toReal < 12 / 11 := by
      rw [h2, e] at h1; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 h1
    have h5 := (memLp_rh_iff hL hc h3).2 (lintegral_ds_lt hL hc h3 h4)
    rw [← h2] at h5
    exact h5.mono_exponent (le_max_left _ _)

/-- **`ρ log ρ` is integrable.** -/
theorem integrable_rh_log {m : ℝ} (hm : 0 < m) (H : ∀ x ∈ slab 1, m ≤ rh hL hc x) :
    IntegrableOn (fun x => rh hL hc x * Real.log (rh hL hc x)) (cell L) := by
  have e1 : (1 : ℝ≥0∞) < 12 / 11 := by
    rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]; norm_num
  have i1 := (memLp_one_iff_integrable.1 ((memLp_rh hL hc 1).2 e1))
  have h2 := (memLp_rh_iff hL hc (p := 21 / 20) (by norm_num)).2
    (lintegral_ds_lt hL hc (by norm_num) (by norm_num))
  have i2 := h2.integrable_norm_rpow (by simp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by norm_num)] at i2
  have hmeas := (aem_rh hL hc).mul (Real.measurable_log.comp_aemeasurable (aem_rh hL hc))
  refine Integrable.mono' ((i1.const_mul |Real.log m|).add (i2.const_mul 20)) hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_cell] with x hx
  have h3 := H x hx.1
  set r := rh hL hc x
  have h4 : 0 < r := hm.trans_le h3
  have h5 : |Real.log r| ≤ |Real.log m| + 20 * r ^ (1 / 20 : ℝ) := by
    have h6 : 0 < r ^ (1 / 20 : ℝ) := by positivity
    have h7 := Real.log_le_rpow_div h4.le (ε := 1 / 20) (by norm_num)
    have h8 := Real.log_le_log hm h3
    rw [abs_le]
    constructor
    · have := neg_abs_le (Real.log m); linarith
    · have := abs_nonneg (Real.log m)
      have e : r ^ (1 / 20 : ℝ) / (1 / 20) = 20 * r ^ (1 / 20 : ℝ) := by ring
      linarith
  simp only [Pi.add_apply]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h4]
  have e : r ^ (21 / 20 : ℝ) = r * r ^ (1 / 20 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one r]
    rw [← Real.rpow_add h4]; norm_num
  rw [e]
  calc r * |Real.log r| ≤ r * (|Real.log m| + 20 * r ^ (1 / 20 : ℝ)) := by gcongr
    _ = _ := by ring

end

/-- **A jump with a density bounded below** (Theorem 10.7, complete statement on the cylinder). Let
`[0, 1] × ℝ / L ℤ` be the flat cylinder with the metric `dt² - dx²`, of circumference `L > 4`, let `Γ = {x = t}` be
the null segment from face to face, and let `0 < c < 1/2`. There are a density `ρ` and a function `u` such
that:

1. `ρ` is a probability density of class `C^∞` on the closed cylinder outside `Γ`, `ρ ≥ m > 0` everywhere, and `ρ`
  is bounded on `{δ ≤ t ≤ 1 - δ}` for every `δ > 0`, hence on every compact subset of the open cylinder;
2. **`ρ` is in `L^p` if and only if `p < 12 / 11`** (`0 ≤ p ≤ ∞`), and `ρ log ρ` is integrable;
3. `ρ` is continuous at the middle of `Γ`, where it is positive by 1;
4. `u` is isotone, with values in `[0, 1]`, equal to `0` and `1` on the two faces, of class `C^∞` up to
  the faces and with future timelike differential outside `Γ`;
5. the entropy `∫ F(du) ρ` is finite, and `u` maximizes the entropy among *all* the isotone functions,
  continuous or not; every maximizer is equal to `u` outside `Γ`: `u` is the entropic time `τ*` of `ρ`;
6. the same holds for the functional of the article, `S_ρ[σ] = ∫ ρ (F(dσ) - (1/2) log ρ)`;
7. `u` jumps across `Γ`: at every interior point of `Γ` its limit is `c` from the past side and `1 - c`
  from the future side;
8. the differential of `u` outside `Γ` is integrable, and the distributional derivative of `u` is
  `∇u dx + (1 - 2 c) ν H¹⌞Γ` with `ν = (dt - dx) / √2` null (see `jump_without_defect_smooth`), and `u` is not in
  `W^{1,1}`;
9. the current `ρ A(du)` is integrable and transports a probability of the bottom face to a probability of
  the top face, and `div (ρ A(du)) = 0` in the weak sense;
10. **it is the only optimal current of the dual problem**: every current `J = b μ + Y λ` (`IsCurrent`: `λ` any
  positive measure on the closed cell, `b` and `Y` causal, sources and targets any probabilities) has cost
  `-∫ log |b| dμ ≥ ∫ F(du) dμ`, and in case of equality `b = A(du)` `μ`-almost everywhere and `Y = 0`
  `λ`-almost everywhere, that is `S = 0`.

Differences with the article. There `L ≥ 8` and the profile has fourth roots; here `L > 4` and the explicit
profile has square roots, so `ρ` and `u` are not those of the article. As a consequence **the critical exponent
is `12 / 11` and not `8 / 5`**, and the formula `ρ = κ (t + x)^(-1/2)` near `Γ` does not hold for this density. The
other conclusions are those of the article. The product by a flat torus (dimension `D ≥ 3`) is not treated. -/
theorem jump_low_complete {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ ρ u : (Fin (1 + 1) → ℝ) → ℝ,
      -- 1. the density
      (ContDiffOn ℝ ∞ ρ (slab 1 \ nullSeg L) ∧ PeriodicL L ρ ∧ (∃ m > 0, ∀ x ∈ slab 1, m ≤ ρ x) ∧
        (∀ δ > 0, ∃ M, ∀ x : Fin (1 + 1) → ℝ, x 0 ∈ Icc δ (1 - δ) → ρ x ≤ M) ∧
        ∫ x in cell L, ρ x = 1) ∧
      -- 2. the exact range of `L^p`, and the entropy of `ρ`
      ((∀ p : ℝ≥0∞, MemLp ρ p (volume.restrict (cell L)) ↔ p < 12 / 11) ∧
        IntegrableOn (fun x => ρ x * Real.log (ρ x)) (cell L)) ∧
      -- 3. the continuity at the middle of the null segment
      (∀ x ∈ nullSeg L, x 0 = 1 / 2 → ContinuousAt ρ x) ∧
      -- 4. the function `u`
      (IsIsotone (d := 1) u ∧ PeriodicL L u ∧
        (∀ x : Fin (1 + 1) → ℝ, x 0 = 0 → u x = 0) ∧ (∀ x : Fin (1 + 1) → ℝ, x 0 = 1 → u x = 1) ∧
        ContDiffOn ℝ ∞ u (slab 1 \ nullSeg L) ∧
        ∀ x ∈ slab 1, x ∉ nullSeg L → Timelike (grad u x)) ∧
      -- 5. `u` is the unique maximizer
      ((∃ E : ℝ, entropy (massL L ρ) (grad u) = (E : EReal)) ∧
        ∀ σ, IsIsotone (d := 1) σ → PeriodicL L σ →
          entropy (massL L ρ) (grad σ) ≤ entropy (massL L ρ) (grad u) ∧
          (entropy (massL L ρ) (grad σ) = entropy (massL L ρ) (grad u) ↔
            ∀ x ∈ slab 1, x ∉ nullSeg L → σ x = u x)) ∧
      -- 6. also for the functional of the article
      ((∃ E : ℝ, articleEntropy 2 (massL L ρ) ρ (grad u) = (E : EReal)) ∧
        ∀ σ, IsIsotone (d := 1) σ → PeriodicL L σ →
          articleEntropy 2 (massL L ρ) ρ (grad σ) ≤ articleEntropy 2 (massL L ρ) ρ (grad u) ∧
          (articleEntropy 2 (massL L ρ) ρ (grad σ) = articleEntropy 2 (massL L ρ) ρ (grad u) ↔
            ∀ x ∈ slab 1, x ∉ nullSeg L → σ x = u x)) ∧
      -- 7. the jump
      (∀ x ∈ nullSeg L, x 0 ∈ Ioo (0 : ℝ) 1 →
        Tendsto u (𝓝[{y | x 1 - x 0 < y 1 - y 0}] x) (𝓝 c) ∧
        Tendsto u (𝓝[{y | y 1 - y 0 < x 1 - x 0}] x) (𝓝 (1 - c))) ∧
      -- 8. the distributional derivative
      (IntegrableOn (grad u) (cell L) ∧
        (∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
          (∀ x : Fin (1 + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) → ∀ Y : Fin (1 + 1) → ℝ,
          IntegrableOn (fun x => u x * fderivWithin ℝ φ (slab 1) x Y) (cell L) ∧
          IntegrableOn (fun x => pair (grad u x) (split Y) * φ x) (cell L) ∧
          -∫ x in cell L, u x * fderivWithin ℝ φ (slab 1) x Y =
            (∫ x in cell L, pair (grad u x) (split Y) * φ x) +
              (1 - 2 * c) * (Y 0 - Y 1) * ∫ t in Ioo (0 : ℝ) 1, φ ![t, t]) ∧
        ¬ ∃ G : (Fin (1 + 1) → ℝ) → ℝ, IntegrableOn G (cell L) ∧
          ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ → PeriodicL L φ →
            (∀ x : Fin (1 + 1) → ℝ, x 0 ∉ Icc (1 / 4 : ℝ) (3 / 4) → φ x = 0) →
            -∫ x in cell L, u x * fderivWithin ℝ φ (slab 1) x (Pi.single 1 1) =
              ∫ x in cell L, G x * φ x) ∧
      -- 9. the current is integrable, from face to face, without divergence
      (IntegrableOn (fun x => ρ x • A (grad u x)) (cell L) ∧
        (∃ π₀ π₁ : Measure ℝ, IsProbabilityMeasure π₀ ∧ IsProbabilityMeasure π₁ ∧
          ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
            ∫ x in cell L, fderivWithin ℝ φ (slab 1) x (current ρ u x) =
              ∫ s, φ ![1, s] ∂π₁ - ∫ s, φ ![0, s] ∂π₀) ∧
        (∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
          (∀ x : Fin (1 + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) →
          ∫ x in cell L, fderivWithin ℝ φ (slab 1) x (current ρ u x) = 0)) ∧
      -- 10. the optimal current is unique and has no singular part
      (IsFaceCurrent (transL L) (ccell L) (massL L ρ) (fun x => A (grad u x)) 0 0 ∧
        IsCurrent (transL L) (ccell L) (massL L ρ) (fun x => A (grad u x)) 0 0 ∧
        -entropy (massL L ρ) (fun x => A (grad u x)) = entropy (massL L ρ) (grad u) ∧
        ∀ (b : (Fin (1 + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin 1)) (lam : Measure (Fin (1 + 1) → ℝ))
          (Y : (Fin (1 + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin 1)),
          IsCurrent (transL L) (ccell L) (massL L ρ) b lam Y →
          entropy (massL L ρ) (grad u) ≤ -entropy (massL L ρ) b ∧
          (-entropy (massL L ρ) b = entropy (massL L ρ) (grad u) →
            b =ᵐ[massL L ρ] (fun x => A (grad u x)) ∧ Y =ᵐ[lam] 0)) := by
  have hJ := jumpData hL hc
  have hw := isWeight hL hc
  have hL0 := hJ.pos
  have hk := totR_pos hL hc
  set T := (tot hL hc).toReal⁻¹ with hT
  have hT0 : 0 < T := inv_pos.2 hk
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9⟩ := core hJ hw T
  have hmass := massL_rhoJ hJ hw T
  set ρ := rhoJ hJ.toStripData (wn hL hc) T with hρ
  set u := uJ L (prof L c) with hu
  have hrh : ρ = rh hL hc := rfl
  have hsub : cell L ⊆ slab 1 := fun x hx => hx.1
  have hK : IsCompact (ccell L) := isCompact_Icc
  have hac : massL L ρ ≪ volume.restrict (openSlab 1) :=
    (withDensity_absolutelyContinuous _ _).trans (restrict_cell_ac hL0)
  have hμK : ∀ᵐ x ∂(massL L ρ), x ∈ ccell L := (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem measurableSet_cell).mono fun x hx => cell_subset hx)
  have hprob : IsProbabilityMeasure (massL L ρ) := by rw [hmass]; exact isProbabilityMeasure_massL hJ hw
  have hcur : IsFaceCurrent (transL L) (ccell L) (massL L ρ) (fun x => A (grad u x)) 0 0 := by
    rw [hmass]; exact isCurrent_uJ hJ hw
  have hci : IntegrableOn (fun x => ρ x • A (grad u x)) (cell L) :=
    Integrable.congr (integrable_current hJ hw) ((rhoJ_ae hJ hw T).mono fun x hx => by simp only [hρ, hx, hu])
  obtain ⟨E, hE⟩ := h6.1
  have hb : entropy (massL L ρ) (grad u) ≠ ⊥ := by rw [hE]; exact EReal.coe_ne_bot _
  have ht : entropy (massL L ρ) (grad u) ≠ ⊤ := by rw [hE]; exact EReal.coe_ne_top _
  obtain ⟨-, -, eA⟩ := entropy_A hac hb ht
  -- the lower bound
  have key : ∀ x ∈ slab 1, x ∉ nullSeg L → ∃ y ∈ Ioo 0 L, ρ x =
      T * (rat L c (fun t => fl hL hc t y) (x 0))⁻¹ := by
    intro x hx hn
    obtain ⟨n, hn1⟩ := exists_open_strip hL0 hx hn
    have hz := loc_mem hx hn1
    have hy := lab_mem (flowData hL hc) hz.1 hz.2
    refine ⟨_, hy, ?_⟩
    have e1 : fl hL hc (loc L n x).1 (lab (flowData hL hc) (loc L n x).1 (loc L n x).2) =
      (loc L n x).2 := flow_lab (flowData hL hc) hz.1 hz.2
    have e2 := dens_wt hL hc hz.1 hy
    rw [e1] at e2
    rw [hρ, rhoJ_eq hJ hw T hx hn1]
    exact (dens_wn hL hc _).trans (congrArg _ e2)
  have hlow : ∃ m > 0, ∀ x ∈ slab 1, m ≤ ρ x := by
    obtain ⟨C, hC, H⟩ := rat_le_all hL hc
    refine ⟨min T (T * C⁻¹), by positivity, fun x hx => ?_⟩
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
  have hlog : IntegrableOn (fun x => ρ x * Real.log (ρ x)) (cell L) := by
    obtain ⟨m, hm, H⟩ := hlow
    exact integrable_rh_log hL hc hm H
  -- the functional of the article
  have hρm : AEMeasurable ρ (volume.restrict (cell L)) := aem_rh hL hc
  have hρ0 : 0 ≤ᵐ[volume.restrict (cell L)] ρ :=
    (ae_restrict_mem measurableSet_cell).mono fun x hx => rh_nonneg hL hc hx.1
  have hl : Integrable (fun x => Real.log (ρ x)) (massL L ρ) := (integrable_log_iff hρm hρ0).2 hlog
  have hF := fun σ => aem_F (aesm_grad_ac hac σ)
  refine ⟨ρ, u, ⟨contDiffOn_rhoJ hJ hw T (contDiffOn_wn hL hc), h1, hlow, fun δ hδ => ?_, h4⟩,
    ⟨memLp_rh hL hc, hlog⟩, fun x hx hx2 => ?_, h5, h6,
    ⟨⟨E - 1 / ((2 : ℕ) : ℝ) * ∫ x, Real.log (ρ x) ∂(massL L ρ), ?_⟩, fun σ hσ hσp => ?_⟩, h7,
    ⟨?_, fun φ hφ hφp hφ0 Y => weak_derivative hJ ⟨hφ, hφp, hφ0⟩ Y, not_weakly_differentiable hJ⟩,
    ⟨hci, h8, h9⟩, hcur, hcur.isCurrent, by rw [eA, neg_neg], fun b lam Y hJ' => ?_⟩
  · rcases le_or_gt δ (1 / 2) with hδ2 | hδ2
    · obtain ⟨k, hk1, H⟩ := le_rat_all hL hc hδ hδ2
      refine ⟨max T (T * k⁻¹), fun x hx => ?_⟩
      have hxs : x ∈ slab 1 := ⟨hδ.le.trans hx.1, by linarith [hx.2]⟩
      by_cases hn : x ∈ nullSeg L
      · rw [h2 x hn]; exact le_max_left _ _
      · obtain ⟨y, hy, e⟩ := key x hxs hn
        rw [e]
        refine le_trans ?_ (le_max_right _ _)
        gcongr
        exact H _ (fl_sol hL hc hy) _ hx
    · exact ⟨0, fun x hx => by linarith [hx.1, hx.2]⟩
  · exact (continuousAt_middle hL hc hx hx2).continuousAt
      (slab_mem_nhds (d := 1) (x := x) ⟨by rw [hx2]; norm_num, by rw [hx2]; norm_num⟩)
  · rw [articleEntropy_eq 2 hl (hF u), hE, ← EReal.coe_sub]
  · have q := fun σ σ' => articleEntropy_le_iff 2 hl (hF σ) (hF σ')
    obtain ⟨q1, q2⟩ := h6.2 σ hσ hσp
    refine ⟨(q σ u).2 q1, ?_⟩
    rw [← q2, le_antisymm_iff, le_antisymm_iff, q σ u, q u σ]
  · obtain ⟨i1, i2⟩ := integrableOn_grad_uJ hJ
    have hg := aesm_grad_ac (restrict_cell_ac hL0) u
    refine Integrable.mono' (g := fun x => ‖(grad u x).1‖) i1.norm hg ?_
    filter_upwards [ae_restrict_mem measurableSet_cell,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (volume_nullSeg hL0))] with x hx hn
    have hc := (h5.2.2.2.2.2 x (hsub hx) hn).causal
    rw [Prod.norm_def]
    exact max_le le_rfl (hc.trans (le_abs_self _))
  · obtain ⟨c1, c2⟩ := IsCurrent.unique transL_zero hK ccell_subset hμK hac h5.1 (inv_iff.2 h5.2.1) hb ht hcur hJ'
    rw [eA, neg_neg] at c1 c2
    exact ⟨c1, c2⟩

end EntropicTime.Jump.Low
