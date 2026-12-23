module

public import Mathlib
public import EntropicTime.Jump4
public import EntropicTime.JumpCore

/-!
# A jump without defect: the main theorem (Theorem 10.6)

The region is the flat cylinder `[0, 1] × ℝ / L ℤ` with the metric `dt² - dx²`, treated through its
covering, the slab `[0, 1] × ℝ`: its points are `x : Fin 2 → ℝ`, `x 0` being the time. The null segment
is `Γ = {x = t, 0 ≤ t ≤ 1}`; its lifts are the segments `x - t = n L` (`nullSeg L`). The vocabulary is
the one of `Duality.lean` and `Trajectories.lean`: `slab`, `grad`, `CausalLE`, `IsIsotone`, `entropy`,
`Timelike`, `current ρ u = ρ A(du)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump

variable {L c : ℝ}

/-! ### A weight for which the density is bounded and vanishes on the null segment -/

variable {U Ut Ur g gr : ℝ × ℝ → ℝ}

/-- There is a weight such that the density is bounded and tends to zero at the ends. -/
lemma exists_isWeight (hJ : JumpData L c U Ut Ur g gr) : ∃ a C, IsWeight hJ.toStripData a ∧ 0 < C ∧
    ∀ z ∈ strip L, dens hJ.toStripData a z ≤
      C * (lab hJ.toFlowData z.1 z.2 * (L - lab hJ.toFlowData z.1 z.2)) := by
  have hL := hJ.pos
  set φ := flow hJ.toFlowData
  set lq : ℝ × ℝ → ℝ := fun z => |Real.log (Ut z * (Ut z - 2 * Ur z))| with hlq
  set S := sp (Ut) (Ur)
  let m : ℝ × ℝ → ℝ := fun w =>
    ((1 + lq (w.1, φ w.1 w.2)) * S (w.1, φ w.1 w.2) + 1) / jac hJ.toFlowData w.1 w.2
  have hc1 : ContinuousOn (fun w : ℝ × ℝ => (w.1, φ w.1 w.2)) (strip L) :=
    continuousOn_fst.prodMk (continuousOn_flow hJ.toFlowData)
  have hmaps : MapsTo (fun w : ℝ × ℝ => (w.1, φ w.1 w.2)) (strip L) (strip L) :=
    fun w hw => hJ.mem_strip hw.1 hw.2
  have hclq : ContinuousOn lq (strip L) :=
    ((hJ.contT.mul (hJ.contT.sub (continuousOn_const.mul hJ.contR))).log
      fun z hz => (mul_pos (hJ.posT z hz) (hJ.posU z hz)).ne').abs
  have hm : ContinuousOn m (strip L) :=
    (((continuousOn_const.add (hclq.comp hc1 hmaps)).mul (hJ.cont_sp.comp hc1 hmaps)).add
      continuousOn_const).div (continuousOn_jac hJ.toFlowData) fun w _ => (jac_pos _ _ _).ne'
  have hS : ∀ w ∈ strip L, 0 < S (w.1, φ w.1 w.2) := fun w hw => hJ.sp_pos (hmaps hw)
  have hl0 : ∀ z, 0 ≤ lq z := fun z => abs_nonneg _
  have hm0 : ∀ w ∈ strip L, 0 ≤ m w := fun w hw => by
    have h1 := hS w hw
    have h2 := hl0 (w.1, φ w.1 w.2)
    have h3 := jac_pos hJ.toFlowData w.1 w.2
    positivity
  obtain ⟨a, ha, ha0, -, ha1, C, hC, H⟩ := exists_weight hL hm hm0
  have key : ∀ z ∈ strip L, ∀ X, 0 ≤ X → X ≤ (1 + lq z) * S z + 1 →
      a (lab hJ.toFlowData z.1 z.2) * X / jac hJ.toFlowData z.1 (lab hJ.toFlowData z.1 z.2) ≤
        C * (lab hJ.toFlowData z.1 z.2 * (L - lab hJ.toFlowData z.1 z.2)) := by
    intro z hz X hX0 hX
    have hy := lab_mem hJ.toFlowData hz.1 hz.2
    have h1 := H z.1 hz.1 _ hy
    have h2 : (z.1, φ z.1 (lab hJ.toFlowData z.1 z.2)) = z := by
      ext
      · rfl
      · exact flow_lab hJ.toFlowData hz.1 hz.2
    simp only [m, h2] at h1
    refine le_trans ?_ h1
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX (ha0 _ hy).le) (jac_pos _ _ _).le
  have hdl : ∀ z ∈ strip L, dens hJ.toStripData a z ≤
      C * (lab hJ.toFlowData z.1 z.2 * (L - lab hJ.toFlowData z.1 z.2)) := fun z hz => by
    have h1 : 0 < S z := hJ.sp_pos hz
    refine key z hz (S z) h1.le ?_
    nlinarith [mul_nonneg (hl0 z) h1.le]
  have hll : ∀ z ∈ strip L, dens hJ.toStripData a z * lq z ≤ C * L ^ 2 := fun z hz => by
    have h1 : 0 < S z := hJ.sp_pos hz
    have h2 := key z hz (S z * lq z) (mul_nonneg h1.le (hl0 z)) (by nlinarith [mul_nonneg (hl0 z) h1.le])
    have hy := lab_mem hJ.toFlowData hz.1 hz.2
    refine le_trans (le_of_eq ?_) (h2.trans ?_)
    · simp only [dens]; ring
    · refine mul_le_mul_of_nonneg_left ?_ hC.le
      nlinarith [hy.1, hy.2, mul_pos hy.1 hy.1]
  have hai : IntegrableOn a (Ioo 0 L) :=
    (ha.integrableOn_Icc (a := 0) (b := L)).mono_set Ioo_subset_Icc_self
  have hvol : volume (cutSlab L) < ⊤ := by
    have h1 := measurePreserving_vec.measure_preimage_emb vecEquiv.measurableEmbedding (cutSlab L)
    have h2 : vec ⁻¹' cutSlab L = Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L := by ext z; exact vec_mem_cutSlab
    rw [← h1, h2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨a, C, ⟨ha.continuousOn, ha0, ?_, ?_⟩, hC, hdl⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hai
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => (ha0 y hy).le)), ha1,
      ENNReal.ofReal_one]
  · refine lt_of_le_of_lt (b := ∫⁻ _ in cutSlab L, ENNReal.ofReal (C * L ^ 2)) ?_ ?_
    · refine setLIntegral_mono' isOpen_cutSlab.measurableSet fun x hx => ?_
      have hz := toS_mem_strip hx
      have h2 : 0 < dens hJ.toStripData a (toS x) :=
        div_pos (mul_pos (ha0 _ (lab_mem _ hz.1 hz.2)) (hJ.sp_pos hz)) (jac_pos _ _ _)
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul h2.le]
      exact ENNReal.ofReal_le_ofReal (hll _ hz)
    · rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol

section
variable (hJ : JumpData L c U Ut Ur g gr) {a : ℝ → ℝ} {C : ℝ} (hw : IsWeight hJ.toStripData a)
  (hC : 0 < C) (hd : ∀ z ∈ strip L, dens hJ.toStripData a z ≤
    C * (lab hJ.toFlowData z.1 z.2 * (L - lab hJ.toFlowData z.1 z.2)))
include hJ hw hC hd

/-- The density tends to zero at the null segment, uniformly in time. -/
lemma dens_small {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ε ≤ L / 2 ∧ ∀ z ∈ strip L, z.2 < ε ∨ L - ε < z.2 →
    dens hJ.toStripData a z ≤ η := by
  have hL0 : 0 < L := hJ.pos
  set δ := η / (C * L) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδe : C * L * δ = η := by rw [hδ]; field_simp
  obtain ⟨ε, hε, H⟩ := flow_mem_compact hJ.toFlowData hδ0
  refine ⟨min (min ε δ) (L / 2), lt_min (lt_min hε hδ0) (by linarith), min_le_right _ _,
    fun z hz hzz => (hd z hz).trans ?_⟩
  have hy := lab_mem hJ.toFlowData hz.1 hz.2
  have he := flow_lab hJ.toFlowData hz.1 hz.2
  set y := lab hJ.toFlowData z.1 z.2
  have hle : y * (L - y) ≤ L * δ := by
    rcases hzz with h1 | h1
    · have h2 : y < δ := by
        by_contra hcon
        have := H z.1 hz.1 y hy (not_lt.1 hcon)
        rw [he] at this
        linarith [h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))]
      nlinarith [hy.1, hy.2]
    · have h2 : z.2 ≤ y := by
        have := flow_le hJ.toFlowData hz.1 hy; rwa [he] at this
      have h3 : L - y < δ := by
        linarith [(min_le_left (min ε δ) (L / 2)).trans (min_le_right ε δ)]
      nlinarith [hy.1, hy.2]
  calc C * (y * (L - y)) ≤ C * (L * δ) := mul_le_mul_of_nonneg_left hle hC.le
    _ = η := by rw [← hδe]; ring

lemma rhoJ_nonneg {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) : 0 ≤ rhoJ hJ.toStripData a 0 x := by
  by_cases hn : x ∈ nullSeg L
  · exact (rhoJ_null hJ hw 0 hn).ge
  · exact (rhoJ_pos hJ hw 0 hx hn).le

lemma rhoJ_le {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) : rhoJ hJ.toStripData a 0 x ≤ C * L ^ 2 := by
  by_cases hn : x ∈ nullSeg L
  · rw [rhoJ_null hJ hw 0 hn]; exact mul_nonneg hC.le (sq_nonneg L)
  · obtain ⟨n, h1⟩ := exists_open_strip hJ.pos hx hn
    rw [rhoJ_eq hJ hw 0 hx h1]
    exact (hd _ (loc_mem hx h1)).trans (mul_le_mul_of_nonneg_left (by
      have hy := lab_mem hJ.toFlowData (loc_mem hx h1).1 (loc_mem hx h1).2
      nlinarith [hy.1, hy.2, mul_pos hy.1 hy.1]) hC.le)

/-- The density is continuous on the closed cylinder, including the null segment and its ends. -/
lemma continuousOn_rhoJ : ContinuousOn (rhoJ hJ.toStripData a 0) (slab 1) := by
  intro x hx
  by_cases hn : x ∈ nullSeg L
  · have h0 := rhoJ_null hJ hw 0 hn
    obtain ⟨-, n, hn⟩ := hn
    rw [Metric.continuousWithinAt_iff']
    intro η hη
    obtain ⟨ε, hε, hεL, H⟩ := dens_small hJ hw hC hd (half_pos hη)
    have o1 : {y : Fin (1 + 1) → ℝ | y 1 - y 0 ∈ Ioo (n * L - ε) (n * L + ε)} ∈ 𝓝 x :=
      (isOpen_Ioo.preimage (f := fun y : Fin (1 + 1) → ℝ => y 1 - y 0) (by fun_prop)).mem_nhds
        ⟨by simp only [hn]; linarith, by simp only [hn]; linarith⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds o1] with y hy hyo
    rw [h0, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (rhoJ_nonneg hJ hw hC hd hy)]
    refine lt_of_le_of_lt ?_ (half_lt_self hη)
    obtain ⟨y1, y2⟩ := hyo
    rcases lt_trichotomy (y 1 - y 0) (n * L) with h1 | h1 | h1
    · have hyn : y ∈ stripN L (n - 1) := by constructor <;> push_cast <;> linarith
      rw [rhoJ_eq hJ hw 0 hy hyn]
      refine H _ (loc_mem hy hyn) (Or.inr ?_)
      simp only [loc]; push_cast; linarith
    · rw [rhoJ_null hJ hw 0 ⟨hy, n, h1⟩]; exact (half_pos hη).le
    · have hyn : y ∈ stripN L n := by constructor <;> linarith
      rw [rhoJ_eq hJ hw 0 hy hyn]
      refine H _ (loc_mem hy hyn) (Or.inl ?_)
      simp only [loc]; linarith
  · exact continuousWithinAt_rhoJ hJ hw 0 hx hn

end

/-- The explicit profile of `Jump4.lean` satisfies the hypotheses of the general construction. -/
theorem jumpData (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    JumpData L c (prof L c) (profT L c) (profR L c) (vel L c) (velR L c) where
  toStripData := stripData hL hc
  two_lt := by linarith
  hc := hc
  smooth _ hz := contDiffAt_prof hL hz
  lim_zero t ht := by
    obtain ⟨h1, h2⟩ := tendsto_prof_zero hL hc ht
    have h3 := h1.tendsto; rw [h2] at h3; exact h3.mono_left nhdsWithin_le_nhds
  lim_top t ht := by
    obtain ⟨h1, h2⟩ := tendsto_prof_top hL hc ht
    have h3 := h1.tendsto; rw [h2] at h3; exact h3.mono_left nhdsWithin_le_nhds

/-- **A jump without defect** (Theorem 10.6). Let `[0, 1] × ℝ / L ℤ` be the flat cylinder with the
metric `dt² - dx²`, of circumference `L > 4`, let `Γ = {x = t}` be the null segment from face to face,
and let `0 < c < 1/2`. There are a density `ρ` and a function `u` such that:

1. `ρ` is a probability density, continuous on the closed cylinder and bounded, zero on `Γ` and
  positive elsewhere;
2. `u` is isotone, with values in `[0, 1]`, equal to `0` and `1` on the two faces, of class `C^∞` up to
  the faces and with future timelike differential outside `Γ`;
3. the entropy `∫ F(du) ρ` is finite, and `u` maximizes the entropy among *all* the isotone functions
  `σ` on the cylinder with values in `[0, 1]`, continuous or not; every maximizer is equal to `u` at
  every point of the closed cylinder outside `Γ`: `u` is the entropic time of `ρ`;
4. `u` jumps across `Γ`: at every interior point of `Γ` its limit is `c` from the past side and `1 - c`
  from the future side;
5. the current `ρ A(du)` has no defect: it transports a probability `π₀` of the bottom face to a
  probability `π₁` of the top face. In particular `div (ρ A(du)) = 0` in the weak sense (6.).

Differences with the article: there `L ≥ 8` and `ρ` is of class `C^∞`, with all its derivatives zero on
`Γ`; here `L > 4`, another explicit profile is used, and `ρ` is only shown to be continuous. The
functional of the article differs from `∫ F(dσ) ρ` by a constant independent of `σ`. That `ρ A(du)` is the
only optimal current, and the description of the measure derivative of `u` (in particular `u ∉ W^{1,1}`), are not stated here, nor
the products with a flat torus in dimension `D ≥ 3`; see `ComplementJumpMain.lean` for the density of class
`C^∞`. The integrand of 5. is integrable, which is not repeated in the statement. -/
theorem jump_without_defect (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ ρ u : (Fin (1 + 1) → ℝ) → ℝ,
      -- 1. the density
      (ContinuousOn ρ (slab 1) ∧ PeriodicL L ρ ∧ (∃ M, ∀ x ∈ slab 1, ρ x ≤ M) ∧
        (∀ x ∈ nullSeg L, ρ x = 0) ∧ (∀ x ∈ slab 1, x ∉ nullSeg L → 0 < ρ x) ∧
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
  obtain ⟨a, C, hw, hC, hd⟩ := exists_isWeight hJ
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := core hJ hw 0
  exact ⟨rhoJ hJ.toStripData a 0, uJ L (prof L c), ⟨continuousOn_rhoJ hJ hw hC hd, h1,
    ⟨C * L ^ 2, fun x hx => rhoJ_le hJ hw hC hd hx⟩, h2, h3, h4⟩, h5⟩

end EntropicTime.Jump
