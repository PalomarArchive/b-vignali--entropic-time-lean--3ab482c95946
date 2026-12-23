module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.ThresholdMain

/-!
# The dimension threshold: discontinuity from `D = 5`

Main theorem `threshold_b`: Theorem 11.1(b) of the article, for a variant of its example.
-/

@[expose] public section

open Real Set Filter Topology SmoothFlow MeasureTheory
open scoped ContDiff ENNReal

namespace EntropicTime.Threshold
variable {k : ℕ}

lemma jumpSeg_spec {x : Sp k} (hx : x ∈ jumpSeg (k + 1)) :
    VV x = 0 ∧ ZZ x = 0 ∧ |UU x| < 1 / 16 ∧ ∀ i, x i ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3⟩ := hx
  have h1' := abs_lt.1 h1
  have hz : ∀ j : Fin k, x j.succ.succ = 1 / 2 := fun j => h3 _ (by simp)
  refine ⟨by unfold VV; rw [h2]; ring, by unfold ZZ; simp [hz], ?_, fun i => ?_⟩
  · unfold UU; rw [h2, show x 0 + x 0 - 1 = 2 * x 0 - 1 by ring]; exact h1
  · have h0 : x 0 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine Fin.cases h0 (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · rw [Fin.succ_zero_eq_one, h2]; exact h0
    · rw [hz]; norm_num

namespace Prof
variable (P : Prof k)

/-- The jump, on the two sides of the null hyperplane inside the cone. -/
lemma G_jump {x : Sp k} (hu : |UU x| ≤ 1 / 16) (hv : |VV x| ≤ 1 / 16) (hz : ZZ x ≤ 1 / 16)
    (hc : P.Λ * ZZ x < VV x ^ 2) :
    (0 < VV x → P.G x = UU x + VV x + P.ε / 8) ∧ (VV x < 0 → P.G x = UU x + VV x - P.ε / 8) := by
  have key : ∀ x : Sp k, |UU x| ≤ 1 / 16 → |VV x| ≤ 1 / 16 → ZZ x ≤ 1 / 16 → P.Λ * ZZ x < VV x ^ 2 →
      0 < VV x → P.G x = UU x + VV x + P.ε / 8 := by
    intro x hu hv hz hc h
    rw [P.G_axis h hc]
    have : P.A 0 0 0 (UU x) (VV x) (ZZ x) = P.ε := by
      unfold A
      rw [P.ha_one _ hu, P.ha_one _ hv, P.ha_one _ (by rwa [abs_of_nonneg (ZZ_nonneg x)])]; ring
    rw [this]
  refine ⟨key x hu hv hz hc, fun h => ?_⟩
  have := key (refl x) (by rwa [UU_refl, abs_neg]) (by rwa [VV_refl, abs_neg]) (by rwa [ZZ_refl])
    (by rw [ZZ_refl, VV_refl, neg_sq]; exact hc) (by rw [VV_refl]; linarith)
  rw [P.G_refl, UU_refl, VV_refl] at this
  linarith

/-- Every neighbourhood of a point of the segment meets both sides in positive measure. -/
lemma jump_measure {x : Sp k} (hx : x ∈ jumpSeg (k + 1)) {N : Set (Sp k)} (hN : N ∈ 𝓝 x) :
    0 < volume (N ∩ {z | P.ut z = z 0 + P.ε / 16}) ∧ 0 < volume (N ∩ {z | P.ut z = z 0 - P.ε / 16}) := by
  obtain ⟨hV, hZ, hU, hin⟩ := jumpSeg_spec hx
  -- a small open neighbourhood where all cut-offs are equal to one
  have hnear : ∀ᶠ z : Sp k in 𝓝 x, z ∈ N ∧ |UU z| ≤ 1 / 16 ∧ |VV z| ≤ 1 / 16 ∧ ZZ z ≤ 1 / 16 ∧
      ∀ i, z i ∈ Ioo (0 : ℝ) 1 := by
    have h1 := (contDiff_UU.continuous.abs.tendsto x).eventually (gt_mem_nhds hU)
    have h2 := (contDiff_VV.continuous.abs.tendsto x).eventually
      (gt_mem_nhds (show |VV x| < 1 / 16 by rw [hV]; norm_num))
    have h3 := (contDiff_ZZ.continuous.tendsto x).eventually
      (gt_mem_nhds (show ZZ x < 1 / 16 by rw [hZ]; norm_num))
    have h4 : ∀ᶠ z : Sp k in 𝓝 x, ∀ i, z i ∈ Ioo (0 : ℝ) 1 :=
      eventually_all.2 fun i => ((continuous_apply i).tendsto x).eventually (isOpen_Ioo.mem_nhds (hin i))
    filter_upwards [hN, h1, h2, h3, h4] with z a1 a2 a3 a4 a5 using ⟨a1, a2.le, a3.le, a4.le, a5⟩
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hnear
  have hut : ∀ z ∈ O, P.ut z = (1 + P.G z) / 2 := fun z hz => by
    unfold ut; rw [fr_eq fun i => Ioo_subset_Ico_self ((hO z hz).2.2.2.2 i.succ)]
  -- moving vertically from the point
  have hvert : ∀ t : ℝ, VV (x + t • (Pi.single 0 1 : Sp k)) = t ∧ ZZ (x + t • (Pi.single 0 1 : Sp k)) = 0 := by
    intro t
    have e : x + t • (Pi.single 0 1 : Sp k) = ti (x 0 + t) x := by rw [ti_eq]; congr 2; ring
    rw [e, ZZ_ti, hZ]
    refine ⟨?_, rfl⟩
    unfold VV at hV ⊢; rw [ti_zero, ti_one]; linarith
  have hct : Continuous fun t : ℝ => x + t • (Pi.single 0 1 : Sp k) := by fun_prop
  have hO0 : ∀ᶠ t : ℝ in 𝓝 0, x + t • (Pi.single 0 1 : Sp k) ∈ O :=
    (hct.tendsto 0).eventually (hOo.mem_nhds (by simpa using hxO))
  have hcone : IsOpen {z : Sp k | P.Λ * ZZ z < VV z ^ 2} :=
    isOpen_lt (contDiff_ZZ.continuous.const_mul _) (contDiff_VV.continuous.pow 2)
  have hp : IsOpen {z : Sp k | 0 < VV z} := isOpen_lt continuous_const contDiff_VV.continuous
  have hn : IsOpen {z : Sp k | VV z < 0} := isOpen_lt contDiff_VV.continuous continuous_const
  constructor
  · obtain ⟨t, h1, h2⟩ := ((hO0.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    have ht : (0 : ℝ) < t := h2
    have hpos := ((hOo.inter hcone).inter hp).measure_pos (volume : Measure (Sp k))
      ⟨_, ⟨h1, by rw [mem_ofPred_eq, (hvert t).1, (hvert t).2]; simp; positivity⟩,
        by rw [mem_ofPred_eq, (hvert t).1]; exact ht⟩
    refine hpos.trans_le (measure_mono ?_)
    rintro z ⟨⟨z1, z2⟩, z3⟩
    obtain ⟨n1, n2, n3, n4, -⟩ := hO z z1
    refine ⟨n1, ?_⟩
    show P.ut z = _
    rw [hut z z1, (P.G_jump n2 n3 n4 z2).1 z3, uv_eq]; ring
  · obtain ⟨t, h1, h2⟩ := ((hO0.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0))).exists
    have ht : t < 0 := h2
    have hpos := ((hOo.inter hcone).inter hn).measure_pos (volume : Measure (Sp k))
      ⟨_, ⟨h1, by rw [mem_ofPred_eq, (hvert t).1, (hvert t).2]; rw [mul_zero]; nlinarith⟩,
        by rw [mem_ofPred_eq, (hvert t).1]; exact ht⟩
    refine hpos.trans_le (measure_mono ?_)
    rintro z ⟨⟨z1, z2⟩, z3⟩
    obtain ⟨n1, n2, n3, n4, -⟩ := hO z z1
    refine ⟨n1, ?_⟩
    show P.ut z = _
    rw [hut z z1, (P.G_jump n2 n3 n4 z2).2 z3, uv_eq]; ring

/-- **The entropic time is essentially discontinuous along the segment.** -/
theorem ut_ess {x : Sp k} (hx : x ∈ jumpSeg (k + 1)) : EssDiscontinuousAt (d := k + 1) P.ut x := by
  intro w hw hc
  have hε := P.hε
  have hbox : box (k + 1) ∈ 𝓝 x := by
    have h4 : ∀ᶠ z : Sp k in 𝓝 x, ∀ i, z i ∈ Ioo (0 : ℝ) 1 :=
      eventually_all.2 fun i => ((continuous_apply i).tendsto x).eventually
        (isOpen_Ioo.mem_nhds ((jumpSeg_spec hx).2.2.2 i))
    filter_upwards [h4] with z hz
    exact (mem_box_iff z).2 fun i => Ioo_subset_Icc_self (hz i)
  have hN : box (k + 1) ∩ ({z | |w z - w x| < P.ε / 64} ∩ {z : Sp k | |z 0 - x 0| < P.ε / 64}) ∈ 𝓝 x := by
    refine inter_mem hbox (inter_mem ?_ ?_)
    · have h1 : ∀ᶠ z in 𝓝 x, w z ∈ Metric.ball (w x) (P.ε / 64) :=
        hc.eventually (Metric.ball_mem_nhds _ (show 0 < P.ε / 64 by positivity))
      filter_upwards [h1] with z hz
      rw [Metric.mem_ball, Real.dist_eq] at hz; exact hz
    · have h1 : ∀ᶠ z : Sp k in 𝓝 x, z 0 ∈ Metric.ball (x 0) (P.ε / 64) :=
        ((continuous_apply 0).tendsto x).eventually (Metric.ball_mem_nhds _ (show 0 < P.ε / 64 by positivity))
      filter_upwards [h1] with z hz
      rw [Metric.mem_ball, Real.dist_eq] at hz; exact hz
  have hw0 : volume {z | z ∈ box (k + 1) ∧ w z ≠ P.ut z} = 0 := by
    have := (ae_restrict_iff' (μ := (volume : Measure (Sp k))) (s := box (k + 1)) measurableSet_Icc).1 hw
    rw [ae_iff] at this
    refine measure_mono_null (fun z hz => ?_) this
    simp only [mem_ofPred_eq, Classical.not_imp]
    exact hz
  have pick : ∀ E : Set (Sp k), 0 < volume ((box (k + 1) ∩ ({z | |w z - w x| < P.ε / 64} ∩
      {z : Sp k | |z 0 - x 0| < P.ε / 64})) ∩ E) → ∃ z ∈ E, |w z - w x| < P.ε / 64 ∧
        |z 0 - x 0| < P.ε / 64 ∧ w z = P.ut z := by
    intro E hE
    by_contra hcon
    push Not at hcon
    refine hE.ne' (measure_mono_null ?_ hw0)
    rintro z ⟨⟨z1, z2, z3⟩, z4⟩
    exact ⟨z1, hcon z z4 z2 z3⟩
  obtain ⟨m1, m2⟩ := P.jump_measure hx hN
  obtain ⟨y, y1, y2, y3, y4⟩ := pick _ m1
  obtain ⟨z, z1, z2, z3, z4⟩ := pick _ m2
  have y1' : P.ut y = y 0 + P.ε / 16 := y1
  have z1' : P.ut z = z 0 - P.ε / 16 := z1
  rw [y4, y1'] at y2; rw [z4, z1'] at z2
  have a1 := abs_lt.1 y2; have a2 := abs_lt.1 y3; have a3 := abs_lt.1 z2; have a4 := abs_lt.1 z3
  linarith [a1.2, a2.1, a3.1, a4.2]

/-! ### The Euler-Lagrange equation -/

lemma grad_ae (hk : 1 ≤ k) : grad (d := k + 1) P.ut =ᵐ[volume.restrict (box (k + 1))] P.pp := by
  filter_upwards [ae_box hk] with x hx using P.grad_ut hx.1 hx.2

lemma tj_top {x : Sp k} (hx : x ∈ Oo k) : P.tj x 1 0 = 1 := by
  have h1 := P.tj_G hx (t := 1) ⟨zero_le_one, le_rfl⟩
  have h2 := (P.G_lt_iff (refl (P.tj x 1))).2.1 (by rw [P.G_refl, h1]; norm_num)
  rw [refl_zero] at h2; linarith

lemma tj_slab {x : Sp k} (hx : x ∈ Oo k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.tj x t ∈ slab (k + 1) := by
  show P.tj x t 0 ∈ Icc (0 : ℝ) 1
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, (P.tj_spec hx).1]; simp
  rcases ht.2.eq_or_lt with h' | h'
  · rw [h', P.tj_top hx]; simp
  · refine Ioo_subset_Icc_self ((P.G_lt_iff _).1.1 ?_)
    rw [P.tj_G hx ht]; exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- **The current of the example is divergence free**: the weak Euler-Lagrange equation. -/
theorem weak_eq (hk : 1 ≤ k) {φ : Sp k → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab (k + 1)))
    (h0 : ∀ x : Sp k, x 0 = 0 ∨ x 0 = 1 → φ x = 0) :
    ∫ x, fderivWithin ℝ φ (slab (k + 1)) x (P.XX x) ∂P.mu = 0 := by
  have hf := P.foliated hk
  have hc1 : ContinuousOn (fderivWithin ℝ φ (slab (k + 1))) (slab (k + 1)) :=
    hφ.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl
  have hbs : box (k + 1) ⊆ slab (k + 1) := fun x hx => (mem_box_iff x).1 hx 0
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Sp k)) (b := 1)).exists_bound_of_continuousOn (hc1.mono hbs)
  obtain ⟨B, hB⟩ := P.XX_bound
  have hcD : ContinuousOn (fun x => fderivWithin ℝ φ (slab (k + 1)) x (P.XX x)) (Oo k ∩ slab (k + 1)) :=
    (hc1.mono inter_subset_right).clm_apply (P.contDiffOn_XX.continuousOn.mono inter_subset_left)
  have hms : AEStronglyMeasurable (fun x => fderivWithin ℝ φ (slab (k + 1)) x (P.XX x)) P.mu := by
    have h1 : AEStronglyMeasurable (fun x => fderivWithin ℝ φ (slab (k + 1)) x (P.XX x))
        ((volume : Measure (Sp k)).restrict (Dm k)) :=
      (hcD.mono (show Dm k ⊆ Oo k ∩ slab (k + 1) from fun x hx => ⟨hx.1, hbs (Dm_subset_box hx)⟩)).aestronglyMeasurable measurableSet_Dm
    rw [restrict_Dm hk] at h1
    exact h1.mono_ac (P.mu_ac hk)
  have hmfin : IsProbabilityMeasure P.mu := hf.isProbabilityMeasure
  have hint : Integrable (fun x => fderivWithin ℝ φ (slab (k + 1)) x (P.XX x)) P.mu := by
    refine (integrable_const (M * B)).mono' hms ?_
    have h1 : ∀ᵐ x ∂P.mu, x ∈ Oo k ∧ ∀ i, x i ∈ Ioo (0 : ℝ) 1 := (P.mu_ac hk).ae_le (ae_box hk)
    filter_upwards [h1] with x hx
    have hxb : x ∈ box (k + 1) := (mem_box_iff x).2 fun i => Ioo_subset_Icc_self (hx.2 i)
    have hM0 := (norm_nonneg _).trans (hM x hxb)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hM x hxb) (hB x hx.1) (norm_nonneg _) hM0)
  rw [← hf.map_eq] at hint hms ⊢
  rw [integral_map hf.measurable.aemeasurable hms]
  have hint' := (integrable_map_measure hms hf.measurable.aemeasurable).1 hint
  rw [integral_prod (fun z => fderivWithin ℝ φ (slab (k + 1)) (P.Gl z) (P.XX (P.Gl z))) hint']
  have hmc : Measurable fun z : (Fin (k + 1) → ℝ) × ℝ => (Fin.cons z.2 z.1 : Sp k) :=
    (mp_cons (k := k)).measurable
  have hD : ∀ᵐ z ∂((lab k).prod (volume.restrict (Ioo (0 : ℝ) 1))), (Fin.cons z.2 z.1 : Sp k) ∈ Dm k := by
    have := ae_restrict_mem (μ := (volume : Measure (Sp k))) (measurableSet_Dm (k := k))
    rw [← map_cons hk] at this
    exact ae_of_ae_map hmc.aemeasurable this
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hD] with w hw
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := ae_neBot.2 fun h => by
    have := congrArg (fun m => m univ) h; simp at this
  obtain ⟨s₀, hs₀⟩ := hw.exists
  set x : Sp k := Fin.cons s₀ w with hx
  have hxO : x ∈ Oo k := hs₀.1
  have hsol := (P.tj_spec hxO).2
  have e : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), fderivWithin ℝ φ (slab (k + 1)) (P.Gl (w, s))
      (P.XX (P.Gl (w, s))) = fderivWithin ℝ φ (slab (k + 1)) (P.tj x s) (P.XX (P.tj x s)) := by
    filter_upwards [hw, ae_restrict_mem measurableSet_Ioo] with s hs hs01
    have e1 : (Fin.cons s w : Sp k) = ti s x := by
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [hx]
    have e2 : P.Gl (w, s) = P.tj x s := by
      unfold Gl
      rw [P.Gm_eq hs]
      unfold Ga'
      show P.tj (Fin.cons s w) s = _
      rw [e1, P.tj_ti hxO s (Ioo_subset_Icc_self hs01)]
    rw [e2]
  rw [integral_congr_ae e, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hcont : ContinuousOn (fun s => fderivWithin ℝ φ (slab (k + 1)) (P.tj x s) (P.XX (P.tj x s)))
      (Icc 0 1) := hcD.comp hsol.cont fun s hs => ⟨hsol.mem s hs, P.tj_slab hxO hs⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun s => φ (P.tj x s))]
  · rw [h0 _ (Or.inr (P.tj_top hxO)), h0 _ (Or.inl (by rw [(P.tj_spec hxO).1]; simp))]; simp
  · rw [uIcc_of_le zero_le_one]
    exact hφ.continuousOn.comp hsol.cont fun s hs => P.tj_slab hxO hs
  · intro s hs
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
    have hin : P.tj x s 0 ∈ Ioo (0 : ℝ) 1 := (P.G_lt_iff _).1.1 (by
      rw [P.tj_G hxO (Ioo_subset_Icc_self hs)]; exact abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have h1 := (hφ.differentiableOn one_ne_zero (P.tj x s)
      (P.tj_slab hxO (Ioo_subset_Icc_self hs))).hasFDerivWithinAt.hasFDerivAt (slab_mem_nhds hin)
    have h2 := (hsol.deriv s ⟨hs.1.le, hs.2⟩).mono Ioi_subset_Ici_self
    exact h1.comp_hasDerivWithinAt s h2
  · refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le zero_le_one]

end Prof

/-- **The dimension threshold, part (b)** (Theorem 11.1(b)). Let `D = d + 1 ≥ 5`. On the flat slab
`[0, 1] × ℝ ^ d / ℤ ^ d`, with the metric `dt² - |dx|²`, there are a density `ρ` and a function `u` such that:

1. `ρ` is a periodic measurable probability density with two positive bounds, `c ≤ ρ ≤ C` everywhere;
2. `u` is isotone (for the causal order of the universal covering), periodic, with values in `[0, 1]`,
  equal to `0` and `1` on the two faces; inside the box and outside the axis `{(t, t', 1/2, …, 1/2)}` (two-dimensional) it is of
  class `C^∞` with a future timelike differential;
3. `u` has finite entropy and maximizes the entropy `∫ F(dσ) ρ` among *all* the isotone functions `σ` with
  values in `[0, 1]`, continuous or not, periodic or not; every maximizer is equal to `u` almost everywhere:
  `u` is the entropic time of `ρ`;
4. there is `κ > 0` such that at every point of the null segment `jumpSeg d`, which is interior, both sets
  `{u = t + κ}` and `{u = t - κ}` have positive measure in every neighbourhood; hence every maximizer of the
  entropy (in particular `u`) is essentially discontinuous at every point of the segment;
5. the current `ρ A(du)` is bounded, and it is divergence free in the weak sense.

Differences with the article: the slab is `[0, 1] × 𝕋 ^ d` with a torus of side `1` instead of
`[-2, 2] × 𝕋 ^ d`; the function `u` is given by one formula with cut-offs, and the density is recovered from the
flow of `A(du)` (the article defines it by a transport equation, region by region); here `ρ` is only shown to
be measurable, whereas the article claims that it is smooth outside a cylinder of codimension `D - 2`.
The functional of the article differs from `∫ F(dσ) ρ` by a constant independent of `σ`. That `u` belongs to
`W^{1,1}` and that `ρ A(du)` is the optimal current are not stated. -/
theorem threshold_b {d : ℕ} (hd : 4 ≤ d) : ∃ (ρ u : (Fin (d + 1) → ℝ) → ℝ) (c C κ M : ℝ),
    -- 1. the density
    (0 < c ∧ Measurable ρ ∧ Periodic ρ ∧ (∀ x, c ≤ ρ x ∧ ρ x ≤ C) ∧ ∫ x in box d, ρ x = 1) ∧
    -- 2. the function
    (IsIsotone u ∧ Periodic u ∧ (∀ x : Fin (d + 1) → ℝ, x 0 = 0 → u x = 0) ∧
      (∀ x : Fin (d + 1) → ℝ, x 0 = 1 → u x = 1) ∧
      ∀ x : Fin (d + 1) → ℝ, (∀ i, x i ∈ Ioo (0 : ℝ) 1) →
        (∃ i : Fin (d + 1), 2 ≤ (i : ℕ) ∧ x i ≠ 1 / 2) → ContDiffAt ℝ ∞ u x ∧ Timelike (grad u x)) ∧
    -- 3. it is the maximizer, unique up to null sets
    ((∃ E : ℝ, entropy (mass ρ) (grad u) = (E : EReal)) ∧
      ∀ σ, IsIsotone σ → entropy (mass ρ) (grad σ) ≤ entropy (mass ρ) (grad u) ∧
        (entropy (mass ρ) (grad σ) = entropy (mass ρ) (grad u) → σ =ᵐ[volume.restrict (box d)] u)) ∧
    -- 4. the jump
    (0 < κ ∧ (jumpSeg d).Nonempty ∧ ∀ x ∈ jumpSeg d, x ∈ interior (box d) ∧
      (∀ N ∈ 𝓝 x, 0 < volume (N ∩ {z | u z = z 0 + κ}) ∧ 0 < volume (N ∩ {z | u z = z 0 - κ})) ∧
      ∀ σ, IsIsotone σ → entropy (mass ρ) (grad σ) = entropy (mass ρ) (grad u) →
        EssDiscontinuousAt σ x) ∧
    -- 5. the current
    ((∀ᵐ x ∂(volume.restrict (box d)), ‖current ρ u x‖ ≤ M) ∧
      ∀ φ : (Fin (d + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab d) →
        (∀ x : Fin (d + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) →
        ∫ x in box d, fderivWithin ℝ φ (slab d) x (current ρ u x) = 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : 3 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨P⟩ := exists_prof hk
  obtain ⟨ρ, c, C, hc, hcC, hρm, hρp, hρb, hmass⟩ := P.exists_density hk1
  obtain ⟨B, hB⟩ := P.XX_bound
  have hfol := P.foliated hk1
  have hprob : IsProbabilityMeasure P.mu := hfol.isProbabilityMeasure
  have hgrad : grad (d := k + 1) P.ut =ᵐ[P.mu] P.pp := (P.mu_ac hk1).ae_le (P.grad_ae hk1)
  have hent : entropy P.mu (grad (d := k + 1) P.ut) = entropy P.mu P.pp := entropy_congr hgrad
  have htime : ∀ᵐ x ∂P.mu, Timelike (P.pp x) := by
    filter_upwards [(P.mu_ac hk1).ae_le (ae_box hk1)] with x hx using P.timelike_pp hx.1
  have hint := P.integrable_entropy hk1
  have hcal : ∀ σ, IsIsotone (d := k + 1) σ → entropy P.mu (grad σ) ≤ entropy P.mu P.pp ∧
      (entropy P.mu (grad σ) = entropy P.mu P.pp ↔ grad σ =ᵐ[P.mu] P.pp) := fun σ hσ =>
    hfol.calibration P.measurable_pp htime hint hσ
  have hutG : (fun x => (1 + P.G x) / 2) =ᵐ[volume.restrict (box (k + 1))] P.ut := by
    filter_upwards [ae_box hk1] with x hx
    unfold Prof.ut
    rw [Prof.fr_eq fun i => Ioo_subset_Ico_self (hx.2 i.succ)]
  have huniq : ∀ σ, IsIsotone (d := k + 1) σ →
      entropy P.mu (grad σ) = entropy P.mu (grad (d := k + 1) P.ut) →
      σ =ᵐ[volume.restrict (box (k + 1))] P.ut := fun σ hσ h =>
    (P.unique_of_grad hk1 hσ ((hcal σ hσ).2.1 (h.trans hent))).trans hutG
  have hρm' : Measurable fun x => ENNReal.ofReal (ρ x) := hρm.ennreal_ofReal
  have hcur : ∀ x : Sp k, x ∈ Oo k → (∀ i, x i ∈ Ioo (0 : ℝ) 1) → current ρ P.ut x = ρ x • P.XX x := by
    intro x hx hi
    unfold current; rw [P.grad_ut hx hi]; rfl
  refine ⟨ρ, P.ut, c, C, P.ε / 16, C * B, ⟨hc, hρm, hρp, hρb, ?_⟩,
    ⟨P.ut_iso, P.ut_periodic, fun x => (P.ut_faces x).1, fun x => (P.ut_faces x).2, ?_⟩,
    ⟨?_, ?_⟩, ⟨by have := P.hε; positivity, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- the total mass
    have h1 : mass ρ univ = 1 := by rw [hmass]; exact measure_univ
    unfold mass at h1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hc.le.trans (hρb x).1)
      hρm.aestronglyMeasurable, h1]; simp
  · -- smoothness outside the axis
    rintro x hx ⟨i, hi, hne⟩
    have hxO : x ∈ Oo k := by
      obtain ⟨j, rfl⟩ : ∃ j : Fin k, i = j.succ.succ := by
        refine ⟨⟨(i : ℕ) - 2, by omega⟩, ?_⟩
        ext; simp; omega
      have h1 : 0 < (x j.succ.succ - 1 / 2) ^ 2 := by
        have : x j.succ.succ - 1 / 2 ≠ 0 := sub_ne_zero.2 hne
        positivity
      exact h1.trans_le (Finset.single_le_sum (f := fun j : Fin k => (x j.succ.succ - 1 / 2) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    refine ⟨?_, by rw [P.grad_ut hxO hx]; exact P.timelike_pp hxO⟩
    have h2 : ContDiffAt ℝ ∞ (fun x => (1 + P.G x) / 2) x :=
      (contDiffAt_const.add (P.contDiffAt_G hxO)).div_const 2
    refine h2.congr_of_eventuallyEq ?_
    have h4 : ∀ᶠ z : Sp k in 𝓝 x, ∀ i, z i ∈ Ioo (0 : ℝ) 1 :=
      eventually_all.2 fun i => ((continuous_apply i).tendsto x).eventually (isOpen_Ioo.mem_nhds (hx i))
    filter_upwards [h4] with z hz
    unfold Prof.ut
    rw [Prof.fr_eq fun i => Ioo_subset_Ico_self (hz i.succ)]
  · rw [hmass, hent]
    exact ⟨_, entropy_eq_integral htime hint⟩
  · intro σ hσ
    rw [hmass]
    exact ⟨by rw [hent]; exact (hcal σ hσ).1, huniq σ hσ⟩
  · refine ⟨fun _ => 1 / 2, ?_, rfl, fun _ _ => rfl⟩
    norm_num
  · intro x hx
    refine ⟨?_, fun N hN => P.jump_measure hx hN, fun σ hσ h => ?_⟩
    · rw [mem_interior_iff_mem_nhds]
      have h4 : ∀ᶠ z : Sp k in 𝓝 x, ∀ i, z i ∈ Ioo (0 : ℝ) 1 :=
        eventually_all.2 fun i => ((continuous_apply i).tendsto x).eventually
          (isOpen_Ioo.mem_nhds ((jumpSeg_spec hx).2.2.2 i))
      filter_upwards [h4] with z hz
      exact (mem_box_iff z).2 fun i => Ioo_subset_Icc_self (hz i)
    · rw [hmass] at h
      exact fun w hw => P.ut_ess hx w (hw.trans (huniq σ hσ h))
  · filter_upwards [ae_box hk1] with x hx
    rw [hcur x hx.1 hx.2, norm_smul, Real.norm_eq_abs, abs_of_pos (hc.trans_le (hρb x).1)]
    exact mul_le_mul (hρb x).2 (hB x hx.1) (norm_nonneg _) (hc.le.trans hcC)
  · intro φ hφ h0
    rw [← P.weak_eq hk1 hφ h0, ← hmass]
    unfold mass
    rw [integral_withDensity_eq_integral_toReal_smul hρm' (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [ae_box hk1] with x hx
    rw [hcur x hx.1 hx.2, map_smul, ENNReal.toReal_ofReal (hc.le.trans (hρb x).1)]

end EntropicTime.Threshold
