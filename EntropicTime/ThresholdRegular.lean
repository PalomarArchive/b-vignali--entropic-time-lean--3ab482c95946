module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.ThresholdDensity
public import EntropicTime.Sobolev7

/-!
# The discontinuous example with its regularity: Theorem 11.1(b)

`threshold_b_regular` contains `threshold_b` (`ThresholdFinal.lean`), for the explicit density of
`ThresholdDensity.lean`, and adds the smoothness of `ρ` and of `u` outside the axis and its translates, on the
whole slab with its faces, and `u ∈ W^{1,1}`, in fact `W^{1,p}` for some `p > 1`.
-/

@[expose] public section

open Real Set Filter Topology SmoothFlow MeasureTheory
open scoped ContDiff ENNReal

namespace EntropicTime.Threshold
variable {k : ℕ}

lemma fr_mem_of_notMem_axes {x : Sp k} (hx : x ∉ axes (k + 1)) : Prof.fr x ∈ Oo k := by
  unfold axes at hx
  simp only [mem_ofPred_eq, not_forall, not_exists] at hx
  obtain ⟨i, hi, hn⟩ := hx
  obtain ⟨j, rfl⟩ : ∃ j : Fin k, i = j.succ.succ := by
    refine ⟨⟨(i : ℕ) - 2, by omega⟩, ?_⟩
    ext; simp; omega
  have h1 : 0 < (Prof.fr x j.succ.succ - 1 / 2) ^ 2 := by
    have : Prof.fr x j.succ.succ - 1 / 2 ≠ 0 := fun h => by
      rw [Prof.fr_succ] at h
      have h5 := Int.fract_add_floor (x j.succ.succ)
      exact hn ⌊x j.succ.succ⌋ (by linarith)
    positivity
  exact h1.trans_le (Finset.single_le_sum (f := fun j : Fin k => (Prof.fr x j.succ.succ - 1 / 2) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

namespace Prof
variable (P : Prof k)

lemma ut_near (x : Sp k) : P.ut =ᶠ[𝓝 x] fun z => (1 + P.G (z + shift (flr x))) / 2 := by
  filter_upwards [ev_flr x] with z hz
  unfold ut
  rw [← fr_add z (flr x), P.G_fr hz]

/-- The entropic time is smooth outside the axis and its translates, also at the faces. -/
theorem contDiffAt_ut {x : Sp k} (hx : fr x ∈ Oo k) : ContDiffAt ℝ ∞ P.ut x := by
  have h2 := P.contDiffAt_G hx
  rw [← add_flr x] at h2
  have h3 : ContDiff ℝ ∞ fun z : Sp k => z + shift (flr x) := contDiff_id.add contDiff_const
  have h4 := ContDiffAt.comp (g := P.G) x h2 h3.contDiffAt
  exact ((contDiffAt_const.add h4).div_const 2).congr_of_eventuallyEq (P.ut_near x)

/-- Its differential at a point of the slab, faces included. -/
lemma grad_ut' {x : Sp k} (hx : fr x ∈ Oo k) (hs : x ∈ slab (k + 1)) :
    grad (d := k + 1) P.ut x = P.pp (fr x) := by
  have h1 : fderiv ℝ P.ut x = (1 / 2 : ℝ) • fderiv ℝ P.G (fr x) := by
    have e : (fun z => (1 + P.G (z + shift (flr x))) / 2) =
        fun z => (1 / 2 : ℝ) * P.G (z + shift (flr x)) + 1 / 2 := by funext z; ring
    have hd : DifferentiableAt ℝ (fun z => P.G (z + shift (flr x))) x := by
      have h2 := (P.contDiffAt_G hx).differentiableAt (by simp)
      rw [← add_flr x] at h2
      have h3 : ContDiff ℝ ∞ fun z : Sp k => z + shift (flr x) := contDiff_id.add contDiff_const
      exact DifferentiableAt.comp (g := P.G) x h2 (h3.contDiffAt.differentiableAt (by simp))
    rw [(P.ut_near x).fderiv_eq, e, fderiv_add_const, fderiv_const_mul hd, fderiv_comp_add_right, add_flr]
  unfold grad pp comps
  rw [fderivWithin_eq_fderiv (uniqueDiffOn_slab x hs) ((P.contDiffAt_ut hx).differentiableAt (by simp)), h1]
  ext <;> simp

/-- The statement of `threshold_b`, for every density of the measure carried by the trajectories. The proof
is the one of `ThresholdFinal.lean`. -/
theorem threshold_of_density (hk : 3 ≤ k) {ρ : Sp k → ℝ} {c C B : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hρm : Measurable ρ) (hρp : Periodic (d := k + 1) ρ) (hρb : ∀ x, c ≤ ρ x ∧ ρ x ≤ C)
    (hmass : mass (d := k + 1) ρ = P.mu) (hB : ∀ x ∈ Oo k, ‖P.XX x‖ ≤ B) :
    -- 1. the density
    (0 < c ∧ Measurable ρ ∧ Periodic (d := k + 1) ρ ∧ (∀ x, c ≤ ρ x ∧ ρ x ≤ C) ∧ ∫ x in box (k + 1), ρ x = 1) ∧
    -- 2. the function
    (IsIsotone (d := k + 1) P.ut ∧ Periodic (d := k + 1) P.ut ∧ (∀ x : Fin (k + 1 + 1) → ℝ, x 0 = 0 → P.ut x = 0) ∧
      (∀ x : Fin (k + 1 + 1) → ℝ, x 0 = 1 → P.ut x = 1) ∧
      ∀ x : Fin (k + 1 + 1) → ℝ, (∀ i, x i ∈ Ioo (0 : ℝ) 1) →
        (∃ i : Fin (k + 1 + 1), 2 ≤ (i : ℕ) ∧ x i ≠ 1 / 2) → ContDiffAt ℝ ∞ P.ut x ∧ Timelike (grad (d := k + 1) P.ut x)) ∧
    -- 3. it is the maximizer, unique up to null sets
    ((∃ E : ℝ, entropy (mass (d := k + 1) ρ) (grad (d := k + 1) P.ut) = (E : EReal)) ∧
      ∀ σ, IsIsotone (d := k + 1) σ → entropy (mass (d := k + 1) ρ) (grad σ) ≤ entropy (mass (d := k + 1) ρ) (grad (d := k + 1) P.ut) ∧
        (entropy (mass (d := k + 1) ρ) (grad σ) = entropy (mass (d := k + 1) ρ) (grad (d := k + 1) P.ut) → σ =ᵐ[volume.restrict (box (k + 1))] P.ut)) ∧
    -- 4. the jump
    (0 < P.ε / 16 ∧ (jumpSeg (k + 1)).Nonempty ∧ ∀ x ∈ jumpSeg (k + 1), x ∈ interior (box (k + 1)) ∧
      (∀ N ∈ 𝓝 x, 0 < volume (N ∩ {z | P.ut z = z 0 + P.ε / 16}) ∧ 0 < volume (N ∩ {z | P.ut z = z 0 - P.ε / 16})) ∧
      ∀ σ, IsIsotone (d := k + 1) σ → entropy (mass (d := k + 1) ρ) (grad σ) = entropy (mass (d := k + 1) ρ) (grad (d := k + 1) P.ut) →
        EssDiscontinuousAt σ x) ∧
    -- 5. the current
    ((∀ᵐ x ∂(volume.restrict (box (k + 1))), ‖current (d := k + 1) ρ P.ut x‖ ≤ C * B) ∧
      ∀ φ : (Fin (k + 1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab (k + 1)) →
        (∀ x : Fin (k + 1 + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) →
        ∫ x in box (k + 1), fderivWithin ℝ φ (slab (k + 1)) x (current (d := k + 1) ρ P.ut x) = 0) := by
  have hk1 : 1 ≤ k := by omega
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
  refine ⟨⟨hc, hρm, hρp, hρb, ?_⟩,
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

/-- The maximizer is in the Sobolev class: this is the theorem of `Sobolev7.lean` on the maximizers of the
densities with two bounds. -/
theorem sobolev_of_bounds {d : ℕ} {ρ u : (Fin (d + 1) → ℝ) → ℝ} {c C : ℝ}
    (hb : Sobolev.HasBounds ρ c C) (hu : Sobolev.IsMaximizer ρ u) :
    IntegrableOn (grad u) (box d) ∧ Sobolev.HasWeakGrad u ∧ Sobolev.IsAbsContOnLines u ∧
      ∃ p : ℝ, 1 < p ∧ IntegrableOn (fun x => Sobolev.normGrad u x ^ p) (box d) := by
  have hcC : c ≤ C := by
    have h0 : (volume.restrict (box d)) ≠ 0 := by
      intro h
      have := congrArg (fun m : Measure (Fin (d + 1) → ℝ) => m univ) h
      simp [box, Real.volume_Icc_pi] at this
    have : (ae (volume.restrict (box d))).NeBot := ae_neBot.2 h0
    obtain ⟨x, h1, h2⟩ := hb.bounds.exists
    exact h1.trans h2
  have hr : 0 < √(C / c) := Real.sqrt_pos.2 (div_pos (hb.pos.trans_le hcC) hb.pos)
  set e := 1 / (3 * √(C / c)) with he
  have he0 : 0 < e := by positivity
  obtain ⟨h1, h2, -, h4, h5⟩ := Sobolev.sobolev_maximizer hb hu he0 le_rfl
  refine ⟨?_, h4, h5, 1 + e, by linarith, (Sobolev.sobolev_maximizer_norm hb hu).1⟩
  have hm : AEStronglyMeasurable (grad u) (volume.restrict (box d)) :=
    ((measurable_grad_indicator u).aestronglyMeasurable).congr
      (ae_box_interior.mono fun _ hx => indicator_of_mem (s := openSlab d) hx.2 _)
  have hfin : IsFiniteMeasure (volume.restrict (box d)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact isCompact_box.measure_lt_top⟩
  refine ((integrable_const (1 : ℝ)).add h2).mono' hm ?_
  filter_upwards [h1] with x hx
  have h6 : 0 < (grad u x).1 := (norm_nonneg _).trans_lt hx.2
  have h7 : ‖grad u x‖ ≤ (grad u x).1 := by
    rw [Prod.norm_def, Real.norm_of_nonneg h6.le]; exact max_le le_rfl hx.2.le
  refine h7.trans ?_
  show _ ≤ 1 + (grad u x).1 ^ (1 + e)
  rcases le_total (grad u x).1 1 with h | h
  · linarith [Real.rpow_nonneg h6.le (1 + e)]
  · have := Real.rpow_le_rpow_of_exponent_le h (show (1 : ℝ) ≤ 1 + e by linarith)
    rw [Real.rpow_one] at this; linarith

end Prof

/-- **The dimension threshold, part (b), with the regularity** (Theorem 11.1(b)). Let `D = d + 1 ≥ 5`. On the
flat slab `[0, 1] × ℝ ^ d / ℤ ^ d`, with the metric `dt² - |dx|²`, there are a density `ρ` and a function `u`
such that:

1. to 5. are the five points of `threshold_b` (`ThresholdFinal.lean`), word for word: `ρ` is a periodic
  probability density with `0 < c ≤ ρ ≤ C` everywhere; `u` is isotone, periodic, equal to `0` and `1` on the
  faces, and it is the maximizer of the entropy among all isotone functions, unique up to null sets; every
  maximizer is essentially discontinuous at every point of the interior null segment `jumpSeg d`; the current
  `ρ A(du)` is bounded and divergence free;
6. at every point outside `axes d` (the axis `x₂ = … = x_d = 1/2` and its integer translates, one flat
  cylinder of codimension `D - 2` in the quotient), `ρ` and `u` are of class `C^∞`, and the differential of
  `u` is future timelike in the closed slab. The points on the lateral sides of the box and on the two faces are
  included: there `C^∞` means in a full neighborhood in `ℝ ^ D`, for the functions `ρ` and `u` themselves, which
  are defined on the whole space;
7. `u` is in `W^{1,1}`: its pointwise differential `grad u` is integrable on the box, and it is the
  distributional differential of `u` in the open slab, for all test functions of class `C¹` with compact support
  in the open slab of the covering `(0, 1) × ℝ ^ d` (`HasWeakGrad`). Moreover `u` is absolutely continuous on
  almost every vertical line, with the traces `0` and `1` (`IsAbsContOnLines`), and `|du| ∈ L^p` for some `p > 1`.

Differences with the article: the torus has side `1` and the slab has height `1`, instead of `[-2, 2] × 𝕋 ^ d`;
`u` is given by one formula with cut-offs; the density is `1 / |det dΓ| ∘ Γ⁻¹`, where `Γ` is the map of the
trajectories of `A(du)`, while the article solves a transport equation region by region. The functional of
the article differs from `∫ F(dσ) ρ` by a constant independent of `σ`. Not stated: that `ρ A(du)` is the
optimal current, and the exact range `p < D/2` of the Sobolev exponents (Proposition 11.2). -/
theorem threshold_b_regular {d : ℕ} (hd : 4 ≤ d) : ∃ (ρ u : (Fin (d + 1) → ℝ) → ℝ) (c C κ M : ℝ),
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
        ∫ x in box d, fderivWithin ℝ φ (slab d) x (current ρ u x) = 0) ∧
    -- 6. the regularity outside the axis and its translates
    (∀ x, x ∉ axes d → ContDiffAt ℝ ∞ ρ x ∧ ContDiffAt ℝ ∞ u x ∧ (x ∈ slab d → Timelike (grad u x))) ∧
    -- 7. the Sobolev regularity of the function
    (IntegrableOn (grad u) (box d) ∧ Sobolev.HasWeakGrad u ∧ Sobolev.IsAbsContOnLines u ∧
      ∃ p : ℝ, 1 < p ∧ IntegrableOn (fun x => Sobolev.normGrad u x ^ p) (box d)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : 3 ≤ k := by omega
  obtain ⟨P⟩ := exists_prof hk
  obtain ⟨c, C, hc, hcC, hρm, hρp, hρb, hmass⟩ := P.rh_spec (by omega)
  obtain ⟨B, hB⟩ := P.XX_bound
  obtain ⟨h1, h2, h3, h4, h5⟩ := P.threshold_of_density hk hc hcC hρm hρp hρb hmass hB
  have hb : Sobolev.HasBounds (d := k + 1) P.rh c C :=
    ⟨hc, hρm.aemeasurable, Eventually.of_forall hρb, h1.2.2.2.2⟩
  have hu : Sobolev.IsMaximizer (d := k + 1) P.rh P.ut := ⟨h2.1, h2.2.1, fun σ hσ _ => (h3.2 σ hσ).1⟩
  refine ⟨P.rh, P.ut, c, C, P.ε / 16, C * B, h1, h2, h3, h4, h5, fun x hx => ?_,
    Prof.sobolev_of_bounds hb hu⟩
  have hx' := fr_mem_of_notMem_axes hx
  exact ⟨P.contDiffAt_rh hx', P.contDiffAt_ut hx', fun hs => by
    rw [P.grad_ut' hx' hs]; exact P.timelike_pp hx'⟩

end EntropicTime.Threshold
