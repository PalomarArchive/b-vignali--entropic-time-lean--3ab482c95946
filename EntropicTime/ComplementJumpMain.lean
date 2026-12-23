module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.ComplementJumpDensity
public import EntropicTime.ComplementJumpMeasure
public import EntropicTime.ComplementDual

/-!
# A jump without defect, with a smooth density (Theorem 10.6, complete statement on the cylinder)

`jump_without_defect` of `JumpMain.lean` gives a continuous density. Here the density is of class `C^∞` up to
the faces and vanishes on the null segment `Γ` with all its derivatives, as in the article; the integrability
of the differential, of the current and of all the integrands is stated; the distributional derivative of the
entropic time is computed; and the optimal current is shown to be unique, without singular part.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace EntropicTime.Complement
open EntropicTime.Jump EntropicTime.Sobolev

variable {L c : ℝ} {U Ut Ur g gr : ℝ × ℝ → ℝ}

lemma mem_ccell {x : Fin (1 + 1) → ℝ} : x ∈ ccell L ↔ x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc 0 L := by
  simp only [ccell, mem_Icc, Pi.le_def, Fin.forall_fin_two]
  simp
  tauto

lemma ccell_subset : ccell L ⊆ slab 1 := fun _ hx => (mem_ccell.1 hx).1

lemma cell_subset : cell L ⊆ ccell L := fun _ hx => mem_ccell.2 ⟨hx.1, Ico_subset_Icc_self hx.2⟩

lemma transL_zero : ∀ k ∈ transL L, k 0 = 0 := by
  rintro _ ⟨n, rfl⟩; rfl

lemma inv_iff {f : (Fin (1 + 1) → ℝ) → ℝ} : Inv (transL L) f ↔ PeriodicL L f := by
  constructor
  · intro h x hx n; exact h x hx _ ⟨n, rfl⟩
  · rintro h x hx _ ⟨n, rfl⟩; exact h x hx n

lemma restrict_cell_ac (hL : 0 < L) :
    volume.restrict (cell L) ≪ volume.restrict (openSlab 1) := by
  rw [Measure.restrict_congr_set (cell_ae hL)]
  exact (Measure.restrict_mono inter_subset_right le_rfl).absolutelyContinuous

section
variable (hJ : JumpData L c U Ut Ur g gr) {a : ℝ → ℝ} (hw : IsWeight hJ.toStripData a)
include hJ hw

lemma rhoJ_nonneg' {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) : 0 ≤ rhoJ hJ.toStripData a 0 x := by
  by_cases hn : x ∈ nullSeg L
  · exact (rhoJ_null hJ hw 0 hn).ge
  · exact (rhoJ_pos hJ hw 0 hx hn).le

/-- **The current `ρ A(du)` is integrable.** -/
lemma integrable_current : IntegrableOn
    (fun x => rhoJ hJ.toStripData a 0 x • A (grad (uJ L U) x)) (cell L) := by
  set ρ := rhoJ hJ.toStripData a 0
  obtain ⟨π₀, π₁, i₀, i₁, hflux⟩ := flux_cell hJ hw 0
  have hsub : cell L ⊆ slab 1 := fun x hx => hx.1
  have h1 := hflux (fun x => x 0) (by fun_prop) fun x _ n => by simp
  have e : ∀ x ∈ cell L, fderivWithin ℝ (fun x : Fin (1 + 1) → ℝ => x 0) (slab 1) x (current ρ (uJ L U) x) =
      ρ x * (A (grad (uJ L U) x)).1 := fun x hx => by
    have h3 : HasFDerivAt (fun x : Fin (1 + 1) → ℝ => x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) => ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) => ℝ) 0).hasFDerivAt
    rw [h3.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_slab x (hsub hx))]
    simp [current, unsplit]
  rw [setIntegral_congr_fun measurableSet_cell e] at h1
  have h2 : ∫ x in cell L, ρ x * (A (grad (uJ L U) x)).1 = 1 := by rw [h1]; simp
  have i1 : IntegrableOn (fun x => ρ x * (A (grad (uJ L U) x)).1) (cell L) := by
    by_contra hcon
    rw [integral_undef hcon] at h2
    exact zero_ne_one h2
  have hg := aesm_grad_ac (restrict_cell_ac hJ.pos) (uJ L U)
  have hA : AEStronglyMeasurable (fun x => A (grad (uJ L U) x)) (volume.restrict (cell L)) :=
    ((aesm_q hg).inv.aestronglyMeasurable).smul (hg.fst.prodMk hg.snd.neg)
  refine Integrable.mono' i1 ((aemeasurable_rhoJ hJ hw 0 measurableSet_cell hsub).aestronglyMeasurable.smul hA) ?_
  filter_upwards [ae_restrict_mem measurableSet_cell,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (volume_nullSeg hJ.pos))] with x hx hn
  have hc := (timelike_A (timelike_grad_uJ hJ (hsub hx) hn)).causal
  rw [norm_smul, Real.norm_of_nonneg (rhoJ_nonneg' hJ hw (hsub hx))]
  refine mul_le_mul_of_nonneg_left ?_ (rhoJ_nonneg' hJ hw (hsub hx))
  rw [Prod.norm_def, Real.norm_of_nonneg hc.fst_nonneg]
  exact max_le le_rfl hc

lemma isProbabilityMeasure_massL : IsProbabilityMeasure (massL L (rhoJ hJ.toStripData a 0)) := by
  have hsub : cell L ⊆ slab 1 := fun x hx => hx.1
  have h1 := integral_rhoJ hJ hw 0
  have h0 : 0 ≤ᵐ[volume.restrict (cell L)] rhoJ hJ.toStripData a 0 :=
    (ae_restrict_mem measurableSet_cell).mono fun x hx => rhoJ_nonneg' hJ hw (hsub hx)
  have i1 : IntegrableOn (rhoJ hJ.toStripData a 0) (cell L) := by
    by_contra hcon
    rw [integral_undef hcon] at h1
    exact zero_ne_one h1
  refine ⟨?_⟩
  rw [massL, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal i1 h0, h1, ENNReal.ofReal_one]

/-- `A(du) μ` is a current, without singular part. -/
theorem isCurrent_uJ : IsFaceCurrent (transL L) (ccell L) (massL L (rhoJ hJ.toStripData a 0))
    (fun x => A (grad (uJ L U) x)) 0 0 := by
  set ρ := rhoJ hJ.toStripData a 0
  have hsub : cell L ⊆ slab 1 := fun x hx => hx.1
  have hm : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (volume.restrict (cell L)) :=
    (aemeasurable_rhoJ hJ hw 0 measurableSet_cell hsub).ennreal_ofReal
  have hlt : ∀ᵐ x ∂(volume.restrict (cell L)), ENNReal.ofReal (ρ x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  obtain ⟨π₀, π₁, i₀, i₁, hflux⟩ := flux_cell hJ hw 0
  have m0 : Measurable fun s : ℝ => (![0, s] : Fin (1 + 1) → ℝ) :=
    (show Continuous fun s : ℝ => (![0, s] : Fin (1 + 1) → ℝ) by fun_prop).measurable
  have m1 : Measurable fun s : ℝ => (![1, s] : Fin (1 + 1) → ℝ) :=
    (show Continuous fun s : ℝ => (![1, s] : Fin (1 + 1) → ℝ) by fun_prop).measurable
  refine ⟨?_, ?_, by simp, by simp, by simp, π₀.map fun s => ![0, s], π₁.map fun s => ![1, s],
    (Measure.isProbabilityMeasure_map_iff m0.aemeasurable).2 i₀,
    (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 i₁, ?_, ?_, fun φ hφ hφT => ?_⟩
  · rw [massL, integrable_withDensity_iff_integrable_smul₀' hm hlt]
    refine (integrable_current hJ hw).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_cell] with x hx
    rw [ENNReal.toReal_ofReal (rhoJ_nonneg' hJ hw (hsub hx))]
  · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_cell,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (volume_nullSeg hJ.pos))] with x hx hn
    exact (timelike_A (timelike_grad_uJ hJ (hsub hx) hn)).causal
  · exact (ae_map_iff (p := fun x : Fin (1 + 1) → ℝ => x 0 = 0) m0.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).2 (ae_of_all _ fun s => rfl)
  · exact (ae_map_iff (p := fun x : Fin (1 + 1) → ℝ => x 0 = 1) m1.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).2 (ae_of_all _ fun s => rfl)
  · have c0 : ContinuousOn φ (slab 1) := hφ.continuousOn
    have hc : IsClosed (slab 1) := isClosed_Icc.preimage (continuous_apply 0)
    have key : ∀ (π : Measure ℝ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        Measurable (fun s : ℝ => (![t, s] : Fin (1 + 1) → ℝ)) →
        ∫ x, φ x ∂(π.map fun s => ![t, s]) = ∫ s, φ ![t, s] ∂π := fun π t ht hmt => by
      refine integral_map hmt.aemeasurable ?_
      have h1 : ∀ᵐ x ∂(π.map fun s => (![t, s] : Fin (1 + 1) → ℝ)), x ∈ slab 1 :=
        (ae_map_iff (p := fun x : Fin (1 + 1) → ℝ => x ∈ slab 1) hmt.aemeasurable hc.measurableSet).2
          (ae_of_all _ fun s => ht)
      have h2 := c0.aestronglyMeasurable (μ := π.map fun s => (![t, s] : Fin (1 + 1) → ℝ)) hc.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem h1] at h2
    rw [key π₀ 0 (by simp) m0, key π₁ 1 (by simp) m1, ← hflux φ hφ (inv_iff.1 hφT), massL,
      integral_withDensity_eq_integral_toReal_smul₀ hm hlt]
    simp only [integral_zero_measure, add_zero]
    refine setIntegral_congr_fun measurableSet_cell fun x hx => ?_
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (rhoJ_nonneg' hJ hw (hsub hx)), fderivWithin_current]

end

/-- **A jump without defect, with a smooth density** (Theorem 10.6). Let `[0, 1] × ℝ / L ℤ` be the flat
cylinder with the metric `dt² - dx²`, of circumference `L > 4`, let `Γ = {x = t}` be the null segment from
face to face, and let `0 < c < 1/2`. There are a density `ρ` and a function `u` such that:

1. `ρ` is a probability density of class `C^∞` on the closed cylinder, bounded, zero on `Γ` together with
  all its derivatives, and positive elsewhere;
2. `u` is isotone, with values in `[0, 1]`, equal to `0` and `1` on the two faces, of class `C^∞` up to
  the faces and with future timelike differential outside `Γ`;
3. the entropy `∫ F(du) ρ` is finite, and `u` maximizes the entropy among *all* the isotone functions,
  continuous or not; every maximizer is equal to `u` outside `Γ`: `u` is the entropic time `τ*` of `ρ`;
4. `u` jumps across `Γ`: at every interior point of `Γ` its limit is `c` from the past side and `1 - c`
  from the future side;
5. the differential of `u` outside `Γ` is integrable, and the distributional derivative of `u` is
  `∇u dx + (1 - 2 c) ν H¹⌞Γ` with `ν = (dt - dx) / √2` null: for every constant vector `Y` and every `φ` of
  class `C¹`, zero on the faces,
  `-∫ u dφ(Y) = ∫ du(Y) φ + (1 - 2 c) (Y⁰ - Y¹) ∫₀¹ φ(t, t) dt` (`dH¹ = √2 dt` on `Γ`). So the singular part is
  the jump part and there is no Cantor part;
6. `u` is not in `W^{1,1}`: no integrable function is the weak derivative of `u` in the direction of `x`;
7. the current `ρ A(du)` is integrable and transports a probability of the bottom face to a probability of
  the top face, and `div (ρ A(du)) = 0` in the weak sense;
8. it is the only optimal current of the dual problem: every current `J = b μ + Y λ` (`IsCurrent`: `λ` any
  positive measure on the closed cell, `b` and `Y` causal) has cost `-∫ log |b| dμ ≥ ∫ F(du) dμ`, and in case of
  equality `b = A(du)` `μ`-almost everywhere and `Y = 0` `λ`-almost everywhere, that is `S = 0`.

Differences with the article: there `L ≥ 8`; here `L > 4` and the explicit profile is another one, so `ρ`
and `u` are not those of the article (the statement of the theorem is the same). The functional of the article
differs from `∫ F(dσ) ρ` by a constant independent of `σ`. In 5, the measure derivative is given by its values
on test functions of class `C¹`, and not as an object of a theory of `BV` functions, which Mathlib does not
have. The product by a flat torus (dimension `D ≥ 3`) is not treated. -/
theorem jump_without_defect_smooth (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ ρ u : (Fin (1 + 1) → ℝ) → ℝ,
      -- 1. the density
      (ContDiffOn ℝ ∞ ρ (slab 1) ∧ PeriodicL L ρ ∧ (∃ M, ∀ x ∈ slab 1, ρ x ≤ M) ∧
        (∀ k : ℕ, ∀ x ∈ nullSeg L, iteratedFDerivWithin ℝ k ρ (slab 1) x = 0) ∧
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
      -- 5. the distributional derivative
      (IntegrableOn (grad u) (cell L) ∧
        ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
          (∀ x : Fin (1 + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) → ∀ Y : Fin (1 + 1) → ℝ,
          IntegrableOn (fun x => u x * fderivWithin ℝ φ (slab 1) x Y) (cell L) ∧
          IntegrableOn (fun x => pair (grad u x) (split Y) * φ x) (cell L) ∧
          -∫ x in cell L, u x * fderivWithin ℝ φ (slab 1) x Y =
            (∫ x in cell L, pair (grad u x) (split Y) * φ x) +
              (1 - 2 * c) * (Y 0 - Y 1) * ∫ t in Ioo (0 : ℝ) 1, φ ![t, t]) ∧
      -- 6. not in `W^{1,1}`
      (¬ ∃ G : (Fin (1 + 1) → ℝ) → ℝ, IntegrableOn G (cell L) ∧
        ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ → PeriodicL L φ →
          (∀ x : Fin (1 + 1) → ℝ, x 0 ∉ Icc (1 / 4 : ℝ) (3 / 4) → φ x = 0) →
          -∫ x in cell L, u x * fderivWithin ℝ φ (slab 1) x (Pi.single 1 1) = ∫ x in cell L, G x * φ x) ∧
      -- 7. the current
      (IntegrableOn (fun x => ρ x • A (grad u x)) (cell L) ∧
        (∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
          IntegrableOn (fun x => fderivWithin ℝ φ (slab 1) x (current ρ u x)) (cell L)) ∧
        (∃ π₀ π₁ : Measure ℝ, IsProbabilityMeasure π₀ ∧ IsProbabilityMeasure π₁ ∧
          ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
            ∫ x in cell L, fderivWithin ℝ φ (slab 1) x (current ρ u x) =
              ∫ s, φ ![1, s] ∂π₁ - ∫ s, φ ![0, s] ∂π₀) ∧
        ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
          (∀ x : Fin (1 + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) →
          ∫ x in cell L, fderivWithin ℝ φ (slab 1) x (current ρ u x) = 0) ∧
      -- 8. the optimal current is unique and has no singular part
      (IsCurrent (transL L) (ccell L) (massL L ρ) (fun x => A (grad u x)) 0 0 ∧
        -entropy (massL L ρ) (fun x => A (grad u x)) = entropy (massL L ρ) (grad u) ∧
        ∀ (b : (Fin (1 + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin 1)) (lam : Measure (Fin (1 + 1) → ℝ))
          (Y : (Fin (1 + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin 1)),
          IsCurrent (transL L) (ccell L) (massL L ρ) b lam Y →
          entropy (massL L ρ) (grad u) ≤ -entropy (massL L ρ) b ∧
          (-entropy (massL L ρ) b = entropy (massL L ρ) (grad u) →
            b =ᵐ[massL L ρ] (fun x => A (grad u x)) ∧ Y =ᵐ[lam] 0)) := by
  have hJ := jumpData hL hc
  have hL0 := hJ.pos
  obtain ⟨a, hw, hsm, hflat⟩ := exists_smooth_weight hJ
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9⟩ := core hJ hw 0
  set ρ := rhoJ hJ.toStripData a 0 with hρ
  set u := uJ L (prof L c) with hu
  have hsub : cell L ⊆ slab 1 := fun x hx => hx.1
  have hK : IsCompact (ccell L) := isCompact_Icc
  have hac : massL L ρ ≪ volume.restrict (openSlab 1) :=
    (withDensity_absolutelyContinuous _ _).trans (restrict_cell_ac hL0)
  have hμK : ∀ᵐ x ∂(massL L ρ), x ∈ ccell L := (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem measurableSet_cell).mono fun x hx => cell_subset hx)
  have hcK : ∀ᵐ x ∂(volume.restrict (cell L)), x ∈ ccell L :=
    (ae_restrict_mem measurableSet_cell).mono fun x hx => cell_subset hx
  have := isProbabilityMeasure_massL hJ hw
  have hcur := isCurrent_uJ hJ hw
  have hci := integrable_current hJ hw
  obtain ⟨E, hE⟩ := h6.1
  have hb : entropy (massL L ρ) (grad u) ≠ ⊥ := by rw [hE]; exact EReal.coe_ne_bot _
  have ht : entropy (massL L ρ) (grad u) ≠ ⊤ := by rw [hE]; exact EReal.coe_ne_top _
  obtain ⟨-, -, eA⟩ := entropy_A hac hb ht
  refine ⟨ρ, u, ⟨hsm, h1, ?_, hflat, h2, h3, h4⟩, h5, h6, h7, ⟨?_, fun φ hφ hφp hφ0 Y =>
    weak_derivative hJ ⟨hφ, hφp, hφ0⟩ Y⟩, not_weakly_differentiable hJ, ⟨hci, fun φ hφ hφp => ?_, h8, h9⟩,
    hcur.isCurrent, by rw [eA, neg_neg], fun b lam Y hJ' => ?_⟩
  · -- bounded on a compact cell, hence everywhere
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hsm.continuousOn.mono ccell_subset)
    refine ⟨M, fun x hx => ?_⟩
    have hx1 : x + shiftL L (-⌊x 1 / L⌋) ∈ ccell L := by
      have e1 : (x + shiftL L (-⌊x 1 / L⌋)) 1 = L * Int.fract (x 1 / L) := by
        have : L * (x 1 / L) = x 1 := by field_simp
        simp only [Pi.add_apply, shiftL_one, Int.fract]; push_cast; linarith
      refine mem_ccell.2 ⟨by simpa [slab] using hx, ?_⟩
      rw [e1]
      exact ⟨mul_nonneg hL0.le (Int.fract_nonneg _), mul_le_of_le_one_right hL0.le (Int.fract_lt_one _).le⟩
    rw [← h1 x hx (-⌊x 1 / L⌋)]
    exact (le_abs_self _).trans (hM _ hx1)
  · obtain ⟨i1, i2⟩ := integrableOn_grad_uJ hJ
    have hg := aesm_grad_ac (restrict_cell_ac hL0) u
    refine Integrable.mono' (g := fun x => ‖(grad u x).1‖) i1.norm hg ?_
    filter_upwards [ae_restrict_mem measurableSet_cell,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (volume_nullSeg hL0))] with x hx hn
    have hc := (h5.2.2.2.2.2 x (hsub hx) hn).causal
    rw [Prod.norm_def]
    exact max_le le_rfl (hc.trans (le_abs_self _))
  · refine (integrable_pair_grad hK ccell_subset hcK hci hφ).congr (ae_of_all _ fun x => ?_)
    simp only [fderivWithin_current, pair_smul_right, hρ, hu]
  · obtain ⟨c1, c2⟩ := IsCurrent.unique transL_zero hK ccell_subset hμK hac h5.1 (inv_iff.2 h5.2.1) hb ht hcur hJ'
    rw [eA, neg_neg] at c1 c2
    exact ⟨c1, c2⟩


end EntropicTime.Complement
