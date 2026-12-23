module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.TorusJump

/-!
# Jumps in every dimension `D ≥ 2` (Theorem 10.6, products with a flat torus)

* `IsJumpExample k L c ρ u`: the conclusions of Theorem 10.6 and Theorem 10.7 on the entropic time `u` of the
  density `ρ`, in dimension `D = k + 2`: unique maximizer, jump across the null strip `Γ × 𝕋 ^ k`, distributional
  derivative, unique optimal current without singular part.
* `IsJumpExample.prod`: they pass from the cylinder (`D = 2`) to its product by `𝕋 ^ k`, for every `k`.
* `jump_without_defect_smooth_all`: Theorem 10.6 for every `D ≥ 2`.

Theorem 10.7 for every `D ≥ 2` is in `TorusJumpLow.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace EntropicTime.Torus
open EntropicTime.Jump EntropicTime.Sobolev EntropicTime.Complement

variable {k : ℕ} {L c : ℝ}

/-! ### The current on the cylinder -/

section
variable {ρ u : (Fin (1 + 1) → ℝ) → ℝ}

lemma isProbabilityMeasure_of (hρ0 : ∀ x ∈ slab 1, 0 ≤ ρ x) (h1 : ∫ x in cell L, ρ x = 1) :
    IsProbabilityMeasure (massL L ρ) := by
  have h0 : 0 ≤ᵐ[volume.restrict (cell L)] ρ :=
    (ae_restrict_mem measurableSet_cell).mono fun x hx => hρ0 _ hx.1
  have i1 : IntegrableOn ρ (cell L) := by
    by_contra hcon
    rw [integral_undef hcon] at h1
    exact zero_ne_one h1
  refine ⟨?_⟩
  rw [massL, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal i1 h0, h1, ENNReal.ofReal_one]

variable (hL : 0 < L) (hρm : AEMeasurable ρ (volume.restrict (cell L))) (hρ0 : ∀ x ∈ slab 1, 0 ≤ ρ x)
  (ht : ∀ x ∈ slab 1, x ∉ nullSeg L → Timelike (grad u x))
  (hflux : ∃ π₀ π₁ : Measure ℝ, IsProbabilityMeasure π₀ ∧ IsProbabilityMeasure π₁ ∧
    ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
      ∫ x in cell L, fderivWithin ℝ φ (slab 1) x (current ρ u x) = ∫ s, φ ![1, s] ∂π₁ - ∫ s, φ ![0, s] ∂π₀)
include hL hρm hρ0 ht hflux

/-- The integrability of the current follows from its flux: the integral of its time component, which is
nonnegative, is `1`. -/
lemma integrable_current_of : IntegrableOn (fun x => ρ x • A (grad u x)) (cell L) := by
  obtain ⟨π₀, π₁, i₀, i₁, hflux⟩ := hflux
  have hsub : cell L ⊆ slab 1 := fun x hx => hx.1
  have h1 := hflux (fun x => x 0) (by fun_prop) fun x _ n => by simp
  have e : ∀ x ∈ cell L, fderivWithin ℝ (fun x : Fin (1 + 1) → ℝ => x 0) (slab 1) x (current ρ u x) =
      ρ x * (A (grad u x)).1 := fun x hx => by
    have h3 : HasFDerivAt (fun x : Fin (1 + 1) → ℝ => x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) => ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) => ℝ) 0).hasFDerivAt
    rw [h3.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_slab x (hsub hx))]
    simp [current, unsplit]
  rw [setIntegral_congr_fun measurableSet_cell e] at h1
  have h2 : ∫ x in cell L, ρ x * (A (grad u x)).1 = 1 := by rw [h1]; simp
  have i1 : IntegrableOn (fun x => ρ x * (A (grad u x)).1) (cell L) := by
    by_contra hcon
    rw [integral_undef hcon] at h2
    exact zero_ne_one h2
  have hg := aesm_grad_ac (restrict_cell_ac hL) u
  have hA : AEStronglyMeasurable (fun x => A (grad u x)) (volume.restrict (cell L)) :=
    ((aesm_q hg).inv.aestronglyMeasurable).smul (hg.fst.prodMk hg.snd.neg)
  refine Integrable.mono' i1 (hρm.aestronglyMeasurable.smul hA) ?_
  filter_upwards [ae_restrict_mem measurableSet_cell, ae_off hL] with x hx hn
  have hc := (timelike_A (ht x (hsub hx) hn.2)).causal
  rw [norm_smul, Real.norm_of_nonneg (hρ0 _ (hsub hx))]
  refine mul_le_mul_of_nonneg_left ?_ (hρ0 _ (hsub hx))
  rw [Prod.norm_def, Real.norm_of_nonneg hc.fst_nonneg]
  exact max_le le_rfl hc

theorem isFaceCurrent_of :
    IsFaceCurrent (transL L) (ccell L) (massL L ρ) (fun x => A (grad u x)) 0 0 := by
  have hint := integrable_current_of hL hρm hρ0 ht hflux
  have hsub : cell L ⊆ slab 1 := fun x hx => hx.1
  have hm : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (volume.restrict (cell L)) := hρm.ennreal_ofReal
  have hlt : ∀ᵐ x ∂(volume.restrict (cell L)), ENNReal.ofReal (ρ x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  obtain ⟨π₀, π₁, i₀, i₁, hflux⟩ := hflux
  have m0 : Measurable fun s : ℝ => (![0, s] : Fin (1 + 1) → ℝ) :=
    (show Continuous fun s : ℝ => (![0, s] : Fin (1 + 1) → ℝ) by fun_prop).measurable
  have m1 : Measurable fun s : ℝ => (![1, s] : Fin (1 + 1) → ℝ) :=
    (show Continuous fun s : ℝ => (![1, s] : Fin (1 + 1) → ℝ) by fun_prop).measurable
  refine ⟨?_, ?_, by simp, by simp, by simp, π₀.map fun s => ![0, s], π₁.map fun s => ![1, s],
    (Measure.isProbabilityMeasure_map_iff m0.aemeasurable).2 i₀,
    (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 i₁, ?_, ?_, fun φ hφ hφT => ?_⟩
  · rw [massL, integrable_withDensity_iff_integrable_smul₀' hm hlt]
    refine hint.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_cell] with x hx
    rw [ENNReal.toReal_ofReal (hρ0 _ (hsub hx))]
  · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_cell, ae_off hL] with x hx hn
    exact (timelike_A (ht x (hsub hx) hn.2)).causal
  · exact (ae_map_iff (p := fun x : Fin (1 + 1) → ℝ => x 0 = 0) m0.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).2 (ae_of_all _ fun s => rfl)
  · exact (ae_map_iff (p := fun x : Fin (1 + 1) → ℝ => x 0 = 1) m1.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).2 (ae_of_all _ fun s => rfl)
  · have c0 : ContinuousOn φ (slab 1) := hφ.continuousOn
    have hc : IsClosed (slab 1) := isClosed_slab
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
    rw [ENNReal.toReal_ofReal (hρ0 _ (hsub hx)), fderivWithin_current]

/-! ### The current on the product -/

/-- The current of the product: it is integrable, it is a current from face to face, and it is the only optimal
one. -/
theorem current_lift (hρ1 : ∫ x in cell L, ρ x = 1) (hiso : IsIsotone (d := 1) u) (hup : PeriodicL L u)
    (hE : ∃ E : ℝ, entropy (massL L ρ) (grad u) = (E : EReal)) :
    -- the current as a vector field
    (IntegrableOn (fun z => ρ (base z) • A (grad (fun z => u (base z)) z)) (cellT k L) ∧
      (∀ φ : (Fin (1 + k + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab (1 + k)) →
        IntegrableOn (fun z => fderivWithin ℝ φ (slab (1 + k)) z
          (current (fun z => ρ (base z)) (fun z => u (base z)) z)) (cellT k L)) ∧
      (∃ π₀ π₁ : Measure (Fin (1 + k + 1) → ℝ), IsProbabilityMeasure π₀ ∧ IsProbabilityMeasure π₁ ∧
        (∀ᵐ z ∂π₀, z 0 = 0) ∧ (∀ᵐ z ∂π₁, z 0 = 1) ∧
        ∀ φ : (Fin (1 + k + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab (1 + k)) → PeriodicLT L φ →
          ∫ z in cellT k L, fderivWithin ℝ φ (slab (1 + k)) z
              (current (fun z => ρ (base z)) (fun z => u (base z)) z) = ∫ z, φ z ∂π₁ - ∫ z, φ z ∂π₀) ∧
      ∀ φ : (Fin (1 + k + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab (1 + k)) → PeriodicLT L φ →
        (∀ z : Fin (1 + k + 1) → ℝ, z 0 = 0 ∨ z 0 = 1 → φ z = 0) →
        ∫ z in cellT k L, fderivWithin ℝ φ (slab (1 + k)) z
          (current (fun z => ρ (base z)) (fun z => u (base z)) z) = 0) ∧
    -- the only optimal current
    (IsFaceCurrent (transT k (transL L)) (setT k (ccell L)) (massLT k L fun z => ρ (base z))
        (fun z => A (grad (fun z => u (base z)) z)) 0 0 ∧
      -entropy (massLT k L fun z => ρ (base z)) (fun z => A (grad (fun z => u (base z)) z)) =
        entropy (massLT k L fun z => ρ (base z)) (grad fun z => u (base z)) ∧
      ∀ (b : (Fin (1 + k + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin (1 + k)))
        (lam : Measure (Fin (1 + k + 1) → ℝ))
        (Y : (Fin (1 + k + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin (1 + k))),
        IsCurrent (transT k (transL L)) (setT k (ccell L)) (massLT k L fun z => ρ (base z)) b lam Y →
        entropy (massLT k L fun z => ρ (base z)) (grad fun z => u (base z)) ≤
          -entropy (massLT k L fun z => ρ (base z)) b ∧
        (-entropy (massLT k L fun z => ρ (base z)) b =
            entropy (massLT k L fun z => ρ (base z)) (grad fun z => u (base z)) →
          b =ᵐ[massLT k L fun z => ρ (base z)] (fun z => A (grad (fun z => u (base z)) z)) ∧ Y =ᵐ[lam] 0)) := by
  have hci := integrable_current_of hL hρm hρ0 ht hflux
  have hJ := isFaceCurrent_of hL hρm hρ0 ht hflux
  have hP := isProbabilityMeasure_of hρ0 hρ1
  have hac := massL_ac hL ρ
  have hK : IsCompact (setT k (ccell L)) := isCompact_setT isCompact_ccell
  have hKs : setT k (ccell L) ⊆ slab (1 + k) := setT_subset ccell_subset
  have eA : ∀ z ∈ slab (1 + k), A (grad (fun z : Fin (1 + k + 1) → ℝ => u (base z)) z) =
      incl (A (grad u (base z))) := fun z hz => by rw [grad_lift u hz, A_incl]
  have eμ := massLT_lift (k := k) hρm
  have hcar : ∀ᵐ z ∂(prodT k (massL L ρ)), z ∈ setT k (ccell L) := ae_prodT_setT (ae_massL_ccell ρ)
  have eA' : (fun z : Fin (1 + k + 1) → ℝ => (incl (A (grad u (base z))) : ℝ × EuclideanSpace ℝ (Fin (1 + k))))
      =ᵐ[prodT k (massL L ρ)] fun z => A (grad (fun z => u (base z)) z) :=
    hcar.mono fun z hz => (eA z (hKs hz)).symm
  have h1 := IsFaceCurrent.lift_zero (k := k) (covers_ccell hL) isCompact_ccell ccell_subset (ae_massL_ccell ρ) hJ
  have hJT : IsFaceCurrent (transT k (transL L)) (setT k (ccell L)) (prodT k (massL L ρ))
      (fun z => A (grad (fun z => u (base z)) z)) 0 0 := by
    obtain ⟨π₀, π₁, i₀, i₁, p0, p1, hfl⟩ := h1.flux
    refine ⟨h1.int_b.congr eA', ?_, h1.int_Y, h1.causal_Y, h1.carried, π₀, π₁, i₀, i₁, p0, p1,
      fun φ hφ hφT => ?_⟩
    · filter_upwards [h1.causal_b, eA'] with z h2 h3
      rwa [← h3]
    · rw [← hfl φ hφ hφT]
      congr 1
      exact integral_congr_ae (eA'.mono fun z hz => by simp only [hz])
  -- the vector field
  have hci' : IntegrableOn (fun z : Fin (1 + k + 1) → ℝ => ρ (base z) • A (grad (fun z => u (base z)) z))
      (cellT k L) := by
    have h2 := (measurePreserving_base (k := k) (volume.restrict (cell L))).integrable_comp_of_integrable hci
    rw [← volume_cellT] at h2
    have h3 : IntegrableOn (fun z : Fin (1 + k + 1) → ℝ =>
        (incl (ρ (base z) • A (grad u (base z))) : ℝ × EuclideanSpace ℝ (Fin (1 + k)))) (cellT k L) :=
      Integrable.mono h2 (continuous_incl.comp_aestronglyMeasurable h2.1) (ae_of_all _ fun z => by simp)
    exact h3.congr_fun (fun z hz => by simp only [eA z (cellT_subset hz), incl_smul]) measurableSet_cellT
  have hcarv : ∀ᵐ z ∂(volume.restrict (cellT k L)), z ∈ setT k (ccell L) :=
    (ae_restrict_mem measurableSet_cellT).mono fun z hz => ⟨cell_subset hz.1, hz.2⟩
  -- the integrals for the two measures
  have hm : AEMeasurable (fun z : Fin (1 + k + 1) → ℝ => ENNReal.ofReal (ρ (base z)))
      (volume.restrict (cellT k L)) := by
    rw [volume_cellT]
    exact (hρm.comp_quasiMeasurePreserving (measurePreserving_base _).quasiMeasurePreserving).ennreal_ofReal
  have eI : ∀ φ : (Fin (1 + k + 1) → ℝ) → ℝ,
      ∫ z, pair (grad φ z) (A (grad (fun z => u (base z)) z)) ∂(prodT k (massL L ρ)) =
        ∫ z in cellT k L, fderivWithin ℝ φ (slab (1 + k)) z
          (current (fun z => ρ (base z)) (fun z => u (base z)) z) := fun φ => by
    rw [← eμ, massLT, integral_withDensity_eq_integral_toReal_smul₀ hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_cellT fun z hz => ?_
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hρ0 _ (mem_slab.2 (cellT_subset hz))), fderivWithin_current]
  obtain ⟨π₀, π₁, i₀, i₁, p0, p1, hfl⟩ := hJT.flux
  have hfl' : ∀ φ : (Fin (1 + k + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab (1 + k)) → PeriodicLT L φ →
      ∫ z in cellT k L, fderivWithin ℝ φ (slab (1 + k)) z
        (current (fun z => ρ (base z)) (fun z => u (base z)) z) = ∫ z, φ z ∂π₁ - ∫ z, φ z ∂π₀ :=
    fun φ hφ hφp => by
      have h2 := hfl φ hφ (inv_iffT.2 hφp)
      rw [eI] at h2
      simpa using h2
  refine ⟨⟨hci', fun φ hφ => ?_, ⟨π₀, π₁, i₀, i₁, p0, p1, hfl'⟩, fun φ hφ hφp hφ0 => ?_⟩, ?_⟩
  · refine (integrable_pair_grad hK hKs hcarv hci' hφ).congr (ae_of_all _ fun z => ?_)
    simp only [fderivWithin_current, pair_smul_right]
  · rw [hfl' φ hφ hφp, integral_congr_ae (p1.mono fun z hz => hφ0 z (Or.inr hz)),
      integral_congr_ae (p0.mono fun z hz => hφ0 z (Or.inl hz))]
    simp
  · rw [eμ]
    have hacT := prodT_ac (k := k) hac
    obtain ⟨E, hE⟩ := hE
    have hET : entropy (prodT k (massL L ρ)) (grad fun z => u (base z)) = (E : EReal) := by
      rw [Torus.entropy_lift hac, hE]
    have hb : entropy (prodT k (massL L ρ)) (grad fun z => u (base z)) ≠ ⊥ := by
      rw [hET]; exact EReal.coe_ne_bot _
    have ht' : entropy (prodT k (massL L ρ)) (grad fun z => u (base z)) ≠ ⊤ := by
      rw [hET]; exact EReal.coe_ne_top _
    obtain ⟨-, -, e⟩ := entropy_A hacT hb ht'
    refine ⟨hJT, by rw [e, neg_neg], fun b lam Y hJ' => ?_⟩
    obtain ⟨c1, c2⟩ := IsCurrent.unique (transT_zero transL_zero) hK hKs hcar hacT (IsIsotone.lift hiso)
      (Inv.lift (inv_iff.2 hup)) hb ht' hJT hJ'
    rw [e, neg_neg] at c1 c2
    exact ⟨c1, c2⟩

end

/-! ### The conclusions, in one structure -/

/-- **The product of a jump by a flat torus.** Let `ρ` be a probability density on the cylinder
`[0, 1] × ℝ / L ℤ` and `u` its entropic time, with the properties of Theorem 10.6 in the vocabulary of
`JumpMain.lean`. Then `ρ ∘ base` and `u ∘ base` have the same properties on the product by `ℝ ^ k / ℤ ^ k`, for every
`k`. The integrability of the current and the uniqueness of the optimal current are not hypotheses: they follow
from the flux. -/
theorem IsJumpExample.prod (hL : 0 < L) {ρ u : (Fin (1 + 1) → ℝ) → ℝ}
    -- the density
    (hρm : AEMeasurable ρ (volume.restrict (cell L))) (hρ0 : ∀ x ∈ slab 1, 0 ≤ ρ x)
    (hρ1 : ∫ x in cell L, ρ x = 1)
    -- the function `u`
    (hu : IsIsotone (d := 1) u ∧ PeriodicL L u ∧
      (∀ x : Fin (1 + 1) → ℝ, x 0 = 0 → u x = 0) ∧ (∀ x : Fin (1 + 1) → ℝ, x 0 = 1 → u x = 1) ∧
      ContDiffOn ℝ ∞ u (slab 1 \ nullSeg L) ∧ ∀ x ∈ slab 1, x ∉ nullSeg L → Timelike (grad u x))
    -- `u` is the unique maximizer
    (hmax : (∃ E : ℝ, entropy (massL L ρ) (grad u) = (E : EReal)) ∧
      ∀ σ, IsIsotone (d := 1) σ → PeriodicL L σ →
        entropy (massL L ρ) (grad σ) ≤ entropy (massL L ρ) (grad u) ∧
        (entropy (massL L ρ) (grad σ) = entropy (massL L ρ) (grad u) ↔
          ∀ x ∈ slab 1, x ∉ nullSeg L → σ x = u x))
    -- the jump
    (hjump : ∀ x ∈ nullSeg L, x 0 ∈ Ioo (0 : ℝ) 1 →
      Tendsto u (𝓝[{y | x 1 - x 0 < y 1 - y 0}] x) (𝓝 c) ∧
      Tendsto u (𝓝[{y | y 1 - y 0 < x 1 - x 0}] x) (𝓝 (1 - c)))
    -- the distributional derivative
    (hgrad : IntegrableOn (grad u) (cell L)) (hparts : ByParts L (1 - 2 * c) u)
    (hsob : ¬ ∃ G : (Fin (1 + 1) → ℝ) → ℝ, IntegrableOn G (cell L) ∧
      ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ → PeriodicL L φ →
        (∀ x : Fin (1 + 1) → ℝ, x 0 ∉ Icc (1 / 4 : ℝ) (3 / 4) → φ x = 0) →
        -∫ x in cell L, u x * fderivWithin ℝ φ (slab 1) x (Pi.single 1 1) = ∫ x in cell L, G x * φ x)
    -- the flux of the current
    (hflux : ∃ π₀ π₁ : Measure ℝ, IsProbabilityMeasure π₀ ∧ IsProbabilityMeasure π₁ ∧
      ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
        ∫ x in cell L, fderivWithin ℝ φ (slab 1) x (current ρ u x) =
          ∫ s, φ ![1, s] ∂π₁ - ∫ s, φ ![0, s] ∂π₀)
    (k : ℕ) : IsJumpExample k L c (fun z => ρ (base z)) (fun z => u (base z)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
  obtain ⟨m1, m2⟩ := maximal_jump (k := k) hL hρm hmax.1 hmax.2 h2 h5.continuousOn h3 h4
  obtain ⟨⟨c1, c2, c3, c4⟩, c5, c6, c7⟩ := current_lift (k := k) hL hρm hρ0 h6 hflux hρ1 h1 h2 hmax.1
  have hcb : ∀ z : Fin (1 + k + 1) → ℝ, Tendsto base (𝓝 z) (𝓝 (base z)) := fun z => continuous_base.tendsto z
  exact
    { isotone := IsIsotone.lift h1
      periodic := PeriodicL.lift h2
      bottom := fun z hz => h3 _ hz
      top := fun z hz => h4 _ hz
      smooth := h5.comp contDiff_base.contDiffOn fun z hz => ⟨mem_slab.2 hz.1, hz.2⟩
      timelike := fun z hz hn => by
        rw [grad_lift u hz, timelike_incl]; exact h6 _ (mem_slab.2 hz) hn
      finite := m1
      maximal := m2
      jump_past := fun z hz ht => (hjump _ hz ht).1.comp
        (tendsto_nhdsWithin_iff.2 ⟨(hcb z).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin⟩)
      jump_future := fun z hz ht => (hjump _ hz ht).2.comp
        (tendsto_nhdsWithin_iff.2 ⟨(hcb z).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin⟩)
      integrable_grad := by
        have i := (measurePreserving_base (k := k) (volume.restrict (cell L))).integrable_comp_of_integrable hgrad
        rw [← volume_cellT] at i
        have i' : IntegrableOn (fun z : Fin (1 + k + 1) → ℝ =>
            (incl (grad u (base z)) : ℝ × EuclideanSpace ℝ (Fin (1 + k)))) (cellT k L) :=
          Integrable.mono i (continuous_incl.comp_aestronglyMeasurable i.1) (ae_of_all _ fun z => by simp)
        exact i'.congr_fun (fun z hz => (grad_lift u (cellT_subset hz)).symm) measurableSet_cellT
      derivative := fun φ hφ hφp hφ0 Y => byParts_lift hL h1 h5.continuousOn hgrad hparts hφ hφp hφ0 Y
      not_sobolev := by
        refine not_weak_lift (fun φ hφ => ?_) hsob
        have i := integrable_u_fderiv (k := 0) hL h1 h5.continuousOn hφ (Pi.single 1 1)
        have e : ∀ z : Fin (1 + 0 + 1) → ℝ, base z = z := fun z => by ext i; rfl
        have e2 : cellT 0 L = cell L := by
          ext z
          exact ⟨fun h => h.1, fun h => ⟨h, fun j => j.elim0, fun j => j.elim0⟩⟩
        rw [e2] at i
        exact i
      integrable_current := c1
      integrable_flux := c2
      flux := c3
      weak_equation := c4
      isFaceCurrent := c5
      duality := c6
      current_unique := c7 }

/-! ### The density -/

lemma contDiffOn_lift {n : WithTop ℕ∞} {f : (Fin (1 + 1) → ℝ) → ℝ} {S : Set (Fin (1 + 1) → ℝ)}
    (h : ContDiffOn ℝ n f S) : ContDiffOn ℝ n (fun z : Fin (1 + k + 1) → ℝ => f (base z)) {z | base z ∈ S} :=
  h.comp contDiff_base.contDiffOn fun _ hz => hz

/-- If all the derivatives of `f` vanish at `base z`, all the derivatives of `f ∘ base` vanish at `z`. -/
lemma iteratedFDerivWithin_lift {f : (Fin (1 + 1) → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f (slab 1)) (n : ℕ)
    {z : Fin (1 + k + 1) → ℝ} (hz : z ∈ slab (1 + k))
    (h : iteratedFDerivWithin ℝ n f (slab 1) (base z) = 0) :
    iteratedFDerivWithin ℝ n (fun z => f (base z)) (slab (1 + k)) z = 0 := by
  have h1 := (baseL : (Fin (1 + k + 1) → ℝ) →L[ℝ] (Fin (1 + 1) → ℝ)).iteratedFDerivWithin_comp_right
    hf uniqueDiffOn_slab (x := z) (show UniqueDiffOn ℝ (baseL ⁻¹' slab 1) from uniqueDiffOn_slab (d := 1 + k))
    (mem_slab.2 hz) (i := n) (by exact_mod_cast le_top)
  have h2 : iteratedFDerivWithin ℝ n (fun z => f (base z)) (slab (1 + k)) z =
    (iteratedFDerivWithin ℝ n f (slab 1) (base z)).compContinuousLinearMap fun _ => baseL := h1
  rw [h2, h]
  ext v; simp

/-- **A jump without defect in every dimension `D ≥ 2`, with a smooth density** (Theorem 10.6 and the sentence
which follows it, for the products with a flat torus). Let `D = k + 2`, let `L > 4` and `0 < c < 1/2`. On the
product of the flat cylinder `[0, 1] × ℝ / L ℤ` and of the flat torus `ℝ ^ k / ℤ ^ k`, with the metric
`dt² - dx² - |dy|²`, there are a density `ρ` and a function `u` such that:

1. `ρ` is a probability density of class `C^∞` up to the faces, bounded, zero on the null strip `Γ × 𝕋 ^ k`
  together with all its derivatives, positive elsewhere, and `ρ log ρ` is integrable;
2. `u` is the entropic time of `ρ`, of class `C^∞` with timelike differential outside the strip; it jumps from
  `c` to `1 - c` across the strip; the singular part of its derivative is the jump part, it is not zero and `u` is
  not in `W^{1,1}`; `ρ A(du)` is divergence-free and it is the only optimal current of the dual problem, without
  singular part: `S = 0` (all this is `IsJumpExample k L c ρ u`).

For `k = 0` this is `jump_without_defect_smooth`.

Differences with the article: there `L ≥ 8`, here `L > 4`, and the explicit profile is another one, so `ρ` and `u`
are not those of the article (the statement is the same). The torus is `ℝ ^ k / ℤ ^ k`, of volume one as in the
article. The measure derivative is given by its values on the test functions of class `C¹`, periodic and zero on
the faces, because Mathlib has no theory of `BV` functions. -/
theorem jump_without_defect_smooth_all (k : ℕ) {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ ρ u : (Fin (1 + k + 1) → ℝ) → ℝ,
      (ContDiffOn ℝ ∞ ρ (slab (1 + k)) ∧ PeriodicLT L ρ ∧ (∃ M, ∀ z ∈ slab (1 + k), ρ z ≤ M) ∧
        (∀ n : ℕ, ∀ z ∈ nullT k L, iteratedFDerivWithin ℝ n ρ (slab (1 + k)) z = 0) ∧
        (∀ z ∈ nullT k L, ρ z = 0) ∧ (∀ z ∈ slab (1 + k), z ∉ nullT k L → 0 < ρ z) ∧
        ∫ z in cellT k L, ρ z = 1 ∧ IntegrableOn (fun z => ρ z * Real.log (ρ z)) (cellT k L)) ∧
      IsJumpExample k L c ρ u := by
  have hL0 : 0 < L := by linarith
  obtain ⟨ρ, u, ⟨r1, r2, ⟨M, r3⟩, r4, r5, r6, r7⟩, h2, h3, h4, ⟨h5, h5'⟩, h6, ⟨-, -, h7, -⟩, -⟩ :=
    jump_without_defect_smooth hL hc
  have hsub : cell L ⊆ slab 1 := fun x hx => hx.1
  have hρm : AEMeasurable ρ (volume.restrict (cell L)) :=
    ((r1.continuousOn.mono hsub).aestronglyMeasurable measurableSet_cell).aemeasurable
  have hρ0 : ∀ x ∈ slab 1, 0 ≤ ρ x := fun x hx => by
    by_cases hn : x ∈ nullSeg L
    · exact (r5 x hn).ge
    · exact (r6 x hx hn).le
  have hs : ContDiffOn ℝ ∞ (fun z : Fin (1 + k + 1) → ℝ => ρ (base z)) (slab (1 + k)) := contDiffOn_lift r1
  refine ⟨fun z => ρ (base z), fun z => u (base z), ⟨hs, PeriodicL.lift r2, ⟨M, fun z hz => r3 _ (mem_slab.2 hz)⟩,
    fun n z hz => iteratedFDerivWithin_lift r1 n (mem_slab.1 hz.1) (r4 n _ hz), fun z hz => r5 _ hz,
    fun z hz hn => r6 _ (mem_slab.2 hz) hn, ?_, ?_⟩,
    IsJumpExample.prod hL0 hρm hρ0 r7 h2 h3 h4 h5 h5' h6 h7 k⟩
  · rw [integral_cellT_base hρm.aestronglyMeasurable, r7]
  · have hK : IsCompact (setT k (ccell L)) := isCompact_setT isCompact_ccell
    have h := Real.continuous_mul_log.comp_continuousOn
      (hs.continuousOn.mono (setT_subset (k := k) (ccell_subset (L := L))))
    exact (h.integrableOn_compact hK).mono_set fun z hz => ⟨cell_subset hz.1, hz.2⟩

end EntropicTime.Torus
