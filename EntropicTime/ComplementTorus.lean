module

public import EntropicTime.ComplementStability

/-!
# Complements: calibrated maximizers on the torus

In `IsCalibrated` (`ComplementStability.lean`) the trajectories live in the covering `[0, 1] × ℝ ^ d`, so for a
density `ρ` on the quotient by `ℤ ^ d` the measure `μ` is the law of the *lifted* trajectories; it projects to
`ρ dx` (hypothesis `μ.map fold = mass ρ` below).

* `isCalibrated_uniform`: the definition is satisfied in every dimension, by the uniform density, `u = t` and
  the vertical trajectories.
* `entropy_lift`, `deficit_lift`, `integral_lift`: for periodic functions the entropy, the deficit and the
  integrals of functions of `U - u` are the same for `μ` and for `ρ dx`.
* `deficit_ge_J0_torus`, `isLeast_deficit_periodic`: the stability inequality on the torus, and the exact
  minimum of the deficit among the periodic competitors.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.Complement
open EntropicTime.Sobolev

variable {d : ℕ}

/-! ### (a) -/

/-- vertical trajectories -/
def Γ₀ (z : (Fin d → ℝ) × ℝ) : Fin (d + 1) → ℝ := Fin.cons z.2 z.1

lemma measurable_Γ₀ : Measurable (Γ₀ (d := d)) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [Γ₀] using measurable_snd
  · simpa [Γ₀, Function.comp_def] using (measurable_pi_apply j).comp (measurable_fst (α := Fin d → ℝ) (β := ℝ))

lemma map_Γ₀ : Measure.map (Γ₀ (d := d))
    ((volume.restrict (Icc (0 : Fin d → ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) =
      volume.restrict (box d) := by
  have e : (volume.restrict (Ioo (0 : ℝ) 1)) = volume.restrict (Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hpi : ∀ n : ℕ, volume.restrict (Icc (0 : Fin n → ℝ) 1) =
      Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Icc 0 1) := fun n => by
    rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]; rfl
  rw [e, box, hpi, hpi]
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) => (volume : Measure ℝ).restrict (Icc 0 1)) 0).symm
  rw [← h.map_eq, ← Measure.prod_swap, Measure.map_map measurable_Γ₀ measurable_swap]
  congr 1
  funext z
  simp [Γ₀, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

lemma grad_time {x : Fin (d + 1) → ℝ} (hx : x ∈ slab d) :
    grad (fun x : Fin (d + 1) → ℝ => x 0) x = (1, 0) := by
  have h3 : HasFDerivAt (fun x : Fin (d + 1) → ℝ => x 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).hasFDerivAt
  have h4 := h3.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_slab x hx)
  ext <;> simp [grad, h4]

theorem isCalibrated_uniform : IsCalibrated (volume.restrict (box d)) (fun x => x 0)
    (volume.restrict (Icc (0 : Fin d → ℝ) 1)) Γ₀ := by
  have hb : volume (box d) = 1 := by simp [box, Real.volume_Icc_pi]
  have hP : IsProbabilityMeasure (volume.restrict (box d)) := ⟨by simp [hb]⟩
  have hac : (volume.restrict (box d)) ≪ volume.restrict (openSlab d) := by
    have h := Complement.mass_ac (d := d) (fun _ => 1)
    rwa [EntropicTime.mass, ENNReal.ofReal_one, show (fun _ : Fin (d + 1) → ℝ => (1 : ℝ≥0∞)) = 1 from rfl,
      withDensity_one] at h
  have hg : grad (fun x : Fin (d + 1) → ℝ => x 0) =ᵐ[volume.restrict (box d)] fun _ => (1, 0) := by
    filter_upwards [ae_restrict_mem measurableSet_box] with x hx using grad_time (box_subset_slab hx)
  have he : entropy (volume.restrict (box d)) (grad fun x : Fin (d + 1) → ℝ => x 0) = ((0 : ℝ) : EReal) := by
    rw [entropy_congr hg, entropy_eq_integral (ae_of_all _ fun _ => by simp [Timelike]) (by simp [q])]
    simp [q]
  refine ⟨hac, ⟨fun x hx => hx, fun x _ y _ h => ?_⟩, ⟨measurable_Γ₀, map_Γ₀, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h1 : 0 ≤ (split (y - x)).1 := (norm_nonneg _).trans h
    simpa [split] using h1
  · exact ae_of_all _ fun ω s hs => by simpa [Γ₀] using hs
  · refine ae_of_all _ fun ω s _ s' _ h => ?_
    have : split (Γ₀ (ω, s') - Γ₀ (ω, s)) = (s' - s, 0) := by ext <;> simp [split, Γ₀]
    rw [CausalLE, this]; simpa [Causal] using h
  · refine ae_of_all _ fun ω => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hx : Γ₀ (ω, s) ∈ openSlab d := by simpa [Γ₀, openSlab] using hs
    rw [indicator_of_mem hx, grad_time (openSlab_subset hx)]
    refine hasDerivAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Γ₀, unsplit, A, sharp, q] using hasDerivAt_id' s
    · simpa [Γ₀, unsplit, A, sharp, q] using hasDerivAt_const s (ω j)
  · rw [he]; exact EReal.coe_ne_bot _
  · rw [he]; exact EReal.coe_ne_top _

/-! ### (b) -/

/-- the projection of the covering on the fundamental domain -/
noncomputable def fold (x : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ := Fin.cons (x 0) fun i => Int.fract (x i.succ)

lemma fold_eq (x : Fin (d + 1) → ℝ) : fold x = x + shift fun i => -⌊x i.succ⌋ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [fold, shift]
  · simp [fold, shift, Int.fract, sub_eq_add_neg]

lemma measurable_fold : Measurable (fold (d := d)) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [fold] using measurable_pi_apply (0 : Fin (d + 1))
  · simpa [fold] using (measurable_pi_apply j.succ).fract

section
variable {μ : Measure (Fin (d + 1) → ℝ)} {ρ u U : (Fin (d + 1) → ℝ) → ℝ}

lemma measurable_F' : Measurable (F : ℝ × EuclideanSpace ℝ (Fin d) → EReal) := by
  classical
  have h1 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin d) | Timelike p} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h2 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) => ((1 / 2 * Real.log (q p) : ℝ) : EReal) :=
    measurable_coe_real_ereal.comp ((Real.measurable_log.comp continuous_q.measurable).const_mul _)
  have h3 : (F : ℝ × EuclideanSpace ℝ (Fin d) → EReal) = fun p =>
      if Timelike p then ((1 / 2 * Real.log (q p) : ℝ) : EReal) else ⊥ := by
    funext p; unfold F; congr
  rw [h3]
  exact Measurable.ite h1 h2 measurable_const

/-- `μ` is a lift of `ρ dx`: same entropy for the periodic functions. -/
theorem entropy_lift (hμ : μ ≪ volume.restrict (openSlab d)) (hf : μ.map fold = mass ρ)
    (hU : Periodic U) : entropy μ (grad U) = entropy (mass ρ) (grad U) := by
  have h1 : grad U =ᵐ[μ] fun x => (openSlab d).indicator (grad U) (fold x) := by
    filter_upwards [hμ.ae_le (ae_restrict_mem measurableSet_openSlab)] with x hx
    have hx' : fold x ∈ openSlab d := by simpa [fold, openSlab] using hx
    rw [indicator_of_mem hx', fold_eq, grad_periodic hU (openSlab_subset hx)]
  have h2 : grad U =ᵐ[mass ρ] (openSlab d).indicator (grad U) := by
    filter_upwards [(Complement.mass_ac ρ).ae_le (ae_restrict_mem measurableSet_openSlab)] with x hx
    rw [indicator_of_mem hx]
  have key : ∀ f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable f →
      ∫⁻ x, f ((openSlab d).indicator (grad U) (fold x)) ∂μ =
        ∫⁻ x, f ((openSlab d).indicator (grad U) x) ∂(mass ρ) := fun f hfm => by
    rw [← hf]
    exact (lintegral_map (hfm.comp (measurable_grad_indicator U)) measurable_fold).symm
  rw [entropy_congr h1, entropy_congr h2, entropy, entropy, eintegral, eintegral,
    key (fun v => (F v).toENNReal) measurable_F'.ereal_toENNReal,
    key (fun v => (-F v).toENNReal) measurable_F'.neg.ereal_toENNReal]

theorem deficit_lift (hμ : μ ≪ volume.restrict (openSlab d)) (hf : μ.map fold = mass ρ)
    (hu : Periodic u) (hU : Periodic U) : deficit μ u U = deficit (mass ρ) u U := by
  rw [deficit, deficit, entropy_lift hμ hf hu, entropy_lift hμ hf hU]

/-- the same for the integrals of functions of `U` and `u` -/
theorem integral_lift (hμ : μ ≪ volume.restrict (openSlab d)) (hf : μ.map fold = mass ρ)
    (hu : IsIsotone u) (hU : IsIsotone U) (pu : Periodic u) (pU : Periodic U) {k : ℝ → ℝ} (hk : Continuous k) :
    ∫ x, k (U x - u x) ∂μ = ∫ x, k (U x - u x) ∂(mass ρ) := by
  have hm : AEStronglyMeasurable (fun x => k (U x - u x)) (μ.map fold) := by
    rw [hf]
    exact (hk.measurable.comp_aemeasurable ((aem_isotone (Complement.mass_ac ρ) hU).sub
      (aem_isotone (Complement.mass_ac ρ) hu))).aestronglyMeasurable
  rw [← hf, integral_map measurable_fold.aemeasurable hm]
  refine integral_congr_ae ?_
  filter_upwards [hμ.ae_le (ae_restrict_mem measurableSet_openSlab)] with x hx
  simp only [fold_eq, pu x (openSlab_subset hx), pU x (openSlab_subset hx)]

/-- Theorem 7.12(b) for the density `ρ` on the torus, from trajectories in the covering. -/
theorem deficit_ge_J0_torus {Ω : Type*} [MeasurableSpace Ω] {α : Measure Ω} [IsProbabilityMeasure α]
    {Γ : Ω × ℝ → (Fin (d + 1) → ℝ)} (h : IsCalibrated μ u α Γ) (hf : μ.map fold = mass ρ)
    (pu : Periodic u) (hU : IsIsotone U) (pU : Periodic U) (hne : entropy (mass ρ) (grad U) ≠ ⊥) :
    6 * (∫ x, |U x - u x| ∂(mass ρ)) ^ 2 + tilt μ u U ≤ deficit (mass ρ) u U := by
  have h1 := (deficit_ge_J0 h hU (by rwa [entropy_lift h.ac hf pU])).2
  rwa [integral_lift h.ac hf h.isotone hU pu pU continuous_abs, deficit_lift h.ac hf pu pU] at h1

/-! ### (c) -/

theorem isLeast_deficit_periodic {Ω : Type*} [MeasurableSpace Ω] {α : Measure Ω} [IsProbabilityMeasure α]
    {Γ : Ω × ℝ → (Fin (d + 1) → ℝ)} (h : IsCalibrated μ u α Γ) (pu : Periodic u) {κ : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) :
    IsLeast {c : EReal | ∃ U, IsIsotone U ∧ Periodic U ∧ entropy μ (grad U) ≠ ⊥ ∧
      κ ≤ ∫ x, |U x - u x| ∂μ ∧ c = ((deficit μ u U : ℝ) : EReal)} (J0 κ) := by
  constructor
  · obtain ⟨a, ha, hκa⟩ := exists_gExp hκ
    obtain ⟨h1, h2, -, h4, h5⟩ := deficit_expComp h ha.ne'
    rw [hκa] at h4
    exact ⟨_, h1, fun x hx k => by simp only [expComp, pu x hx k], h2, h4.ge, by rw [h5, h4]⟩
  · rintro c ⟨U, hU, -, hne, hk, rfl⟩
    exact (isLeast_deficit h hκ).2 ⟨U, hU, hne, hk, rfl⟩

end

end EntropicTime.Complement
