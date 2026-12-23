module

public import Mathlib
public import EntropicTime.JumpMain

/-!
# Complements: the derivative of the function with a jump

For the function `u` of Theorem 10.6, this file computes the distributional derivative on the cylinder:
`Du = ∇u dx + (1 - 2 c) ν H¹⌞Γ`, with `∇u` integrable and `ν = (dt - dx) / √2`. The part carried by the
null segment `Γ` is not zero, so `u` is not in `W^{1,1}`, and there is no other singular part. The integral
over `Γ` is written with the parameter `t`, for which `H¹ = √2 dt`: `ν(Y) dH¹ = (Y⁰ - Y¹) dt`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace EntropicTime.Complement
open EntropicTime.Jump

variable {L c : ℝ} {U Ut Ur g gr : ℝ × ℝ → ℝ}

lemma integrableOn_indicator_inter {X : Type*} [MeasurableSpace X] {μ : Measure X} {h : X → ℝ} {S T : Set X}
    (hT : MeasurableSet T) : IntegrableOn (T.indicator h) S μ ↔ IntegrableOn h (S ∩ T) μ := by
  rw [IntegrableOn, integrable_indicator_iff hT, IntegrableOn, Measure.restrict_restrict hT, inter_comm,
    IntegrableOn]

/-- The integral over a cell of the cylinder in the coordinates `(t, r = x - t)`. -/
lemma integral_cell_strip (hL : 0 < L) {h : (Fin (1 + 1) → ℝ) → ℝ}
    (hper : ∀ x ∈ openSlab 1, ∀ n : ℤ, h (x + shiftL L n) = h x) :
    ∫ x in cell L, h x = ∫ z in Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L, h (vec z) := by
  rw [integral_cell hL hper, ← measurePreserving_vec.setIntegral_preimage_emb vecEquiv.measurableEmbedding]
  congr 2
  ext z; exact vec_mem_cutSlab

lemma integrableOn_cell_strip (hL : 0 < L) {h : (Fin (1 + 1) → ℝ) → ℝ}
    (hper : ∀ x ∈ openSlab 1, ∀ n : ℤ, h (x + shiftL L n) = h x) :
    IntegrableOn h (cell L) ↔ IntegrableOn (fun z => h (vec z)) (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) := by
  have h1 : IntegrableOn h (cell L) ↔ IntegrableOn h (cutSlab L) := by
    rw [integrableOn_congr_set_ae (cell_ae hL), integrableOn_congr_set_ae (cutSlab_ae hL),
      ← integrableOn_indicator_inter measurableSet_openSlab,
      ← integrableOn_indicator_inter measurableSet_openSlab]
    exact (fundamental hL (φ := fun x => x 1) (by fun_prop) (by simp)).integrableOn_iff
      (fundamental hL (φ := fun x => x 1 - x 0) (by fun_prop) (by intro x n; simp; ring))
      (indicator_periodic hL hper)
  rw [h1, ← measurePreserving_vec.integrableOn_comp_preimage vecEquiv.measurableEmbedding]
  have : vec ⁻¹' cutSlab L = Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L := by ext z; exact vec_mem_cutSlab
  rw [this]; rfl

section
variable (hJ : JumpData L c U Ut Ur g gr)
include hJ

/-! ### The differential is integrable -/

omit hJ in
lemma ae_time_off_null (y : ℝ) : ∀ᵐ t : ℝ, ∀ n : ℤ, y - t ≠ n * L := by
  rw [ae_all_iff]; intro n
  have : {t : ℝ | ¬ y - t ≠ n * L} = {y - n * L} := by
    ext t; simp only [ne_eq, not_not, mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [ae_iff, this]; exact measure_singleton _

lemma lintegral_slope : ∫⁻ x in cell L, ENNReal.ofReal (grad (uJ L U) x).1 ≤ ENNReal.ofReal L := by
  have hiso := isIsotone_uJ hJ
  set w : (Fin (1 + 1) → ℝ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (((openSlab 1).indicator (grad (uJ L U)) x).1) with hw
  have hwm : Measurable w := (measurable_grad_indicator (d := 1) (uJ L U)).fst.ennreal_ofReal
  have hcell : (cell L) =ᵐ[volume] ({x | x 1 ∈ Ico 0 L} ∩ openSlab 1 : Set _) := cell_ae hJ.pos
  have hmp := (volume_preserving_finTwoArrow ℝ).symm
  have hset : MeasurableSet ({x : Fin (1 + 1) → ℝ | x 1 ∈ Ico 0 L} ∩ openSlab 1) :=
    (measurableSet_Ico.preimage (measurable_pi_apply 1)).inter measurableSet_openSlab
  have e1 : ∫⁻ x in cell L, ENNReal.ofReal (grad (uJ L U) x).1 =
      ∫⁻ x in {x | x 1 ∈ Ico 0 L} ∩ openSlab 1, w x := by
    rw [setLIntegral_congr hcell]
    exact setLIntegral_congr_fun hset fun x hx => by simp only [hw, indicator_of_mem hx.2]
  have e2 : ∫⁻ x in {x | x 1 ∈ Ico 0 L} ∩ openSlab 1, w x =
      ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ Ico 0 L, w ![z.1, z.2] := by
    rw [← hmp.setLIntegral_comp_preimage hset hwm]
    congr 2
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, openSlab, mem_prod]
    exact and_comm
  have hwm' : Measurable fun z : ℝ × ℝ => w ![z.1, z.2] := hwm.comp hmp.measurable
  rw [e1, e2, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hwm'.aemeasurable]
  calc ∫⁻ y in Ico 0 L, ∫⁻ t in Ioo (0 : ℝ) 1, w ![t, y] ≤ ∫⁻ _ in Ico 0 L, 1 := ?_
    _ = ENNReal.ofReal L := by simp
  refine lintegral_mono fun y => ?_
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, (![t, y] : Fin (1 + 1) → ℝ) ∈ slab 1 := fun t ht => ⟨ht.1.le, ht.2.le⟩
  refine le_trans (lintegral_mono_ae ?_) (lintegral_deriv_le_one (f := fun t => uJ L U ![t, y])
    (fun s hs t ht hst => hiso.isotone _ (hin s hs) _ (hin t ht) (causalLE_iff.2
      ⟨by simp; linarith, by simp; linarith⟩)) fun s hs => hiso.mem_Icc _ (hin s hs))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (ae_time_off_null y)] with t ht hn
  have hx : (![t, y] : Fin (1 + 1) → ℝ) ∈ openSlab 1 := ht
  have hxn : (![t, y] : Fin (1 + 1) → ℝ) ∉ nullSeg L := fun h => by
    obtain ⟨-, n, h⟩ := h; exact hn n (by simpa using h)
  obtain ⟨n, h1⟩ := exists_open_strip hJ.pos (hin t ht) hxn
  have h2 := ((contDiffWithinAt_uJ hJ (hin t ht) h1).differentiableWithinAt
    (by simp)).hasFDerivWithinAt.hasFDerivAt (slab_mem_nhds hx)
  have h3 : HasDerivAt (fun t : ℝ => (![t, y] : Fin (1 + 1) → ℝ)) (Pi.single 0 1) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa using hasDerivAt_id' t
    · simpa using hasDerivAt_const t y
  have h4 := h2.comp_hasDerivAt t h3
  simp only [hw, indicator_of_mem hx]
  exact (congrArg ENNReal.ofReal h4.deriv.symm).le

/-- **`∇u` is integrable on the cylinder**, with `∫ ∂ₜu ≤ L` and `|∂ₓu| ≤ ∂ₜu`. -/
theorem integrableOn_grad_uJ : IntegrableOn (fun x => (grad (uJ L U) x).1) (cell L) ∧
    IntegrableOn (fun x => (grad (uJ L U) x).2 0) (cell L) := by
  have hiso := isIsotone_uJ hJ
  have hae : ∀ᵐ x ∂(volume.restrict (cell L)), x ∈ openSlab 1 := by
    rw [Measure.restrict_congr_set (cell_ae hJ.pos)]
    exact (ae_restrict_mem ((measurableSet_Ico.preimage (measurable_pi_apply 1)).inter
      measurableSet_openSlab)).mono fun x hx => hx.2
  have hm := measurable_grad_indicator (d := 1) (uJ L U)
  have m1 : AEStronglyMeasurable (fun x => (grad (uJ L U) x).1) (volume.restrict (cell L)) :=
    hm.fst.aestronglyMeasurable.congr (hae.mono fun x hx => by simp only [indicator_of_mem hx])
  have m2 : AEStronglyMeasurable (fun x => (grad (uJ L U) x).2 0) (volume.restrict (cell L)) := by
    have h1 : Measurable fun x => ((openSlab 1).indicator (grad (uJ L U)) x).2 0 :=
      (show Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0 by fun_prop).measurable.comp hm.snd
    exact h1.aestronglyMeasurable.congr (hae.mono fun x hx => by simp only [indicator_of_mem hx])
  have hc : ∀ᵐ x ∂(volume.restrict (cell L)), Causal (grad (uJ L U) x) :=
    hae.mono fun x hx => hiso.causal_grad hx
  have i1 : IntegrableOn (fun x => (grad (uJ L U) x).1) (cell L) := by
    refine ⟨m1, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hc.mono fun x hx => hx.fst_nonneg)]
    exact (lintegral_slope hJ).trans_lt ENNReal.ofReal_lt_top
  refine ⟨i1, i1.mono' m2 (hc.mono fun x hx => ?_)⟩
  exact (PiLp.norm_apply_le _ 0).trans hx

/-! ### Integration by parts -/

/-- The test functions: of class `C¹` on the closed cylinder, zero on the two faces. -/
structure IsTest (L : ℝ) (φ : (Fin (1 + 1) → ℝ) → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 φ (slab 1)
  periodic : PeriodicL L φ
  zero : ∀ x : Fin (1 + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0

lemma U_mem {z : ℝ × ℝ} (hz : z ∈ strip L) : U z ∈ Icc (0 : ℝ) 1 := by
  have h1 : vec z ∈ slab 1 := by simpa [slab, vec] using hz.1
  have h2 : vec z ∈ stripN L 0 := by simpa [stripN, vec] using hz.2
  have h3 := uJ_mem hJ h1
  rwa [uJ_eq hJ h1 h2, show loc L 0 (vec z) = z by ext <;> simp [loc, vec]] at h3

lemma contU : ContinuousOn U (strip L) := fun z hz => (hJ.derivU z hz).continuousAt.continuousWithinAt

lemma integrable_Ut_Ur : IntegrableOn Ut (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) ∧
    IntegrableOn Ur (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) := by
  obtain ⟨i1, i2⟩ := integrableOn_grad_uJ hJ
  have hp := grad_periodicL (uJ_periodic hJ)
  have hs : ∀ x ∈ openSlab 1, x ∈ slab 1 := fun x hx => Ioo_subset_Icc_self hx
  rw [integrableOn_cell_strip hJ.pos fun x hx n => by rw [hp x (hs x hx) n]] at i1 i2
  have hB : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) := measurableSet_Ioo.prod measurableSet_Ioo
  have h1 : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L, grad (uJ L U) (vec z) = cov (Ut z) (Ur z) := fun z hz => by
    rw [grad_cut hJ (vec_mem_cutSlab.2 hz), toS_vec]
  have i4 : IntegrableOn Ur (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) :=
    i2.congr_fun (fun z hz => by simp only [h1 z hz, cov]) hB
  refine ⟨(i1.add i4).congr_fun (fun z hz => ?_) hB, i4⟩
  simp only [Pi.add_apply, h1 z hz, cov]; ring

section
variable {φ : (Fin (1 + 1) → ℝ) → ℝ} (hφ : IsTest L φ)
include hφ

omit hJ in
/-- The derivative of a test function in a direction, in the coordinates `(t, r)`. -/
lemma IsTest.hasDerivAt {z : ℝ × ℝ} (hz : z.1 ∈ Ioo (0 : ℝ) 1) {v : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {s : ℝ}
    (hγ : HasDerivAt γ v s) (hs : γ s = z) :
    HasDerivAt (fun s => φ (vec (γ s))) (fderivWithin ℝ φ (slab 1) (vec z) (vec v)) s := by
  have hx : (vec z) 0 ∈ Ioo (0 : ℝ) 1 := by simpa [vec] using hz
  have h1 := ((hφ.smooth.differentiableOn (by simp)) (vec z) (Ioo_subset_Icc_self hx)).hasFDerivWithinAt.hasFDerivAt
    (slab_mem_nhds hx)
  rw [← hs] at h1
  have h2 : HasDerivAt (fun s => vec (γ s)) (vec v) s := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hγ
    · exact (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hγ
  have h3 := h1.comp_hasDerivAt s h2
  rwa [hs] at h3

omit hJ in
lemma IsTest.bounded (L' : ℝ) (v : Fin (1 + 1) → ℝ) : ∃ M, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 L',
    ‖φ (vec z)‖ ≤ M ∧ ‖fderivWithin ℝ φ (slab 1) (vec z) v‖ ≤ M := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc 0 L') := isCompact_Icc.prod isCompact_Icc
  have hm : MapsTo vec (Icc (0 : ℝ) 1 ×ˢ Icc 0 L') (slab 1) := fun z hz => by simpa [slab, vec] using hz.1
  obtain ⟨M1, h1⟩ := hK.exists_bound_of_continuousOn (hφ.smooth.continuousOn.comp continuous_vec.continuousOn hm)
  obtain ⟨M2, h2⟩ := hK.exists_bound_of_continuousOn
    (((hφ.smooth.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).clm_apply
      (continuousOn_const (c := v))).comp continuous_vec.continuousOn hm)
  exact ⟨max M1 M2, fun z hz => ⟨(h1 z hz).trans (le_max_left _ _), (h2 z hz).trans (le_max_right _ _)⟩⟩

lemma ibp_integrable (v : Fin (1 + 1) → ℝ) :
    IntegrableOn (fun z => U z * fderivWithin ℝ φ (slab 1) (vec z) v) (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) ∧
    IntegrableOn (fun z => Ut z * φ (vec z)) (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) ∧
    IntegrableOn (fun z => Ur z * φ (vec z)) (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) := by
  obtain ⟨M, hM⟩ := hφ.bounded L v
  have hB : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) := measurableSet_Ioo.prod measurableSet_Ioo
  have hs1 : Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L ⊆ strip L := prod_mono Ioo_subset_Icc_self le_rfl
  have hs2 : Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L ⊆ Icc 0 1 ×ˢ Icc 0 L := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hm : MapsTo vec (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) (slab 1) := fun z hz => by
    simpa [slab, vec] using Ioo_subset_Icc_self hz.1
  have c1 : ContinuousOn (fun z => φ (vec z)) (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) :=
    hφ.smooth.continuousOn.comp continuous_vec.continuousOn hm
  have c2 : ContinuousOn (fun z => fderivWithin ℝ φ (slab 1) (vec z) v) (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) :=
    ((hφ.smooth.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).clm_apply
      (continuousOn_const (c := v))).comp continuous_vec.continuousOn hm
  have hfin : volume (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  obtain ⟨i1, i2⟩ := integrable_Ut_Ur hJ
  have hb : ∀ᵐ z ∂(volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L)), ‖φ (vec z)‖ ≤ M :=
    (ae_restrict_mem hB).mono fun z hz => (hM z (hs2 hz)).1
  refine ⟨?_, i1.mul_bdd (c1.aestronglyMeasurable hB) hb, i2.mul_bdd (c1.aestronglyMeasurable hB) hb⟩
  refine (integrableOn_const (C := M) hfin).mono' ((((contU hJ).mono hs1).mul c2).aestronglyMeasurable hB) ?_
  filter_upwards [ae_restrict_mem hB] with z hz
  have h1 := U_mem hJ (hs1 hz)
  have h2 := (hM z (hs2 hz)).2
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h1.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1.2).trans h2

/-- Integration by parts along the null direction `(1, 1)`, tangent to `Γ`: there is no jump. -/
lemma ibp_tangent : ∫ z in Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L,
    (U z * fderivWithin ℝ φ (slab 1) (vec z) (vec (1, 0)) + Ut z * φ (vec z)) = 0 := by
  obtain ⟨i1, i2, -⟩ := ibp_integrable hJ hφ (vec (1, 0))
  have i3 : IntegrableOn (fun z => U z * fderivWithin ℝ φ (slab 1) (vec z) (vec (1, 0)) + Ut z * φ (vec z))
    (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) := i1.add i2
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at i3
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ i3]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, (t, r) ∈ strip L := fun t ht => ⟨ht, hr⟩
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, vec (t, r) ∈ slab 1 := fun t ht => by simpa [slab, vec] using ht
  have hl : Continuous fun t : ℝ => ((t, r) : ℝ × ℝ) := by fun_prop
  have hlv : Continuous fun t : ℝ => vec (t, r) := continuous_vec.comp hl
  have cU : ContinuousOn (fun t => U (t, r)) (Icc 0 1) := (contU hJ).comp hl.continuousOn hm
  have cT : ContinuousOn (fun t => Ut (t, r)) (Icc 0 1) := hJ.contT.comp hl.continuousOn hm
  have cφ : ContinuousOn (fun t => φ (vec (t, r))) (Icc 0 1) := hφ.smooth.continuousOn.comp hlv.continuousOn hv
  have cd : ContinuousOn (fun t => fderivWithin ℝ φ (slab 1) (vec (t, r)) (vec (1, 0))) (Icc 0 1) :=
    ((hφ.smooth.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).clm_apply
      (continuousOn_const (c := vec (1, 0)))).comp hlv.continuousOn hv
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (cU.mul cφ)
    (f' := fun t => U (t, r) * fderivWithin ℝ φ (slab 1) (vec (t, r)) (vec (1, 0)) + Ut (t, r) * φ (vec (t, r)))
    (fun t ht => by
      have h2 : HasDerivAt (fun t : ℝ => ((t, r) : ℝ × ℝ)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t r)
      have h3 := (hJ.derivU (t, r) (hm t (Ioo_subset_Icc_self ht))).comp_hasDerivAt t h2
      have h4 := hφ.hasDerivAt (z := (t, r)) ht h2 rfl
      refine (h3.mul h4).congr_deriv ?_
      simp; ring)
    (((cU.mul cd).add (cT.mul cφ)).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h1
  change ∫ t in Ioo (0 : ℝ) 1, (U (t, r) * fderivWithin ℝ φ (slab 1) (vec (t, r)) (vec (1, 0)) +
    Ut (t, r) * φ (vec (t, r))) = 0
  rw [h1]
  simp [hφ.zero (vec (1, r)) (Or.inr rfl), hφ.zero (vec (0, r)) (Or.inl rfl)]

/-- Integration by parts in the direction of `x`, across `Γ`: the jump is `1 - 2 c`. -/
lemma ibp_space : ∫ z in Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L,
    (U z * fderivWithin ℝ φ (slab 1) (vec z) (vec (0, 1)) + Ur z * φ (vec z)) =
      (1 - 2 * c) * ∫ t in Ioo (0 : ℝ) 1, φ ![t, t] := by
  obtain ⟨i1, -, i2⟩ := ibp_integrable hJ hφ (vec (0, 1))
  have hL := hJ.pos
  have i3 : IntegrableOn (fun z => U z * fderivWithin ℝ φ (slab 1) (vec z) (vec (0, 1)) + Ur z * φ (vec z))
    (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) := i1.add i2
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at i3
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ i3, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, i3.prod_right_ae] with t ht hi
  have hm : ∀ r ∈ Ioo 0 L, (t, r) ∈ strip L := fun r hr => ⟨Ioo_subset_Icc_self ht, hr⟩
  have hl : Continuous fun r : ℝ => ((t, r) : ℝ × ℝ) := by fun_prop
  have hlv : Continuous fun r : ℝ => φ (vec (t, r)) :=
    hφ.smooth.continuousOn.comp_continuous (continuous_vec.comp hl) fun r => by
      simpa [slab, vec] using Ioo_subset_Icc_self ht
  have l1 : Tendsto (fun r => U (t, r)) (𝓝[>] 0) (𝓝 c) := by
    refine (hJ.lim_zero t ht).comp (tendsto_nhdsWithin_iff.2 ⟨hl.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [Ioo_mem_nhdsGT hL] with r hr using hm r hr
  have l2 : Tendsto (fun r => U (t, r)) (𝓝[<] L) (𝓝 (1 - c)) := by
    refine (hJ.lim_top t ht).comp (tendsto_nhdsWithin_iff.2 ⟨hl.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [Ioo_mem_nhdsLT hL] with r hr using hm r hr
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hL
    (f := fun r => U (t, r) * φ (vec (t, r)))
    (f' := fun r => U (t, r) * fderivWithin ℝ φ (slab 1) (vec (t, r)) (vec (0, 1)) + Ur (t, r) * φ (vec (t, r)))
    (fun r hr => by
      have h2 : HasDerivAt (fun r : ℝ => ((t, r) : ℝ × ℝ)) (0, 1) r :=
        (hasDerivAt_const r t).prodMk (hasDerivAt_id r)
      have h3 := (hJ.derivU (t, r) (hm r hr)).comp_hasDerivAt r h2
      have h4 := hφ.hasDerivAt (z := (t, r)) ht h2 rfl
      refine (h3.mul h4).congr_deriv ?_
      simp; ring)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).2 hi)
    (l1.mul (hlv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    (l2.mul (hlv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at h1
  have e0 : vec (t, 0) = ![t, t] := by simp [vec]
  have e1 : φ (vec (t, L)) = φ ![t, t] := by
    have h2 := hφ.periodic ![t, t] (Ioo_subset_Icc_self ht) 1
    rw [← h2]; congr 1; ext i; fin_cases i <;> simp [vec]
  refine h1.trans ?_
  rw [e0, e1]; ring

/-- **The distributional derivative of `u`** (Theorem 10.6, part 2): for every constant vector `Y` and every
test function `φ`,
`-∫ u dφ(Y) = ∫ du(Y) φ + (1 - 2 c) (Y⁰ - Y¹) ∫₀¹ φ(t, t) dt`,
that is `Du = ∇u dx + (1 - 2 c) ν H¹⌞Γ` with `ν = (dt - dx) / √2`. The three integrands are integrable. -/
theorem weak_derivative (Y : Fin (1 + 1) → ℝ) :
    IntegrableOn (fun x => uJ L U x * fderivWithin ℝ φ (slab 1) x Y) (cell L) ∧
    IntegrableOn (fun x => pair (grad (uJ L U) x) (split Y) * φ x) (cell L) ∧
    -∫ x in cell L, uJ L U x * fderivWithin ℝ φ (slab 1) x Y =
      (∫ x in cell L, pair (grad (uJ L U) x) (split Y) * φ x) +
        (1 - 2 * c) * (Y 0 - Y 1) * ∫ t in Ioo (0 : ℝ) 1, φ ![t, t] := by
  have hs : ∀ x ∈ openSlab 1, x ∈ slab 1 := fun x hx => Ioo_subset_Icc_self hx
  have hp1 : ∀ x ∈ openSlab 1, ∀ n : ℤ, uJ L U (x + shiftL L n) * fderivWithin ℝ φ (slab 1) (x + shiftL L n) Y =
      uJ L U x * fderivWithin ℝ φ (slab 1) x Y := fun x hx n => by
    rw [uJ_periodic hJ x (hs x hx) n, fderivWithin_periodicL hφ.periodic (hs x hx) n]
  have hp2 : ∀ x ∈ openSlab 1, ∀ n : ℤ, pair (grad (uJ L U) (x + shiftL L n)) (split Y) * φ (x + shiftL L n) =
      pair (grad (uJ L U) x) (split Y) * φ x := fun x hx n => by
    rw [grad_periodicL (uJ_periodic hJ) x (hs x hx) n, hφ.periodic x (hs x hx) n]
  have hB : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) := measurableSet_Ioo.prod measurableSet_Ioo
  have hY : Y = Y 0 • vec (1, 0) + (Y 1 - Y 0) • vec (0, 1) := by
    ext i; fin_cases i <;> simp [vec]
  obtain ⟨i1, i2, i3⟩ := ibp_integrable hJ hφ (vec (1, 0))
  obtain ⟨j1, -, -⟩ := ibp_integrable hJ hφ (vec (0, 1))
  have e1 : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L, uJ L U (vec z) * fderivWithin ℝ φ (slab 1) (vec z) Y =
      Y 0 * (U z * fderivWithin ℝ φ (slab 1) (vec z) (vec (1, 0))) +
        (Y 1 - Y 0) * (U z * fderivWithin ℝ φ (slab 1) (vec z) (vec (0, 1))) := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := cutSlab_sub (vec_mem_cutSlab.2 hz)
    rw [uJ_eq hJ h1 h2, h3, toS_vec]
    conv_lhs => rw [hY]
    simp only [map_add, map_smul, smul_eq_mul]; ring
  have e2 : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L, pair (grad (uJ L U) (vec z)) (split Y) * φ (vec z) =
      Y 0 * (Ut z * φ (vec z)) + (Y 1 - Y 0) * (Ur z * φ (vec z)) := fun z hz => by
    rw [grad_cut hJ (vec_mem_cutSlab.2 hz), toS_vec]
    simp [pair, cov, split, PiLp.inner_apply]; ring
  have k1 : IntegrableOn _ (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) := (i1.const_mul (Y 0)).add (j1.const_mul (Y 1 - Y 0))
  have k2 : IntegrableOn _ (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) := (i2.const_mul (Y 0)).add (i3.const_mul (Y 1 - Y 0))
  refine ⟨(integrableOn_cell_strip hJ.pos hp1).2 (k1.congr_fun (fun z hz => (e1 z hz).symm) hB),
    (integrableOn_cell_strip hJ.pos hp2).2 (k2.congr_fun (fun z hz => (e2 z hz).symm) hB), ?_⟩
  rw [integral_cell_strip hJ.pos hp1, integral_cell_strip hJ.pos hp2, setIntegral_congr_fun hB e1,
    setIntegral_congr_fun hB e2, integral_add (i1.const_mul _) (j1.const_mul _),
    integral_add (i2.const_mul _) (i3.const_mul _)]
  simp only [MeasureTheory.integral_const_mul]
  have h1 := ibp_tangent hJ hφ
  have h2 := ibp_space hJ hφ
  rw [integral_add i1 i2] at h1
  rw [integral_add j1 i3] at h2
  linear_combination (-Y 0) * h1 - (Y 1 - Y 0) * h2

end

/-! ### `u` is not in `W^{1,1}` -/

/-- **`u` is not in `W^{1,1}`**: no integrable function is the weak derivative of `u` in the direction of `x`,
even if only the test functions of class `C^∞` with compact support in `(0, 1) × ℝ / L ℤ` are used. -/
theorem not_weakly_differentiable : ¬ ∃ G : (Fin (1 + 1) → ℝ) → ℝ, IntegrableOn G (cell L) ∧
    ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ → PeriodicL L φ →
      (∀ x : Fin (1 + 1) → ℝ, x 0 ∉ Icc (1 / 4 : ℝ) (3 / 4) → φ x = 0) →
      -∫ x in cell L, uJ L U x * fderivWithin ℝ φ (slab 1) x (Pi.single 1 1) = ∫ x in cell L, G x * φ x := by
  rintro ⟨G, hG, H⟩
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let φ : ℕ → (Fin (1 + 1) → ℝ) → ℝ := fun n x => b (x 0) * (Real.cos (Real.pi * (x 1 - x 0) / L) ^ 2) ^ n
  have hL := hJ.pos
  have hsm : ∀ n, ContDiff ℝ ∞ (φ n) := fun n => by
    refine (b.contDiff.comp (show ContDiff ℝ ∞ fun x : Fin (1 + 1) → ℝ => x 0 by fun_prop)).mul (ContDiff.pow (ContDiff.pow
      (Real.contDiff_cos.comp ?_) 2) n)
    fun_prop
  have hb0 : ∀ t : ℝ, t ∉ Icc (1 / 4 : ℝ) (3 / 4) → b t = 0 := fun t ht => by
    refine b.zero_of_le_dist ?_
    change 1 / 4 ≤ dist t (1 / 2)
    rw [Real.dist_eq]
    by_contra hcon
    have := abs_lt.1 (not_le.1 hcon)
    exact ht ⟨by linarith [this.1], by linarith [this.2]⟩
  have hper : ∀ n, PeriodicL L (φ n) := fun n x _ k => by
    have h1 : Real.pi * (x 1 + k * L - x 0) / L = Real.pi * (x 1 - x 0) / L + k * Real.pi := by
      field_simp; ring
    have h2 : Real.cos (Real.pi * (x 1 - x 0) / L + k * Real.pi) ^ 2 =
        Real.cos (Real.pi * (x 1 - x 0) / L) ^ 2 := by
      rw [Real.cos_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul]; simp
    simp only [φ, Pi.add_apply, shiftL_zero, shiftL_one, add_zero, h1, h2]
  have htest : ∀ n, IsTest L (φ n) := fun n => ⟨((hsm n).of_le (by simp)).contDiffOn, hper n, fun x hx => by
    simp only [φ]
    rw [hb0 _ (by rcases hx with h | h <;> rw [h] <;> norm_num), zero_mul]⟩
  obtain ⟨-, i2⟩ := integrableOn_grad_uJ hJ
  have hle : ∀ n x, ‖φ n x‖ ≤ 1 := fun n x => by
    have h1 := Real.cos_sq_le_one (Real.pi * (x 1 - x 0) / L)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg b.nonneg, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) b.le_one).trans (pow_le_one₀ (sq_nonneg _) h1)
  have hdiag : ∀ n t, φ n ![t, t] = b t := fun n t => by simp [φ]
  have key : ∀ n, ∫ x in cell L, (G x - (grad (uJ L U) x).2 0) * φ n x =
      -((1 - 2 * c) * ∫ t in Ioo (0 : ℝ) 1, b t) := fun n => by
    obtain ⟨-, k2, k3⟩ := weak_derivative hJ (htest n) (Pi.single 1 1)
    rw [H (φ n) (hsm n) (hper n) fun x hx => by simp only [φ]; rw [hb0 _ hx, zero_mul]] at k3
    have h1 : ∀ x, pair (grad (uJ L U) x) (split (Pi.single 1 1)) = (grad (uJ L U) x).2 0 := fun x => by
      simp [pair, split, PiLp.inner_apply]
    simp only [h1, hdiag] at k2 k3
    have k4 : IntegrableOn (fun x => G x * φ n x) (cell L) :=
      hG.mul_bdd (c := 1) (hsm n).continuous.aestronglyMeasurable (ae_of_all _ (hle n))
    simp only [sub_mul]
    rw [integral_sub k4 k2, k3]
    simp
    ring
  have hlim : Tendsto (fun n => ∫ x in cell L, (G x - (grad (uJ L U) x).2 0) * φ n x) atTop (𝓝 0) := by
    have h1 : (0 : ℝ) = ∫ x in cell L, (0 : ℝ) := by simp
    rw [h1]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖G x - (grad (uJ L U) x).2 0‖)
      (fun n => (hG.sub i2).1.mul (hsm n).continuous.aestronglyMeasurable) (hG.sub i2).norm
      (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hle n x)
    · have h2 : ∀ᵐ x : Fin (1 + 1) → ℝ, x ∉ nullSeg L := measure_eq_zero_iff_ae_notMem.1 (volume_nullSeg hL)
      have hcellm : MeasurableSet (cell L) := (measurableSet_Icc.preimage (measurable_pi_apply 0)).inter
        (measurableSet_Ico.preimage (measurable_pi_apply 1))
      filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem hcellm] with x hx hxc
      have h3 : Real.cos (Real.pi * (x 1 - x 0) / L) ^ 2 < 1 := by
        refine lt_of_le_of_ne (Real.cos_sq_le_one _) fun h => hx ⟨hxc.1, ?_⟩
        have h4 : Real.sin (Real.pi * (x 1 - x 0) / L) = 0 := by
          have := Real.sin_sq_add_cos_sq (Real.pi * (x 1 - x 0) / L)
          rw [h] at this; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h4
        refine ⟨n, ?_⟩
        have := Real.pi_pos.ne'
        field_simp at hn; linarith
      have h5 := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) h3).const_mul
        ((G x - (grad (uJ L U) x).2 0) * b (x 0))
      rw [mul_zero] at h5
      refine h5.congr fun n => ?_
      simp only [φ]; ring
  have h0 := tendsto_nhds_unique (hlim.congr key |> fun h => h) tendsto_const_nhds
  have hbpos : 0 < ∫ t in Ioo (0 : ℝ) 1, b t := by
    have hsup : Function.support b ⊆ Ioo (0 : ℝ) 1 := by
      rw [b.support_eq]; intro t ht
      have h1 : dist t (1 / 2) < 1 / 4 := ht
      rw [Real.dist_eq] at h1
      have := abs_lt.1 h1
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      by_contra h; exact ht (hsup h)]
    exact b.integral_pos
  have := mul_pos (show 0 < 1 - 2 * c by linarith [hJ.hc.2]) hbpos
  linarith

end

end EntropicTime.Complement
