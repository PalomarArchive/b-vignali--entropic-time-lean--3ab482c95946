module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.TorusCurrent
public import EntropicTime.JumpLowMain
public import EntropicTime.ComplementJumpMain

/-!
# Jumps in every dimension `D ≥ 2`: the lemmas

The cylinder `[0, 1] × ℝ / L ℤ` of Theorem 10.6 is multiplied by the torus `ℝ ^ k / ℤ ^ k`, of volume one, so that
`D = k + 2`. Every property of a density `ρ` and of its entropic time `u` on the cylinder is transferred to
`ρ ∘ base` and `u ∘ base`. The two theorems are in `TorusJumpMain.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace EntropicTime.Torus
open EntropicTime.Jump EntropicTime.Sobolev EntropicTime.Complement

/-! ### The vocabulary -/

variable {k : ℕ} {L c : ℝ}

lemma inv_iffT {f : (Fin (1 + k + 1) → ℝ) → ℝ} : Inv (transT k (transL L)) f ↔ PeriodicLT L f := by
  constructor
  · intro h z hz n m
    exact h z hz _ (join_mem_transT (T := transL L) ⟨n, rfl⟩ m)
  · rintro h z hz t ⟨⟨n, hn⟩, m, hm⟩
    rw [← join_base_fib t, hm, ← hn]
    exact h z hz n m

lemma PeriodicLT.slice {f : (Fin (1 + k + 1) → ℝ) → ℝ} (h : PeriodicLT L f) (y : Fin k → ℝ) :
    PeriodicL L fun x => f (join x y) := inv_iff.1 (Inv.slice (inv_iffT.2 h) y)

lemma PeriodicL.lift {f : (Fin (1 + 1) → ℝ) → ℝ} (h : PeriodicL L f) :
    PeriodicLT (k := k) L fun z => f (base z) := inv_iffT.1 (Inv.lift (inv_iff.2 h))

lemma covers_ccell (hL : 0 < L) : Covers (transL L) (ccell L) := by
  intro x hx
  refine ⟨_, ⟨-⌊x 1 / L⌋, rfl⟩, ?_⟩
  have e1 : (x + shiftL L (-⌊x 1 / L⌋)) 1 = L * Int.fract (x 1 / L) := by
    have : L * (x 1 / L) = x 1 := by field_simp
    simp only [Pi.add_apply, shiftL_one, Int.fract]; push_cast; linarith
  refine mem_ccell.2 ⟨by simpa [slab] using hx, ?_⟩
  rw [e1]
  exact ⟨mul_nonneg hL.le (Int.fract_nonneg _), mul_le_of_le_one_right hL.le (Int.fract_lt_one _).le⟩

lemma isCompact_ccell : IsCompact (ccell L) := isCompact_Icc

lemma volume_cellT : (volume.restrict (cellT k L) : Measure (Fin (1 + k + 1) → ℝ)) =
    prodT k (volume.restrict (cell L)) := volume_setT _

instance (ρ : (Fin (1 + 1) → ℝ) → ℝ) : SFinite (massL L ρ) := by unfold massL; infer_instance

lemma massLT_lift {ρ : (Fin (1 + 1) → ℝ) → ℝ} (hρ : AEMeasurable ρ (volume.restrict (cell L))) :
    massLT k L (fun z => ρ (base z)) = prodT k (massL L ρ) := by
  rw [massLT, volume_cellT, prodT_withDensity (f := fun x => ENNReal.ofReal (ρ x)) hρ.ennreal_ofReal, massL]

lemma massL_ac (hL : 0 < L) (ρ : (Fin (1 + 1) → ℝ) → ℝ) : massL L ρ ≪ volume.restrict (openSlab 1) :=
  (withDensity_absolutelyContinuous _ _).trans (restrict_cell_ac hL)

lemma measurableSet_cellT : MeasurableSet (cellT k L) :=
  (measurableSet_cell.preimage continuous_base.measurable).inter
    (measurableSet_Icc.preimage continuous_fib.measurable)

lemma cellT_subset : cellT k L ⊆ slab (1 + k) := setT_subset fun _ hx => hx.1

lemma ae_cell_ccell : ∀ᵐ x ∂(volume.restrict (cell L)), x ∈ ccell L :=
  (ae_restrict_mem measurableSet_cell).mono fun _ hx => cell_subset hx

lemma ae_massL_ccell (ρ : (Fin (1 + 1) → ℝ) → ℝ) : ∀ᵐ x ∂(massL L ρ), x ∈ ccell L :=
  (withDensity_absolutelyContinuous _ _).ae_le ae_cell_ccell

lemma integral_cellT_base {f : (Fin (1 + 1) → ℝ) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (cell L))) :
    ∫ z in cellT k L, f (base z) = ∫ x in cell L, f x := by
  have h := measurePreserving_base (k := k) (volume.restrict (cell L))
  rw [volume_cellT]
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable (by rwa [h.map_eq])).symm

/-! ### The function `u` off the null segment -/

lemma stripN_disjoint (hL : 0 < L) {n : ℤ} {x : Fin (1 + 1) → ℝ} (hx : x ∈ stripN L n) : x ∉ nullSeg L := by
  rintro ⟨-, m, hm⟩
  obtain ⟨h1, h2⟩ := hx
  rw [hm] at h1 h2
  have a1 : (n : ℝ) < m := lt_of_mul_lt_mul_right h1 hL.le
  have a2 : (m : ℝ) < n + 1 := lt_of_mul_lt_mul_right h2 hL.le
  have b1 : n < m := by exact_mod_cast a1
  have b2 : m < n + 1 := by exact_mod_cast a2
  omega

lemma timeOpen_strip (hL : 0 < L) : TimeOpen (slab 1 \ nullSeg L) := by
  intro x hx
  obtain ⟨n, hn⟩ := exists_open_strip hL hx.1 hx.2
  have ho := (isOpen_stripN L n).mem_nhds (show x ∈ stripN L n from hn)
  have hc : ∀ s : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + (s * ε) • e₀ 1 ∈ stripN L n := fun s => by
    have h1 : Continuous fun ε : ℝ => x + (s * ε) • e₀ 1 := by fun_prop
    have h2 := h1.tendsto 0
    simp only [mul_zero, zero_smul, add_zero] at h2
    exact (h2.mono_left nhdsWithin_le_nhds) ho
  constructor
  · intro h
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h), hc 1] with ε hε h3
    rw [one_mul] at h3
    refine ⟨⟨?_, ?_⟩, stripN_disjoint hL h3⟩
    · have := hx.1.1; simp; linarith [hε.1]
    · simp; linarith [hε.2]
  · intro h
    filter_upwards [Ioo_mem_nhdsGT h, hc (-1)] with ε hε h3
    rw [neg_one_mul, neg_smul, ← sub_eq_add_neg] at h3
    refine ⟨⟨?_, ?_⟩, stripN_disjoint hL h3⟩
    · simp; linarith [hε.2]
    · have := hx.1.2; simp; linarith [hε.1]

lemma mem_nhds_off (hL : 0 < L) {x : Fin (1 + 1) → ℝ} (hx : x ∈ openSlab 1) (hn : x ∉ nullSeg L) :
    slab 1 \ nullSeg L ∈ 𝓝 x := by
  obtain ⟨n, h⟩ := exists_open_strip hL (Ioo_subset_Icc_self hx) hn
  filter_upwards [slab_mem_nhds hx, (isOpen_stripN L n).mem_nhds (show x ∈ stripN L n from h)] with y h1 h2
  exact ⟨h1, stripN_disjoint hL h2⟩

lemma ae_off (hL : 0 < L) : ∀ᵐ x ∂(volume.restrict (cell L)), x ∈ openSlab 1 ∧ x ∉ nullSeg L := by
  filter_upwards [(restrict_cell_ac hL).ae_le (ae_restrict_mem measurableSet_openSlab),
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (volume_nullSeg hL))] with x h1 h2 using ⟨h1, h2⟩

lemma aesm_off (hL : 0 < L) {u : (Fin (1 + 1) → ℝ) → ℝ} (hu : ContinuousOn u (slab 1 \ nullSeg L)) :
    AEStronglyMeasurable u (volume.restrict (cell L)) := by
  have hm : MeasurableSet (slab 1 \ nullSeg L) := isClosed_slab.measurableSet.diff measurableSet_nullSeg
  have h1 := hu.aestronglyMeasurable (μ := volume.restrict (cell L)) hm
  have h2 : ∀ᵐ x ∂(volume.restrict (cell L)), x ∈ slab 1 \ nullSeg L :=
    (ae_off hL).mono fun x hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
  rwa [Measure.restrict_eq_self_of_ae_mem h2] at h1

/-! ### The unique maximizer -/

theorem maximal_jump (hL : 0 < L) {ρ u : (Fin (1 + 1) → ℝ) → ℝ}
    (hρ : AEMeasurable ρ (volume.restrict (cell L)))
    (hE : ∃ E : ℝ, entropy (massL L ρ) (grad u) = (E : EReal))
    (hmax : ∀ σ, IsIsotone (d := 1) σ → PeriodicL L σ →
      entropy (massL L ρ) (grad σ) ≤ entropy (massL L ρ) (grad u) ∧
      (entropy (massL L ρ) (grad σ) = entropy (massL L ρ) (grad u) ↔
        ∀ x ∈ slab 1, x ∉ nullSeg L → σ x = u x))
    (hup : PeriodicL L u) (huc : ContinuousOn u (slab 1 \ nullSeg L))
    (h0 : ∀ x : Fin (1 + 1) → ℝ, x 0 = 0 → u x = 0) (h1 : ∀ x : Fin (1 + 1) → ℝ, x 0 = 1 → u x = 1) :
    (∃ E : ℝ, entropy (massLT k L fun z => ρ (base z)) (grad fun z => u (base z)) = (E : EReal)) ∧
    ∀ σ, IsIsotone (d := 1 + k) σ → PeriodicLT L σ →
      entropy (massLT k L fun z => ρ (base z)) (grad σ) ≤
        entropy (massLT k L fun z => ρ (base z)) (grad fun z => u (base z)) ∧
      (entropy (massLT k L fun z => ρ (base z)) (grad σ) =
          entropy (massLT k L fun z => ρ (base z)) (grad fun z => u (base z)) ↔
        ∀ z ∈ slab (1 + k), z ∉ nullT k L → σ z = u (base z)) := by
  have hac := massL_ac hL ρ
  rw [massLT_lift hρ]
  refine ⟨by rw [Torus.entropy_lift hac]; exact hE, fun σ hσ hσp => ?_⟩
  have h := maximal_lift (k := k) hac (C := PeriodicL L) (S := slab 1 \ nullSeg L) hE
    (fun σ hσ hp => by
      obtain ⟨a1, a2⟩ := hmax σ hσ hp
      exact ⟨a1, a2.trans ⟨fun h x hx => h x hx.1 hx.2, fun h x hx hn => h x ⟨hx, hn⟩⟩⟩)
    sdiff_subset (timeOpen_strip hL)
    ((withDensity_absolutelyContinuous _ _).ae_le ((ae_off hL).mono fun x hx => mem_nhds_off hL hx.1 hx.2))
    huc h0 h1 hσ hσp.slice
  refine ⟨h.1, h.2.trans ⟨fun h z hz hn => ?_, fun h z hz => h z (mem_slab.1 hz.1.1) hz.1.2⟩⟩
  -- from the unit cube to all the points, by periodicity
  set m : Fin k → ℤ := fun j => -⌊fib z j⌋ with hm
  have e0 : shiftL L 0 = 0 := by ext i; fin_cases i <;> simp
  have e := hσp z hz 0 m
  rw [← e, h _ ⟨by rw [base_add, base_join, e0, add_zero]; exact ⟨mem_slab.2 hz, hn⟩, ?_⟩, base_add, base_join,
    e0, add_zero]
  rw [fib_add, fib_join]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simp only [Pi.zero_apply, Pi.add_apply, hm]; push_cast; linarith [Int.floor_le (fib z j)]
  · simp only [Pi.one_apply, Pi.add_apply, hm]; push_cast; linarith [Int.lt_floor_add_one (fib z j)]

/-! ### Derivatives of the test functions in the directions of the torus -/

section
variable {d : ℕ}

lemma fderivWithin_lift {f : (Fin (d + 1) → ℝ) → ℝ} {z : Fin (d + k + 1) → ℝ} (hz : z ∈ slab (d + k))
    (h : DifferentiableWithinAt ℝ f (slab d) (base z)) (v : Fin (d + k + 1) → ℝ) :
    fderivWithin ℝ (fun z => f (base z)) (slab (d + k)) z v = fderivWithin ℝ f (slab d) (base z) (base v) := by
  have h1 : HasFDerivWithinAt (fun z => f (base z)) _ (slab (d + k)) z :=
    h.hasFDerivWithinAt.comp z (baseL.hasFDerivAt.hasFDerivWithinAt) fun _ hx => mem_slab.2 hx
  rw [h1.fderivWithin (uniqueDiffOn_slab z hz)]; rfl

lemma contDiff_fiber {φ : (Fin (d + k + 1) → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab (d + k)))
    {x : Fin (d + 1) → ℝ} (hx : x ∈ slab d) : ContDiff ℝ 1 fun y => φ (join x y) := by
  rw [← contDiffOn_univ]
  have h1 : ContDiff ℝ 1 fun y : Fin k → ℝ => (join x y : Fin (d + k + 1) → ℝ) :=
    (joinL : ((Fin (d + 1) → ℝ) × (Fin k → ℝ)) →L[ℝ] (Fin (d + k + 1) → ℝ)).contDiff.comp
      (contDiff_const.prodMk contDiff_id)
  exact hφ.comp h1.contDiffOn fun y _ => join_mem_slab.2 hx

lemma fderiv_fiber {φ : (Fin (d + k + 1) → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab (d + k)))
    {x : Fin (d + 1) → ℝ} (hx : x ∈ slab d) (y v : Fin k → ℝ) :
    fderiv ℝ (fun y => φ (join x y)) y v = fderivWithin ℝ φ (slab (d + k)) (join x y) (join 0 v) := by
  have h1 : HasFDerivAt (fun y : Fin k → ℝ => (join x y : Fin (d + k + 1) → ℝ))
      (joinL.comp (ContinuousLinearMap.inr ℝ (Fin (d + 1) → ℝ) (Fin k → ℝ))) y :=
    joinL.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  have h2 := (hφ.differentiableOn one_ne_zero _ (join_mem_slab.2 hx : join x y ∈ slab (d + k))).hasFDerivWithinAt
  have h3 := (h2.comp y h1.hasFDerivWithinAt (s := univ) fun y _ => join_mem_slab.2 hx).hasFDerivAt univ_mem
  have h4 : HasFDerivAt (fun y => φ (join x y)) _ y := h3
  rw [h4.fderiv]; simp

/-- **Integration against the derivative of a test function on the product**: only the component of the
direction in the base remains. -/
lemma integral_mul_fderiv {T : Set (Fin (d + 1) → ℝ)} (hT : (0 : Fin (d + 1) → ℝ) ∈ T)
    {ν : Measure (Fin (d + 1) → ℝ)} [SFinite ν] (hν : ∀ᵐ x ∂ν, x ∈ slab d)
    {g : (Fin (d + 1) → ℝ) → ℝ} {φ : (Fin (d + k + 1) → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab (d + k)))
    (hφT : Inv (transT k T) φ)
    (hi : ∀ v, Integrable (fun z => g (base z) * fderivWithin ℝ φ (slab (d + k)) z v) (prodT k ν))
    (v : Fin (d + k + 1) → ℝ) :
    ∫ z, g (base z) * fderivWithin ℝ φ (slab (d + k)) z v ∂(prodT k ν) =
      ∫ y, ∫ x, g x * fderivWithin ℝ (fun x => φ (join x y)) (slab d) x (base v) ∂ν ∂(cube k) := by
  have hv : v = join (base v) 0 + join 0 (fib v) := by rw [← join_add]; simp
  have e : ∀ z, g (base z) * fderivWithin ℝ φ (slab (d + k)) z v =
      g (base z) * fderivWithin ℝ φ (slab (d + k)) z (join (base v) 0) +
        g (base z) * fderivWithin ℝ φ (slab (d + k)) z (join 0 (fib v)) := fun z => by
    conv_lhs => rw [hv, map_add, mul_add]
  simp only [e]
  rw [integral_add (hi _) (hi _), integral_prodT (hi _)]
  have h2 : ∫ z, g (base z) * fderivWithin ℝ φ (slab (d + k)) z (join 0 (fib v)) ∂(prodT k ν) = 0 := by
    rw [integral_prodT' (hi _)]
    refine (integral_congr_ae (hν.mono fun x hx => ?_)).trans (integral_zero _ _)
    simp only [base_join, ← fderiv_fiber hφ hx]
    rw [integral_const_mul, integral_fderiv_periodic (contDiff_fiber hφ hx), mul_zero]
    intro y m
    have h4 := hφT _ (join_mem_slab.2 hx : join x y ∈ slab (d + k)) _ (join_mem_transT hT m)
    rwa [← join_add, add_zero] at h4
  rw [h2, add_zero]
  refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (hν.mono fun x hx => ?_))
  simp only [base_join]
  rw [fderivWithin_slice hx (hφ.differentiableOn one_ne_zero _ (join_mem_slab.2 hx))]

end

lemma zero_mem_transL : (0 : Fin (1 + 1) → ℝ) ∈ transL L := ⟨0, by ext i; fin_cases i <;> simp⟩

/-! ### The distributional derivative -/

lemma integrable_u_fderiv (hL : 0 < L) {u : (Fin (1 + 1) → ℝ) → ℝ} (hiso : IsIsotone (d := 1) u)
    (huc : ContinuousOn u (slab 1 \ nullSeg L)) {φ : (Fin (1 + k + 1) → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (slab (1 + k))) (v : Fin (1 + k + 1) → ℝ) :
    IntegrableOn (fun z => u (base z) * fderivWithin ℝ φ (slab (1 + k)) z v) (cellT k L) := by
  have hK : IsCompact (setT k (ccell L)) := isCompact_setT isCompact_ccell
  have hKs : setT k (ccell L) ⊆ slab (1 + k) := setT_subset ccell_subset
  have c1 : ContinuousOn (fun z => fderivWithin ℝ φ (slab (1 + k)) z v) (slab (1 + k)) :=
    (hφ.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).clm_apply continuousOn_const
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (c1.mono hKs)
  have hsub : cellT k L ⊆ setT k (ccell L) := fun z hz => ⟨cell_subset hz.1, hz.2⟩
  have i1 : IntegrableOn (fun z => fderivWithin ℝ φ (slab (1 + k)) z v) (cellT k L) :=
    ((c1.mono hKs).integrableOn_compact hK).mono_set hsub
  have m1 : AEStronglyMeasurable (fun z => u (base z)) (volume.restrict (cellT k L)) := by
    rw [volume_cellT]
    exact (aesm_off hL huc).comp_measurePreserving (measurePreserving_base _)
  refine i1.bdd_mul m1 (c := 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_cellT] with z hz
  have := hiso.mem_Icc _ (mem_slab.2 (cellT_subset hz))
  rw [Real.norm_of_nonneg this.1]; exact this.2

/-- The formula of integration by parts on the cylinder, for the function `u` and the coefficient `a` of the
jump. -/
def ByParts (L a : ℝ) (u : (Fin (1 + 1) → ℝ) → ℝ) : Prop :=
  ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
    (∀ x : Fin (1 + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) → ∀ Y : Fin (1 + 1) → ℝ,
    IntegrableOn (fun x => u x * fderivWithin ℝ φ (slab 1) x Y) (cell L) ∧
    IntegrableOn (fun x => pair (grad u x) (split Y) * φ x) (cell L) ∧
    -∫ x in cell L, u x * fderivWithin ℝ φ (slab 1) x Y =
      (∫ x in cell L, pair (grad u x) (split Y) * φ x) + a * (Y 0 - Y 1) * ∫ t in Ioo (0 : ℝ) 1, φ ![t, t]

theorem byParts_lift (hL : 0 < L) {a : ℝ} {u : (Fin (1 + 1) → ℝ) → ℝ} (hiso : IsIsotone (d := 1) u)
    (huc : ContinuousOn u (slab 1 \ nullSeg L)) (hg : IntegrableOn (grad u) (cell L)) (h : ByParts L a u)
    {φ : (Fin (1 + k + 1) → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab (1 + k))) (hφp : PeriodicLT L φ)
    (hφ0 : ∀ z : Fin (1 + k + 1) → ℝ, z 0 = 0 ∨ z 0 = 1 → φ z = 0) (Y : Fin (1 + k + 1) → ℝ) :
    IntegrableOn (fun z => u (base z) * fderivWithin ℝ φ (slab (1 + k)) z Y) (cellT k L) ∧
    IntegrableOn (fun z => pair (grad (fun z => u (base z)) z) (split Y) * φ z) (cellT k L) ∧
    -∫ z in cellT k L, u (base z) * fderivWithin ℝ φ (slab (1 + k)) z Y =
      (∫ z in cellT k L, pair (grad (fun z => u (base z)) z) (split Y) * φ z) +
        a * (base Y 0 - base Y 1) * ∫ y in Icc (0 : Fin k → ℝ) 1, ∫ t in Ioo (0 : ℝ) 1, φ (join ![t, t] y) := by
  have i1 := fun v => integrable_u_fderiv (k := k) hL hiso huc hφ v
  have hs : ∀ᵐ x ∂(volume.restrict (cell L)), x ∈ slab 1 :=
    (ae_restrict_mem measurableSet_cell).mono fun x hx => hx.1
  have eg : ∀ z ∈ cellT k L, pair (grad (fun z => u (base z)) z) (split Y) * φ z =
      pair (grad u (base z)) (split (base Y)) * φ z := fun z hz => by
    rw [grad_lift u (cellT_subset hz), pair_incl_left, split_base]
  have i2 : IntegrableOn (fun z => pair (grad u (base z)) (split (base Y)) * φ z) (cellT k L) := by
    have hK : IsCompact (setT k (ccell L)) := isCompact_setT isCompact_ccell
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hφ.continuousOn.mono (setT_subset ccell_subset))
    have h1 : IntegrableOn (fun x => pair (grad u x) (split (base Y))) (cell L) := by
      refine Integrable.mono' (g := fun x => 2 * ‖grad u x‖ * ‖split (base Y)‖) ((hg.norm.const_mul 2).mul_const _)
        (aesm_pair hg.1 aestronglyMeasurable_const) (ae_of_all _ fun x => abs_pair_le _ _)
    have h2 : IntegrableOn (fun z => pair (grad u (base z)) (split (base Y))) (cellT k L) := by
      rw [IntegrableOn, volume_cellT]
      exact (measurePreserving_base _).integrable_comp_of_integrable h1
    refine h2.mul_bdd (c := M) ?_ ?_
    · exact (hφ.continuousOn.mono cellT_subset).aestronglyMeasurable measurableSet_cellT
    · exact (ae_restrict_mem measurableSet_cellT).mono fun z hz => hM z ⟨cell_subset hz.1, hz.2⟩
  refine ⟨i1 Y, i2.congr_fun (fun z hz => (eg z hz).symm) measurableSet_cellT, ?_⟩
  rw [setIntegral_congr_fun measurableSet_cellT eg]
  have i1' := i1
  simp only [IntegrableOn, volume_cellT] at i1' i2
  rw [volume_cellT, integral_mul_fderiv zero_mem_transL hs hφ (inv_iffT.2 hφp) i1' Y, integral_prodT i2]
  have hsl := fun y : Fin k → ℝ => h _ (contDiffOn_slice hφ y) (hφp.slice y)
    (fun x hx => hφ0 _ (by simpa using hx)) (base Y)
  have j1 : Integrable (fun y => ∫ x in cell L, u x *
      fderivWithin ℝ (fun x => φ (join x y)) (slab 1) x (base Y)) (cube k) := by
    have h1 := (measurableEmbedding_join.integrable_map_iff.1 (i1' (join (base Y) 0))).integral_prod_right
    refine h1.congr (ae_of_all _ fun y => integral_congr_ae (hs.mono fun x hx => ?_))
    simp only [Function.comp_apply, base_join]
    rw [fderivWithin_slice hx (hφ.differentiableOn one_ne_zero _ (join_mem_slab.2 hx))]
  have j2 : Integrable (fun y => ∫ x in cell L, pair (grad u x) (split (base Y)) * φ (join x y)) (cube k) := by
    have h1 := (measurableEmbedding_join.integrable_map_iff.1 i2).integral_prod_right
    refine h1.congr (ae_of_all _ fun y => ?_)
    simp only [Function.comp_apply, base_join]
  have e3 : ∀ y, a * (base Y 0 - base Y 1) * ∫ t in Ioo (0 : ℝ) 1, φ (join ![t, t] y) =
      -(∫ x in cell L, u x * fderivWithin ℝ (fun x => φ (join x y)) (slab 1) x (base Y)) -
        ∫ x in cell L, pair (grad u x) (split (base Y)) * φ (join x y) := fun y => by
    rw [(hsl y).2.2]; ring
  have e4 : ∫ y in Icc (0 : Fin k → ℝ) 1, ∫ t in Ioo (0 : ℝ) 1, φ (join ![t, t] y) =
    ∫ y, (∫ t in Ioo (0 : ℝ) 1, φ (join ![t, t] y)) ∂(cube k) := rfl
  simp only [base_join]
  rw [e4, ← integral_const_mul]
  simp only [e3]
  have j3 : Integrable (fun y => -∫ x in cell L, u x *
      fderivWithin ℝ (fun x => φ (join x y)) (slab 1) x (base Y)) (cube k) := j1.neg
  rw [integral_sub j3 j2, integral_neg]
  ring

/-- **`u ∘ base` is not in `W^{1,1}`** if `u` is not. -/
theorem not_weak_lift {u : (Fin (1 + 1) → ℝ) → ℝ}
    (hi : ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) →
      IntegrableOn (fun x => u x * fderivWithin ℝ φ (slab 1) x (Pi.single 1 1)) (cell L))
    (h : ¬ ∃ G : (Fin (1 + 1) → ℝ) → ℝ, IntegrableOn G (cell L) ∧
      ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ → PeriodicL L φ →
        (∀ x : Fin (1 + 1) → ℝ, x 0 ∉ Icc (1 / 4 : ℝ) (3 / 4) → φ x = 0) →
        -∫ x in cell L, u x * fderivWithin ℝ φ (slab 1) x (Pi.single 1 1) = ∫ x in cell L, G x * φ x) :
    ¬ ∃ G : (Fin (1 + k + 1) → ℝ) → ℝ, IntegrableOn G (cellT k L) ∧
      ∀ φ : (Fin (1 + k + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ → PeriodicLT L φ →
        (∀ z : Fin (1 + k + 1) → ℝ, z 0 ∉ Icc (1 / 4 : ℝ) (3 / 4) → φ z = 0) →
        -∫ z in cellT k L, u (base z) * fderivWithin ℝ φ (slab (1 + k)) z (eX k) =
          ∫ z in cellT k L, G z * φ z := by
  rintro ⟨G, hG, hGφ⟩
  refine h ⟨fun x => ∫ y, G (join x y) ∂(cube k), ?_, fun φ hφ hφp hφ0 => ?_⟩
  · rw [IntegrableOn, volume_cellT] at hG
    exact (measurableEmbedding_join.integrable_map_iff.1 hG).integral_prod_left
  · have hφ1 : ContDiffOn ℝ 1 φ (slab 1) := (hφ.of_le (by exact_mod_cast le_top)).contDiffOn
    have h1 := hGφ (fun z => φ (base z)) (hφ.comp contDiff_base) (PeriodicL.lift hφp) fun z hz => hφ0 _ hz
    have h2 : ∫ z in cellT k L, u (base z) * fderivWithin ℝ (fun z => φ (base z)) (slab (1 + k)) z (eX k) =
        ∫ x in cell L, u x * fderivWithin ℝ φ (slab 1) x (Pi.single 1 1) := by
      rw [← integral_cellT_base (k := k) (hi φ hφ1).1]
      refine setIntegral_congr_fun measurableSet_cellT fun z hz => ?_
      have hz' := cellT_subset hz
      rw [fderivWithin_lift hz' (hφ1.differentiableOn one_ne_zero _ (mem_slab.2 hz')), eX, base_join]
    rw [h2] at h1
    rw [h1]
    -- Fubini
    have hK : IsCompact (setT k (ccell L)) := isCompact_setT isCompact_ccell
    have c2 : Continuous fun z : Fin (1 + k + 1) → ℝ => φ (base z) := hφ.continuous.comp continuous_base
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn c2.continuousOn
    have i3 : IntegrableOn (fun z => G z * φ (base z)) (cellT k L) :=
      hG.mul_bdd (c := M) c2.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_cellT).mono fun z hz => hM z ⟨cell_subset hz.1, hz.2⟩)
    rw [IntegrableOn, volume_cellT] at i3
    rw [volume_cellT, integral_prodT' i3]
    simp only [base_join]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact integral_mul_const _ _

end EntropicTime.Torus
