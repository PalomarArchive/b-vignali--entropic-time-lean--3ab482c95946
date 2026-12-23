module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.ComplementDual

/-!
# Products with a flat torus: the coordinates

A point of the slab `[0, 1] × ℝ ^ (d + k)` is written `join x y`, with `x` a point of the slab
`[0, 1] × ℝ ^ d` and `y ∈ ℝ ^ k`. The first component is `base`, the second one is `fib`. The metric is the
product of the Minkowski metric of `ℝ ^ (1 + d)` and of the Euclidean metric of `ℝ ^ k`. This file contains the
relations between the differentials of a function on the product, of its slices `x ↦ σ (join x y)`, and of the
lift `u ∘ base` of a function `u`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.Torus
open EntropicTime.Sobolev

variable {d k : ℕ}

@[simp] lemma base_join (x : Fin (d + 1) → ℝ) (y : Fin k → ℝ) : base (join x y) = x := by
  ext i; simp only [base, join, Fin.val_castLE, i.2, dite_true]

@[simp] lemma fib_join (x : Fin (d + 1) → ℝ) (y : Fin k → ℝ) : fib (join x y) = y := by
  ext j
  have h : ¬ (d + 1 + (j : ℕ) < d + 1) := by omega
  simp only [fib, join, h, dite_false]
  congr 1; ext; simp only []; omega

@[simp] lemma join_base_fib (z : Fin (d + k + 1) → ℝ) : join (base z) (fib z) = z := by
  ext i
  by_cases h : (i : ℕ) < d + 1
  · simp only [join, h, dite_true, base]; rfl
  · simp only [join, h, dite_false, fib]; congr 1; ext; simp only []; omega

@[simp] lemma base_zero_apply (z : Fin (d + k + 1) → ℝ) : base z 0 = z 0 := rfl

@[simp] lemma join_zero_apply (x : Fin (d + 1) → ℝ) (y : Fin k → ℝ) : join x y 0 = x 0 := by
  rw [← base_zero_apply (join x y), base_join]

@[simp] lemma base_add (z w : Fin (d + k + 1) → ℝ) : base (z + w) = base z + base w := rfl
@[simp] lemma fib_add (z w : Fin (d + k + 1) → ℝ) : fib (z + w) = fib z + fib w := rfl
@[simp] lemma base_smul (c : ℝ) (z : Fin (d + k + 1) → ℝ) : base (c • z) = c • base z := rfl
@[simp] lemma fib_smul (c : ℝ) (z : Fin (d + k + 1) → ℝ) : fib (c • z) = c • fib z := rfl

lemma ext_iff_base_fib {z w : Fin (d + k + 1) → ℝ} : z = w ↔ base z = base w ∧ fib z = fib w :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => by rw [← join_base_fib z, h.1, h.2, join_base_fib]⟩

lemma join_add (x x' : Fin (d + 1) → ℝ) (y y' : Fin k → ℝ) :
    join (x + x') (y + y') = join x y + join x' y' := by simp [ext_iff_base_fib]

lemma join_smul (c : ℝ) (x : Fin (d + 1) → ℝ) (y : Fin k → ℝ) :
    join (c • x) (c • y) = c • join x y := by simp [ext_iff_base_fib]

lemma continuous_base : Continuous (base : (Fin (d + k + 1) → ℝ) → _) := by unfold base; fun_prop
lemma continuous_fib : Continuous (fib : (Fin (d + k + 1) → ℝ) → _) := by unfold fib; fun_prop

lemma continuous_join :
    Continuous fun p : (Fin (d + 1) → ℝ) × (Fin k → ℝ) => (join p.1 p.2 : Fin (d + k + 1) → ℝ) := by
  refine continuous_pi fun i => ?_
  by_cases h : (i : ℕ) < d + 1 <;> simp only [join, h, dite_true, dite_false] <;> fun_prop

/-- `base` as a continuous linear map. -/
def baseL : (Fin (d + k + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
  { toFun := base, map_add' := base_add, map_smul' := base_smul, cont := continuous_base }

/-- `join` as a continuous linear map. -/
def joinL : ((Fin (d + 1) → ℝ) × (Fin k → ℝ)) →L[ℝ] (Fin (d + k + 1) → ℝ) :=
  { toFun := fun p => join p.1 p.2, map_add' := fun _ _ => join_add _ _ _ _,
    map_smul' := fun _ _ => join_smul _ _ _, cont := continuous_join }

@[simp] lemma baseL_apply (z : Fin (d + k + 1) → ℝ) : baseL z = base z := rfl
@[simp] lemma joinL_apply (p : (Fin (d + 1) → ℝ) × (Fin k → ℝ)) :
    (joinL p : Fin (d + k + 1) → ℝ) = join p.1 p.2 := rfl

@[simp] lemma mem_slab {z : Fin (d + k + 1) → ℝ} : base z ∈ slab d ↔ z ∈ slab (d + k) := Iff.rfl
@[simp] lemma mem_openSlab {z : Fin (d + k + 1) → ℝ} : base z ∈ openSlab d ↔ z ∈ openSlab (d + k) := Iff.rfl

@[simp] lemma join_mem_slab {x : Fin (d + 1) → ℝ} {y : Fin k → ℝ} : join x y ∈ slab (d + k) ↔ x ∈ slab d := by
  rw [← mem_slab, base_join]

@[simp] lemma join_mem_openSlab {x : Fin (d + 1) → ℝ} {y : Fin k → ℝ} :
    join x y ∈ openSlab (d + k) ↔ x ∈ openSlab d := by
  rw [← mem_openSlab, base_join]

lemma mem_box {z : Fin (d + k + 1) → ℝ} : z ∈ box (d + k) ↔ base z ∈ box d ∧ fib z ∈ Icc (0 : Fin k → ℝ) 1 := by
  simp only [box, mem_Icc, Pi.le_def]
  constructor
  · intro h; exact ⟨⟨fun i => h.1 _, fun i => h.2 _⟩, ⟨fun i => h.1 _, fun i => h.2 _⟩⟩
  · rintro ⟨h1, h2⟩
    rw [← join_base_fib z]
    constructor <;> intro i <;> by_cases h : (i : ℕ) < d + 1 <;> simp only [join, h, dite_true, dite_false]
    · exact h1.1 _
    · exact h2.1 _
    · exact h1.2 _
    · exact h2.2 _

/-! ### Measures -/

lemma measurePreserving_join : MeasurePreserving
    (fun p : (Fin (d + 1) → ℝ) × (Fin k → ℝ) => (join p.1 p.2 : Fin (d + k + 1) → ℝ))
    (volume.prod volume) volume := by
  let e : Fin (d + 1) ⊕ Fin k ≃ Fin (d + k + 1) := finSumFinEquiv.trans (finCongr (by omega))
  have h1 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin (d + 1) ⊕ Fin k => ℝ)
  have h2 := volume_measurePreserving_piCongrLeft (fun _ : Fin (d + k + 1) => ℝ) e
  convert h2.comp h1 using 1
  ext p i
  obtain ⟨j, rfl⟩ := e.surjective i
  simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft]
  rw [Equiv.piCongrLeft_apply_apply]
  rcases j with j | j
  · exact congrFun (base_join p.1 p.2) j
  · have h3 : e (Sum.inr j) = ⟨d + 1 + j, by omega⟩ := by ext; simp [e]
    rw [h3]
    exact congrFun (fib_join p.1 p.2) j

lemma measurable_join : Measurable
    (fun p : (Fin (d + 1) → ℝ) × (Fin k → ℝ) => (join p.1 p.2 : Fin (d + k + 1) → ℝ)) :=
  continuous_join.measurable

/-- The homeomorphism `(x, y) ↦ join x y`. -/
def joinH : ((Fin (d + 1) → ℝ) × (Fin k → ℝ)) ≃ₜ (Fin (d + k + 1) → ℝ) where
  toFun p := join p.1 p.2
  invFun z := (base z, fib z)
  left_inv p := by simp
  right_inv z := by simp
  continuous_toFun := continuous_join
  continuous_invFun := continuous_base.prodMk continuous_fib

lemma measurableEmbedding_join : MeasurableEmbedding
    (fun p : (Fin (d + 1) → ℝ) × (Fin k → ℝ) => (join p.1 p.2 : Fin (d + k + 1) → ℝ)) :=
  joinH.measurableEmbedding

/-- The unit cube of `ℝ ^ k`, a fundamental domain of the torus of volume one, with its measure. -/
noncomputable def cube (k : ℕ) : Measure (Fin k → ℝ) := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure (cube k) := ⟨by
  rw [cube, Measure.restrict_apply_univ, Real.volume_Icc_pi]; simp⟩

/-- The product of the measure `μ` and of the torus of volume one, on the product slab. -/
noncomputable def prodT (k : ℕ) (μ : Measure (Fin (d + 1) → ℝ)) : Measure (Fin (d + k + 1) → ℝ) :=
  (μ.prod (cube k)).map fun p => join p.1 p.2

lemma setT_box : setT k (box d) = box (d + k) := by ext z; exact mem_box.symm

lemma volume_setT (K : Set (Fin (d + 1) → ℝ)) :
    (volume.restrict (setT k K) : Measure (Fin (d + k + 1) → ℝ)) = prodT k (volume.restrict K) := by
  rw [prodT, cube, Measure.prod_restrict, ← measurePreserving_join.map_eq,
    measurableEmbedding_join.restrict_map]
  congr 2; ext p; simp [setT]

lemma measurePreserving_base (μ : Measure (Fin (d + 1) → ℝ)) [SFinite μ] :
    MeasurePreserving base (prodT k μ) μ := by
  refine ⟨continuous_base.measurable, ?_⟩
  rw [prodT, Measure.map_map continuous_base.measurable measurable_join]
  have : (base ∘ fun p : (Fin (d + 1) → ℝ) × (Fin k → ℝ) => (join p.1 p.2 : Fin (d + k + 1) → ℝ)) = Prod.fst := by
    ext p; simp
  rw [this, Measure.map_fst_prod, measure_univ, one_smul]

lemma prodT_withDensity {μ : Measure (Fin (d + 1) → ℝ)} [SFinite μ] {f : (Fin (d + 1) → ℝ) → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    (prodT k μ).withDensity (fun z => f (base z)) = prodT k (μ.withDensity f) := by
  rw [prodT, prodT, prod_withDensity_left₀ hf]
  refine Measure.ext fun s hs => ?_
  rw [withDensity_apply _ hs, Measure.map_apply measurable_join hs,
    withDensity_apply _ (measurable_join hs), measurableEmbedding_join.restrict_map,
    measurableEmbedding_join.lintegral_map]
  simp only [base_join]

/-- The density `ρ ∘ base` gives the product of the measure `ρ dx` and of the torus. -/
lemma mass_lift {ρ : (Fin (d + 1) → ℝ) → ℝ} (hρ : AEMeasurable ρ (volume.restrict (box d))) :
    mass (fun z : Fin (d + k + 1) → ℝ => ρ (base z)) = prodT k (mass ρ) := by
  rw [mass, ← setT_box, volume_setT, prodT_withDensity (f := fun x => ENNReal.ofReal (ρ x)) hρ.ennreal_ofReal,
    mass]

instance (μ : Measure (Fin (d + 1) → ℝ)) [IsProbabilityMeasure μ] : IsProbabilityMeasure (prodT k μ) :=
  ⟨by rw [prodT, Measure.map_apply measurable_join MeasurableSet.univ, preimage_univ, measure_univ]⟩

instance (μ : Measure (Fin (d + 1) → ℝ)) [IsFiniteMeasure μ] : IsFiniteMeasure (prodT k μ) := by
  unfold prodT; infer_instance

lemma prodT_ac {μ : Measure (Fin (d + 1) → ℝ)} [SFinite μ] (hμ : μ ≪ volume.restrict (openSlab d)) :
    prodT k μ ≪ volume.restrict (openSlab (d + k)) := by
  have h1 : (volume.restrict (openSlab (d + k)) : Measure (Fin (d + k + 1) → ℝ)) =
      ((volume.restrict (openSlab d)).prod volume).map fun p => join p.1 p.2 := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (Fin k → ℝ))), Measure.prod_restrict,
      ← measurePreserving_join.map_eq, measurableEmbedding_join.restrict_map]
    congr 2; ext p; simp
  rw [h1]
  exact (hμ.prod Measure.restrict_le_self.absolutelyContinuous).map measurable_join

lemma lintegral_prodT {μ : Measure (Fin (d + 1) → ℝ)} [SFinite μ] {f : (Fin (d + k + 1) → ℝ) → ℝ≥0∞}
    (hf : AEMeasurable f (prodT k μ)) : ∫⁻ z, f z ∂(prodT k μ) = ∫⁻ y, ∫⁻ x, f (join x y) ∂μ ∂(cube k) := by
  rw [prodT, measurableEmbedding_join.lintegral_map]
  exact lintegral_prod_symm _ (hf.comp_measurable measurable_join)

lemma integral_prodT {μ : Measure (Fin (d + 1) → ℝ)} [SFinite μ] {f : (Fin (d + k + 1) → ℝ) → ℝ}
    (hf : Integrable f (prodT k μ)) : ∫ z, f z ∂(prodT k μ) = ∫ y, ∫ x, f (join x y) ∂μ ∂(cube k) := by
  rw [prodT, measurableEmbedding_join.integral_map]
  exact integral_prod_symm _ (measurableEmbedding_join.integrable_map_iff.1 hf)

lemma ae_prodT {μ : Measure (Fin (d + 1) → ℝ)} [SFinite μ] {P : (Fin (d + k + 1) → ℝ) → Prop}
    (h : ∀ᵐ z ∂(prodT k μ), P z) : ∀ᵐ y ∂(cube k), ∀ᵐ x ∂μ, P (join x y) := by
  have h1 := ae_of_ae_map measurable_join.aemeasurable h
  have h2 := (Measure.measurePreserving_swap (μ := cube k) (ν := μ)).quasiMeasurePreserving.ae h1
  exact Measure.ae_ae_of_ae_prod h2

lemma ae_prodT_base {μ : Measure (Fin (d + 1) → ℝ)} [SFinite μ] {P : (Fin (d + 1) → ℝ) → Prop}
    (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ z ∂(prodT k μ), P (base z) :=
  (measurePreserving_base μ).quasiMeasurePreserving.ae h

/-! ### Covectors -/

/-- The restriction of a covector of the product to the base. -/
noncomputable def proj (p : ℝ × EuclideanSpace ℝ (Fin (d + k))) : ℝ × EuclideanSpace ℝ (Fin d) :=
  (p.1, WithLp.toLp 2 fun i => p.2 (Fin.castAdd k i))

/-- The restriction of a covector of the product to the torus. -/
noncomputable def rest (p : ℝ × EuclideanSpace ℝ (Fin (d + k))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j => p.2 (Fin.natAdd d j)

/-- The covector (or vector) of the base, extended by zero on the torus. -/
noncomputable def incl (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ × EuclideanSpace ℝ (Fin (d + k)) :=
  (p.1, WithLp.toLp 2 (Fin.append (fun i => p.2 i) fun _ => 0))

@[simp] lemma proj_fst (p : ℝ × EuclideanSpace ℝ (Fin (d + k))) : (proj p).1 = p.1 := rfl
@[simp] lemma incl_fst (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (incl p : ℝ × EuclideanSpace ℝ (Fin (d + k))).1 = p.1 := rfl

lemma norm_sq_split (p : ℝ × EuclideanSpace ℝ (Fin (d + k))) :
    ‖p.2‖ ^ 2 = ‖(proj p).2‖ ^ 2 + ‖rest p‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, proj, rest]

@[simp] lemma norm_incl_snd (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖(incl p : ℝ × EuclideanSpace ℝ (Fin (d + k))).2‖ = ‖p.2‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, incl]

@[simp] lemma norm_incl (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖(incl p : ℝ × EuclideanSpace ℝ (Fin (d + k)))‖ = ‖p‖ := by
  rw [Prod.norm_def, Prod.norm_def, norm_incl_snd, incl_fst]

@[simp] lemma proj_incl (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    proj (incl p : ℝ × EuclideanSpace ℝ (Fin (d + k))) = p := by
  ext i <;> simp [proj, incl]

@[simp] lemma incl_zero : (incl 0 : ℝ × EuclideanSpace ℝ (Fin (d + k))) = 0 := by
  rw [← norm_eq_zero, norm_incl, norm_zero]

lemma norm_proj_snd_le (p : ℝ × EuclideanSpace ℝ (Fin (d + k))) : ‖(proj p).2‖ ≤ ‖p.2‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_split p]; linarith [sq_nonneg ‖rest p‖]

lemma Timelike.proj {p : ℝ × EuclideanSpace ℝ (Fin (d + k))} (h : Timelike p) : Timelike (proj p) :=
  (norm_proj_snd_le p).trans_lt h

/-- Restricting a covector to the base does not decrease `F`. -/
lemma F_le_F_proj (p : ℝ × EuclideanSpace ℝ (Fin (d + k))) : F p ≤ F (proj p) := by
  by_cases h : Timelike p
  · rw [F_of_timelike h, F_of_timelike (Timelike.proj h), EReal.coe_le_coe_iff]
    have h1 : q p ≤ q (proj p) := by
      unfold q; rw [norm_sq_split p, proj_fst]; linarith [sq_nonneg ‖rest p‖]
    linarith [Real.log_le_log h.q_pos h1]
  · rw [F_of_not_timelike h]; exact bot_le

@[simp] lemma timelike_incl {p : ℝ × EuclideanSpace ℝ (Fin d)} :
    Timelike (incl p : ℝ × EuclideanSpace ℝ (Fin (d + k))) ↔ Timelike p := by
  simp only [Timelike, norm_incl_snd, incl_fst]

@[simp] lemma causal_incl {p : ℝ × EuclideanSpace ℝ (Fin d)} :
    Causal (incl p : ℝ × EuclideanSpace ℝ (Fin (d + k))) ↔ Causal p := by
  simp only [Causal, norm_incl_snd, incl_fst]

@[simp] lemma q_incl (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    q (incl p : ℝ × EuclideanSpace ℝ (Fin (d + k))) = q p := by simp only [q, norm_incl_snd, incl_fst]

@[simp] lemma F_incl (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    F (incl p : ℝ × EuclideanSpace ℝ (Fin (d + k))) = F p := by
  by_cases h : Timelike p
  · rw [F_of_timelike h, F_of_timelike (timelike_incl.2 h), q_incl]
  · rw [F_of_not_timelike h, F_of_not_timelike (mt timelike_incl.1 h)]

lemma incl_smul (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (incl (c • p) : ℝ × EuclideanSpace ℝ (Fin (d + k))) = c • incl p := by
  ext i
  · simp
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [incl]

lemma A_incl (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    A (incl p : ℝ × EuclideanSpace ℝ (Fin (d + k))) = incl (A p) := by
  rw [A, A, incl_smul, q_incl]
  congr 1
  ext i
  · simp [sharp]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [incl, sharp]

lemma pair_incl_right (p : ℝ × EuclideanSpace ℝ (Fin (d + k))) (Y : ℝ × EuclideanSpace ℝ (Fin d)) :
    pair p (incl Y) = pair (proj p) Y := by
  simp [pair, PiLp.inner_apply, Fin.sum_univ_add, proj, incl]

lemma pair_incl_left (p : ℝ × EuclideanSpace ℝ (Fin d)) (Y : ℝ × EuclideanSpace ℝ (Fin (d + k))) :
    pair (incl p) Y = pair p (proj Y) := by
  simp [pair, PiLp.inner_apply, Fin.sum_univ_add, proj, incl]

lemma split_base (z : Fin (d + k + 1) → ℝ) : split (base z) = proj (split z) := by
  ext i <;> rfl

lemma split_join_zero (x : Fin (d + 1) → ℝ) : split (join x (0 : Fin k → ℝ)) = incl (split x) := by
  ext i
  · simp [split]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [split, incl, Fin.append_left]
      exact congrFun (base_join x (0 : Fin k → ℝ)) i.succ
    · simp only [split, incl, Fin.append_right]
      have := congrFun (fib_join x (0 : Fin k → ℝ)) i
      simp only [fib] at this
      convert this using 2
      ext; simp; omega

lemma continuous_incl : Continuous (incl : _ → ℝ × EuclideanSpace ℝ (Fin (d + k))) := by
  refine continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]; fun_prop
  · simp only [Fin.append_right]; fun_prop

lemma continuous_proj : Continuous (proj : ℝ × EuclideanSpace ℝ (Fin (d + k)) → _) := by
  unfold proj; fun_prop

/-! ### Differentials -/

lemma hasFDerivAt_slice (x : Fin (d + 1) → ℝ) (y : Fin k → ℝ) :
    HasFDerivAt (fun x => (join x y : Fin (d + k + 1) → ℝ))
      (joinL.comp (ContinuousLinearMap.inl ℝ (Fin (d + 1) → ℝ) (Fin k → ℝ))) x := by
  have h : (fun x => (join x y : Fin (d + k + 1) → ℝ)) = fun x => joinL (x, y) := rfl
  rw [h]
  have h1 : HasFDerivAt (fun x : Fin (d + 1) → ℝ => (x, y))
      (ContinuousLinearMap.inl ℝ (Fin (d + 1) → ℝ) (Fin k → ℝ)) x := by
    exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  exact joinL.hasFDerivAt.comp x h1

lemma contDiff_slice (y : Fin k → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x => (join x y : Fin (d + k + 1) → ℝ)) :=
  (joinL : ((Fin (d + 1) → ℝ) × (Fin k → ℝ)) →L[ℝ] (Fin (d + k + 1) → ℝ)).contDiff.comp
    (contDiff_id.prodMk contDiff_const)

lemma contDiff_base {n : WithTop ℕ∞} : ContDiff ℝ n (base : (Fin (d + k + 1) → ℝ) → _) :=
  (baseL : (Fin (d + k + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)).contDiff

lemma mapsTo_slice (y : Fin k → ℝ) :
    MapsTo (fun x => (join x y : Fin (d + k + 1) → ℝ)) (slab d) (slab (d + k)) :=
  fun _ hx => join_mem_slab.2 hx

lemma differentiable_slice {σ : (Fin (d + k + 1) → ℝ) → ℝ} {x : Fin (d + 1) → ℝ} {y : Fin k → ℝ}
    (h : DifferentiableWithinAt ℝ σ (slab (d + k)) (join x y)) :
    DifferentiableWithinAt ℝ (fun x => σ (join x y)) (slab d) x :=
  h.comp x (hasFDerivAt_slice x y).differentiableAt.differentiableWithinAt (mapsTo_slice y)

lemma fderivWithin_slice {σ : (Fin (d + k + 1) → ℝ) → ℝ} {x : Fin (d + 1) → ℝ} {y : Fin k → ℝ}
    (hx : x ∈ slab d) (h : DifferentiableWithinAt ℝ σ (slab (d + k)) (join x y)) (v : Fin (d + 1) → ℝ) :
    fderivWithin ℝ (fun x => σ (join x y)) (slab d) x v =
      fderivWithin ℝ σ (slab (d + k)) (join x y) (join v 0) := by
  have h1 := h.hasFDerivWithinAt.comp x (hasFDerivAt_slice x y).hasFDerivWithinAt (mapsTo_slice y)
  have h2 : HasFDerivWithinAt (fun x => σ (join x y)) _ (slab d) x := h1
  rw [h2.fderivWithin (uniqueDiffOn_slab x hx)]
  simp

/-- The differential of a slice is the restriction of the differential. -/
lemma grad_slice {σ : (Fin (d + k + 1) → ℝ) → ℝ} {x : Fin (d + 1) → ℝ} {y : Fin k → ℝ} (hx : x ∈ slab d)
    (h : DifferentiableWithinAt ℝ σ (slab (d + k)) (join x y)) :
    grad (fun x => σ (join x y)) x = proj (grad σ (join x y)) := by
  have key : ∀ i : Fin (d + 1), join (Pi.single i (1 : ℝ)) (0 : Fin k → ℝ) =
      Pi.single (Fin.castLE (by omega) i) 1 := by
    intro i
    rw [ext_iff_base_fib, base_join, fib_join]
    constructor
    · ext j
      simp only [base, Pi.single_apply, Fin.castLE_inj]
    · ext j
      have : (⟨d + 1 + j, by omega⟩ : Fin (d + k + 1)) ≠ Fin.castLE (by omega) i := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [fib, Pi.single_apply, this, ite_false, Pi.zero_apply]
  ext i
  · simp only [grad, proj_fst]
    rw [fderivWithin_slice hx h, key]; rfl
  · simp only [grad, proj]
    rw [fderivWithin_slice hx h, key]; rfl

lemma grad_eq_zero {σ : (Fin (d + 1) → ℝ) → ℝ} {x : Fin (d + 1) → ℝ}
    (h : ¬ DifferentiableWithinAt ℝ σ (slab d) x) : grad σ x = 0 := by
  ext <;> simp [grad, fderivWithin_zero_of_not_differentiableWithinAt h]

lemma differentiableWithinAt_lift {u : (Fin (d + 1) → ℝ) → ℝ} {z : Fin (d + k + 1) → ℝ} :
    DifferentiableWithinAt ℝ (fun z => u (base z)) (slab (d + k)) z ↔
      DifferentiableWithinAt ℝ u (slab d) (base z) := by
  constructor
  · intro h
    rw [← join_base_fib z] at h
    have := differentiable_slice h
    simpa using this
  · intro h
    exact h.comp z (baseL.differentiableAt.differentiableWithinAt) fun _ hx => mem_slab.2 hx

/-- The differential of `u ∘ base` is the differential of `u`, extended by zero on the torus. -/
lemma grad_lift (u : (Fin (d + 1) → ℝ) → ℝ) {z : Fin (d + k + 1) → ℝ} (hz : z ∈ slab (d + k)) :
    grad (fun z => u (base z)) z = incl (grad u (base z)) := by
  by_cases h : DifferentiableWithinAt ℝ u (slab d) (base z)
  swap
  · rw [grad_eq_zero h, grad_eq_zero (mt differentiableWithinAt_lift.1 h), incl_zero]
  have h1 : HasFDerivWithinAt (fun z => u (base z)) _ (slab (d + k)) z :=
    h.hasFDerivWithinAt.comp z (baseL.hasFDerivAt.hasFDerivWithinAt) fun _ hx => mem_slab.2 hx
  have h2 : ∀ v, fderivWithin ℝ (fun z => u (base z)) (slab (d + k)) z v =
      fderivWithin ℝ u (slab d) (base z) (base v) := fun v => by
    rw [h1.fderivWithin (uniqueDiffOn_slab z hz)]; rfl
  have key : ∀ i : Fin (d + 1), base (Pi.single (Fin.castLE (by omega) i) (1 : ℝ) : Fin (d + k + 1) → ℝ) =
      Pi.single i 1 := by
    intro i; ext j
    simp only [base, Pi.single_apply, Fin.castLE_inj]
  have key' : ∀ j : Fin k, base (Pi.single (Fin.natAdd d j).succ (1 : ℝ) : Fin (d + k + 1) → ℝ) = 0 := by
    intro i; ext j
    have : Fin.castLE (by omega) j ≠ (Fin.natAdd d i).succ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [base, Pi.single_apply, this, ite_false, Pi.zero_apply]
  ext i
  · simp only [grad, incl_fst, h2]
    exact congrArg _ (key 0)
  · simp only [grad, incl, h2]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact congrArg _ (key i.succ)
    · rw [Fin.append_right, key', map_zero]

/-! ### Isotone functions -/

lemma causalLE_join {x x' : Fin (d + 1) → ℝ} (y : Fin k → ℝ) (h : CausalLE x x') :
    CausalLE (join x y : Fin (d + k + 1) → ℝ) (join x' y) := by
  have : (join x' y - join x y : Fin (d + k + 1) → ℝ) = join (x' - x) 0 := by
    rw [ext_iff_base_fib]
    constructor
    · rw [base_join]; show base (join x' y) - base (join x y) = _; simp
    · rw [fib_join]; show fib (join x' y) - fib (join x y) = _; simp
  rw [CausalLE, this, split_join_zero, causal_incl]
  exact h

lemma causalLE_base {z w : Fin (d + k + 1) → ℝ} (h : CausalLE z w) : CausalLE (base z) (base w) := by
  have h1 : base w - base z = base (w - z) := rfl
  rw [CausalLE, h1, split_base]
  exact (norm_proj_snd_le _).trans h

/-- The slices of an isotone function are isotone. -/
lemma IsIsotone.slice {σ : (Fin (d + k + 1) → ℝ) → ℝ} (h : IsIsotone σ) (y : Fin k → ℝ) :
    IsIsotone fun x : Fin (d + 1) → ℝ => σ (join x y) :=
  ⟨fun _ hx => h.mem_Icc _ (join_mem_slab.2 hx), fun _ hx _ hx' hl =>
    h.isotone _ (join_mem_slab.2 hx) _ (join_mem_slab.2 hx') (causalLE_join y hl)⟩

/-- The lift of an isotone function is isotone. -/
lemma IsIsotone.lift {u : (Fin (d + 1) → ℝ) → ℝ} (h : IsIsotone u) :
    IsIsotone fun z : Fin (d + k + 1) → ℝ => u (base z) :=
  ⟨fun _ hz => h.mem_Icc _ (mem_slab.2 hz), fun _ hz _ hw hl =>
    h.isotone _ (mem_slab.2 hz) _ (mem_slab.2 hw) (causalLE_base hl)⟩

lemma shift_join (m : Fin d → ℤ) (n : Fin k → ℤ) :
    shift (Fin.append m n) = (join (shift m) fun j => (n j : ℝ) : Fin (d + k + 1) → ℝ) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [shift]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [shift, Fin.cons_succ, Fin.append_left]
      exact (congrFun (base_join (shift m) fun j => (n j : ℝ)) i.succ).symm
    · simp only [shift, Fin.cons_succ, Fin.append_right]
      have := congrFun (fib_join (shift m) fun j => (n j : ℝ)) i
      simp only [fib] at this
      rw [← this]
      congr 1; ext; simp; omega

lemma Periodic.slice {σ : (Fin (d + k + 1) → ℝ) → ℝ} (h : Periodic σ) (y : Fin k → ℝ) :
    Periodic fun x : Fin (d + 1) → ℝ => σ (join x y) := fun x hx m => by
  have h1 := h _ (join_mem_slab.2 hx : join x y ∈ slab (d + k)) (Fin.append m 0)
  have h2 : (fun j => ((0 : Fin k → ℤ) j : ℝ)) = 0 := by ext; simp
  rwa [shift_join, ← join_add, h2, add_zero] at h1

lemma Periodic.lift {u : (Fin (d + 1) → ℝ) → ℝ} (h : Periodic u) :
    Periodic fun z : Fin (d + k + 1) → ℝ => u (base z) := fun z hz m => by
  have h1 : base (shift m : Fin (d + k + 1) → ℝ) = shift fun i => m (Fin.castAdd k i) := by
    ext i; refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · simp only [base, shift, Fin.cons_succ]; rfl
  show u (base (z + shift m)) = _
  rw [base_add, h1]
  exact h _ (mem_slab.2 hz) _

end EntropicTime.Torus
