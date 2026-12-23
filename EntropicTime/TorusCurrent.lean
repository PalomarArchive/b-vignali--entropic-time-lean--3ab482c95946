module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.TorusMax

/-!
# Products with a flat torus: the currents and the periodic functions

* `IsFaceCurrent.lift`: if `b μ + Y λ` is a current of the slab `[0, 1] × ℝ ^ d` modulo the translations of `T`,
  from face to face, then its lift, tangent to the first factor and invariant by the torus, is a current of the
  product by `ℝ ^ k / ℤ ^ k`.
* `integral_fderiv_periodic`: on the unit cube, the integral of a directional derivative of a periodic function
  is zero. It is the only integration by parts needed in the directions of the torus.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.Torus
open EntropicTime.Sobolev EntropicTime.Complement

variable {d k : ℕ}

lemma join_mem_transT {T : Set (Fin (d + 1) → ℝ)} {t : Fin (d + 1) → ℝ} (ht : t ∈ T) (m : Fin k → ℤ) :
    (join t fun j => (m j : ℝ)) ∈ transT k T := ⟨by rwa [base_join], m, fib_join _ _⟩

lemma transT_zero {T : Set (Fin (d + 1) → ℝ)} (hT : ∀ t ∈ T, t 0 = 0) : ∀ t ∈ transT k T, t 0 = 0 :=
  fun t ht => hT _ ht.1

lemma Inv.slice {T : Set (Fin (d + 1) → ℝ)} {φ : (Fin (d + k + 1) → ℝ) → ℝ} (h : Inv (transT k T) φ)
    (y : Fin k → ℝ) : Inv T fun x => φ (join x y) := fun x hx t ht => by
  have h1 := h _ (join_mem_slab.2 hx : join x y ∈ slab (d + k)) _ (join_mem_transT ht 0)
  have h2 : (fun j => ((0 : Fin k → ℤ) j : ℝ)) = 0 := by ext; simp
  rwa [← join_add, h2, add_zero] at h1

lemma Inv.lift {T : Set (Fin (d + 1) → ℝ)} {u : (Fin (d + 1) → ℝ) → ℝ} (h : Inv T u) :
    Inv (transT k T) fun z => u (base z) := fun z hz t ht => h _ (mem_slab.2 hz) _ ht.1

lemma isCompact_setT {K : Set (Fin (d + 1) → ℝ)} (hK : IsCompact K) : IsCompact (setT k K) := by
  have h := (hK.prod (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := 1))).image continuous_join
  convert h using 1
  ext z
  constructor
  · intro hz; exact ⟨(base z, fib z), hz, join_base_fib z⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨by simpa using hp.1, by simpa using hp.2⟩

lemma setT_subset {K : Set (Fin (d + 1) → ℝ)} (hK : K ⊆ slab d) : setT k K ⊆ slab (d + k) :=
  fun _ hz => mem_slab.1 (hK hz.1)

lemma ae_prodT_setT {μ : Measure (Fin (d + 1) → ℝ)} [SFinite μ] {K : Set (Fin (d + 1) → ℝ)}
    (h : ∀ᵐ x ∂μ, x ∈ K) : ∀ᵐ z ∂(prodT k μ), z ∈ setT k K := by
  have h1 : ∀ᵐ z ∂(prodT k μ), fib z ∈ Icc (0 : Fin k → ℝ) 1 := by
    rw [prodT, measurableEmbedding_join.ae_map_iff]
    simp only [fib_join]
    exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ae_prodT_base h, h1] with z h2 h3 using ⟨h2, h3⟩

/-- Every point of the slab has a translate in the compact set `K`. -/
def Covers (T K : Set (Fin (d + 1) → ℝ)) : Prop := ∀ x ∈ slab d, ∃ t ∈ T, x + t ∈ K

lemma Covers.lift {T K : Set (Fin (d + 1) → ℝ)} (h : Covers T K) : Covers (transT k T) (setT k K) := by
  intro z hz
  obtain ⟨t, ht, h1⟩ := h _ (mem_slab.2 hz)
  refine ⟨_, join_mem_transT ht fun j => -⌊fib z j⌋, by simpa using h1, ?_⟩
  rw [fib_add, fib_join]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simp only [Pi.zero_apply, Pi.add_apply]; push_cast; linarith [Int.floor_le (fib z j)]
  · simp only [Pi.one_apply, Pi.add_apply]; push_cast; linarith [Int.lt_floor_add_one (fib z j)]

lemma Covers.bounded {T K : Set (Fin (d + 1) → ℝ)} (h : Covers T K) (hK : IsCompact K) (hKs : K ⊆ slab d)
    {φ : (Fin (d + 1) → ℝ) → ℝ} (hφ : ContinuousOn φ (slab d)) (hφT : Inv T φ) :
    ∃ M, ∀ x ∈ slab d, ‖φ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hφ.mono hKs)
  refine ⟨M, fun x hx => ?_⟩
  obtain ⟨t, ht, h1⟩ := h x hx
  rw [← hφT x hx t ht]
  exact hM _ h1

lemma isClosed_slab : IsClosed (slab d) := isClosed_Icc.preimage (continuous_apply 0)

lemma Covers.integrable {T K : Set (Fin (d + 1) → ℝ)} (h : Covers T K) (hK : IsCompact K) (hKs : K ⊆ slab d)
    {φ : (Fin (d + 1) → ℝ) → ℝ} (hφ : ContinuousOn φ (slab d)) (hφT : Inv T φ)
    {ν : Measure (Fin (d + 1) → ℝ)} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ slab d) : Integrable φ ν := by
  obtain ⟨M, hM⟩ := h.bounded hK hKs hφ hφT
  have h2 := hφ.aestronglyMeasurable (μ := ν) isClosed_slab.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem hν] at h2
  exact Integrable.of_bound h2 M (hν.mono fun x hx => hM x hx)

lemma contDiffOn_slice {φ : (Fin (d + k + 1) → ℝ) → ℝ} {n : WithTop ℕ∞} (h : ContDiffOn ℝ n φ (slab (d + k)))
    (y : Fin k → ℝ) : ContDiffOn ℝ n (fun x => φ (join x y)) (slab d) :=
  h.comp (contDiff_slice y).contDiffOn (mapsTo_slice y)

/-- The flux of the lifted field through a function is the average over the torus of the fluxes through its
slices. -/
lemma flux_slices {K : Set (Fin (d + 1) → ℝ)} (hK : IsCompact K) (hKs : K ⊆ slab d)
    {ν : Measure (Fin (d + 1) → ℝ)} [SFinite ν] (hν : ∀ᵐ x ∂ν, x ∈ K)
    {b : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)} (hb : Integrable b ν)
    {φ : (Fin (d + k + 1) → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab (d + k))) :
    Integrable (fun z => pair (grad φ z) (incl (b (base z)))) (prodT k ν) ∧
    Integrable (fun y => ∫ x, pair (grad (fun x => φ (join x y)) x) (b x) ∂ν) (cube k) ∧
    ∫ z, pair (grad φ z) (incl (b (base z))) ∂(prodT k ν) =
      ∫ y, ∫ x, pair (grad (fun x => φ (join x y)) x) (b x) ∂ν ∂(cube k) := by
  have hb' : Integrable (fun z => (incl (b (base z)) : ℝ × EuclideanSpace ℝ (Fin (d + k)))) (prodT k ν) := by
    have h1 := (measurePreserving_base (k := k) ν).integrable_comp_of_integrable hb
    refine h1.mono (continuous_incl.comp_aestronglyMeasurable h1.1) (ae_of_all _ fun z => ?_)
    simp
  have hi := integrable_pair_grad (isCompact_setT (k := k) hK) (setT_subset hKs) (ae_prodT_setT hν) hb' hφ
  have e : ∀ y, ∫ x, pair (grad φ (join x y)) (incl (b (base (join x y : Fin (d + k + 1) → ℝ)))) ∂ν =
      ∫ x, pair (grad (fun x => φ (join x y)) x) (b x) ∂ν := fun y => by
    refine integral_congr_ae (hν.mono fun x hx => ?_)
    have hx' : (join x y : Fin (d + k + 1) → ℝ) ∈ slab (d + k) := join_mem_slab.2 (hKs hx)
    simp only [base_join]
    rw [pair_incl_right, grad_slice (hKs hx) (hφ.differentiableOn one_ne_zero _ hx')]
  refine ⟨hi, ?_, ?_⟩
  · have h1 := (measurableEmbedding_join.integrable_map_iff.1 hi).integral_prod_right
    refine h1.congr (ae_of_all _ fun y => ?_)
    exact e y
  · rw [integral_prodT hi]
    exact integral_congr_ae (ae_of_all _ e)

/-- **The product of a current by a flat torus.** -/
theorem IsFaceCurrent.lift {T K : Set (Fin (d + 1) → ℝ)} (hc : Covers T K) (hK : IsCompact K)
    (hKs : K ⊆ slab d) {μ lam : Measure (Fin (d + 1) → ℝ)} [SFinite μ] [SFinite lam] (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {b Y : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)} (h : IsFaceCurrent T K μ b lam Y) :
    IsFaceCurrent (transT k T) (setT k K) (prodT k μ) (fun z => incl (b (base z))) (prodT k lam)
      (fun z => incl (Y (base z))) := by
  have hint : ∀ {ν : Measure (Fin (d + 1) → ℝ)} [SFinite ν] {b : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)},
      Integrable b ν →
      Integrable (fun z => (incl (b (base z)) : ℝ × EuclideanSpace ℝ (Fin (d + k)))) (prodT k ν) := by
    intro ν _ b hb
    have h1 := (measurePreserving_base (k := k) ν).integrable_comp_of_integrable hb
    exact h1.mono (continuous_incl.comp_aestronglyMeasurable h1.1) (ae_of_all _ fun z => by simp)
  obtain ⟨π₀, π₁, i₀, i₁, p0, p1, hfl⟩ := h.flux
  have s0 : ∀ᵐ x ∂π₀, x ∈ slab d := p0.mono fun x hx => ⟨hx.ge, by rw [hx]; exact zero_le_one⟩
  have s1 : ∀ᵐ x ∂π₁, x ∈ slab d := p1.mono fun x hx => ⟨by rw [hx]; exact zero_le_one, hx.le⟩
  refine ⟨hint h.int_b, (ae_prodT_base h.causal_b).mono fun z hz => causal_incl.2 hz, hint h.int_Y,
    (ae_prodT_base h.causal_Y).mono fun z hz => causal_incl.2 hz, ae_prodT_setT h.carried,
    prodT k π₀, prodT k π₁, inferInstance, inferInstance, ae_prodT_base p0, ae_prodT_base p1,
    fun φ hφ hφT => ?_⟩
  obtain ⟨-, j1, e1⟩ := flux_slices (k := k) hK hKs hμ h.int_b hφ
  obtain ⟨-, j2, e2⟩ := flux_slices (k := k) hK hKs h.carried h.int_Y hφ
  have hc' := hc.lift (k := k)
  have t0 : ∀ᵐ z ∂(prodT k π₀), z ∈ slab (d + k) := ae_prodT_base s0
  have t1 : ∀ᵐ z ∂(prodT k π₁), z ∈ slab (d + k) := ae_prodT_base s1
  have m0 := hc'.integrable (isCompact_setT hK) (setT_subset hKs) hφ.continuousOn hφT t0
  have m1 := hc'.integrable (isCompact_setT hK) (setT_subset hKs) hφ.continuousOn hφT t1
  have n0 : Integrable (fun y => ∫ x, φ (join x y) ∂π₀) (cube k) :=
    (measurableEmbedding_join.integrable_map_iff.1 m0).integral_prod_right
  have n1 : Integrable (fun y => ∫ x, φ (join x y) ∂π₁) (cube k) :=
    (measurableEmbedding_join.integrable_map_iff.1 m1).integral_prod_right
  rw [e1, e2, integral_prodT m0, integral_prodT m1, ← integral_add j1 j2, ← integral_sub n1 n0]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact hfl _ (contDiffOn_slice hφ y) (Inv.slice hφT y)

/-- Fubini on the product, the torus first. -/
lemma integral_prodT' {μ : Measure (Fin (d + 1) → ℝ)} [SFinite μ] {f : (Fin (d + k + 1) → ℝ) → ℝ}
    (hf : Integrable f (prodT k μ)) : ∫ z, f z ∂(prodT k μ) = ∫ x, ∫ y, f (join x y) ∂(cube k) ∂μ := by
  rw [prodT, measurableEmbedding_join.integral_map]
  exact integral_prod _ (measurableEmbedding_join.integrable_map_iff.1 hf)

lemma prodT_zero : prodT k (0 : Measure (Fin (d + 1) → ℝ)) = 0 := by simp [prodT]

/-- The case of a current without singular part. -/
theorem IsFaceCurrent.lift_zero {T K : Set (Fin (d + 1) → ℝ)} (hc : Covers T K) (hK : IsCompact K)
    (hKs : K ⊆ slab d) {μ : Measure (Fin (d + 1) → ℝ)} [SFinite μ] (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {b : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)} (h : IsFaceCurrent T K μ b 0 0) :
    IsFaceCurrent (transT k T) (setT k K) (prodT k μ) (fun z => incl (b (base z))) 0 0 := by
  have h1 := IsFaceCurrent.lift (k := k) hc hK hKs hμ h
  rw [prodT_zero] at h1
  convert h1 using 1
  ext1 z; simp

/-! ### Periodic functions on the torus -/

lemma periodic_faces {n : ℕ} {ψ : (Fin (n + 1) → ℝ) → ℝ}
    (hp : ∀ (y : Fin (n + 1) → ℝ) (m : Fin (n + 1) → ℤ), ψ (y + fun j => (m j : ℝ)) = ψ y) (i : Fin (n + 1))
    (x : Fin n → ℝ) : ψ (i.insertNth (1 : ℝ) x) = ψ (i.insertNth (0 : ℝ) x) := by
  rw [← hp (i.insertNth 0 x) (Pi.single i 1)]
  congr 1
  ext j
  refine Fin.succAboveCases i ?_ (fun j => ?_) j
  · simp
  · simp

lemma clm_eq_sum {n : ℕ} (l : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    l v = ∑ i, (v i • l) (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (v i) : Fin n → ℝ) = v i • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, _root_.smul_apply]

lemma integral_fderiv_periodic_succ {n : ℕ} {ψ : (Fin (n + 1) → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hp : ∀ (y : Fin (n + 1) → ℝ) (m : Fin (n + 1) → ℤ), ψ (y + fun j => (m j : ℝ)) = ψ y)
    (v : Fin (n + 1) → ℝ) : ∫ y in Icc (0 : Fin (n + 1) → ℝ) 1, fderiv ℝ ψ y v = 0 := by
  have hd : Continuous fun y => fderiv ℝ ψ y := hψ.continuous_fderiv one_ne_zero
  have hi : IntegrableOn (fun y => ∑ i, (v i • fderiv ℝ ψ y) (Pi.single i 1)) (Icc 0 1) := by
    simp only [← clm_eq_sum]
    exact (hd.clm_apply continuous_const).integrableOn_Icc
  have hc : ∀ i : Fin (n + 1), ContinuousOn (fun y => v i • ψ y) (Icc 0 1) := fun i =>
    (hψ.continuous.const_smul (v i)).continuousOn
  have hd' : ∀ y (i : Fin (n + 1)), HasFDerivAt (fun y => v i • ψ y) (v i • fderiv ℝ ψ y) y := fun y i =>
    (hψ.differentiable one_ne_zero y).hasFDerivAt.const_smul (v i)
  have key : ∫ y in Icc (0 : Fin (n + 1) → ℝ) 1, ∑ i, (v i • fderiv ℝ ψ y) (Pi.single i 1) =
      ∑ i : Fin (n + 1), ((∫ x in Icc ((0 : Fin (n + 1) → ℝ) ∘ i.succAbove) ((1 : Fin (n + 1) → ℝ) ∘ i.succAbove),
        v i • ψ (i.insertNth (1 : ℝ) x)) - ∫ x in Icc ((0 : Fin (n + 1) → ℝ) ∘ i.succAbove) ((1 : Fin (n + 1) → ℝ) ∘ i.succAbove),
        v i • ψ (i.insertNth (0 : ℝ) x)) :=
    integral_divergence_of_hasFDerivAt_off_countable' (0 : Fin (n + 1) → ℝ) 1
      (fun i => zero_le_one) (fun i y => v i • ψ y) (fun i y => v i • fderiv ℝ ψ y) ∅ countable_empty
      hc (fun x _ i => hd' x i) hi
  simp only [clm_eq_sum _ v]
  rw [key]
  simp only [periodic_faces hp, sub_self, Finset.sum_const_zero]

/-- **Integration by parts on the torus**: the integral over the unit cube of a directional derivative of a
periodic function of class `C¹` is zero. -/
theorem integral_fderiv_periodic {ψ : (Fin k → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hp : ∀ (y : Fin k → ℝ) (m : Fin k → ℤ), ψ (y + fun j => (m j : ℝ)) = ψ y) (v : Fin k → ℝ) :
    ∫ y, fderiv ℝ ψ y v ∂(cube k) = 0 := by
  rcases k with _ | n
  · have : v = 0 := Subsingleton.elim _ _
    rw [this]; simp only [map_zero, integral_zero]
  · exact integral_fderiv_periodic_succ hψ hp v

end EntropicTime.Torus
