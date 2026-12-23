module

public import Mathlib
public import EntropicTime.RankDefs
public import EntropicTime.RankVolume
public import EntropicTime.RankProb
public import EntropicTime.RankConst
public import EntropicTime.RankBoost

/-!
# The lower bound for the volume of the order polytope of a sample

For a density `ρ` on the flat slab and a temporal solution `u`, the log-volume of the labelings of a
sample of size `N` is, with high probability, at least
`-(N / (d + 1)) log N + N (energy ρ u + c - η)`, where `c` is the constant of the thin slabs
(`lower`).

Proof. By bounded differences it is enough to bound the mean (`lower_of_mean`).
* The labels of the level `k h ≤ u < (k + 1) h`, `h = T N ^ (-1 / (d + 1))`, are taken in an
  interval of length about `h`; the points near the seams of the torus are removed (`lower_levels`).
* The levels are cut by the functions `t` and `t + x i` into cells of size `O(h)`, then in each cell
  by the same functions in the frame boosted along `du` (`lowerE_cuts`). The positions of the cuts
  are chosen by the pigeonhole principle, so that few points are close to them.
* A piece is contained in a tile, to which the comparison with a Poisson sample applies
  (`lowerE_tile`). No distinction of interior and boundary tiles is needed: the loss is controlled
  by the total volume of the tiles minus that of the pieces (`lowerE_cell`).
* The sum over the cells is a Riemann sum of the energy (`lower_mean_fixed`, `lower_mean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace EntropicTime.RankLimit

variable {d : ℕ}

/-- The parallelepiped `{a ≤ t < a + τ, b i ≤ t + x i < b i + K}`. -/
def lowerTile (a : ℝ) (b : Fin d → ℝ) (τ K : ℝ) : Set (Pt d) :=
  {z | z 0 ∈ Ico a (a + τ) ∧ ∀ i : Fin d, z 0 + z i.succ ∈ Ico (b i) (b i + K)}

/-- The shear `(t, x) ↦ (t, t + x)`. -/
def lowerShear (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i j => if i = j then 1 else if j = 0 then 1 else 0

lemma lowerShear_det (d : ℕ) : (lowerShear d).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [lowerShear]
  · intro i j hij
    have h : i < j := hij
    have h0 : j ≠ 0 :=
      (Fin.pos_of_ne_zero fun h' => by subst h'; exact absurd h (Fin.not_lt_zero _)).ne'
    simp [lowerShear, h.ne, h0]

lemma lowerShear_apply (z : Pt d) : Matrix.toLin' (lowerShear d) z 0 = z 0 ∧
    ∀ i : Fin d, Matrix.toLin' (lowerShear d) z i.succ = z 0 + z i.succ := by
  constructor
  · simp [Matrix.mulVec, dotProduct, lowerShear, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]
  · intro i
    simp [Matrix.mulVec, dotProduct, lowerShear, Fin.sum_univ_succ, Fin.succ_ne_zero]

lemma lowerTile_eq (a : ℝ) (b : Fin d → ℝ) (τ K : ℝ) : lowerTile a b τ K =
    Matrix.toLin' (lowerShear d) ⁻¹' (Set.pi univ fun i =>
      Ico ((Fin.cons a b : Pt d) i) ((Fin.cons (a + τ) (fun i => b i + K) : Pt d) i)) := by
  ext z
  obtain ⟨h0, h1⟩ := lowerShear_apply z
  simp only [lowerTile, mem_ofPred_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_succ, h0, h1,
    Fin.cons_zero, Fin.cons_succ]

lemma lowerTile_measurable (a : ℝ) (b : Fin d → ℝ) (τ K : ℝ) :
    MeasurableSet (lowerTile a b τ K) := by
  rw [lowerTile_eq]
  exact (LinearMap.continuous_of_finiteDimensional _).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

lemma lowerTile_volume (a : ℝ) (b : Fin d → ℝ) (τ K : ℝ) :
    volume (lowerTile a b τ K) = ENNReal.ofReal τ * ENNReal.ofReal K ^ d := by
  rw [lowerTile_eq, Measure.addHaar_preimage_linearMap _ (by simp [lowerShear_det])]
  simp [lowerShear_det, Real.volume_pi_Ico, Fin.prod_univ_succ]

lemma lowerTile_volume_real (a : ℝ) (b : Fin d → ℝ) {τ K : ℝ} (hτ : 0 ≤ τ) (hK : 0 ≤ K) :
    volume.real (lowerTile a b τ K) = τ * K ^ d := by
  simp [measureReal_def, lowerTile_volume, ENNReal.toReal_mul, hτ, hK]

/-- The tiles are the translates of `tile`. -/
lemma lowerTile_eq_image (a : ℝ) (b : Fin d → ℝ) (τ K : ℝ) : lowerTile a b τ K =
    (fun v => (Fin.cons a fun i => b i - a : Pt d) + v) '' tile d τ K := by
  ext z
  simp only [mem_image]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨z - (Fin.cons a fun i => b i - a : Pt d), ⟨?_, fun i => ?_⟩, by abel⟩
    · simp only [mem_Ico, Pi.sub_apply, Fin.cons_zero] at h0 ⊢
      constructor <;> linarith [h0.1, h0.2]
    · have := h1 i
      simp only [mem_Ico, Pi.sub_apply, Fin.cons_zero, Fin.cons_succ] at this ⊢
      constructor <;> linarith [this.1, this.2]
  · rintro ⟨v, ⟨h0, h1⟩, rfl⟩
    refine ⟨?_, fun i => ?_⟩
    · simp only [mem_Ico, Pi.add_apply, Fin.cons_zero] at h0 ⊢
      constructor <;> linarith [h0.1, h0.2]
    · have := h1 i
      simp only [mem_Ico, Pi.add_apply, Fin.cons_zero, Fin.cons_succ] at this ⊢
      constructor <;> linarith [this.1, this.2]

/-! ### Causal vectors -/

lemma lower_split_add (v w : Pt d) : split (v + w) = split v + split w := by ext <;> simp [split]

lemma lower_causal_abs {v : Pt d} (h : Causal (split v)) (i : Fin d) : |v i.succ| ≤ v 0 :=
  (by simpa [split] using PiLp.norm_apply_le (split v).2 i : |v i.succ| ≤ ‖(split v).2‖).trans h

lemma lower_causal_nonneg {v : Pt d} (h : Causal (split v)) : 0 ≤ v 0 := (norm_nonneg _).trans h

lemma lower_causal_add {v : Pt d} (h : Causal (split v)) (i : Fin d) :
    0 ≤ v 0 + v i.succ ∧ v 0 + v i.succ ≤ 2 * v 0 := by
  have := abs_le.1 (lower_causal_abs h i)
  constructor <;> linarith [this.1, this.2]

/-- Bounds for the differential of `u`. -/
structure LowerBounds (u : Pt d → ℝ) (m M : ℝ) : Prop where
  pos : 0 < m
  gap : ∀ x ∈ slab d, ‖(grad u x).2‖ + m ≤ (grad u x).1
  upper : ∀ x ∈ slab d, (grad u x).1 ≤ M

lemma lower_exists_bounds {ρ u : Pt d → ℝ} (hu : IsTemporalSolution ρ u) :
    ∃ m M, LowerBounds u m M := by
  have h0 : (0 : Pt d) ∈ box d := left_mem_Icc.2 zero_le_one
  have hg := (continuousOn_grad hu.smooth).mono box_subset_slab
  have hc : ContinuousOn (fun x => (grad u x).1 - ‖(grad u x).2‖) (box d) :=
    (continuous_fst.sub continuous_snd.norm).comp_continuousOn hg
  obtain ⟨a, ha, hmin⟩ := isCompact_box.exists_isMinOn ⟨0, h0⟩ hc
  obtain ⟨m', M, hM⟩ := Leaves.exists_isTimeFunction hu
  refine ⟨_, M, sub_pos.2 (hu.timelike a (box_subset_slab ha)), fun x hx => ?_, hM.upper⟩
  obtain ⟨k, hk⟩ := exists_shift_mem_box hx
  have h1 : (grad u a).1 - ‖(grad u a).2‖ ≤
    (grad u (x + shift k)).1 - ‖(grad u (x + shift k)).2‖ := hmin hk
  rw [grad_periodic hu.periodic hx k] at h1
  linarith

lemma LowerBounds.timelike {u : Pt d → ℝ} {m M : ℝ} (h : LowerBounds u m M) {x : Pt d}
    (hx : x ∈ slab d) : Timelike (grad u x) := by
  have := h.gap x hx
  have := h.pos
  unfold Timelike; linarith

lemma LowerBounds.q_ge {u : Pt d → ℝ} {m M : ℝ} (h : LowerBounds u m M) {x : Pt d}
    (hx : x ∈ slab d) : m ^ 2 ≤ q (grad u x) := by
  have h1 := h.gap x hx
  have h2 := h.pos
  have h3 := norm_nonneg (grad u x).2
  unfold q; nlinarith

lemma LowerBounds.pair_ge {u : Pt d → ℝ} {m M : ℝ} (h : LowerBounds u m M) {x v : Pt d}
    (hx : x ∈ slab d) (hv : Causal (split v)) : m * v 0 ≤ pair (grad u x) (split v) := by
  have h1 := h.gap x hx
  have h2 := h.pos
  have h3 := norm_nonneg (grad u x).2
  have h4 := (abs_le.1 (abs_real_inner_le_norm (grad u x).2 (split v).2)).1
  have h5 : ‖(split v).2‖ ≤ v 0 := hv
  have h6 := norm_nonneg (split v).2
  have h7 : (split v).1 = v 0 := rfl
  unfold pair
  rw [h7]
  nlinarith [mul_le_mul_of_nonneg_left h5 h3, mul_le_mul_of_nonneg_right h1 (h6.trans h5)]

/-- Along a causal vector, `u` grows by at least `m` times the time. -/
lemma LowerBounds.growth {u : Pt d → ℝ} {m M : ℝ} (h : LowerBounds u m M)
    (hu : ContDiffOn ℝ 1 u (slab d)) {x y : Pt d} (hx : x ∈ slab d) (hy : y ∈ slab d)
    (hxy : CausalLE x y) : m * (y 0 - x 0) ≤ u y - u x := by
  let l : ℝ → Pt d := fun s => x + s • (y - x)
  have hlm : MapsTo l (Icc 0 1) (slab d) := fun s hs => by
    have h := convex_slab hx hy (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s) hs.1 (by ring)
    have : l s = (1 - s) • x + s • y := by simp only [l]; module
    rwa [this]
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (u ∘ l)
      (fderivWithin ℝ u (slab d) (l s) (y - x)) (Icc 0 1) s := by
    intro s hs
    have h1 : HasDerivWithinAt l (y - x) (Icc 0 1) s := by
      have := (((hasDerivAt_id s).smul_const (y - x)).const_add x).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1)
      rwa [one_smul] at this
    exact (hu.differentiableOn one_ne_zero (l s)
      (hlm hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s h1 hlm
  have h2 := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv (f := u ∘ l)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => ((hd s (interior_subset hs)).mono interior_subset).differentiableWithinAt)
    (C := m * (y 0 - x 0)) (fun s hs => by
      rw [((hd s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.1 hs)).deriv,
        fderivWithin_eq_pair]
      exact h.pair_ge (hlm (interior_subset hs)) hxy)
    0 (by simp) 1 (by simp) zero_le_one
  simpa [l] using h2

/-- Uniform affine approximation of `u`. -/
lemma lower_affine {u : Pt d → ℝ} (hu : ContDiffOn ℝ 1 u (slab d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ box d, ∀ z ∈ box d, ‖z - x‖ < δ →
      |u z - u x - pair (grad u x) (split (z - x))| ≤ ε * ‖z - x‖ := by
  have hc : ContinuousOn (fderivWithin ℝ u (slab d)) (box d) :=
    (hu.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).mono box_subset_slab
  have h1 := isCompact_box.uniformContinuousOn_of_continuous hc
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 ε hε
  refine ⟨δ, hδ, fun x hx z hz hxz => ?_⟩
  have h3 : Convex ℝ (box d ∩ Metric.ball x δ) := (convex_Icc _ _).inter (convex_ball _ _)
  have := h3.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := u)
    (f' := fderivWithin ℝ u (slab d)) (φ := fderivWithin ℝ u (slab d) x) (C := ε)
    (fun y (hy : y ∈ box d ∩ Metric.ball x δ) => ((hu.differentiableOn one_ne_zero y
      (box_subset_slab hy.1)).hasFDerivWithinAt).mono (inter_subset_left.trans box_subset_slab))
    (fun y (hy : y ∈ box d ∩ Metric.ball x δ) => by
      rw [← dist_eq_norm]; exact (h2 y hy.1 x hx hy.2).le)
    ⟨hx, Metric.mem_ball_self hδ⟩ ⟨hz, by rwa [Metric.mem_ball, dist_eq_norm]⟩
  rwa [fderivWithin_eq_pair, Real.norm_eq_abs] at this

/-- Uniform approximation of a continuous function on the box. -/
lemma lower_unif {f : Pt d → ℝ} (hf : ContinuousOn f (slab d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ box d, ∀ z ∈ box d, ‖z - x‖ < δ → |f z - f x| < ε := by
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_box.uniformContinuousOn_of_continuous (hf.mono box_subset_slab)) ε hε
  exact ⟨δ, hδ, fun x hx z hz h => by
    rw [← Real.dist_eq]; exact h2 z hz x hx (by rwa [dist_eq_norm])⟩

/-- Euclidean components are bounded by the sup norm. -/
lemma lower_norm_split_le (v : Pt d) : ‖(split v).2‖ ≤ (d + 1) * ‖v‖ := by
  have h : ‖(split v).2‖ ≤ ∑ i : Fin d, |v i.succ| := by
    have := EuclideanSpace.norm_eq (split v).2
    rw [this, Real.sqrt_le_left (by positivity)]
    simpa [split] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i : Fin d => |v i.succ|) (fun i _ => abs_nonneg _)
  refine h.trans ((Finset.sum_le_card_nsmul _ _ ‖v‖ fun i _ => norm_le_pi_norm v i.succ).trans ?_)
  simp; nlinarith [norm_nonneg v]

/-! ### Expected log-volumes -/

/-- The mean log-volume of the points of the sample that fall in `P`. -/
noncomputable def lowerE {d : ℕ} (ν : Measure (Pt d)) (N : ℕ) (P : Set (Pt d)) : ℝ :=
  ∫ x : Fin N → Pt d, lvolOn (rel (minkR d) x) {i | x i ∈ P} 0 1 ∂(Measure.pi fun _ => ν)

/-- A boosted and dilated tile. -/
def lowerBTile (φ : Pt d ≃L[ℝ] Pt d) (l a : ℝ) (b : Fin d → ℝ) (τ K : ℝ) : Set (Pt d) :=
  {z | l⁻¹ • φ.symm z ∈ lowerTile a b τ K}

lemma lowerBTile_measurable (φ : Pt d ≃L[ℝ] Pt d) (l a : ℝ) (b : Fin d → ℝ) (τ K : ℝ) :
    MeasurableSet (lowerBTile φ l a b τ K) :=
  (φ.symm.continuous.const_smul l⁻¹).measurable (lowerTile_measurable a b τ K)

/-- The boost followed by the dilation. -/
noncomputable def lowerDil (φ : Pt d ≃L[ℝ] Pt d) {l : ℝ} (hl : 0 < l) : Pt d ≃L[ℝ] Pt d :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 l hl.ne')).trans φ

lemma lowerDil_apply (φ : Pt d ≃L[ℝ] Pt d) {l : ℝ} (hl : 0 < l) (v : Pt d) :
    lowerDil φ hl v = φ (l • v) := rfl

lemma lowerBTile_eq_image (φ : Pt d ≃L[ℝ] Pt d) {l : ℝ} (hl : 0 < l) (a : ℝ) (b : Fin d → ℝ)
    (τ K : ℝ) : lowerBTile φ l a b τ K = φ '' (l • lowerTile a b τ K) := by
  ext z
  rw [φ.image_eq_preimage_symm, mem_preimage, mem_smul_set_iff_inv_smul_mem₀ hl.ne']
  rfl

lemma lowerBTile_eq_image' (φ : Pt d ≃L[ℝ] Pt d) {l : ℝ} (hl : 0 < l) (a : ℝ) (b : Fin d → ℝ)
    (τ K : ℝ) : ∃ z : Pt d,
      lowerBTile φ l a b τ K = (fun v => z + lowerDil φ hl v) '' tile d τ K := by
  refine ⟨lowerDil φ hl (Fin.cons a fun i => b i - a : Pt d), ?_⟩
  rw [lowerBTile_eq_image φ hl, lowerTile_eq_image, ← image_smul, image_image, image_image]
  simp [lowerDil_apply, smul_add]

lemma lowerBTile_volume {φ : Pt d ≃L[ℝ] Pt d} (hφ : ∀ S, volume (φ '' S) = volume S) {l : ℝ}
    (hl : 0 < l) (a : ℝ) (b : Fin d → ℝ) (τ K : ℝ) : volume (lowerBTile φ l a b τ K) =
      ENNReal.ofReal (l ^ (d + 1)) * (ENNReal.ofReal τ * ENNReal.ofReal K ^ d) := by
  rw [lowerBTile_eq_image φ hl, hφ, Measure.addHaar_smul, lowerTile_volume]
  simp [abs_of_pos hl]

lemma lowerBTile_volume_real {φ : Pt d ≃L[ℝ] Pt d} (hφ : ∀ S, volume (φ '' S) = volume S) {l : ℝ}
    (hl : 0 < l) (a : ℝ) (b : Fin d → ℝ) {τ K : ℝ} (hτ : 0 ≤ τ) (hK : 0 ≤ K) :
    volume.real (lowerBTile φ l a b τ K) = l ^ (d + 1) * (τ * K ^ d) := by
  rw [measureReal_def, lowerBTile_volume hφ hl]
  simp [ENNReal.toReal_mul, hτ, hK, hl.le]

/-- **One tile.** -/
lemma lowerE_tile (ν : Measure (Pt d)) [IsProbabilityMeasure ν] {φ : Pt d ≃L[ℝ] Pt d}
    (hφ : ∀ S, volume (φ '' S) = volume S)
    (hφc : ∀ v, Causal (split (φ v)) ↔ Causal (split v)) {l : ℝ} (hl : 0 < l) {a : ℝ}
    {b : Fin d → ℝ} {τ K : ℝ} (hτ : 0 < τ) (hK : 0 < K) {P : Set (Pt d)} (hP : MeasurableSet P)
    {N : ℕ} {R : ℝ} (hR : 0 ≤ R) (hR1 : N * R * l ^ (d + 1) = 1)
    (h : ν.restrict P ≤ ENNReal.ofReal (R * Real.exp (-ν.real P)) •
      volume.restrict (lowerBTile φ l a b τ K)) :
    -lowerE ν N P ≤ Real.exp (τ * K ^ d - N * ν.real P) *
      -poi (τ * K ^ d) (meanLog (tile d τ K)) := by
  have hv := lowerBTile_volume_real hφ hl a b hτ.le hK.le
  have hv0 : volume (lowerBTile φ l a b τ K) ≠ 0 := by
    rw [lowerBTile_volume hφ hl]; positivity
  have hv1 : volume (lowerBTile φ l a b τ K) ≠ ∞ := by
    rw [lowerBTile_volume hφ hl]; finiteness
  have h1 := neg_lvolOn_le_poi ν hP (lowerBTile_measurable φ l a b τ K) hv0 hv1
    (Λ := R * Real.exp (-ν.real P)) (by positivity) h N (μ := τ * K ^ d) (by
      rw [hv]
      have : Real.exp (-ν.real P) * Real.exp (ν.real P) = 1 := by rw [← Real.exp_add]; simp
      linear_combination (-(τ * K ^ d)) * hR1 -
        (N * R * l ^ (d + 1) * (τ * K ^ d)) * this)
  obtain ⟨z, hz⟩ := lowerBTile_eq_image' φ hl a b τ K
  have ht : MeasurableSet (tile d τ K) := by
    have := lowerTile_measurable (d := d) 0 0 τ K
    simpa [lowerTile, tile] using this
  have h2 : meanLog (lowerBTile φ l a b τ K) = meanLog (tile d τ K) := by
    funext n
    rw [hz]
    refine meanLog_image (lowerDil φ hl) (fun v => ?_) z ht n
    rw [lowerDil_apply, hφc, split_smul]
    simp only [Causal, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hl,
      smul_eq_mul]
    exact mul_le_mul_iff_right₀ hl
  rwa [h2] at h1

lemma lowerE_empty (ν : Measure (Pt d)) (N : ℕ) : lowerE ν N ∅ = 0 := by
  unfold lowerE
  rw [show (fun x : Fin N → Pt d => lvolOn (rel (minkR d) x) {i | x i ∈ (∅ : Set (Pt d))} 0 1) =
    fun _ => 0 from ?_, integral_zero]
  funext x
  have h := neg_log_factorial_le (r := rel (minkR d) x) {i | x i ∈ (∅ : Set (Pt d))}
  have h2 : {i | x i ∈ (∅ : Set (Pt d))} = (∅ : Set (Fin N)) := by ext; simp
  rw [h2] at h ⊢
  exact le_antisymm h.2 (by simpa using h.1)

/-- The index of a point: its level, and its position with respect to the boosted cuts. -/
noncomputable def lowerIdx (u : Pt d → ℝ) (φ : Pt d ≃L[ℝ] Pt d) (l h K : ℝ) (o : Fin d → ℝ)
    (z : Pt d) : ℤ × (Fin d → ℤ) :=
  (⌊u z / h⌋, fun i => ⌊((l⁻¹ • φ.symm z) 0 + (l⁻¹ • φ.symm z) i.succ - o i) / K⌋)

lemma lower_floor_iff {x a h : ℝ} (hh : 0 < h) {k : ℤ} :
    ⌊(x - a) / h⌋ = k ↔ x ∈ Ico (a + k * h) (a + k * h + h) := by
  rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh, mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma lower_exp_aux {μ x : ℝ} (hx : 0 ≤ x) (hxμ : x ≤ μ) :
    Real.exp x * μ ≤ μ + x * (μ * Real.exp μ) := by
  have h1 : Real.exp x ≤ 1 + x * Real.exp x := by
    have := Real.add_one_le_exp (-x)
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  have h3 := Real.exp_le_exp.2 hxμ
  have h4 : 0 ≤ μ := hx.trans hxμ
  calc _ ≤ (1 + x * Real.exp μ) * μ := by
        refine mul_le_mul_of_nonneg_right (h1.trans ?_) h4
        nlinarith
    _ = _ := by ring

/-- The hypotheses on a cell: a boost adapted to the covector `p`. -/
structure LowerBoost (p : ℝ × EuclideanSpace ℝ (Fin d)) (φ : Pt d ≃L[ℝ] Pt d) (C : ℝ) : Prop where
  time : Timelike p
  causal : ∀ v, Causal (split (φ v)) ↔ Causal (split v)
  pair_eq : ∀ v, pair p (split (φ v)) = len p * v 0
  vol : ∀ S, volume (φ '' S) = volume S
  bound : ∀ v, ‖φ v‖ ≤ C * ‖v‖

lemma LowerBoost.bound_nonneg {p : ℝ × EuclideanSpace ℝ (Fin d)} {φ : Pt d ≃L[ℝ] Pt d} {C : ℝ}
    (h : LowerBoost p φ C) : 0 ≤ C := by
  by_contra hC0
  have h1 := (norm_nonneg _).trans (h.bound (Pi.single 0 1))
  have h2 : (0 : ℝ) < ‖(Pi.single 0 1 : Pt d)‖ := by simp [Pi.norm_single]
  nlinarith

/-- **One cell.** -/
lemma lowerE_cell (ν : Measure (Pt d)) [IsProbabilityMeasure ν] {u : Pt d → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} {φ : Pt d ≃L[ℝ] Pt d} {C : ℝ} (hφ : LowerBoost p φ C)
    {l h K ε c L e A : ℝ} {B : Fin d → ℝ} (hl : 0 < l) (hh : 0 < h) (hK : 0 < K) (hε : 0 < ε)
    (o : Fin d → ℝ) {τ : ℝ} (hτ : τ = (1 + ε) * h / (l * len p)) {S : Set (Pt d)}
    (hu : ∀ z ∈ S, |u z - c - pair p (split z)| ≤ ε * h / 2)
    (hS : S ⊆ lowerTile A B L L) (hL : 0 ≤ L) (he : l * (C * (K + τ)) ≤ e)
    {N : ℕ} {R R' : ℝ} (hR : 0 ≤ R) (hR0 : 0 ≤ R') (hR1 : N * R * l ^ (d + 1) = 1)
    (hR' : R' * Real.exp (τ * K ^ d / N) ≤ R)
    (hν : ν.restrict S ≤ ENNReal.ofReal R' • volume)
    {G : ℝ} (hG0 : 0 ≤ G) (hG : -poi (τ * K ^ d) (meanLog (tile d τ K)) ≤ τ * K ^ d * G)
    (I : Finset (ℤ × (Fin d → ℤ))) (hI : ∀ z ∈ S, lowerIdx u φ l h K o z ∈ I)
    (hm : ∀ v, MeasurableSet (S ∩ lowerIdx u φ l h K o ⁻¹' {v})) :
    0 ≤ N * R * (1 + ε) * (L + 4 * e) ^ (d + 1) - N * ν.real S ∧
    -∑ v ∈ I, lowerE ν N (S ∩ lowerIdx u φ l h K o ⁻¹' {v}) ≤
      G * (N * ν.real S + (1 + τ * K ^ d * Real.exp (τ * K ^ d)) *
        (N * R * (1 + ε) * (L + 4 * e) ^ (d + 1) - N * ν.real S)) := by
  classical
  have hC0 := hφ.bound_nonneg
  have hp := len_pos hφ.time
  have hlp : 0 < l * len p := mul_pos hl hp
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp at hR1
    · exact_mod_cast h0
  set μ := τ * K ^ d with hμ
  have hμ0 : 0 < μ := by positivity
  have hRl : R * l ^ (d + 1) = 1 / N := by field_simp; linarith
  set P : ℤ × (Fin d → ℤ) → Set (Pt d) := fun v => S ∩ lowerIdx u φ l h K o ⁻¹' {v} with hP
  -- first coordinate in the boosted frame
  have hw0 : ∀ z : Pt d, (l⁻¹ • φ.symm z) 0 * (l * len p) = pair p (split z) := fun z => by
    have := hφ.pair_eq (φ.symm z)
    rw [φ.apply_symm_apply] at this
    rw [this, Pi.smul_apply, smul_eq_mul]; field_simp
  have hidx : ∀ v z, lowerIdx u φ l h K o z = v → u z ∈ Ico (v.1 * h) (v.1 * h + h) ∧
      ∀ i, (l⁻¹ • φ.symm z) 0 + (l⁻¹ • φ.symm z) i.succ ∈
        Ico (o i + v.2 i * K) (o i + v.2 i * K + K) := by
    rintro v z rfl
    refine ⟨?_, fun i => (lower_floor_iff hK).1 rfl⟩
    have := (lower_floor_iff (x := u z) (a := 0) hh (k := ⌊u z / h⌋)).1 (by simp)
    rw [zero_add] at this
    exact this
  -- the big tiles
  let b : ℤ × (Fin d → ℤ) → Fin d → ℝ := fun v i => o i + v.2 i * K
  have hbig : ∀ v, P v ⊆ lowerBTile φ l ((v.1 * h - ε * h / 2 - c) / (l * len p)) (b v) τ K := by
    rintro v z ⟨hz, hzv⟩
    obtain ⟨h1, h2⟩ := hidx v z hzv
    refine ⟨?_, h2⟩
    have h3 := abs_le.1 (hu z hz)
    rw [← hw0 z] at h3
    rw [mem_Ico, div_le_iff₀ hlp, hτ, ← add_div, lt_div_iff₀ hlp]
    constructor <;> nlinarith [h1.1, h1.2, h3.1, h3.2]
  -- the exact tiles
  let P₀ : ℤ × (Fin d → ℤ) → Set (Pt d) := fun v =>
    lowerBTile φ l ((v.1 * h - c) / (l * len p)) (b v) (h / (l * len p)) K
  have hP₀v : ∀ v, volume (P₀ v) = ENNReal.ofReal (l ^ (d + 1) * (μ / (1 + ε))) := fun v => by
    have hv := lowerBTile_volume_real hφ.vol hl ((v.1 * h - c) / (l * len p)) (b v)
      (τ := h / (l * len p)) (K := K) (by positivity) hK.le
    have hv1 : volume (P₀ v) ≠ ∞ := by
      simp only [P₀]; rw [lowerBTile_volume hφ.vol hl]; finiteness
    rw [← ENNReal.ofReal_toReal hv1]
    congr 1
    refine Eq.trans hv ?_
    rw [hμ, hτ]; field_simp
  have hdisj : ∀ v v', v ≠ v' → Disjoint (P₀ v) (P₀ v') := by
    intro v v' hne
    rw [Set.disjoint_left]
    rintro z ⟨h1, h2⟩ ⟨h3, h4⟩
    refine hne (Prod.ext ?_ (funext fun i => ?_))
    · have h5 : ∀ w : ℤ × (Fin d → ℤ), (l⁻¹ • φ.symm z) 0 ∈ Ico ((w.1 * h - c) / (l * len p))
          ((w.1 * h - c) / (l * len p) + h / (l * len p)) →
          ⌊(pair p (split z) - (-c)) / h⌋ = w.1 := by
        intro w hw
        rw [mem_Ico, div_le_iff₀ hlp, ← add_div, lt_div_iff₀ hlp, hw0] at hw
        rw [lower_floor_iff hh]
        constructor <;> linarith [hw.1, hw.2]
      rw [← h5 v h1, ← h5 v' h3]
    · rw [← (lower_floor_iff hK).2 (h2 i), ← (lower_floor_iff hK).2 (h4 i)]
  have hC : ∀ v, (P v).Nonempty → P₀ v ⊆
      lowerTile (A - 2 * e) (fun i => B i - 2 * e) (L + 4 * e) (L + 4 * e) := by
    rintro v ⟨z, hz⟩ z' hz'
    have hzS := hS hz.1
    obtain ⟨h1, h2⟩ := hbig v hz
    obtain ⟨h3, h4⟩ := hz'
    set w := l⁻¹ • φ.symm z with hw
    set w' := l⁻¹ • φ.symm z' with hw'
    have hτh : h / (l * len p) ≤ τ := by
      rw [hτ]; exact div_le_div_of_nonneg_right (by nlinarith) hlp.le
    have hah : (v.1 * h - c) / (l * len p) =
        (v.1 * h - ε * h / 2 - c) / (l * len p) + ε * h / 2 / (l * len p) := by ring
    have hτe : τ = h / (l * len p) + 2 * (ε * h / 2 / (l * len p)) := by rw [hτ]; ring
    have hεp : 0 < ε * h / 2 / (l * len p) := by positivity
    have h5 : |w' 0 - w 0| ≤ τ := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
    have h6 : ‖w' - w‖ ≤ K + τ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [Real.norm_eq_abs, Pi.sub_apply]
      refine Fin.cases (by linarith) (fun i => ?_) j
      have h7 := h2 i
      have h8 := h4 i
      rw [abs_le] at h5 ⊢
      constructor <;> linarith [h7.1, h7.2, h8.1, h8.2, h5.1, h5.2]
    have h7 : z' - z = l • φ (w' - w) := by
      rw [hw, hw', ← smul_sub, ← map_sub, map_smul, φ.apply_symm_apply, smul_smul,
        mul_inv_cancel₀ hl.ne', one_smul]
    have h8 : ‖z' - z‖ ≤ e := by
      rw [h7, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
      refine le_trans (mul_le_mul_of_nonneg_left ((hφ.bound _).trans ?_) hl.le) he
      exact mul_le_mul_of_nonneg_left h6 hC0
    have h9 : ∀ j, |z' j - z j| ≤ e := fun j =>
      (by simpa using norm_le_pi_norm (z' - z) j : |z' j - z j| ≤ ‖z' - z‖).trans h8
    obtain ⟨hA, hB⟩ := hzS
    have h10 := abs_le.1 (h9 0)
    refine ⟨?_, fun i => ?_⟩
    · constructor <;> linarith [hA.1, hA.2, h10.1, h10.2]
    · have h11 := abs_le.1 (h9 i.succ)
      have := hB i
      constructor <;> linarith [this.1, this.2, h10.1, h10.2, h11.1, h11.2]
  set J := I.filter fun v => (P v).Nonempty with hJ
  -- number of tiles
  have hcard : (J.card : ℝ) * μ ≤ N * R * (1 + ε) * (L + 4 * e) ^ (d + 1) := by
    rcases J.eq_empty_or_nonempty with hJe | ⟨v₀, hv₀⟩
    · rw [hJe]
      have he0 : 0 ≤ L + 4 * e := by
        by_contra hcon
        have : 0 ≤ l * (C * (K + τ)) := by positivity
        linarith
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
    have hne : (P v₀).Nonempty := (Finset.mem_filter.1 hv₀).2
    have hLe : 0 ≤ L + 4 * e := by
      have : 0 ≤ l * (C * (K + τ)) := by positivity
      linarith
    have h1 : volume (⋃ v ∈ J, P₀ v) ≤
        volume (lowerTile (A - 2 * e) (fun i => B i - 2 * e) (L + 4 * e) (L + 4 * e)) :=
      measure_mono (iUnion₂_subset fun v hv => hC v (Finset.mem_filter.1 hv).2)
    rw [measure_biUnion_finset (fun v _ v' _ hvv => hdisj v v' hvv)
      (fun v _ => lowerBTile_measurable _ _ _ _ _ _), lowerTile_volume] at h1
    simp only [hP₀v, Finset.sum_const, nsmul_eq_mul] at h1
    rw [← ENNReal.ofReal_pow hLe, ← ENNReal.ofReal_mul hLe, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 : (J.card : ℝ) * μ = N * R * (1 + ε) * (J.card * (l ^ (d + 1) * (μ / (1 + ε)))) := by
      have h3 : (1 + ε) * (μ / (1 + ε)) = μ := by field_simp
      linear_combination (-(J.card * μ)) * hR1 - N * R * l ^ (d + 1) * J.card * h3
    rw [h2]
    refine mul_le_mul_of_nonneg_left (h1.trans_eq (pow_succ' _ _).symm) (by positivity)
  -- the measure of the pieces
  have hνv : ∀ v, N * ν.real (P v) ≤ μ := by
    intro v
    have h1 : ν (P v) ≤ ENNReal.ofReal R' * ENNReal.ofReal (l ^ (d + 1) * μ) := by
      calc ν (P v) = ν.restrict S (P v) := by
            rw [Measure.restrict_apply (hm v), inter_eq_left.2 inter_subset_left]
        _ ≤ (ENNReal.ofReal R' • volume) (P v) := hν _
        _ = ENNReal.ofReal R' * volume (P v) := rfl
        _ ≤ _ := by
            refine mul_le_mul_right ((measure_mono (hbig v)).trans_eq ?_) _
            rw [lowerBTile_volume hφ.vol hl, ENNReal.ofReal_mul (by positivity), hμ,
              ENNReal.ofReal_mul hτ0.le, ENNReal.ofReal_pow hK.le]
    have h2 : ν.real (P v) ≤ R' * (l ^ (d + 1) * μ) := by
      rw [← ENNReal.ofReal_mul hR0] at h1
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    have h3 : R' ≤ R := by
      refine le_trans ?_ hR'
      exact le_mul_of_one_le_right hR0 (Real.one_le_exp (by positivity))
    calc N * ν.real (P v) ≤ N * (R * (l ^ (d + 1) * μ)) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) hN.le
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = μ := by linear_combination μ * hR1
  have hE : ∀ v, -lowerE ν N (P v) ≤
      (μ + (μ - N * ν.real (P v)) * (μ * Real.exp μ)) * G := by
    intro v
    have h1 := lowerE_tile ν hφ.vol hφ.causal hl (a := (v.1 * h - ε * h / 2 - c) / (l * len p))
      (b := b v) hτ0 hK (hm v) hR hR1 (by
        refine Measure.le_iff.2 fun s hs => ?_
        rw [Measure.restrict_apply hs, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
        calc ν (s ∩ P v) = ν.restrict S (s ∩ P v) := by
              rw [Measure.restrict_apply (hs.inter (hm v)),
                inter_eq_left.2 (inter_subset_right.trans inter_subset_left)]
          _ ≤ (ENNReal.ofReal R' • volume) (s ∩ P v) := hν _
          _ = ENNReal.ofReal R' * volume (s ∩ P v) := rfl
          _ ≤ _ := by
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
                (measure_mono (inter_subset_inter_right _ (hbig v)))
              have h3 : ν.real (P v) ≤ μ / N := by
                rw [le_div_iff₀ hN, mul_comm]; exact hνv v
              calc R' = R' * Real.exp (μ / N) * Real.exp (-(μ / N)) := by
                    rw [mul_assoc, ← Real.exp_add]; simp
                _ ≤ R * Real.exp (-ν.real (P v)) :=
                    mul_le_mul hR' (Real.exp_le_exp.2 (neg_le_neg h3)) (Real.exp_pos _).le hR)
    refine h1.trans ?_
    calc _ ≤ Real.exp (μ - N * ν.real (P v)) * (μ * G) :=
          mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le
      _ = Real.exp (μ - N * ν.real (P v)) * μ * G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (lower_exp_aux (sub_nonneg.2 (hνv v))
          (sub_le_self _ (by positivity))) hG0
  have hsum : ∑ v ∈ J, ν.real (P v) = ν.real S := by
    rw [← measureReal_biUnion_finset (fun v _ v' _ hvv => ?_) (fun v _ => hm v)]
    · congr 1
      ext z
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨v, _, hz⟩; exact hz.1
      · intro hz
        exact ⟨_, Finset.mem_filter.2 ⟨hI z hz, z, hz, rfl⟩, hz, rfl⟩
    · rw [Function.onFun, Set.disjoint_left]
      rintro z ⟨_, h1⟩ ⟨_, h2⟩
      exact hvv (h1.symm.trans h2)
  have hzero : ∑ v ∈ I, lowerE ν N (P v) = ∑ v ∈ J, lowerE ν N (P v) := by
    rw [hJ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · rfl
    · rw [not_nonempty_iff_eq_empty.1 hv, lowerE_empty]
  have hW : N * ν.real S ≤ J.card * μ := by
    rw [← hsum, Finset.mul_sum, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun v _ => hνv v
  refine ⟨by linarith, ?_⟩
  change -∑ v ∈ I, lowerE ν N (P v) ≤ _
  rw [hzero, ← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum fun v _ => hE v).trans ?_
  clear_value μ
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hG0
  have hX : 0 ≤ 1 + μ * Real.exp μ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hcard hX]

/-! ### Integrals over a sample -/

lemma lower_lvolOn_bounds {N : ℕ} (r : Fin N → Fin N → Prop) [IsStrictOrder (Fin N) r]
    (s : Set (Fin N)) : |lvolOn r s 0 1| ≤ N * Real.log (N + 2) := by
  have h := (lvolOn_mem (r := r) one_pos le_rfl le_rfl (admissible_unit s)
    (fun i _ => by simp)).2
  rw [div_one, Real.log_one, mul_zero] at h
  rw [abs_le]
  exact ⟨h.1, h.2.trans (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith)))⟩

lemma lower_integrable_lvolOn (ν : Measure (Pt d)) [IsProbabilityMeasure ν] (N : ℕ)
    {R : Set (Pt d × Pt d)} (hR : MeasurableSet R)
    (hR' : ∀ x : Fin N → Pt d, IsStrictOrder (Fin N) (rel R x)) {P : Set (Pt d)}
    (hP : MeasurableSet P) : Integrable (fun x : Fin N → Pt d => lvolOn (rel R x) {i | x i ∈ P} 0 1)
      (Measure.pi fun _ => ν) := by
  have h1 := measurable_lvolOn hR hP (φ₀ := fun _ => 0) (φ₁ := fun _ => 1)
    measurable_const measurable_const N
  refine Integrable.of_bound (C := N * Real.log (N + 2)) h1.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact lower_lvolOn_bounds _ _

open Classical in
/-- The number of points of the sample in `P`. -/
noncomputable def lowerCnt {N : ℕ} (P : Set (Pt d)) (x : Fin N → Pt d) : ℝ :=
  (Finset.card {i | x i ∈ P} : ℝ)

lemma lowerCnt_eq {N : ℕ} (P : Set (Pt d)) (x : Fin N → Pt d) :
    lowerCnt P x = ∑ i, P.indicator (fun _ => (1 : ℝ)) (x i) := by
  classical
  simp [lowerCnt, Set.indicator_apply, Finset.sum_boole]

lemma lower_integrable_ind (ν : Measure (Pt d)) [IsProbabilityMeasure ν] {N : ℕ} {P : Set (Pt d)}
    (hP : MeasurableSet P) (i : Fin N) : Integrable (fun x : Fin N → Pt d =>
      P.indicator (fun _ => (1 : ℝ)) (x i)) (Measure.pi fun _ => ν) :=
  (measurePreserving_eval (fun _ : Fin N => ν) i).integrable_comp_of_integrable
    ((integrable_const (1 : ℝ)).indicator hP)

lemma lowerCnt_integrable (ν : Measure (Pt d)) [IsProbabilityMeasure ν] {N : ℕ} {P : Set (Pt d)}
    (hP : MeasurableSet P) : Integrable (fun x : Fin N → Pt d => lowerCnt P x)
      (Measure.pi fun _ => ν) := by
  simp only [lowerCnt_eq]
  exact integrable_finsetSum _ fun i _ => lower_integrable_ind ν hP i

lemma lowerCnt_integral (ν : Measure (Pt d)) [IsProbabilityMeasure ν] {N : ℕ} {P : Set (Pt d)}
    (hP : MeasurableSet P) :
    ∫ x : Fin N → Pt d, lowerCnt P x ∂(Measure.pi fun _ => ν) = N * ν.real P := by
  simp only [lowerCnt_eq]
  rw [integral_finsetSum _ fun i _ => lower_integrable_ind ν hP i]
  have : ∀ i : Fin N, ∫ x : Fin N → Pt d, P.indicator (fun _ => (1 : ℝ)) (x i)
      ∂(Measure.pi fun _ => ν) = ν.real P := fun i => by
    have h := (measurePreserving_eval (fun _ : Fin N => ν) i).map_eq
    rw [← integral_indicator_one hP]
    conv_rhs => rw [← h]
    rw [integral_map (measurable_pi_apply i).aemeasurable
      ((measurable_const.indicator hP).aestronglyMeasurable)]
    rfl
  simp [this]

/-! ### Removal of points, levels, passage from the torus to Minkowski space -/

lemma lower_remove {n : ℕ} (r : Fin n → Fin n → Prop) [IsStrictOrder (Fin n) r] (s : Set (Fin n))
    (F : Finset (Fin n)) :
    lvolOn r s 0 1 - Real.log n * F.card ≤ lvolOn r (s ∪ F) 0 1 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.coe_insert, union_insert]
    have hn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    push_cast
    by_cases h : i ∈ s ∪ F
    · rw [insert_eq_of_mem h]; linarith
    · linarith [(lvolOn_insert_unit (r := r) h).1]

lemma lower_lvolOn_congr {n : ℕ} {r r' : Fin n → Fin n → Prop} {s : Set (Fin n)}
    (h : ∀ i ∈ s, ∀ j ∈ s, (r i j ↔ r' i j)) (a b : Fin n → ℝ) :
    lvolOn r s a b = lvolOn r' s a b := by
  unfold lvolOn
  have : (fun i j => i ∈ s ∧ j ∈ s ∧ r i j) = fun i j => i ∈ s ∧ j ∈ s ∧ r' i j := by
    funext i j
    exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (h i h1 j h2).1 h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (h i h1 j h2).2 h3⟩⟩
  rw [this]

/-- The part of the box away from the seams. -/
def lowerCore (d : ℕ) (w : ℝ) : Set (Pt d) :=
  {z | z ∈ box d ∧ ∀ i : Fin d, z i.succ ∈ Ioo w (1 - w)}

lemma lowerCore_measurable (d : ℕ) (w : ℝ) : MeasurableSet (lowerCore d w) := by
  have : lowerCore d w = box d ∩ ⋂ i : Fin d, (fun z : Pt d => z i.succ) ⁻¹' Ioo w (1 - w) := by
    ext z; simp [lowerCore]
  rw [this]
  exact measurableSet_box.inter
    (MeasurableSet.iInter fun i => (measurable_pi_apply i.succ) measurableSet_Ioo)

lemma lower_minkR_abs {x y : Pt d} (h : CausalLE x y) :
    0 ≤ y 0 - x 0 ∧ ∀ i : Fin d, |y i.succ - x i.succ| ≤ y 0 - x 0 :=
  ⟨lower_causal_nonneg h, fun i => lower_causal_abs h i⟩

lemma lower_torus_iff {u : Pt d → ℝ} {m M h w : ℝ} (hb : LowerBounds u m M)
    (hu : ContDiffOn ℝ 1 u (slab d)) (hper : Periodic u) (hw : h / m ≤ w) {x y : Pt d}
    (hx : x ∈ lowerCore d w) (hy : y ∈ lowerCore d w) (hxy : u y - u x < h) :
    (x, y) ∈ torusR d ↔ (x, y) ∈ minkR d := by
  have hm := hb.pos
  have hxs := box_subset_slab hx.1
  have hys := box_subset_slab hy.1
  have hzero : y + shift 0 = y := by
    funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [shift]
  have hzero' : x + shift 0 = x := by
    funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [shift]
  constructor
  · rintro ⟨⟨k, hk⟩, h2⟩
    have h3 := hb.growth hu hxs (shift_mem hys k) hk
    rw [hper y hys k] at h3
    have h4 : (y + shift k) 0 - x 0 < w :=
      lt_of_lt_of_le ((lt_div_iff₀ hm).2 (by linarith)) hw
    have hk0 : k = 0 := by
      funext i
      have h5 := abs_le.1 ((lower_minkR_abs hk).2 i)
      have h6 := hx.2 i
      have h7 := hy.2 i
      have h8 : (y + shift k) i.succ = y i.succ + k i := by simp [shift]
      rw [h8] at h5
      have h9 : (k i : ℝ) < 1 := by linarith [h5.2, h6.2, h7.1]
      have h10 : (-1 : ℝ) < k i := by linarith [h5.1, h6.1, h7.2]
      have h11 : k i < 1 := by exact_mod_cast h9
      have h12 : -1 < k i := by exact_mod_cast h10
      simp only [Pi.zero_apply]; omega
    subst hk0
    rw [hzero] at hk
    refine ⟨hk, fun hxy' => h2 ⟨0, ?_⟩⟩
    simp only at hxy'
    subst hxy'
    rwa [hzero]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨0, by rwa [hzero]⟩, ?_⟩
    rintro ⟨k, hk⟩
    have h3 := (lower_minkR_abs hk).1
    have h4 := lower_minkR_abs h1
    have h5 : (x + shift k) 0 = x 0 := by simp [shift]
    rw [h5] at h3
    refine h2 (funext fun j => ?_)
    refine Fin.cases ?_ (fun i => ?_) j
    · change x 0 = y 0; linarith [h4.1]
    · have h6 := abs_le.1 (h4.2 i)
      change x i.succ = y i.succ
      linarith [h6.1, h6.2, h4.1]

/-- **Levels and seams**, for one sample. -/
lemma lower_levels_pointwise {u : Pt d → ℝ} {m M h w : ℝ} (hb : LowerBounds u m M)
    (hu : ContDiffOn ℝ 1 u (slab d)) (hper : Periodic u)
    (h01 : ∀ x ∈ slab d, u x ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (hw : h / m ≤ w) {n : ℕ}
    (hn : 1 / h < n) {N : ℕ} (x : Fin N → Pt d) (hx : ∀ i, x i ∈ box d) :
    N * Real.log (1 / n) + ∑ k ∈ Finset.range n,
        lvolOn (rel (minkR d) x) {i | x i ∈ lowerCore d w ∩ {z | ⌊u z / h⌋ = k}} 0 1 -
      Real.log N * lowerCnt (lowerCore d w)ᶜ x ≤ lvol (rel (torusR d) x) := by
  classical
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hu0 : ∀ i, 0 ≤ u (x i) / h := fun i =>
    div_nonneg (h01 _ (box_subset_slab (hx i))).1 hh.le
  let g : Fin N → ℕ := fun i => ⌊u (x i) / h⌋₊
  have hg : ∀ i (k : ℕ), g i = k ↔ ⌊u (x i) / h⌋ = k := fun i k => by
    rw [← Int.natCast_floor_eq_floor (hu0 i)]; norm_cast
  have h1 := lvol_ge_levels (r := rel (torusR d) x) g (fun i j hij => by
      obtain ⟨⟨k, hk⟩, -⟩ := hij
      have hxi := box_subset_slab (hx i)
      have hxj := box_subset_slab (hx j)
      have h2 := hb.growth hu hxi (shift_mem hxj k) hk
      rw [hper _ hxj k] at h2
      have h3 := mul_nonneg hb.pos.le (lower_minkR_abs hk).1
      exact Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hh.le))
    (M := n) (fun i => by
      rw [Nat.floor_lt (hu0 i)]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (h01 _ (box_subset_slab (hx i))).2 hh.le) hn)
    (h := 1 / n) (by positivity) (by rw [mul_one_div_cancel hn0.ne'])
  have h2 : ∀ k ∈ Finset.range n,
      lvolOn (rel (minkR d) x) {i | x i ∈ lowerCore d w ∩ {z | ⌊u z / h⌋ = k}} 0 1 -
        Real.log N * (Finset.card {i | x i ∉ lowerCore d w ∧ g i = k} : ℝ) ≤
      lvolOn (rel (torusR d) x) (g ⁻¹' {k}) 0 1 := by
    intro k _
    have h3 := lower_remove (rel (torusR d) x)
      {i | x i ∈ lowerCore d w ∩ {z | ⌊u z / h⌋ = k}} ({i | x i ∉ lowerCore d w ∧ g i = k})
    have h4 : {i | x i ∈ lowerCore d w ∩ {z | ⌊u z / h⌋ = k}} ∪
        (({i | x i ∉ lowerCore d w ∧ g i = k} : Finset (Fin N)) : Set (Fin N)) = g ⁻¹' {k} := by
      ext i
      simp only [mem_union, mem_ofPred_eq, mem_inter_iff, Finset.coe_filter, Finset.mem_univ,
        true_and, mem_preimage, mem_singleton_iff, ← hg]
      tauto
    rw [h4] at h3
    rw [lower_lvolOn_congr (r' := rel (torusR d) x)]
    · exact h3
    · rintro i ⟨hi, hi'⟩ j ⟨hj, hj'⟩
      refine (lower_torus_iff hb hu hper hw hi hj ?_).symm
      have h5 := (Int.floor_eq_iff.1 (hi' : ⌊u (x i) / h⌋ = k)).1
      have h6 := (Int.floor_eq_iff.1 (hj' : ⌊u (x j) / h⌋ = k)).2
      rw [le_div_iff₀ hh] at h5
      rw [div_lt_iff₀ hh] at h6
      linarith
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h3
  have h4 : ∑ k ∈ Finset.range n, (Finset.card {i | x i ∉ lowerCore d w ∧ g i = k} : ℝ) ≤
      lowerCnt (lowerCore d w)ᶜ x := by
    rw [lowerCnt, ← Nat.cast_sum]
    refine Nat.cast_le.2 ?_
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      obtain ⟨k, _, h5, _⟩ := hi
      exact h5
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi hi'
      simp only [Finset.mem_filter] at hi hi'
      exact hab (hi.2.2.symm.trans hi'.2.2)
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.log_natCast_nonneg N)
  linarith

/-- **Levels and seams**, in mean. -/
lemma lower_levels {ρ u : Pt d → ℝ} (hρ : IsDensity ρ) {m M h w : ℝ} (hb : LowerBounds u m M)
    (hu : ContDiffOn ℝ 1 u (slab d)) (hper : Periodic u)
    (h01 : ∀ x ∈ slab d, u x ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (hw : h / m ≤ w) {n : ℕ}
    (hn : 1 / h < n) (N : ℕ)
    (hm : ∀ k : ℤ, MeasurableSet (lowerCore d w ∩ {z | ⌊u z / h⌋ = k})) :
    N * Real.log (1 / n) + ∑ k ∈ Finset.range n,
        lowerE (mass ρ) N (lowerCore d w ∩ {z | ⌊u z / h⌋ = (k : ℤ)}) -
      Real.log N * (N * (mass ρ).real (lowerCore d w)ᶜ) ≤
        ∫ x : Fin N → Pt d, lvol (rel (torusR d) x) ∂(Measure.pi fun _ => mass ρ) := by
  have := isProbabilityMeasure_mass hρ
  have hbox : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => mass ρ), ∀ i, x i ∈ box d := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin N => mass ρ) i).ae
      ((mass_ac ρ).ae_le (ae_restrict_mem measurableSet_box))
  have hi1 : ∀ k ∈ Finset.range n, Integrable (fun x : Fin N → Pt d => lvolOn (rel (minkR d) x)
      {i | x i ∈ lowerCore d w ∩ {z | ⌊u z / h⌋ = (k : ℤ)}} 0 1) (Measure.pi fun _ => mass ρ) :=
    fun k _ => lower_integrable_lvolOn _ N (measurableSet_minkR d) (fun x => inferInstance) (hm k)
  have hi2 := lowerCnt_integrable (mass ρ) (N := N) (lowerCore_measurable d w).compl
  have hi3 : Integrable (fun x : Fin N → Pt d => lvol (rel (torusR d) x))
      (Measure.pi fun _ => mass ρ) := by
    have := lower_integrable_lvolOn (mass ρ) N (measurableSet_torusR d) (fun x => inferInstance)
      MeasurableSet.univ
    refine this.congr (Eventually.of_forall fun x => ?_)
    exact lvolOn_univ
  have h1 := integral_mono_ae (((integrable_const (N * Real.log (1 / n))).add
    (integrable_finsetSum _ hi1)).sub (hi2.const_mul (Real.log N))) hi3
    (hbox.mono fun x hx => by
      simpa using lower_levels_pointwise hb hu hper h01 hh hw hn x hx)
  refine le_trans (le_of_eq ?_) h1
  rw [integral_sub' ((integrable_const _).add (integrable_finsetSum _ hi1)) (hi2.const_mul _),
    integral_add' (integrable_const _) (integrable_finsetSum _ hi1),
    integral_const_mul (Real.log N),
    lowerCnt_integral _ (lowerCore_measurable d w).compl, integral_finsetSum _ hi1]
  simp [lowerE]

/-! ### Concentration -/

/-- It is enough to bound the mean. -/
lemma lower_of_mean {ρ : Pt d → ℝ} (hρ : IsDensity ρ) {f : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (h : ∀ᶠ N : ℕ in atTop, f N ≤
      ∫ x : Fin N → Pt d, lvol (rel (torusR d) x) ∂(Measure.pi fun _ => mass ρ)) :
    HighProb ρ fun N x => f N - N * η ≤ lvol (rel (torusR d) x) := by
  have := isProbabilityMeasure_mass hρ
  refine ⟨1, one_pos, ?_⟩
  -- `log 2 + √N ≤ η ^ 2 N / (2 log ^ 2 N)`
  have hlim : ∀ᶠ N : ℕ in atTop, Real.log N ≤ (η / 4) * (N : ℝ) ^ (1 / 4 : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (p := fun y : ℝ => Real.log y ≤ (η / 4) * y ^ (1 / 4 : ℝ))
      (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
        (by positivity : 0 < η / 4)).mp ((eventually_ge_atTop 1).mono fun y hy hle => by
          rwa [Real.norm_of_nonneg (Real.log_nonneg hy),
            Real.norm_of_nonneg (by positivity)] at hle))
  filter_upwards [h, hlim, eventually_ge_atTop 2] with N h1 h2 h3
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast h3
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hmeas : Measurable fun x : Fin N → Pt d => lvol (rel (torusR d) x) := by
    have := measurable_lvolOn (measurableSet_torusR d) MeasurableSet.univ (φ₀ := fun _ => 0)
      (φ₁ := fun _ => 1) measurable_const measurable_const N
    have h' : (fun x : Fin N → Pt d => lvol (rel (torusR d) x)) = fun x =>
        lvolOn (rel (torusR d) x) {i | x i ∈ univ} ((fun _ => 0) ∘ x) ((fun _ => 1) ∘ x) :=
      funext fun x => lvolOn_univ.symm
    rw [h']; exact this
  have h4 := mcdiarmid (mass ρ) hmeas (fun x i z => lvol_update x i z) (t := N * η) (by positivity)
  refine (measure_mono fun x hx => ?_).trans (h4.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [mem_ofPred_eq, not_le] at hx ⊢
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · have h5 : √(N : ℝ) = ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    set y := (N : ℝ) ^ (1 / 4 : ℝ) with hy
    have hy1 : 1 ≤ y := Real.one_le_rpow (by linarith) (by norm_num)
    have hNy : (N : ℝ) = (y ^ 2) ^ 2 := by rw [← h5, Real.sq_sqrt (by positivity)]
    have h6 : 2 * y ^ 2 ≤ (N * η) ^ 2 / (2 * N * Real.log N ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h7 : Real.log N ^ 2 ≤ (η / 4 * y) ^ 2 := pow_le_pow_left₀ hL.le h2 2
      calc 2 * y ^ 2 * (2 * N * Real.log N ^ 2) ≤ 2 * y ^ 2 * (2 * N * (η / 4 * y) ^ 2) := by
            gcongr
        _ = N * (y ^ 2) ^ 2 * η ^ 2 / 4 := by ring
        _ ≤ (N * η) ^ 2 := by rw [← hNy]; nlinarith [sq_nonneg (N * η)]
    rw [h5, one_mul]
    calc 2 * Real.exp (-((N * η) ^ 2 / (2 * N * Real.log N ^ 2))) ≤
          Real.exp 1 * Real.exp (-(2 * y ^ 2)) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg h6)) (Real.exp_pos _).le
            (Real.exp_pos _).le
          have := Real.add_one_le_exp (1 : ℝ); linarith
      _ ≤ _ := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith)

/-- The indices of a point with respect to cuts with spacing `J b`. -/
noncomputable def lowerCut {m : ℕ} (g : Fin m → Pt d → ℝ) (a : ℝ) (o : Fin m → ℝ) (z : Pt d) :
    Fin m → ℤ := fun i => ⌊(g i z - o i) / a⌋

lemma lowerCut_measurable {m : ℕ} {g : Fin m → Pt d → ℝ} (hg : ∀ i, Measurable (g i)) (a : ℝ)
    (o : Fin m → ℝ) : Measurable (lowerCut g a o) :=
  Measurable.of_eval fun i => (((hg i).sub_const _).div_const _).floor

/-- Two partitions of `S` with the same classes give the same sum. -/
lemma lower_sum_partition {α β : Type} {S : Set (Pt d)} (E : Set (Pt d) → ℝ) (hE : E ∅ = 0)
    (F : Pt d → α) (F' : Pt d → β) (T : Finset α) (T' : Finset β) (hT : ∀ z ∈ S, F z ∈ T)
    (hT' : ∀ z ∈ S, F' z ∈ T') (h : ∀ z ∈ S, ∀ z' ∈ S, F z = F z' ↔ F' z = F' z') :
    ∑ v ∈ T, E (S ∩ F ⁻¹' {v}) = ∑ v ∈ T', E (S ∩ F' ⁻¹' {v}) := by
  classical
  have key : ∀ {γ : Type} (G : Pt d → γ) (R : Finset γ), (∀ z ∈ S, G z ∈ R) →
      ∃ X : Finset (Set (Pt d)), (∀ A, A ∈ X ↔ ∃ z ∈ S, A = S ∩ G ⁻¹' {G z}) ∧
        ∑ v ∈ R, E (S ∩ G ⁻¹' {v}) = ∑ A ∈ X, E A := by
    intro γ G R hR
    refine ⟨(R.filter fun v => (S ∩ G ⁻¹' {v}).Nonempty).image fun v => S ∩ G ⁻¹' {v}, ?_, ?_⟩
    · intro A
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨_, z, hz, hzv⟩, rfl⟩
        obtain rfl : G z = v := hzv
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨G z, ⟨hR z hz, z, hz, rfl⟩, rfl⟩
    · rw [Finset.sum_image, Finset.sum_filter]
      · refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hv
        · rfl
        · rw [not_nonempty_iff_eq_empty.1 hv, hE]
      · intro v hv v' _ hvv
        obtain ⟨z, hz⟩ := (Finset.mem_filter.1 hv).2
        have h1 : z ∈ S ∩ G ⁻¹' {v'} := by
          have h2 : S ∩ G ⁻¹' {v} = S ∩ G ⁻¹' {v'} := hvv
          rw [← h2]; exact hz
        exact (hz.2 : G z = v).symm.trans h1.2
  obtain ⟨X, h1, h2⟩ := key F T hT
  obtain ⟨X', h3, h4⟩ := key F' T' hT'
  have h5 : X = X' := by
    ext A
    rw [h1, h3]
    refine exists_congr fun z => and_congr_right fun hz => ?_
    have h6 : S ∩ F ⁻¹' {F z} = S ∩ F' ⁻¹' {F' z} := by
      ext z'
      exact and_congr_right fun hz' => h z' hz' z hz
    rw [h6]
  rw [h2, h4, h5]

/-- A pair separated by the cuts lies in the strip around the cut. -/
lemma lower_strip {b y y' : ℝ} (hb : 0 < b) {J : ℕ} (hJ : 0 < J) {j : ℕ} (h : y' - y ≤ b / 2)
    {k : ℤ} (h1 : ⌊(y - (j + 1 / 2) * b) / (J * b)⌋ ≤ k)
    (h2 : k < ⌊(y' - (j + 1 / 2) * b) / (J * b)⌋) :
    ⌊y / b⌋ = j + (k + 1) * J ∧ ⌊y' / b⌋ = j + (k + 1) * J := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJb : 0 < J * b := by positivity
  have h3 := Int.floor_le_iff.1 h1
  have h4 := Int.le_floor.1 (Int.add_one_le_iff.2 h2)
  rw [div_lt_iff₀ hJb] at h3
  rw [le_div_iff₀ hJb] at h4
  push_cast at h4
  constructor <;> rw [Int.floor_eq_iff, le_div_iff₀ hb, div_lt_iff₀ hb] <;> push_cast <;>
    constructor <;> nlinarith

lemma lower_card_le_cnt {N : ℕ} {P : Set (Pt d)} {x : Fin N → Pt d} {F : Finset (Fin N)}
    (h : ∀ i ∈ F, x i ∈ P) : (F.card : ℝ) ≤ lowerCnt P x :=
  Nat.cast_le.2 (Finset.card_le_card fun i hi => by simpa using h i hi)

/-- **One family of cuts.** -/
lemma lowerE_cut_one (ν : Measure (Pt d)) [IsProbabilityMeasure ν] (N : ℕ) {κ : Type}
    (T : Finset κ) (f : Pt d → κ) {S : Set (Pt d)} (hf : ∀ z ∈ S, f z ∈ T)
    (hfm : ∀ v, MeasurableSet (S ∩ f ⁻¹' {v})) (g : Pt d → ℝ)
    (hg : Measurable g) {b : ℝ} (hb : 0 < b) {J : ℕ} (hJ : 0 < J)
    (hrel : ∀ z ∈ S, ∀ z' ∈ S, f z = f z' → (z, z') ∈ minkR d →
      0 ≤ g z' - g z ∧ g z' - g z ≤ b / 2) :
    ∃ o : ℝ, ∀ t : Finset ℤ, (∀ z ∈ S, ⌊(g z - o) / (J * b)⌋ ∈ t) →
      ∑ v ∈ T ×ˢ t, lowerE ν N (S ∩ (fun z => (f z, ⌊(g z - o) / (J * b)⌋)) ⁻¹' {v}) -
        Real.log 2 * (N * ν.real S) / J ≤ ∑ v ∈ T, lowerE ν N (S ∩ f ⁻¹' {v}) := by
  classical
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hSm : MeasurableSet S := by
    have : S = ⋃ v ∈ T, S ∩ f ⁻¹' {v} := by
      ext z
      simp only [mem_iUnion, exists_prop]
      exact ⟨fun hz => ⟨f z, hf z hz, hz, rfl⟩, fun ⟨_, _, hz⟩ => hz.1⟩
    rw [this]
    exact T.measurableSet_biUnion fun v _ => hfm v
  -- the strips
  let A : ℕ → Set (Pt d) := fun j => S ∩ {z | ⌊g z / b⌋ % (J : ℤ) = j}
  have hAm : ∀ j, MeasurableSet (A j) := fun j => hSm.inter
    ((hg.div_const b).floor (MeasurableSet.of_discrete (s := {k : ℤ | k % (J : ℤ) = j})))
  obtain ⟨j, hj, hjA⟩ : ∃ j ∈ Finset.range J, ν.real (A j) ≤ ν.real S / J := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 hJ.ne') ?_
    rw [← measureReal_biUnion_finset ?_ fun j _ => hAm j]
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hJ0.ne']
      exact measureReal_mono (iUnion₂_subset fun j _ => inter_subset_left)
    · intro i _ i' _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro z ⟨_, h1⟩ ⟨_, h2⟩
      have h1' : ⌊g z / b⌋ % (J : ℤ) = i := h1
      have h2' : ⌊g z / b⌋ % (J : ℤ) = i' := h2
      exact hne (by exact_mod_cast h1'.symm.trans h2')
  refine ⟨(j + 1 / 2) * b, fun t ht => ?_⟩
  set G : Pt d → ℤ := fun z => ⌊(g z - (j + 1 / 2) * b) / (J * b)⌋ with hG
  have hGm : Measurable G := ((hg.sub_const _).div_const _).floor
  have hpm : ∀ v k, MeasurableSet (S ∩ (fun z => (f z, G z)) ⁻¹' {(v, k)}) := by
    intro v k
    have : S ∩ (fun z => (f z, G z)) ⁻¹' {(v, k)} = (S ∩ f ⁻¹' {v}) ∩ G ⁻¹' {k} := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.mk.injEq, and_assoc]
    rw [this]
    exact (hfm v).inter (hGm (measurableSet_singleton k))
  -- the inequality for one sample
  have hpt : ∀ x : Fin N → Pt d,
      ∑ v ∈ T ×ˢ t, lvolOn (rel (minkR d) x)
          {i | x i ∈ S ∩ (fun z => (f z, G z)) ⁻¹' {v}} 0 1 - Real.log 2 * lowerCnt (A j) x ≤
        ∑ v ∈ T, lvolOn (rel (minkR d) x) {i | x i ∈ S ∩ f ⁻¹' {v}} 0 1 := by
    intro x
    let bad : κ → ℤ → Finset (Fin N) := fun v k => {i | i ∈ {i | x i ∈ S ∩ f ⁻¹' {v}} ∧
      ∃ i' ∈ {i | x i ∈ S ∩ f ⁻¹' {v}}, (rel (minkR d) x i i' ∧ G (x i) ≤ k ∧ k < G (x i')) ∨
        (rel (minkR d) x i' i ∧ G (x i') ≤ k ∧ k < G (x i))}
    have h1 : ∀ v ∈ T, ∑ k ∈ t, lvolOn (rel (minkR d) x)
        {i | x i ∈ S ∩ (fun z => (f z, G z)) ⁻¹' {(v, k)}} 0 1 -
          Real.log 2 * ∑ k ∈ t, ((bad v k).card : ℝ) ≤
        lvolOn (rel (minkR d) x) {i | x i ∈ S ∩ f ⁻¹' {v}} 0 1 := by
      intro v _
      have h2 := lvolOn_ge_cuts (r := rel (minkR d) x) {i | x i ∈ S ∩ f ⁻¹' {v}}
        (fun i => G (x i)) (fun i hi i' hi' hr => by
          have h3 := (hrel _ hi.1 _ hi'.1 ((hi.2 : f (x i) = v).trans
            (hi'.2 : f (x i') = v).symm) hr).1
          exact Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) (by positivity)))
        t (fun i hi => ht _ hi.1)
      refine le_trans (le_of_eq ?_) h2
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        ext i
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, Prod.mk.injEq,
          and_assoc]
      · refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
        simp only [bad]
        congr!
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
    have hloc : ∀ v k i, i ∈ bad v k → x i ∈ S ∧ f (x i) = v ∧
        ⌊g (x i) / b⌋ = j + (k + 1) * J := by
      intro v k i hi
      obtain ⟨hi1, i', hi2, h3⟩ := (Finset.mem_filter.1 hi).2
      have hi1' : f (x i) = v := hi1.2
      have hi2' : f (x i') = v := hi2.2
      refine ⟨hi1.1, hi1', ?_⟩
      rcases h3 with ⟨hr, h4, h5⟩ | ⟨hr, h4, h5⟩
      · exact (lower_strip hb hJ (hrel _ hi1.1 _ hi2.1 (hi1'.trans hi2'.symm) hr).2 h4 h5).1
      · exact (lower_strip hb hJ (hrel _ hi2.1 _ hi1.1 (hi2'.trans hi1'.symm) hr).2 h4 h5).2
    have h3 : ∑ v ∈ T, ∑ k ∈ t, ((bad v k).card : ℝ) ≤ lowerCnt (A j) x := by
      rw [← Finset.sum_product', ← Nat.cast_sum, ← Finset.card_biUnion]
      · refine lower_card_le_cnt fun i hi => ?_
        obtain ⟨⟨v, k⟩, _, h4⟩ := Finset.mem_biUnion.1 hi
        obtain ⟨h5, _, h6⟩ := hloc v k i h4
        refine ⟨h5, ?_⟩
        change ⌊g (x i) / b⌋ % (J : ℤ) = j
        rw [h6, Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast Finset.mem_range.1 hj)
      · rintro ⟨v, k⟩ _ ⟨v', k'⟩ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro i hi hi'
        obtain ⟨_, h5, h6⟩ := hloc v k i hi
        obtain ⟨_, h7, h8⟩ := hloc v' k' i hi'
        refine hne (Prod.ext (h5.symm.trans h7) ?_)
        have h9 : (k + 1) * (J : ℤ) = (k' + 1) * J := by linarith [h6.symm.trans h8]
        have h10 := mul_right_cancel₀ (by exact_mod_cast hJ.ne' : (J : ℤ) ≠ 0) h9
        simpa using h10
    rw [Finset.sum_product]
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    linarith
  -- integration
  have hi1 : ∀ v ∈ T ×ˢ t, Integrable (fun x : Fin N → Pt d => lvolOn (rel (minkR d) x)
      {i | x i ∈ S ∩ (fun z => (f z, G z)) ⁻¹' {v}} 0 1) (Measure.pi fun _ => ν) := fun v _ =>
    lower_integrable_lvolOn ν N (measurableSet_minkR d) (fun x => inferInstance) (hpm v.1 v.2)
  have hi2 : ∀ v ∈ T, Integrable (fun x : Fin N → Pt d => lvolOn (rel (minkR d) x)
      {i | x i ∈ S ∩ f ⁻¹' {v}} 0 1) (Measure.pi fun _ => ν) := fun v _ =>
    lower_integrable_lvolOn ν N (measurableSet_minkR d) (fun x => inferInstance) (hfm v)
  have hi3 := (lowerCnt_integrable ν (N := N) (hAm j)).const_mul (Real.log 2)
  have h1 := integral_mono ((integrable_finsetSum _ hi1).sub hi3) (integrable_finsetSum _ hi2) hpt
  rw [integral_sub' (integrable_finsetSum _ hi1) hi3, integral_const_mul (Real.log 2),
    lowerCnt_integral ν (hAm j), integral_finsetSum _ hi1, integral_finsetSum _ hi2] at h1
  refine le_trans (sub_le_sub_left ?_ _) h1
  calc _ ≤ Real.log 2 * (N * (ν.real S / J)) := by gcongr
    _ = _ := by ring

/-- **Several families of cuts.** -/
theorem lowerE_cuts (ν : Measure (Pt d)) [IsProbabilityMeasure ν] (N : ℕ) {κ : Type}
    (T : Finset κ) (f : Pt d → κ) {S : Set (Pt d)} (hf : ∀ z ∈ S, f z ∈ T)
    (hfm : ∀ v, MeasurableSet (S ∩ f ⁻¹' {v})) {m : ℕ} (g : Fin m → Pt d → ℝ)
    (hg : ∀ i, Measurable (g i)) {b : ℝ} (hb : 0 < b) {J : ℕ} (hJ : 2 ≤ J)
    (hrel : ∀ z ∈ S, ∀ z' ∈ S, f z = f z' → (z, z') ∈ minkR d → ∀ i,
      0 ≤ g i z' - g i z ∧ g i z' - g i z ≤ b / 2)
    (hbd : ∃ B, ∀ z ∈ S, ∀ i, |g i z| ≤ B) :
    ∃ o : Fin m → ℝ, ∀ T' : Finset (κ × (Fin m → ℤ)),
      (∀ z ∈ S, (f z, lowerCut g (J * b) o z) ∈ T') →
      ∑ v ∈ T', lowerE ν N (S ∩ (fun z => (f z, lowerCut g (J * b) o z)) ⁻¹' {v}) -
        Real.log 2 * m * (N * ν.real S) / J ≤ ∑ v ∈ T, lowerE ν N (S ∩ f ⁻¹' {v}) := by
  classical
  have hJ0 : 0 < J := by omega
  have ha : (0 : ℝ) < J * b := by
    have : (0 : ℝ) < J := by exact_mod_cast hJ0
    positivity
  have hfin : ∀ (g' : Pt d → ℝ) (o B : ℝ), (∀ z ∈ S, |g' z| ≤ B) →
      ∀ z ∈ S, ⌊(g' z - o) / (J * b)⌋ ∈
        Finset.Icc ⌊(-B - o) / (J * b)⌋ ⌊(B - o) / (J * b)⌋ := by
    intro g' o B h z hz
    have h1 := abs_le.1 (h z hz)
    exact Finset.mem_Icc.2 ⟨Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) ha.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) ha.le)⟩
  obtain ⟨B, hB⟩ := hbd
  induction m with
  | zero =>
    refine ⟨0, fun T' hT' => le_of_eq ?_⟩
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero]
    exact lower_sum_partition (lowerE ν N) (lowerE_empty ν N) _ f T' T hT' hf fun z _ z' _ => by
      simp only [Prod.mk.injEq, and_iff_left_iff_imp]
      exact fun _ => Subsingleton.elim _ _
  | succ m ih =>
    obtain ⟨o, ho⟩ := ih (fun i => g i.castSucc) (fun i => hg _)
      (fun z hz z' hz' h h' i => hrel z hz z' hz' h h' _) (fun z hz i => hB z hz _)
    set f' : Pt d → κ × (Fin m → ℤ) := fun z =>
      (f z, lowerCut (fun i => g i.castSucc) (J * b) o z) with hf'
    let T₁ : Finset (κ × (Fin m → ℤ)) := T ×ˢ Fintype.piFinset fun i =>
      Finset.Icc ⌊(-B - o i) / (J * b)⌋ ⌊(B - o i) / (J * b)⌋
    have hT₁ : ∀ z ∈ S, f' z ∈ T₁ := fun z hz => Finset.mem_product.2 ⟨hf z hz,
      Fintype.mem_piFinset.2 fun i => hfin _ _ B (fun z hz => hB z hz _) z hz⟩
    have hf'm : ∀ v, MeasurableSet (S ∩ f' ⁻¹' {v}) := by
      rintro ⟨v, w⟩
      have : S ∩ f' ⁻¹' {(v, w)} = (S ∩ f ⁻¹' {v}) ∩
          lowerCut (fun i => g i.castSucc) (J * b) o ⁻¹' {w} := by
        ext z
        simp only [hf', mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.mk.injEq, and_assoc]
      rw [this]
      exact (hfm v).inter (lowerCut_measurable (fun i => hg _) _ _ (measurableSet_singleton _))
    obtain ⟨o₁, ho₁⟩ := lowerE_cut_one ν N T₁ f' hT₁ hf'm (g (Fin.last m)) (hg _) hb hJ0
      (fun z hz z' hz' h h' => hrel z hz z' hz' (Prod.ext_iff.1 h).1 h' _)
    refine ⟨Fin.snoc o o₁, fun T' hT' => ?_⟩
    have h1 := ho T₁ hT₁
    have h2 := ho₁ _ (hfin (g (Fin.last m)) o₁ B fun z hz => hB z hz _)
    have h3 := lower_sum_partition (S := S) (lowerE ν N) (lowerE_empty ν N)
      (fun z => (f z, lowerCut g (J * b) (Fin.snoc o o₁) z))
      (fun z => (f' z, ⌊(g (Fin.last m) z - o₁) / (J * b)⌋)) T' _ hT'
      (fun z hz => Finset.mem_product.2 ⟨hT₁ z hz,
        hfin (g (Fin.last m)) o₁ B (fun z hz => hB z hz _) z hz⟩) (fun z _ z' _ => by
        simp only [hf', Prod.mk.injEq, funext_iff, lowerCut, Fin.forall_fin_succ',
          Fin.snoc_castSucc, Fin.snoc_last, and_assoc])
    rw [h3]
    push_cast
    have h4 : Real.log 2 * (m + 1) * (N * ν.real S) / J =
        Real.log 2 * m * (N * ν.real S) / J + Real.log 2 * (N * ν.real S) / J := by ring
    rw [h4]
    linarith

/-! ### The law of the sample -/

lemma lower_mass_apply (ρ : Pt d → ℝ) {P : Set (Pt d)} (hP : MeasurableSet P) (hPb : P ⊆ box d) :
    mass ρ P = ∫⁻ z in P, ENNReal.ofReal (ρ z) := by
  rw [mass, withDensity_apply _ hP, Measure.restrict_restrict hP, inter_eq_left.2 hPb]

lemma lower_mass_restrict_le {ρ : Pt d → ℝ} {P : Set (Pt d)} (hP : MeasurableSet P)
    (hPb : P ⊆ box d) {R : ℝ} (h : ∀ z ∈ P, ρ z ≤ R) :
    (mass ρ).restrict P ≤ ENNReal.ofReal R • volume := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.restrict_apply hs, lower_mass_apply ρ (hs.inter hP) (inter_subset_right.trans hPb)]
  calc _ ≤ ∫⁻ _ in s ∩ P, ENNReal.ofReal R :=
        setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal (h z hz.2)
    _ = ENNReal.ofReal R * volume (s ∩ P) := by simp
    _ ≤ ENNReal.ofReal R * volume s := mul_le_mul_right (measure_mono inter_subset_left) _

lemma lower_mass_le {ρ : Pt d → ℝ} {P : Set (Pt d)} (hP : MeasurableSet P)
    (hPb : P ⊆ box d) {R : ℝ} (hR : 0 ≤ R) (h : ∀ z ∈ P, ρ z ≤ R) :
    (mass ρ).real P ≤ R * volume.real P := by
  have h1 := lower_mass_restrict_le hP hPb h P
  rw [Measure.restrict_apply_self] at h1
  have h2 : volume P ≠ ∞ := ((measure_mono hPb).trans_lt isCompact_box.measure_lt_top).ne
  have h3 := ENNReal.toReal_mono (b := ENNReal.ofReal R * volume P) (by finiteness) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR] at h3

lemma lower_mass_ge {ρ : Pt d → ℝ} (hρ : IsDensity ρ) {P : Set (Pt d)} (hP : MeasurableSet P)
    (hPb : P ⊆ box d) {R : ℝ} (hR : 0 ≤ R) (h : ∀ z ∈ P, R ≤ ρ z) :
    R * volume.real P ≤ (mass ρ).real P := by
  have := isProbabilityMeasure_mass hρ
  have h1 : ENNReal.ofReal R * volume P ≤ mass ρ P := by
    rw [lower_mass_apply ρ hP hPb, ← setLIntegral_const]
    exact setLIntegral_mono' hP fun z hz => ENNReal.ofReal_le_ofReal (h z hz)
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR] at h3

lemma lower_integral_mass {ρ : Pt d → ℝ} (hρ : IsDensity ρ) (f : Pt d → ℝ) :
    ∫ z, f z ∂(mass ρ) = ∫ z in box d, ρ z * f z := by
  rw [mass, integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_density hρ)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_box fun z hz => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hρ.pos z (box_subset_slab hz)).le]

/-- The seams have a small mass. -/
lemma lower_seam {ρ : Pt d → ℝ} (hρ : IsDensity ρ) {R w : ℝ} (hR : 0 ≤ R)
    (h : ∀ z ∈ box d, ρ z ≤ R) (hw : 0 ≤ w) :
    (mass ρ).real (lowerCore d w)ᶜ ≤ d * (2 * (R * w)) := by
  have := isProbabilityMeasure_mass hρ
  let U : Fin d → Set (Pt d) := fun i => {z | z ∈ box d ∧ z i.succ ∈ Icc 0 w}
  let V : Fin d → Set (Pt d) := fun i => {z | z ∈ box d ∧ z i.succ ∈ Icc (1 - w) 1}
  have hUV : ∀ (i : Fin d) (a : ℝ), (mass ρ).real {z | z ∈ box d ∧ z i.succ ∈ Icc a (a + w)} ≤
      R * w := by
    intro i a
    have hm : MeasurableSet {z : Pt d | z ∈ box d ∧ z i.succ ∈ Icc a (a + w)} :=
      measurableSet_box.inter ((measurable_pi_apply i.succ) measurableSet_Icc)
    refine (lower_mass_le hm (fun z hz => hz.1) hR fun z hz => h z hz.1).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hR
    have hsub : {z : Pt d | z ∈ box d ∧ z i.succ ∈ Icc a (a + w)} ⊆
        Icc (Function.update 0 i.succ a) (Function.update 1 i.succ (a + w)) := by
      rintro z ⟨h1, h2⟩
      constructor <;> intro j <;> by_cases hj : j = i.succ
      · subst hj; simpa using h2.1
      · simpa [hj] using h1.1 j
      · subst hj; simpa using h2.2
      · simpa [hj] using h1.2 j
    have h3 : volume (Icc (Function.update 0 i.succ a) (Function.update 1 i.succ (a + w)) :
        Set (Pt d)) = ENNReal.ofReal w := by
      rw [Real.volume_Icc_pi, Finset.prod_eq_single i.succ]
      · rw [Function.update_self, Function.update_self]; congr 1; ring
      · intro j _ hj; simp [hj]
      · simp
    calc _ ≤ volume.real (Icc (Function.update 0 i.succ a) (Function.update 1 i.succ (a + w)) :
          Set (Pt d)) := measureReal_mono hsub (by rw [h3]; finiteness)
      _ = w := by rw [measureReal_def, h3, ENNReal.toReal_ofReal hw]
  have h0 : (mass ρ) (box d)ᶜ = 0 := by
    refine mass_ac ρ ?_
    rw [Measure.restrict_apply measurableSet_box.compl]; simp
  have hsub : (lowerCore d w)ᶜ ⊆ (box d)ᶜ ∪ ⋃ i ∈ (Finset.univ : Finset (Fin d)),
      ({z : Pt d | z ∈ box d ∧ z i.succ ∈ Icc 0 (0 + w)} ∪
        {z | z ∈ box d ∧ z i.succ ∈ Icc (1 - w) (1 - w + w)}) := by
    intro z hz
    by_cases hb : z ∈ box d
    · right
      have h1 : ∃ i : Fin d, z i.succ ∉ Ioo w (1 - w) := by
        by_contra hcon
        push Not at hcon
        exact hz ⟨hb, hcon⟩
      obtain ⟨i, hi⟩ := h1
      refine mem_iUnion₂.2 ⟨i, Finset.mem_univ _, ?_⟩
      have h2 := hb.1 i.succ
      have h3 := hb.2 i.succ
      simp only [Pi.zero_apply, Pi.one_apply] at h2 h3
      rcases le_or_gt (z i.succ) w with h4 | h4
      · exact Or.inl ⟨hb, h2, by linarith⟩
      · refine Or.inr ⟨hb, ?_, by linarith⟩
        by_contra h5
        exact hi ⟨h4, by linarith⟩
    · exact Or.inl hb
  have h0' : (mass ρ).real (box d)ᶜ = 0 := by rw [measureReal_def, h0]; rfl
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [h0', zero_add]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2 * (R * w)) fun i _ => ?_).trans_eq (by simp)
  refine (measureReal_union_le _ _).trans ?_
  linarith [hUV i 0, hUV i (1 - w)]

/-! ### Cells -/

/-- The coordinates `(t, t + x)`. -/
def lowerSh (i : Fin (d + 1)) (z : Pt d) : ℝ :=
  (Fin.cons (z 0) (fun i : Fin d => z 0 + z i.succ) : Pt d) i

lemma lowerSh_continuous (i : Fin (d + 1)) : Continuous (lowerSh (d := d) i) := by
  exact Fin.cases (continuous_apply 0)
    (fun i => (continuous_apply 0).add (continuous_apply i.succ)) i

/-- The cell with index `Q`. -/
def lowerCellSet (o : Fin (d + 1) → ℝ) (L : ℝ) (Q : Fin (d + 1) → ℤ) : Set (Pt d) :=
  lowerTile (o 0 + Q 0 * L) (fun i => o i.succ + Q i.succ * L) L L

lemma lower_mem_cell {o : Fin (d + 1) → ℝ} {L : ℝ} (hL : 0 < L) {Q : Fin (d + 1) → ℤ} {z : Pt d} :
    lowerCut lowerSh L o z = Q ↔ z ∈ lowerCellSet o L Q := by
  simp only [funext_iff, Fin.forall_fin_succ, lowerCut, lower_floor_iff hL, lowerSh, Fin.cons_zero,
    Fin.cons_succ, lowerCellSet, lowerTile, mem_ofPred_eq]

lemma lower_cell_dist {o : Fin (d + 1) → ℝ} {L : ℝ} (hL : 0 < L) {Q : Fin (d + 1) → ℤ} {z z' : Pt d}
    (hz : z ∈ lowerCellSet o L Q) (hz' : z' ∈ lowerCellSet o L Q) : ‖z' - z‖ ≤ 2 * L := by
  obtain ⟨h1, h2⟩ := hz
  obtain ⟨h3, h4⟩ := hz'
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
  refine Fin.cases ?_ (fun i => ?_) j
  · constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  · have h5 := h2 i
    have h6 := h4 i
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h5.1, h5.2, h6.1, h6.2]

/-- Riemann sum of the density over the cells that meet the box. -/
lemma lower_cells_sum {ρ : Pt d → ℝ} (hρ : IsDensity ρ) {R η L : ℝ} (hη : 0 ≤ η) (hL : 0 < L)
    (hR : ∀ z ∈ box d, ρ z ≤ R) {o : Fin (d + 1) → ℝ} (I : Finset (Fin (d + 1) → ℤ))
    (y : (Fin (d + 1) → ℤ) → Pt d) (hy : ∀ Q ∈ I, y Q ∈ box d ∩ lowerCellSet o L Q)
    (h : ∀ Q ∈ I, ∀ z ∈ box d ∩ lowerCellSet o L Q, ρ (y Q) ≤ (1 + η) * ρ z) :
    ∑ Q ∈ I, ρ (y Q) * L ^ (d + 1) ≤ 1 + η + R * ((1 + 4 * L) ^ (d + 1) - 1) := by
  have := isProbabilityMeasure_mass hρ
  have hcm : ∀ Q, MeasurableSet (lowerCellSet o L Q) := fun Q => lowerTile_measurable _ _ _ _
  have hdis : ∀ Q Q', Q ≠ Q' → Disjoint (lowerCellSet o L Q) (lowerCellSet o L Q') := by
    intro Q Q' hne
    rw [Set.disjoint_left]
    intro z h1 h2
    exact hne (((lower_mem_cell hL).2 h1).symm.trans ((lower_mem_cell hL).2 h2))
  have hcf : ∀ Q, volume (lowerCellSet o L Q) ≠ ∞ := fun Q => by
    rw [lowerCellSet, lowerTile_volume]; finiteness
  have hR0 : 0 ≤ R := by
    have h0 : (0 : Pt d) ∈ box d := left_mem_Icc.2 zero_le_one
    exact (hρ.pos 0 (box_subset_slab h0)).le.trans (hR 0 h0)
  have h1 : ∀ Q ∈ I, ρ (y Q) * L ^ (d + 1) ≤ (1 + η) * (mass ρ).real (box d ∩ lowerCellSet o L Q) +
      R * volume.real (lowerCellSet o L Q \ box d) := by
    intro Q hQ
    have hv : volume.real (lowerCellSet o L Q) = L ^ (d + 1) := by
      rw [lowerCellSet, lowerTile_volume_real _ _ hL.le hL.le]; ring
    have hyQ := hy Q hQ
    have hpos := hρ.pos _ (box_subset_slab hyQ.1)
    have h2 := lower_mass_ge hρ (measurableSet_box.inter (hcm Q)) inter_subset_left
      (R := ρ (y Q) / (1 + η)) (by positivity) (fun z hz => by
        rw [div_le_iff₀ (by positivity), mul_comm]; exact h Q hQ z hz)
    have h3 := measureReal_inter_add_sdiff (μ := volume) (s := lowerCellSet o L Q) measurableSet_box
      (hcf Q)
    rw [← hv, ← h3, mul_add, inter_comm]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (hR _ hyQ.1) measureReal_nonneg)
    calc _ = (1 + η) * (ρ (y Q) / (1 + η) * volume.real (box d ∩ lowerCellSet o L Q)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hR0)
  · rw [← measureReal_biUnion_finset
      (fun Q _ Q' _ hne => (hdis Q Q' hne).mono inter_subset_right inter_subset_right)
      (fun Q _ => measurableSet_box.inter (hcm Q))]
    exact mul_le_of_le_one_right (by positivity) measureReal_le_one
  · rw [← measureReal_biUnion_finset
      (fun Q _ Q' _ hne => (hdis Q Q' hne).mono sdiff_subset sdiff_subset)
      (fun Q _ => (hcm Q).diff measurableSet_box)
      (fun Q _ => measure_ne_top_of_subset sdiff_subset (hcf Q))]
    have hbig : volume.real (Icc (fun _ => -(2 * L)) (fun _ => 1 + 2 * L) : Set (Pt d)) =
        (1 + 4 * L) ^ (d + 1) := by
      rw [measureReal_def, Real.volume_Icc_pi_toReal (fun _ => by linarith)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; ring
    have hbox : volume.real (box d) = 1 := by
      rw [measureReal_def, box, Real.volume_Icc_pi_toReal (fun _ => by simp)]; simp
    have hsub : box d ⊆ Icc (fun _ => -(2 * L)) (fun _ => 1 + 2 * L) := by
      intro z hz
      constructor <;> intro j
      · have := hz.1 j; simp only [Pi.zero_apply] at this; linarith
      · have := hz.2 j; simp only [Pi.one_apply] at this; linarith
    have hdiff := measureReal_sdiff (μ := volume) hsub measurableSet_box
      isCompact_Icc.measure_lt_top.ne
    rw [hbig, hbox] at hdiff
    rw [← hdiff]
    refine measureReal_mono ?_ ?_
    · refine iUnion₂_subset fun Q hQ => sdiff_subset_sdiff_left fun z hz => ?_
      have h4 := lower_cell_dist hL (hy Q hQ).2 hz
      have h5 := (hy Q hQ).1
      constructor <;> intro j <;> have h6 := (norm_le_pi_norm (z - y Q) j).trans h4 <;>
        rw [Real.norm_eq_abs, Pi.sub_apply, abs_le] at h6
      · have := h5.1 j; simp only [Pi.zero_apply] at this; linarith [h6.1]
      · have := h5.2 j; simp only [Pi.one_apply] at this; linarith [h6.2]
    · exact measure_ne_top_of_subset sdiff_subset isCompact_Icc.measure_lt_top.ne

/-- The values of the integer parts of finitely many bounded functions. -/
lemma lower_exists_finset {ι : Type} [Fintype ι] [DecidableEq ι] {S : Set (Pt d)}
    (G : ι → Pt d → ℝ) (hG : ∃ B, ∀ z ∈ S, ∀ i, |G i z| ≤ B) :
    ∃ T : Finset (ι → ℤ), ∀ z ∈ S, (fun i => ⌊G i z⌋) ∈ T := by
  obtain ⟨B, hB⟩ := hG
  refine ⟨Fintype.piFinset fun _ => Finset.Icc ⌊-B⌋ ⌊B⌋, fun z hz => ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  have := abs_le.1 (hB z hz i)
  exact Finset.mem_Icc.2 ⟨Int.floor_le_floor this.1, Int.floor_le_floor this.2⟩

lemma lower_bdd {ι : Type} [Fintype ι] (G : ι → Pt d → ℝ) (hG : ∀ i, ContinuousOn (G i) (box d)) :
    ∃ B, ∀ z ∈ box d, ∀ i, |G i z| ≤ B := by
  have : ContinuousOn (fun z i => G i z) (box d) := continuousOn_pi.2 hG
  obtain ⟨B, hB⟩ := isCompact_box.exists_bound_of_continuousOn this
  exact ⟨B, fun z hz i => (norm_le_pi_norm (fun i => G i z) i).trans (hB z hz)⟩

/-- The radius that normalizes the density. -/
lemma lower_radius (d : ℕ) {R : ℝ} (hR : 0 < R) : R * (R ^ (-(1 / ((d : ℝ) + 1)))) ^ (d + 1) = 1 ∧
    Real.log (R ^ (-(1 / ((d : ℝ) + 1)))) = -(1 / (d + 1) * Real.log R) := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    have : -(1 / ((d : ℝ) + 1)) * ((d + 1 : ℕ) : ℝ) = -1 := by push_cast; field_simp
    rw [this, Real.rpow_neg_one, mul_inv_cancel₀ hR.ne']
  · rw [Real.log_rpow hR]; ring

lemma lower_radius_anti (d : ℕ) {R R' : ℝ} (hR : 0 < R) (h : R ≤ R') :
    R' ^ (-(1 / ((d : ℝ) + 1))) ≤ R ^ (-(1 / ((d : ℝ) + 1))) :=
  Real.rpow_le_rpow_of_nonpos hR h (by
    have : (0 : ℝ) ≤ 1 / ((d : ℝ) + 1) := by positivity
    linarith)

/-- The integrand of the lower bound. -/
noncomputable def lowerPsi (ρ u : Pt d → ℝ) (z : Pt d) : ℝ :=
  1 / (d + 1) * Real.log (ρ z) - 1 / 2 * Real.log (q (grad u z))

lemma lower_meanLog_nonpos (S : Set (Pt d)) (n : ℕ) : meanLog S n ≤ 0 :=
  integral_nonpos fun x => by
    simp only [Pi.zero_apply]
    rw [← lvolOn_univ]
    exact (neg_log_factorial_le (r := rel (minkR d) x) univ).2

lemma lower_poi_nonpos (S : Set (Pt d)) {μ : ℝ} (hμ : 0 ≤ μ) : poi μ (meanLog S) ≤ 0 :=
  tsum_nonpos fun n => mul_nonpos_of_nonneg_of_nonpos (by positivity) (lower_meanLog_nonpos S n)

lemma lower_split_sub (v w : Pt d) : split (v - w) = split v - split w := by ext <;> simp [split]

/-- Length of a relation in the boosted frame. -/
lemma lower_boost_step {p : ℝ × EuclideanSpace ℝ (Fin d)} {φ : Pt d ≃L[ℝ] Pt d} {C m M : ℝ}
    (hφ : LowerBoost p φ C) (hm : 0 < m) (hlen : m ≤ len p) (hp2 : ‖p.2‖ ≤ M) (hp1 : p.1 ≤ M)
    {z z' : Pt d} (hc : CausalLE z z') {s l b : ℝ} (hs : z' 0 - z 0 ≤ s) (hl : 0 < l)
    (hb : 2 * (2 * M * s / m) ≤ l * b) (i : Fin d) :
    0 ≤ ((l⁻¹ • φ.symm z') 0 + (l⁻¹ • φ.symm z') i.succ) -
        ((l⁻¹ • φ.symm z) 0 + (l⁻¹ • φ.symm z) i.succ) ∧
      ((l⁻¹ • φ.symm z') 0 + (l⁻¹ • φ.symm z') i.succ) -
        ((l⁻¹ • φ.symm z) 0 + (l⁻¹ • φ.symm z) i.succ) ≤ b := by
  have hvc : Causal (split (z' - z)) := hc
  have hv0 : (z' - z) 0 ≤ s := hs
  have hgv : ((l⁻¹ • φ.symm z') 0 + (l⁻¹ • φ.symm z') i.succ) -
      ((l⁻¹ • φ.symm z) 0 + (l⁻¹ • φ.symm z) i.succ) =
      l⁻¹ * (φ.symm (z' - z) 0 + φ.symm (z' - z) i.succ) := by
    simp only [map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [hgv]
  generalize z' - z = v at hvc hv0
  generalize hw : φ.symm v = w
  have hv : v = φ w := by rw [← hw, φ.apply_symm_apply]
  have hwc : Causal (split w) := (hφ.causal w).1 (hv ▸ hvc)
  have hw0 : len p * w 0 = pair p (split v) := by rw [hv, hφ.pair_eq]
  have hM : 0 ≤ M := (norm_nonneg _).trans hp2
  have hv00 := lower_causal_nonneg hvc
  have hw00 := lower_causal_nonneg hwc
  have hpv : pair p (split v) ≤ 2 * M * v 0 := by
    have h7 := (abs_le.1 (abs_real_inner_le_norm p.2 (split v).2)).2
    have h8 : ‖(split v).2‖ ≤ v 0 := hvc
    have h9 := mul_le_mul hp2 h8 (norm_nonneg _) hM
    have h10 := mul_le_mul_of_nonneg_right hp1 hv00
    have h11 : (split v).1 = v 0 := rfl
    unfold pair
    rw [h11]
    linarith
  have hw1 : w 0 ≤ 2 * M * s / m := by
    rw [le_div_iff₀ hm]
    have h1 := mul_le_mul_of_nonneg_right hlen hw00
    have h2 := mul_le_mul_of_nonneg_left hv0 (by positivity : 0 ≤ 2 * M)
    linarith
  have h12 := lower_causal_add hwc i
  refine ⟨mul_nonneg (inv_nonneg.2 hl.le) h12.1, ?_⟩
  rw [inv_mul_le_iff₀ hl]
  linarith [h12.2]

lemma lower_G_le (d : ℕ) {e T r k ρy τ : ℝ} (he : 0 < e) (hT : 0 < T) (hr : 0 < r) (hk : 0 < k)
    (hρ : 0 < ρy) (hr3 : Real.log r = -(1 / ((d : ℝ) + 1) * Real.log ((1 + e) * ρy)))
    (hτ : τ = (1 + e) * T / (r * k)) :
    Real.log τ ≤ 1 / ((d : ℝ) + 1) * Real.log ρy - Real.log k + 2 * e + Real.log T := by
  have h2 : Real.log τ = Real.log (1 + e) + Real.log T - Real.log r - Real.log k := by
    rw [hτ, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hT.ne',
      Real.log_mul hr.ne' hk.ne']
    ring
  have h3 : Real.log (1 + e) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + e by positivity); linarith
  have h3' : 0 ≤ Real.log (1 + e) := Real.log_nonneg (by linarith)
  rw [Real.log_mul (by positivity) hρ.ne'] at hr3
  have h5 : 1 / ((d : ℝ) + 1) * Real.log (1 + e) ≤ e := by
    have : 1 / ((d : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith
  rw [h2, hr3]
  linarith

/-- **One cell**: the boosted cuts and the tiles. -/
lemma lower_cell_cuts (ν : Measure (Pt d)) [IsProbabilityMeasure ν] {u : Pt d → ℝ}
    (hu : ContDiffOn ℝ 1 u (slab d)) {m M : ℝ} (hb : LowerBounds u m M)
    {p : ℝ × EuclideanSpace ℝ (Fin d)} {φ : Pt d ≃L[ℝ] Pt d} {C : ℝ} (hφ : LowerBoost p φ C)
    (hlenm : m ≤ len p) (hp2 : ‖p.2‖ ≤ M) (hp1 : p.1 ≤ M)
    {l h K ε c L e A b₁ : ℝ} {B : Fin d → ℝ} (hl0 : 0 < l) (hh0 : 0 < h) (hK : 0 < K) (hε : 0 < ε)
    (hb₁ : 0 < b₁) {J₁ : ℕ} (hJ₁ : 2 ≤ J₁) (hJK : J₁ * b₁ = K)
    (hstep : 2 * (2 * M * (h / m) / m) ≤ l * (b₁ / 2))
    {τ : ℝ} (hτ : τ = (1 + ε) * h / (l * len p)) {S : Set (Pt d)} (hSb : S ⊆ box d)
    (haff : ∀ z ∈ S, |u z - c - pair p (split z)| ≤ ε * h / 2)
    (hS : S ⊆ lowerTile A B L L) (hL : 0 ≤ L) (he : l * (C * (K + τ)) ≤ e)
    {N : ℕ} {R R' : ℝ} (hR : 0 ≤ R) (hR0 : 0 ≤ R') (hR1 : N * R * l ^ (d + 1) = 1)
    (hR' : R' * Real.exp (τ * K ^ d / N) ≤ R)
    (hν : ν.restrict S ≤ ENNReal.ofReal R' • volume)
    {G : ℝ} (hG0 : 0 ≤ G) (hG : -poi (τ * K ^ d) (meanLog (tile d τ K)) ≤ τ * K ^ d * G)
    (hm : ∀ k : ℤ, MeasurableSet (S ∩ (fun z => ⌊u z / h⌋) ⁻¹' {k}))
    (I : Finset ℤ) (hI : ∀ z ∈ S, ⌊u z / h⌋ ∈ I) :
    0 ≤ N * R * (1 + ε) * (L + 4 * e) ^ (d + 1) - N * ν.real S ∧
    -∑ k ∈ I, lowerE ν N (S ∩ (fun z => ⌊u z / h⌋) ⁻¹' {k}) ≤
      G * (N * ν.real S + (1 + τ * K ^ d * Real.exp (τ * K ^ d)) *
        (N * R * (1 + ε) * (L + 4 * e) ^ (d + 1) - N * ν.real S)) +
      Real.log 2 * d * (N * ν.real S) / J₁ := by
  have hm0 := hb.pos
  let g : Fin d → Pt d → ℝ := fun i z => (l⁻¹ • φ.symm z) 0 + (l⁻¹ • φ.symm z) i.succ
  have hgc : ∀ i, Continuous (g i) := fun i =>
    ((continuous_apply 0).comp (φ.symm.continuous.const_smul l⁻¹)).add
      ((continuous_apply i.succ).comp (φ.symm.continuous.const_smul l⁻¹))
  obtain ⟨o, ho⟩ := lowerE_cuts ν N I (fun z => ⌊u z / h⌋) hI hm g
    (fun i => (hgc i).measurable) hb₁ hJ₁ (by
      intro z hz z' hz' hzz hzc i
      have hc : CausalLE z z' := hzc.1
      have h1 := hb.growth hu (box_subset_slab (hSb hz)) (box_subset_slab (hSb hz')) hc
      have h2 : u z' - u z < h := by
        have h5 := (Int.floor_eq_iff.1 (rfl : ⌊u z / h⌋ = ⌊u z / h⌋)).1
        have h6 := (Int.floor_eq_iff.1 (hzz.symm : ⌊u z' / h⌋ = ⌊u z / h⌋)).2
        rw [le_div_iff₀ hh0] at h5
        rw [div_lt_iff₀ hh0] at h6
        linarith
      have hv0 : z' 0 - z 0 ≤ h / m := by
        rw [le_div_iff₀ hm0, mul_comm]; linarith
      exact lower_boost_step hφ hm0 hlenm hp2 hp1 hc hv0 hl0 hstep i)
    (by
      obtain ⟨B', hB'⟩ := lower_bdd g fun i => (hgc i).continuousOn
      exact ⟨B', fun z hz => hB' z (hSb hz)⟩)
  rw [hJK] at ho
  obtain ⟨I₂, hI₂⟩ := lower_exists_finset (S := S) (fun i z => (g i z - o i) / K) (by
    obtain ⟨B', hB'⟩ := lower_bdd (fun i z => (g i z - o i) / K) fun i =>
      (((hgc i).sub continuous_const).div_const K).continuousOn
    exact ⟨B', fun z hz => hB' z (hSb hz)⟩)
  have hcov : ∀ z ∈ S, (⌊u z / h⌋, lowerCut g K o z) ∈ I ×ˢ I₂ := fun z hz =>
    Finset.mem_product.2 ⟨hI z hz, hI₂ z hz⟩
  have hcut := ho (I ×ˢ I₂) hcov
  obtain ⟨hW, hcell⟩ := lowerE_cell ν hφ hl0 hh0 hK hε o hτ haff hS hL he hR hR0 hR1 hR' hν
    hG0 hG (I ×ˢ I₂) hcov (fun v => by
      have : S ∩ lowerIdx u φ l h K o ⁻¹' {v} =
          (S ∩ (fun z => ⌊u z / h⌋) ⁻¹' {v.1}) ∩ lowerCut g K o ⁻¹' {v.2} := by
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.ext_iff, and_assoc]
        rfl
      rw [this]
      exact (hm _).inter (lowerCut_measurable (fun i => (hgc i).measurable) K o
        (measurableSet_singleton _)))
  refine ⟨hW, ?_⟩
  have hcell' : -∑ v ∈ I ×ˢ I₂, lowerE ν N
      (S ∩ (fun z => (⌊u z / h⌋, lowerCut g K o z)) ⁻¹' {v}) ≤ _ := hcell
  linarith

set_option maxHeartbeats 400000 in
/-- **One cell, with the boosted cuts.** -/
lemma lower_cell_final {ρ u : Pt d → ℝ} (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u) {m M : ℝ}
    (hb : LowerBounds u m M) {C : ℝ} (hC : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), Timelike p →
      m ^ 2 ≤ q p → p.1 ≤ M → ∃ φ, LowerBoost p φ C)
    {ρ₀ ρ₁ r₀ r₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρb : ∀ z ∈ box d, ρ₀ ≤ ρ z ∧ ρ z ≤ ρ₁)
    (hr₀ : r₀ = (2 * ρ₁) ^ (-(1 / ((d : ℝ) + 1)))) (hr₁ : r₁ = ρ₀ ^ (-(1 / ((d : ℝ) + 1))))
    {c ε T K e₂ Γ : ℝ} (hT : 0 < T) (hK : 0 < K) (he₂ : 0 < e₂) (he₂1 : e₂ ≤ 1)
    {J₁ : ℕ} (hJ₁ : 2 ≤ J₁) (hJK : J₁ * (8 * M * T / (m ^ 2 * r₀)) = K)
    (hlow : ∀ τ ∈ Icc (T / (r₁ * M)) (2 * T / (r₀ * m)),
      (τ * K ^ d) * (c - ε - Real.log τ) ≤ poi (τ * K ^ d) (meanLog (tile d τ K)))
    (hΓ : ∀ τ ∈ Icc (T / (r₁ * M)) (2 * T / (r₀ * m)),
      (1 + τ * K ^ d * Real.exp (τ * K ^ d)) * (Real.log τ + ε - c) ≤ Γ)
    {N : ℕ} {ℓ L : ℝ} (hℓ : 0 < ℓ) (hNℓ : N * ℓ ^ (d + 1) = 1) (hL : 0 ≤ L)
    (hexp : ∀ τ ∈ Icc (T / (r₁ * M)) (2 * T / (r₀ * m)),
      (1 + e₂ / 2) * Real.exp (τ * K ^ d / N) ≤ 1 + e₂)
    (hLe : (L + 4 * (ℓ * (r₁ * (C * (K + 2 * T / (r₀ * m)))))) ^ (d + 1) ≤ (1 + e₂) * L ^ (d + 1))
    {S : Set (Pt d)} (hSm : MeasurableSet S) (hSb : S ⊆ box d) {A : ℝ} {B : Fin d → ℝ}
    (hS : S ⊆ lowerTile A B L L) {y : Pt d} (hy : y ∈ S)
    (haff : ∀ z ∈ S, |u z - u y - pair (grad u y) (split (z - y))| ≤ e₂ * (T * ℓ) / 2)
    (hosc : ∀ z ∈ S, ρ z ≤ (1 + e₂ / 2) * ρ y)
    (hψ : ∀ z ∈ S, lowerPsi ρ u y ≤ lowerPsi ρ u z + ε)
    (hψi : Integrable (lowerPsi ρ u) (mass ρ))
    (hm : ∀ k : ℤ, MeasurableSet (S ∩ (fun z => ⌊u z / (T * ℓ)⌋) ⁻¹' {k}))
    (I : Finset ℤ) (hI : ∀ z ∈ S, ⌊u z / (T * ℓ)⌋ ∈ I) :
    -∑ k ∈ I, lowerE (mass ρ) N (S ∩ (fun z => ⌊u z / (T * ℓ)⌋) ⁻¹' {k}) ≤
      N * ∫ z in S, (lowerPsi ρ u z + (2 * e₂ + Real.log T + 2 * ε - c)) ∂(mass ρ) +
        N * Γ * ((1 + e₂) ^ 3 * (ρ y * L ^ (d + 1)) - (mass ρ).real S) +
        Real.log 2 * d * (N * (mass ρ).real S) / J₁ := by
  have := isProbabilityMeasure_mass hρ
  have hm0 := hb.pos
  have hyb := hSb hy
  have hys := box_subset_slab hyb
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp at hNℓ
    · exact_mod_cast h0
  set p := grad u y with hp
  have hpt : Timelike p := hb.timelike hys
  have hq := hb.q_ge hys
  have hpM := hb.upper y hys
  have hp0 : m ≤ p.1 := by linarith [hb.gap y hys, norm_nonneg (grad u y).2]
  have hM : 0 < M := by linarith
  obtain ⟨φ, hφ⟩ := hC p hpt hq hpM
  have hC0 := hφ.bound_nonneg
  have hlenm : m ≤ len p := by rw [len]; exact Real.le_sqrt_of_sq_le hq
  have hlen0 : 0 < len p := len_pos hpt
  have hlenM : len p ≤ M := by
    rw [len]
    refine Real.sqrt_le_iff.2 ⟨hM.le, ?_⟩
    unfold q
    nlinarith [sq_nonneg ‖p.2‖]
  -- normalization
  have hρy := hρb y hyb
  have hρy0 : 0 < ρ y := hρ₀.trans_le hρy.1
  set R := (1 + e₂) * ρ y with hR
  have hR0 : 0 < R := by positivity
  set r := R ^ (-(1 / ((d : ℝ) + 1))) with hr
  obtain ⟨hr2, hr3⟩ := lower_radius d hR0
  rw [← hr] at hr2 hr3
  have hr0 : 0 < r := Real.rpow_pos_of_pos hR0 _
  have hr₀r : r₀ ≤ r := by
    rw [hr₀]; exact lower_radius_anti d hR0 (by rw [hR]; nlinarith)
  have hrr₁ : r ≤ r₁ := by
    rw [hr₁]; exact lower_radius_anti d hρ₀ (by rw [hR]; nlinarith)
  have hr₀0 : 0 < r₀ := by
    rw [hr₀]; exact Real.rpow_pos_of_pos (by linarith) _
  have hr₁0 : 0 < r₁ := hr0.trans_le hrr₁
  set l := ℓ * r with hl
  have hl0 : 0 < l := by positivity
  set h := T * ℓ with hh
  have hh0 : 0 < h := by positivity
  set τ := (1 + e₂) * h / (l * len p) with hτ
  have hτ' : τ = (1 + e₂) * T / (r * len p) := by
    rw [hτ, hh, hl]; field_simp
  have hτ0 : 0 < τ := by positivity
  have hτI : τ ∈ Icc (T / (r₁ * M)) (2 * T / (r₀ * m)) := by
    rw [hτ']
    constructor
    · refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) ?_
      exact mul_le_mul hrr₁ hlenM hlen0.le hr₁0.le
    · refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) ?_
      exact mul_le_mul hr₀r hlenm hm0.le hr0.le
  set μ := τ * K ^ d with hμ
  have hμ0 : 0 < μ := by positivity
  set G := Real.log τ + ε - c with hG
  have hGp : -poi μ (meanLog (tile d τ K)) ≤ μ * G := by
    have := hlow τ hτI
    rw [hG]; linarith
  have hG0 : 0 ≤ G := by
    have h1 := lower_poi_nonpos (tile d τ K) hμ0.le
    by_contra hcon
    nlinarith
  -- the estimate of the tiles
  have hosc0 : (0 : ℝ) ≤ (1 + e₂ / 2) * ρ y := by positivity
  have hb₁ : 0 < 8 * M * T / (m ^ 2 * r₀) := by positivity
  have hstep : 2 * (2 * M * (h / m) / m) ≤ l * (8 * M * T / (m ^ 2 * r₀) / 2) := by
    calc _ = ℓ * r₀ * (8 * M * T / (m ^ 2 * r₀) / 2) := by rw [hh]; field_simp; ring
      _ ≤ _ := by rw [hl]; gcongr
  have haff' : ∀ z ∈ S, |u z - (u y - pair p (split y)) - pair p (split z)| ≤ e₂ * h / 2 := by
    intro z hz
    have := haff z hz
    rw [lower_split_sub] at this
    have h1 : pair p (split z - split y) = pair p (split z) - pair p (split y) := by
      simp only [pair, Prod.fst_sub, Prod.snd_sub, inner_sub_right]; ring
    rw [h1] at this
    calc _ = |u z - u y - (pair p (split z) - pair p (split y))| := by congr 1; ring
      _ ≤ _ := this
  have he : l * (C * (K + τ)) ≤ ℓ * (r₁ * (C * (K + 2 * T / (r₀ * m)))) := by
    rw [hl, mul_assoc]
    have := hτI.2
    gcongr
  have hNR : N * R * l ^ (d + 1) = 1 := by
    rw [hl, mul_pow]; linear_combination R * r ^ (d + 1) * hNℓ + hr2
  have hRR : (1 + e₂ / 2) * ρ y * Real.exp (τ * K ^ d / N) ≤ R := by
    calc _ = ρ y * ((1 + e₂ / 2) * Real.exp (τ * K ^ d / N)) := by ring
      _ ≤ ρ y * (1 + e₂) := mul_le_mul_of_nonneg_left (hexp τ hτI) hρy0.le
      _ = R := by rw [hR]; ring
  obtain ⟨hW, hcell⟩ := lower_cell_cuts (mass ρ) hu.smooth hb hφ hlenm
    (by linarith [hb.gap y hys]) hpM hl0 hh0 hK he₂ hb₁ hJ₁ hJK hstep hτ hSb haff' hS hL he
    hR0.le hosc0 hNR hRR (lower_mass_restrict_le hSm hSb hosc) hG0 hGp hm I hI
  clear hstep haff' he hNR hRR haff hosc hS
  -- the constants
  have hGH : ∀ z ∈ S, G ≤ lowerPsi ρ u z + (2 * e₂ + Real.log T + 2 * ε - c) := by
    intro z hz
    have h1 := hψ z hz
    have h2 := lower_G_le d he₂ hT hr0 hlen0 hρy0 (hr3.trans (by rw [hR])) hτ'
    rw [log_len hpt] at h2
    have h6 : lowerPsi ρ u y = 1 / (d + 1) * Real.log (ρ y) - 1 / 2 * Real.log (q p) := rfl
    rw [h6] at h1
    linarith only [h1, h2, hG]
  have hint : G * (mass ρ).real S ≤
      ∫ z in S, (lowerPsi ρ u z + (2 * e₂ + Real.log T + 2 * ε - c)) ∂(mass ρ) := by
    have h1 : ∫ _ in S, G ∂(mass ρ) = G * (mass ρ).real S := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h1]
    exact setIntegral_mono_on (integrable_const _).integrableOn
      (hψi.add (integrable_const _)).integrableOn hSm hGH
  have hWle : N * R * (1 + e₂) * (L + 4 * (ℓ * (r₁ * (C * (K + 2 * T / (r₀ * m)))))) ^ (d + 1) ≤
      N * ((1 + e₂) ^ 3 * (ρ y * L ^ (d + 1))) := by
    calc _ ≤ N * R * (1 + e₂) * ((1 + e₂) * L ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left hLe (by positivity)
      _ = _ := by rw [hR]; ring
  set W := N * R * (1 + e₂) * (L + 4 * (ℓ * (r₁ * (C * (K + 2 * T / (r₀ * m)))))) ^ (d + 1)
  have hΓ0 := hΓ τ hτI
  have hfin : (1 + μ * Real.exp μ) * G * (W - N * (mass ρ).real S) ≤
      N * Γ * ((1 + e₂) ^ 3 * (ρ y * L ^ (d + 1)) - (mass ρ).real S) := by
    have hΓ1 : 0 ≤ Γ := le_trans (by positivity) hΓ0
    calc _ ≤ Γ * (W - N * (mass ρ).real S) := mul_le_mul_of_nonneg_right hΓ0 hW
      _ ≤ Γ * (N * ((1 + e₂) ^ 3 * (ρ y * L ^ (d + 1))) - N * (mass ρ).real S) :=
          mul_le_mul_of_nonneg_left (by linarith) hΓ1
      _ = _ := by ring
  have hint' := mul_le_mul_of_nonneg_left hint hN.le
  calc _ ≤ G * (N * (mass ρ).real S + (1 + μ * Real.exp μ) * (W - N * (mass ρ).real S)) +
        Real.log 2 * d * (N * (mass ρ).real S) / J₁ := by linarith
    _ = N * (G * (mass ρ).real S) + (1 + μ * Real.exp μ) * G * (W - N * (mass ρ).real S) +
        Real.log 2 * d * (N * (mass ρ).real S) / J₁ := by ring
    _ ≤ _ := by linarith

/-- The constants of the construction for a fixed density: bounds, and the scale-free parameters. -/
structure LowerData (ρ u : Pt d → ℝ) (m M C ρ₀ ρ₁ r₀ r₁ c ε T K e₂ Γ : ℝ) (J₁ : ℕ) : Prop where
  dens : IsDensity ρ
  sol : IsTemporalSolution ρ u
  bounds : LowerBounds u m M
  boost : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), Timelike p → m ^ 2 ≤ q p → p.1 ≤ M →
    ∃ φ, LowerBoost p φ C
  pos : 0 < ρ₀
  rho : ∀ z ∈ box d, ρ₀ ≤ ρ z ∧ ρ z ≤ ρ₁
  r₀_eq : r₀ = (2 * ρ₁) ^ (-(1 / ((d : ℝ) + 1)))
  r₁_eq : r₁ = ρ₀ ^ (-(1 / ((d : ℝ) + 1)))
  T_pos : 0 < T
  K_pos : 0 < K
  e_pos : 0 < e₂
  e_le : e₂ ≤ 1
  J_ge : 2 ≤ J₁
  J_eq : J₁ * (8 * M * T / (m ^ 2 * r₀)) = K
  low : ∀ τ ∈ Icc (T / (r₁ * M)) (2 * T / (r₀ * m)),
    (τ * K ^ d) * (c - ε - Real.log τ) ≤ poi (τ * K ^ d) (meanLog (tile d τ K))
  gam : ∀ τ ∈ Icc (T / (r₁ * M)) (2 * T / (r₀ * m)),
    (1 + τ * K ^ d * Real.exp (τ * K ^ d)) * (Real.log τ + ε - c) ≤ Γ
  gam_pos : 0 ≤ Γ

/-- **The mean, for a fixed size of the sample.** -/
lemma lower_mean_fixed {ρ u : Pt d → ℝ} {m M C ρ₀ ρ₁ r₀ r₁ c ε T K e₂ Γ : ℝ} {J₁ : ℕ}
    (D : LowerData ρ u m M C ρ₀ ρ₁ r₀ r₁ c ε T K e₂ Γ J₁) {H₀ : ℝ}
    (hH₀ : ∀ z ∈ box d, |lowerPsi ρ u z + (2 * e₂ + Real.log T + 2 * ε - c)| ≤ H₀)
    (hψi : Integrable (lowerPsi ρ u) (mass ρ))
    {N : ℕ} {ℓ L : ℝ} (hℓ : 0 < ℓ) (hNℓ : N * ℓ ^ (d + 1) = 1) {J₂ : ℕ} (hJ₂ : 2 ≤ J₂)
    (hL : L = J₂ * (4 * (T * ℓ) / m))
    (hexp : ∀ τ ∈ Icc (T / (r₁ * M)) (2 * T / (r₀ * m)),
      (1 + e₂ / 2) * Real.exp (τ * K ^ d / N) ≤ 1 + e₂)
    (hLe : (L + 4 * (ℓ * (r₁ * (C * (K + 2 * T / (r₀ * m)))))) ^ (d + 1) ≤ (1 + e₂) * L ^ (d + 1))
    (haff : ∀ x ∈ box d, ∀ z ∈ box d, ‖z - x‖ ≤ 2 * L →
      |u z - u x - pair (grad u x) (split (z - x))| ≤ e₂ * (T * ℓ) / 2)
    (hosc : ∀ x ∈ box d, ∀ z ∈ box d, ‖z - x‖ ≤ 2 * L → ρ z ≤ (1 + e₂ / 2) * ρ x)
    (hψ : ∀ x ∈ box d, ∀ z ∈ box d, ‖z - x‖ ≤ 2 * L → lowerPsi ρ u x ≤ lowerPsi ρ u z + ε)
    {n : ℕ} (hn : 1 / (T * ℓ) < n) {σ : ℝ}
    (hσ : (mass ρ).real (lowerCore d (T * ℓ / m))ᶜ = σ) :
    N * Real.log (1 / n) - Real.log N * (N * σ) - Real.log 2 * (d + 1) * N / J₂ -
      Real.log 2 * d * N / J₁ -
      N * (∫ z, (lowerPsi ρ u z + (2 * e₂ + Real.log T + 2 * ε - c)) ∂(mass ρ) + H₀ * σ) -
      N * Γ * ((1 + e₂) ^ 3 * (1 + e₂ + ρ₁ * ((1 + 4 * L) ^ (d + 1) - 1)) - (1 - σ)) ≤
      ∫ x : Fin N → Pt d, lvol (rel (torusR d) x) ∂(Measure.pi fun _ => mass ρ) := by
  classical
  have hρ := D.dens
  have hu := D.sol
  have hb := D.bounds
  have hm0 := hb.pos
  have hT := D.T_pos
  have he₂ := D.e_pos
  have := isProbabilityMeasure_mass hρ
  set h := T * ℓ with hh
  have hh0 : 0 < h := by positivity
  have hJ₂0 : (0 : ℝ) < J₂ := by exact_mod_cast (by omega : 0 < J₂)
  have hL0 : 0 < L := by rw [hL]; positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  set S := lowerCore d (h / m) with hS
  have hSm : MeasurableSet S := lowerCore_measurable d _
  have hSb : S ⊆ box d := fun z hz => hz.1
  have h01 : ∀ x ∈ slab d, u x ∈ Icc (0 : ℝ) 1 := (hu.isCompetitor).mem_Icc
  let f : Pt d → ℤ := fun z => ⌊u z / h⌋
  have hfm : ∀ P ⊆ box d, MeasurableSet P → ∀ k : ℤ, MeasurableSet (P ∩ f ⁻¹' {k}) := by
    intro P hP hPm k
    have h1 : P ∩ f ⁻¹' {k} = P ∩ (box d).indicator u ⁻¹' {y | ⌊y / h⌋ = k} := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, f]
      refine and_congr_right fun hz => ?_
      rw [indicator_of_mem (hP hz)]
    rw [h1]
    have h2 : Measurable ((box d).indicator u) := by
      have h3 := (hu.smooth.continuousOn.mono box_subset_slab)
      rw [← piecewise_eq_indicator]
      exact h3.measurable_piecewise continuousOn_const measurableSet_box
    exact hPm.inter (h2 ((measurable_id.div_const h).floor (measurableSet_singleton k)))
  -- levels and seams
  have hlev := lower_levels hρ hb hu.smooth hu.periodic h01 hh0 (le_refl (h / m)) hn N
    (hfm S hSb hSm)
  rw [hσ] at hlev
  let I : Finset ℤ := (Finset.range n).map Nat.castEmbedding
  have hI : ∀ z ∈ S, f z ∈ I := by
    intro z hz
    have h1 := h01 z (box_subset_slab (hSb hz))
    have h2 : 0 ≤ f z := Int.floor_nonneg.2 (div_nonneg h1.1 hh0.le)
    have h3 : f z < n := by
      rw [Int.floor_lt]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right h1.2 hh0.le) (by exact_mod_cast hn)
    exact Finset.mem_map.2 ⟨(f z).toNat, Finset.mem_range.2 (by omega),
      Int.toNat_of_nonneg h2⟩
  have hsumI : ∑ k ∈ Finset.range n, lowerE (mass ρ) N (S ∩ {z | ⌊u z / h⌋ = (k : ℤ)}) =
      ∑ k ∈ I, lowerE (mass ρ) N (S ∩ f ⁻¹' {k}) := by
    rw [Finset.sum_map]; rfl
  rw [hsumI] at hlev
  -- cells
  obtain ⟨o, ho⟩ := lowerE_cuts (mass ρ) N I f hI (hfm S hSb hSm) (lowerSh (d := d))
    (fun i => (lowerSh_continuous i).measurable) (b := 4 * h / m) (by positivity) hJ₂ (by
      intro z hz z' hz' hzz hzc i
      have hc : CausalLE z z' := hzc.1
      have h1 := hb.growth hu.smooth (box_subset_slab (hSb hz)) (box_subset_slab (hSb hz')) hc
      have h2 : u z' - u z < h := by
        have h5 := (Int.floor_eq_iff.1 (rfl : ⌊u z / h⌋ = ⌊u z / h⌋)).1
        have h6 := (Int.floor_eq_iff.1 (hzz.symm : ⌊u z' / h⌋ = ⌊u z / h⌋)).2
        rw [le_div_iff₀ hh0] at h5
        rw [div_lt_iff₀ hh0] at h6
        linarith
      have hv0 : z' 0 - z 0 ≤ h / m := by
        rw [le_div_iff₀ hm0, mul_comm]; linarith
      have hv1 := lower_causal_nonneg hc
      have hv2 := fun i => lower_causal_add hc i
      simp only [Pi.sub_apply] at hv1 hv2
      have h7 : 4 * h / m / 2 = 2 * (h / m) := by ring
      rw [h7]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [lowerSh, Fin.cons_zero]
        constructor <;> linarith
      · simp only [lowerSh, Fin.cons_succ]
        constructor <;> linarith [(hv2 j).1, (hv2 j).2])
    (by
      obtain ⟨B', hB'⟩ := lower_bdd (lowerSh (d := d)) fun i => (lowerSh_continuous i).continuousOn
      exact ⟨B', fun z hz => hB' z (hSb hz)⟩)
  rw [← hL] at ho
  obtain ⟨I₂, hI₂⟩ := lower_exists_finset (S := S) (fun i z => (lowerSh i z - o i) / L) (by
    obtain ⟨B', hB'⟩ := lower_bdd (fun i z => (lowerSh (d := d) i z - o i) / L) fun i =>
      (((lowerSh_continuous i).sub continuous_const).div_const L).continuousOn
    exact ⟨B', fun z hz => hB' z (hSb hz)⟩)
  have hcut := ho (I ×ˢ I₂) fun z hz => Finset.mem_product.2 ⟨hI z hz, hI₂ z hz⟩
  let SQ : (Fin (d + 1) → ℤ) → Set (Pt d) := fun Q => S ∩ lowerCellSet o L Q
  have hSQm : ∀ Q, MeasurableSet (SQ Q) := fun Q => hSm.inter (lowerTile_measurable _ _ _ _)
  have hSQ : ∀ k Q, S ∩ (fun z => (f z, lowerCut lowerSh L o z)) ⁻¹' {(k, Q)} =
      SQ Q ∩ f ⁻¹' {k} := by
    intro k Q
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.mk.injEq, SQ,
      ← lower_mem_cell hL0]
    tauto
  let I₃ := I₂.filter fun Q => (SQ Q).Nonempty
  have hsum1 : ∑ v ∈ I ×ˢ I₂, lowerE (mass ρ) N
      (S ∩ (fun z => (f z, lowerCut lowerSh L o z)) ⁻¹' {v}) =
      ∑ Q ∈ I₃, ∑ k ∈ I, lowerE (mass ρ) N (SQ Q ∩ f ⁻¹' {k}) := by
    rw [Finset.sum_product_right, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp only [hSQ]
    split_ifs with hQ
    · rfl
    · rw [not_nonempty_iff_eq_empty.1 hQ]
      simp [lowerE_empty]
  rw [hsum1] at hcut
  have hne : ∀ Q, ∃ y, Q ∈ I₃ → y ∈ SQ Q := fun Q => by
    by_cases hQ : Q ∈ I₃
    · obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hQ).2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hQ⟩
  choose y hy using hne
  have hdist : ∀ Q ∈ I₃, ∀ z ∈ lowerCellSet o L Q, ‖z - y Q‖ ≤ 2 * L := fun Q hQ z hz =>
    lower_cell_dist hL0 (hy Q hQ).2 hz
  set H : Pt d → ℝ := fun z => lowerPsi ρ u z + (2 * e₂ + Real.log T + 2 * ε - c) with hH
  have hHi : Integrable H (mass ρ) := hψi.add (integrable_const _)
  have hcell : ∀ Q ∈ I₃, -∑ k ∈ I, lowerE (mass ρ) N (SQ Q ∩ f ⁻¹' {k}) ≤
      N * ∫ z in SQ Q, H z ∂(mass ρ) +
        N * Γ * ((1 + e₂) ^ 3 * (ρ (y Q) * L ^ (d + 1)) - (mass ρ).real (SQ Q)) +
        Real.log 2 * d * (N * (mass ρ).real (SQ Q)) / J₁ := by
    intro Q hQ
    have hyQ := hy Q hQ
    have hsub : SQ Q ⊆ box d := inter_subset_left.trans hSb
    exact lower_cell_final hρ hu hb D.boost D.pos D.rho D.r₀_eq D.r₁_eq hT D.K_pos he₂ D.e_le
      D.J_ge D.J_eq D.low D.gam hℓ hNℓ hL0.le hexp hLe (hSQm Q) hsub inter_subset_right hyQ
      (fun z hz => haff _ (hsub hyQ) z (hsub hz) (hdist Q hQ z hz.2))
      (fun z hz => hosc _ (hsub hyQ) z (hsub hz) (hdist Q hQ z hz.2))
      (fun z hz => hψ _ (hsub hyQ) z (hsub hz) (hdist Q hQ z hz.2)) hψi
      (hfm _ hsub (hSQm Q)) I (fun z hz => hI z hz.1)
  have hdis : (I₃ : Set (Fin (d + 1) → ℤ)).PairwiseDisjoint SQ := by
    intro Q _ Q' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z h1 h2
    exact hne (((lower_mem_cell hL0).2 h1.2).symm.trans ((lower_mem_cell hL0).2 h2.2))
  have hUn : ⋃ Q ∈ I₃, SQ Q = S := by
    ext z
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨Q, _, hz⟩; exact hz.1
    · intro hz
      have hz' : z ∈ SQ (lowerCut lowerSh L o z) := ⟨hz, (lower_mem_cell hL0).1 rfl⟩
      exact ⟨_, Finset.mem_filter.2 ⟨hI₂ z hz, z, hz'⟩, hz'⟩
  have hmassS : ∑ Q ∈ I₃, (mass ρ).real (SQ Q) = 1 - σ := by
    rw [← measureReal_biUnion_finset hdis (fun Q _ => hSQm Q), hUn, ← hσ,
      probReal_compl_eq_one_sub hSm]
    ring
  have hσ0 : 0 ≤ σ := hσ ▸ measureReal_nonneg
  have hintS : ∑ Q ∈ I₃, ∫ z in SQ Q, H z ∂(mass ρ) ≤ ∫ z, H z ∂(mass ρ) + H₀ * σ := by
    rw [← integral_biUnion_finset I₃ (fun Q _ => hSQm Q) hdis (fun Q _ => hHi.integrableOn), hUn,
      ← integral_add_compl hSm hHi]
    have h1 : ‖∫ z in Sᶜ, H z ∂(mass ρ)‖ ≤ H₀ * (mass ρ).real Sᶜ := by
      refine norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) ?_
      refine ae_restrict_of_ae ?_
      filter_upwards [(mass_ac ρ).ae_le (ae_restrict_mem measurableSet_box)] with z hz
      exact hH₀ z hz
    rw [hσ, Real.norm_eq_abs] at h1
    linarith [(abs_le.1 h1).1]
  have hriem := lower_cells_sum hρ he₂.le hL0 (fun z hz => (D.rho z hz).2) I₃ y (o := o)
    (fun Q hQ => ⟨hSb (hy Q hQ).1, (hy Q hQ).2⟩) (fun Q hQ z hz => by
      have h1 := hosc z hz.1 (y Q) (hSb (hy Q hQ).1) (by
        rw [norm_sub_rev]; exact hdist Q hQ z hz.2)
      have h2 := hρ.pos z (box_subset_slab hz.1)
      nlinarith)
  have htot := Finset.sum_le_sum hcell
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hmassS, ← Finset.sum_div,
    ← Finset.mul_sum, ← Finset.mul_sum, hmassS] at htot
  have h1 := mul_le_mul_of_nonneg_left hintS hN
  have h2 : N * Γ * ((1 + e₂) ^ 3 * ∑ Q ∈ I₃, ρ (y Q) * L ^ (d + 1) - (1 - σ)) ≤
      N * Γ * ((1 + e₂) ^ 3 * (1 + e₂ + ρ₁ * ((1 + 4 * L) ^ (d + 1) - 1)) - (1 - σ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hN D.gam_pos)
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hriem (by positivity)) _
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : Real.log 2 * d * (N * (1 - σ)) / J₁ ≤ Real.log 2 * d * N / J₁ := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h4 : Real.log 2 * ((d + 1 : ℕ) : ℝ) * (N * (mass ρ).real S) / J₂ ≤
      Real.log 2 * (d + 1) * N / J₂ := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    push_cast
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hN measureReal_le_one) (by positivity)
  linarith

lemma lower_psi_continuousOn {ρ u : Pt d → ℝ} (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u) :
    ContinuousOn (lowerPsi ρ u) (slab d) := by
  refine (continuousOn_const.mul (hρ.continuousOn.log fun z hz => (hρ.pos z hz).ne')).sub
    (continuousOn_const.mul (ContinuousOn.log ?_ fun z hz => (hu.timelike z hz).q_pos.ne'))
  exact continuous_q.comp_continuousOn (continuousOn_grad hu.smooth)

/-- The microscopic length `N ^ (-1 / (d + 1))`. -/
noncomputable def lowerLen (d N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / ((d : ℝ) + 1)))

lemma lowerLen_facts (d : ℕ) {N : ℕ} (hN : 0 < N) : 0 < lowerLen d N ∧
    N * lowerLen d N ^ (d + 1) = 1 ∧ Real.log (lowerLen d N) = -(1 / (d + 1) * Real.log N) := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨Real.rpow_pos_of_pos h _, lower_radius d h⟩

lemma lowerLen_tendsto (d : ℕ) : Tendsto (lowerLen d) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / ((d : ℝ) + 1))).comp
    tendsto_natCast_atTop_atTop

lemma lowerLen_log_tendsto (d : ℕ) :
    Tendsto (fun N : ℕ => Real.log N * lowerLen d N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.log y / y ^ (1 / ((d : ℝ) + 1))) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by positivity)).tendsto_div_nhds_zero
  refine (h1.comp tendsto_natCast_atTop_atTop).congr fun N => ?_
  simp only [Function.comp, lowerLen]
  rw [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

/-- The parameters `T`, `K`, `J₁`. -/
lemma lower_choose_TK {c : ℝ} (hc : IsSlabConst d c) {m M r₀ r₁ : ℝ} (hm : 0 < m)
    (hmM : m ≤ M) (hr₀ : 0 < r₀) (hr : r₀ ≤ r₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ T K : ℝ, ∃ J₁ : ℕ, 1 ≤ T ∧ 0 < K ∧ 2 ≤ J₁ ∧ Real.log 2 * d / J₁ ≤ ε ∧
      J₁ * (8 * M * T / (m ^ 2 * r₀)) = K ∧
      ∀ τ ∈ Icc (T / (r₁ * M)) (2 * T / (r₀ * m)),
        (τ * K ^ d) * (c - ε - Real.log τ) ≤ poi (τ * K ^ d) (meanLog (tile d τ K)) := by
  have hM : 0 < M := hm.trans_le hmM
  have hr₁ : 0 < r₁ := hr₀.trans_le hr
  have h1 := hc.low (1 / (r₁ * M)) (2 / (r₀ * m)) (by positivity)
    (div_le_div₀ (by norm_num) (by norm_num) (by positivity)
      (mul_le_mul hr hmM hm.le hr₁.le)) ε hε
  obtain ⟨T, h2, hT⟩ := (h1.and (eventually_ge_atTop 1)).exists
  have hT0 : 0 < T := by linarith
  have hb : 0 < 8 * M * T / (m ^ 2 * r₀) := by positivity
  have h3 : Tendsto (fun J : ℕ => (J : ℝ) * (8 * M * T / (m ^ 2 * r₀))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hb
  have h4 : ∀ᶠ J : ℕ in atTop, Real.log 2 * d / J ≤ ε :=
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2 * d)).eventually (ge_mem_nhds hε)
  obtain ⟨J₁, h5, h6, h7⟩ := ((h3.eventually h2).and (h4.and (eventually_ge_atTop 2))).exists
  have hJ : (0 : ℝ) < J₁ := by exact_mod_cast (by omega : 0 < J₁)
  refine ⟨T, _, J₁, hT, by positivity, h7, h6, rfl, fun τ hτ => h5 τ ?_⟩
  rwa [show 1 / (r₁ * M) * T = T / (r₁ * M) by ring,
    show 2 / (r₀ * m) * T = 2 * T / (r₀ * m) by ring]

lemma lower_cube_le {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    (1 + e) ^ 3 * (1 + e + e) - (1 - e) ≤ 24 * e := by
  have h2 : e ^ 2 ≤ e := by nlinarith
  have h3 : e ^ 3 ≤ e := by nlinarith
  have h4 : e ^ 4 ≤ e := by nlinarith [mul_nonneg h0 h0]
  nlinarith

/-- All the constants. -/
lemma lower_exists_data {ρ u : Pt d → ℝ} (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u) {c : ℝ}
    (hc : IsSlabConst d c) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ m M C ρ₀ ρ₁ r₀ r₁ T K e₂ Γ : ℝ, ∃ J₁ : ℕ,
      LowerData ρ u m M C ρ₀ ρ₁ r₀ r₁ c ε T K e₂ Γ J₁ ∧ 1 ≤ T ∧ Real.log 2 * d / J₁ ≤ ε ∧
        e₂ ≤ ε ∧ Γ * (24 * e₂) ≤ ε := by
  obtain ⟨m, M, hb⟩ := lower_exists_bounds hu
  have hm := hb.pos
  have h0 : (0 : Pt d) ∈ box d := left_mem_Icc.2 zero_le_one
  have hmM : m ≤ M := by
    have h1 := hb.gap 0 (box_subset_slab h0)
    have h2 := hb.upper 0 (box_subset_slab h0)
    linarith [norm_nonneg (grad u 0).2]
  obtain ⟨C, hC⟩ := exists_boost d (m := m ^ 2) (M := M) (by positivity)
  have hρc := hρ.continuousOn.mono (box_subset_slab (d := d))
  obtain ⟨a, ha, hmin⟩ := isCompact_box.exists_isMinOn ⟨0, h0⟩ hρc
  obtain ⟨b, hb', hmax⟩ := isCompact_box.exists_isMaxOn ⟨0, h0⟩ hρc
  have hρ₀ : 0 < ρ a := hρ.pos a (box_subset_slab ha)
  have hab : ρ a ≤ ρ b := hmin hb'
  have hr₀ : 0 < (2 * ρ b) ^ (-(1 / ((d : ℝ) + 1))) := Real.rpow_pos_of_pos (by linarith) _
  have hr := lower_radius_anti d hρ₀ (show ρ a ≤ 2 * ρ b by linarith)
  obtain ⟨T, K, J₁, hT, hK, hJ, hJε, hJK, hlow⟩ := lower_choose_TK hc hm hmM
    hr₀ hr hε
  set r₀ := (2 * ρ b) ^ (-(1 / ((d : ℝ) + 1)))
  set r₁ := (ρ a) ^ (-(1 / ((d : ℝ) + 1)))
  have hT0 : 0 < T := by linarith
  have hM : 0 < M := hm.trans_le hmM
  have hr₁ : 0 < r₁ := hr₀.trans_le hr
  set t := 2 * T / (r₀ * m) with ht
  have ht0 : 0 < t := by positivity
  set Γ := (1 + t * K ^ d * Real.exp (t * K ^ d)) * (|Real.log t| + ε + |c|) with hΓ
  have hΓ0 : 0 < Γ := by positivity
  have he : 0 < min ε (ε / (24 * Γ)) := by positivity
  refine ⟨m, M, C, ρ a, ρ b, r₀, r₁, T, K, min ε (ε / (24 * Γ)), Γ, J₁,
    ⟨hρ, hu, hb, fun p hp h1 h2 => ?_, hρ₀, fun z hz => ⟨hmin hz, hmax hz⟩, rfl, rfl, hT0, hK, he,
      (min_le_left _ _).trans hε1, hJ, hJK, hlow, fun τ hτ => ?_, hΓ0.le⟩, hT, hJε,
      min_le_left _ _, ?_⟩
  · obtain ⟨φ, h3, h4, -, h5, h6, -⟩ := hC p hp h1 h2
    exact ⟨φ, hp, h3, h4, h5, h6⟩
  · have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ.1
    have h1 : Real.log τ ≤ |Real.log t| :=
      (Real.log_le_log hτ0 hτ.2).trans (le_abs_self _)
    have h2 : Real.log τ + ε - c ≤ |Real.log t| + ε + |c| := by linarith [neg_abs_le c]
    have h3 : τ * K ^ d ≤ t * K ^ d := mul_le_mul_of_nonneg_right hτ.2 (by positivity)
    have h4 : 1 + τ * K ^ d * Real.exp (τ * K ^ d) ≤ 1 + t * K ^ d * Real.exp (t * K ^ d) := by
      gcongr
    calc _ ≤ (1 + τ * K ^ d * Real.exp (τ * K ^ d)) * (|Real.log t| + ε + |c|) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
  · calc _ ≤ Γ * (24 * (ε / (24 * Γ))) := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp

lemma lower_energy {ρ u : Pt d → ℝ} (hρ : IsDensity ρ) :
    ∫ z, lowerPsi ρ u z ∂(mass ρ) = -energy ρ u := by
  rw [lower_integral_mass hρ, energy, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [lowerPsi]; ring

/-- **The mean.** -/
lemma lower_mean {ρ u : Pt d → ℝ} (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u) {c : ℝ}
    (hc : IsSlabConst d c) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ N : ℕ in atTop, -(N / (d + 1) * Real.log N) + N * (energy ρ u + c - 12 * ε) ≤
      ∫ x : Fin N → Pt d, lvol (rel (torusR d) x) ∂(Measure.pi fun _ => mass ρ) := by
  have := isProbabilityMeasure_mass hρ
  obtain ⟨m, M, C, ρ₀, ρ₁, r₀, r₁, T, K, e₂, Γ, J₁, D, hT1, hJ₁, he₂ε, hΓε⟩ :=
    lower_exists_data hρ hu hc hε hε1
  have hm := D.bounds.pos
  have hT := D.T_pos
  have hK := D.K_pos
  have he₂ := D.e_pos
  have h0 : (0 : Pt d) ∈ box d := left_mem_Icc.2 zero_le_one
  have hρ₁ : 0 < ρ₁ := D.pos.trans_le ((D.rho 0 h0).1.trans (D.rho 0 h0).2)
  -- the function `ψ`
  have hψc := lower_psi_continuousOn hρ hu
  obtain ⟨H₀, hH₀⟩ := isCompact_box.exists_bound_of_continuousOn
    ((hψc.mono box_subset_slab).add (continuousOn_const (c := 2 * e₂ + Real.log T + 2 * ε - c)))
  have hH₀0 : 0 ≤ H₀ := (norm_nonneg _).trans (hH₀ 0 h0)
  have hψi : Integrable (lowerPsi ρ u) (mass ρ) := by
    obtain ⟨B, hB⟩ := isCompact_box.exists_bound_of_continuousOn (hψc.mono box_subset_slab)
    refine Integrable.of_bound (C := B) ?_ ?_
    · exact ((hψc.mono box_subset_slab).aestronglyMeasurable measurableSet_box).mono_ac (mass_ac ρ)
    · filter_upwards [(mass_ac ρ).ae_le (ae_restrict_mem measurableSet_box)] with z hz
      exact hB z hz
  -- the parameter `J₂`
  set β := 4 * T / m with hβ
  have hβ0 : 0 < β := by positivity
  set e₀ := r₁ * (C * (K + 2 * T / (r₀ * m))) with he₀
  obtain ⟨J₂, hJ₂2, hJ₂ε, hJ₂e⟩ : ∃ J₂ : ℕ, 2 ≤ J₂ ∧ Real.log 2 * (d + 1) / J₂ ≤ ε ∧
      (J₂ * β + 4 * e₀) ^ (d + 1) ≤ (1 + e₂) * (J₂ * β) ^ (d + 1) := by
    have h1 : ∀ᶠ J : ℕ in atTop, Real.log 2 * (d + 1) / J ≤ ε :=
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2 * (d + 1))).eventually (ge_mem_nhds hε)
    have h2 : Tendsto (fun J : ℕ => (1 + 4 * e₀ / β / J) ^ (d + 1)) atTop
        (𝓝 ((1 + 0) ^ (d + 1))) :=
      ((tendsto_const_div_atTop_nhds_zero_nat _).const_add 1).pow _
    have h3 : ∀ᶠ J : ℕ in atTop, (1 + 4 * e₀ / β / J) ^ (d + 1) ≤ 1 + e₂ :=
      h2.eventually (ge_mem_nhds (by simpa using he₂))
    obtain ⟨J, h4, h5, h6⟩ := (h1.and (h3.and (eventually_ge_atTop 2))).exists
    have hJ : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
    refine ⟨J, h6, h4, ?_⟩
    calc _ = (1 + 4 * e₀ / β / J) ^ (d + 1) * (J * β) ^ (d + 1) := by
          rw [← mul_pow]; congr 1; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)
  have hJ₂0 : (0 : ℝ) < J₂ := by exact_mod_cast (by omega : 0 < J₂)
  set L₀ := J₂ * β with hL₀
  have hL₀0 : 0 < L₀ := by positivity
  -- moduli of continuity
  obtain ⟨δ₁, hδ₁, haff⟩ := lower_affine hu.smooth (ε := e₂ * T / (4 * L₀)) (by positivity)
  obtain ⟨δ₂, hδ₂, hosc⟩ := lower_unif hρ.continuousOn (ε := e₂ / 2 * ρ₀)
    (mul_pos (by positivity) D.pos)
  obtain ⟨δ₃, hδ₃, hψ⟩ := lower_unif hψc hε
  -- eventual properties
  have hℓ := lowerLen_tendsto d
  have ev1 : ∀ δ > 0, ∀ᶠ N : ℕ in atTop, 2 * (lowerLen d N * L₀) < δ := fun δ hδ => by
    have h1 : Tendsto (fun N : ℕ => 2 * (lowerLen d N * L₀)) atTop (𝓝 (2 * (0 * L₀))) :=
      (hℓ.mul_const L₀).const_mul 2
    exact h1.eventually (gt_mem_nhds (by simpa using hδ))
  have ev2 : ∀ᶠ N : ℕ in atTop,
      (1 + e₂ / 2) * Real.exp (2 * T / (r₀ * m) * K ^ d / N) ≤ 1 + e₂ := by
    have h1 : Tendsto (fun N : ℕ => (1 + e₂ / 2) * Real.exp (2 * T / (r₀ * m) * K ^ d / N)) atTop
        (𝓝 ((1 + e₂ / 2) * Real.exp 0)) :=
      ((Real.continuous_exp.tendsto 0).comp
        (tendsto_const_div_atTop_nhds_zero_nat _)).const_mul _
    exact h1.eventually (ge_mem_nhds (by simp; linarith))
  have ev3 : ∀ᶠ N : ℕ in atTop, ρ₁ * ((1 + 4 * (lowerLen d N * L₀)) ^ (d + 1) - 1) ≤ e₂ := by
    have h1 : Tendsto (fun N : ℕ => ρ₁ * ((1 + 4 * (lowerLen d N * L₀)) ^ (d + 1) - 1)) atTop
        (𝓝 (ρ₁ * ((1 + 4 * (0 * L₀)) ^ (d + 1) - 1))) :=
      (((((hℓ.mul_const L₀).const_mul 4).const_add 1).pow _).sub_const 1).const_mul ρ₁
    exact h1.eventually (ge_mem_nhds (by simpa using he₂))
  set s := d * (2 * (ρ₁ * (T / m))) with hs
  have ev4 : ∀ B δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, B * (s * lowerLen d N) ≤ δ := fun B δ hδ => by
    have h1 : Tendsto (fun N : ℕ => B * (s * lowerLen d N)) atTop (𝓝 (B * (s * 0))) :=
      (hℓ.const_mul s).const_mul B
    exact h1.eventually (ge_mem_nhds (by simpa using hδ))
  have ev5 : ∀ᶠ N : ℕ in atTop, Real.log N * (s * lowerLen d N) ≤ ε := by
    have h1 : Tendsto (fun N : ℕ => s * (Real.log N * lowerLen d N)) atTop (𝓝 (s * 0)) :=
      (lowerLen_log_tendsto d).const_mul s
    refine (h1.eventually (ge_mem_nhds (by simpa using hε))).mono fun N hN => ?_
    linarith [show Real.log N * (s * lowerLen d N) = s * (Real.log N * lowerLen d N) by ring]
  have ev6 : ∀ᶠ N : ℕ in atTop, T * lowerLen d N ≤ ε := by
    have h1 : Tendsto (fun N : ℕ => T * lowerLen d N) atTop (𝓝 (T * 0)) := hℓ.const_mul T
    exact h1.eventually (ge_mem_nhds (by simpa using hε))
  filter_upwards [ev1 δ₁ hδ₁, ev1 δ₂ hδ₂, ev1 δ₃ hδ₃, ev2, ev3, ev4 1 e₂ he₂, ev4 H₀ ε hε, ev5, ev6,
    eventually_gt_atTop 0] with N h1 h2 h3 h4 h5 h6 h7 h8 h9 hN
  obtain ⟨hl0, hNl, hlog⟩ := lowerLen_facts d hN
  set ℓ := lowerLen d N with hℓdef
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hLeq : ℓ * L₀ = J₂ * (4 * (T * ℓ) / m) := by rw [hL₀, hβ]; ring
  set n : ℕ := ⌊1 / (T * ℓ)⌋₊ + 1 with hn
  have hTl : 0 < T * ℓ := by positivity
  have hn1 : 1 / (T * ℓ) < n := by rw [hn]; push_cast; exact Nat.lt_floor_add_one _
  set σ := (mass ρ).real (lowerCore d (T * ℓ / m))ᶜ with hσ
  have hσs : σ ≤ s * ℓ := by
    refine (lower_seam hρ hρ₁.le (fun z hz => (D.rho z hz).2) (by positivity)).trans_eq ?_
    rw [hs]; ring
  have hmain := lower_mean_fixed D hH₀ hψi hl0 hNl hJ₂2 hLeq
    (fun τ hτ => by
      refine le_trans ?_ h4
      have := hτ.2
      gcongr)
    (by
      calc _ = ℓ ^ (d + 1) * (L₀ + 4 * e₀) ^ (d + 1) := by rw [← mul_pow, he₀]; congr 1; ring
        _ ≤ ℓ ^ (d + 1) * ((1 + e₂) * L₀ ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left hJ₂e (by positivity)
        _ = _ := by rw [mul_pow]; ring)
    (fun x hx z hz hxz => by
      refine (haff x hx z hz (hxz.trans_lt h1)).trans ?_
      calc _ ≤ e₂ * T / (4 * L₀) * (2 * (ℓ * L₀)) := mul_le_mul_of_nonneg_left hxz (by positivity)
        _ = _ := by field_simp; ring)
    (fun x hx z hz hxz => by
      have h10 := (abs_lt.1 (hosc x hx z hz (hxz.trans_lt h2))).2
      have h11 := mul_le_mul_of_nonneg_left (D.rho x hx).1 (by positivity : 0 ≤ e₂ / 2)
      linarith)
    (fun x hx z hz hxz => by
      have h10 := (abs_lt.1 (hψ x hx z hz (hxz.trans_lt h3))).1
      linarith)
    hn1 hσ.symm
  refine le_trans ?_ hmain
  -- final accounting
  have a1 : Real.log T - 1 / (d + 1) * Real.log N - ε ≤ Real.log (1 / n) := by
    have hn2 : (n : ℝ) ≤ (1 + T * ℓ) / (T * ℓ) := by
      rw [hn, add_div, div_self hTl.ne']; push_cast
      exact add_le_add_left (Nat.floor_le (by positivity)) 1
    have hnp : (0 : ℝ) < n := lt_trans (by positivity) hn1
    have a2 := Real.log_le_log hnp hn2
    rw [Real.log_div (by positivity) hTl.ne', Real.log_mul hT.ne' hl0.ne', hlog] at a2
    have a3 := Real.log_le_sub_one_of_pos (show 0 < 1 + T * ℓ by positivity)
    rw [show Real.log (1 / (n : ℝ)) = -Real.log n by rw [one_div, Real.log_inv]]
    linarith
  have hσ0 : 0 ≤ σ := measureReal_nonneg
  have a4 : Real.log N * σ ≤ ε :=
    (mul_le_mul_of_nonneg_left hσs (Real.log_natCast_nonneg N)).trans h8
  have a5 : H₀ * σ ≤ ε := (mul_le_mul_of_nonneg_left hσs hH₀0).trans h7
  have a6 : ∫ z, (lowerPsi ρ u z + (2 * e₂ + Real.log T + 2 * ε - c)) ∂(mass ρ) =
      -energy ρ u + (2 * e₂ + Real.log T + 2 * ε - c) := by
    rw [integral_add hψi (integrable_const _), lower_energy hρ]; simp
  have a7 : Γ * ((1 + e₂) ^ 3 * (1 + e₂ + ρ₁ * ((1 + 4 * (ℓ * L₀)) ^ (d + 1) - 1)) - (1 - σ)) ≤
      ε := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ D.gam_pos) hΓε
    refine le_trans ?_ (lower_cube_le he₂.le D.e_le)
    have a8 : (1 + e₂) ^ 3 * (1 + e₂ + ρ₁ * ((1 + 4 * (ℓ * L₀)) ^ (d + 1) - 1)) ≤
        (1 + e₂) ^ 3 * (1 + e₂ + e₂) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  rw [a6]
  have key : -(1 / (d + 1) * Real.log N) + (energy ρ u + c - 12 * ε) ≤
      Real.log (1 / n) - Real.log N * σ - Real.log 2 * (d + 1) / J₂ - Real.log 2 * d / J₁ -
        (-energy ρ u + (2 * e₂ + Real.log T + 2 * ε - c) + H₀ * σ) -
        Γ * ((1 + e₂) ^ 3 * (1 + e₂ + ρ₁ * ((1 + 4 * (ℓ * L₀)) ^ (d + 1) - 1)) - (1 - σ)) := by
    linarith
  calc _ = N * (-(1 / (d + 1) * Real.log N) + (energy ρ u + c - 12 * ε)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key hN0.le
    _ = _ := by ring

/-- **Lower bound for the log-volume.** -/
theorem lower {d : ℕ} {ρ u : Pt d → ℝ} (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u) {c : ℝ}
    (hc : IsSlabConst d c) {η : ℝ} (hη : 0 < η) :
    HighProb ρ fun N x => -(N / (d + 1) * Real.log N) + N * (energy ρ u + c - η) ≤
      lvol (rel (torusR d) x) := by
  have hε : 0 < min 1 (η / 24) := by positivity
  obtain ⟨θ, hθ, h⟩ := lower_of_mean hρ (half_pos hη)
    (lower_mean hρ hu hc hε (min_le_left _ _))
  refine ⟨θ, hθ, h.mono fun N hN => (measure_mono ?_).trans hN⟩
  intro x hx hx'
  refine hx (le_trans ?_ hx')
  have h1 : 12 * min 1 (η / 24) ≤ η / 2 := by linarith [min_le_right 1 (η / 24)]
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  linarith

end EntropicTime.RankLimit
