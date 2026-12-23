module

public import Mathlib
public import EntropicTime.Laminate

/-!
# Realization of laminates by exact solutions

Let `ν` be a laminate of finite order supported in `𝒦_I`, whose split matrices have weights in the
interior of `I`. For every bounded open set `Ω` there is a Lipschitz map with the affine boundary values
of the barycenter, whose gradient lies *exactly* in `𝒦_I` almost everywhere, and whose gradient has a
distribution as close as we want to `ν` (`realization`). This replaces Lemma 8.17 and Lemma 8.18
of the article.

The article uses convex integration (an in-approximation). Here an exact and elementary construction is
enough: a matrix `Z` close to a point of `𝒦` with `F(Z) ≠ 0` is the barycenter of *three* matrices of
`𝒦`, close to `Z`, of the form `Z + r ⊗ nᵢ` with a common vector `r`; so the pyramid
`Z x + r min (1 + nᵢ x)` over a triangle is an exact solution with the boundary values `Z x`. The open
sets are filled with small copies of such pyramids, by the Vitali covering theorem.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace EntropicTime.Laminate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `h` is a Lipschitz perturbation of the linear map `Z`, supported in `Ω`, such that `Z + Dh` lies
in `C` almost everywhere in `Ω`, and the mean of `G (Z + Dh)` on `Ω` is `m` up to `ε`. -/
structure Fill (C : Set Mat) (G : Mat → E) (Z : Mat) (m : E) (ε : ℝ) (L : ℝ≥0) (Ω : Set Plane)
    (h : Plane → Plane) : Prop where
  lip : LipschitzWith L h
  zero : ∀ x ∉ Ω, h x = 0
  jac : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ h x ∧ Z + fderiv ℝ h x ∈ C
  int : ‖(∫ x in Ω, G (Z + fderiv ℝ h x)) - volume.real Ω • m‖ ≤ ε * volume.real Ω

/-- The value `m` of the functional `G` is *realizable* at `Z`, with gradients in `S`: on every bounded
open set there are maps with boundary values `Z x`, with gradients in a compact subset of `S`, such that
the mean of `G` of the gradient is as close as we want to `m`. -/
def Realizable (S : Set Mat) (G : Mat → E) (Z : Mat) (m : E) : Prop :=
  ∀ ε > 0, ∃ C ⊆ S, IsCompact C ∧ ∃ L : ℝ≥0, ∀ Ω : Set Plane, IsOpen Ω → Bornology.IsBounded Ω →
    ∃ h, Fill C G Z m ε L Ω h

/-- The functionals that we consider: measurable, and bounded on the compact subsets of `S`. -/
structure LocBounded (S : Set Mat) (G : Mat → E) : Prop where
  meas : StronglyMeasurable G
  bdd : ∀ C ⊆ S, IsCompact C → ∃ M, ∀ Z ∈ C, ‖G Z‖ ≤ M

lemma measurable_jac (Z : Mat) (h : Plane → Plane) : Measurable fun x => Z + fderiv ℝ h x :=
  (measurable_fderiv ℝ h).const_add Z

lemma measure_ne_top_of_bdd {Ω : Set Plane} (hb : Bornology.IsBounded Ω) : volume Ω ≠ ∞ :=
  hb.measure_lt_top.ne

omit [NormedSpace ℝ E] in
lemma integrableOn_G {S C : Set Mat} {G : Mat → E} (hG : LocBounded S G) (hC : C ⊆ S)
    (hCc : IsCompact C) {Z : Mat} {h : Plane → Plane} {Ω : Set Plane} (hb : Bornology.IsBounded Ω)
    (hj : ∀ᵐ x ∂(volume.restrict Ω), Z + fderiv ℝ h x ∈ C) :
    IntegrableOn (fun x => G (Z + fderiv ℝ h x)) Ω := by
  obtain ⟨M, hM⟩ := hG.bdd C hC hCc
  exact Measure.integrableOn_of_bounded (measure_ne_top_of_bdd hb)
    (hG.meas.comp_measurable (measurable_jac Z h)).aestronglyMeasurable (M := M)
    (hj.mono fun x hx => hM _ hx)

/-! ### Gluing -/

section glue

variable {ι : Type*} {O : ι → Set Plane}

open Classical in
/-- The map equal to `f i` on `O i` and to `0` outside the union of the disjoint sets `O i`. -/
noncomputable def glued (O : ι → Set Plane) (f : ι → Plane → Plane) (x : Plane) : Plane :=
  if h : ∃ i, x ∈ O i then f h.choose x else 0

lemma glued_of_mem (hd : Pairwise (Function.onFun Disjoint O)) (f : ι → Plane → Plane) {i : ι}
    {x : Plane} (hx : x ∈ O i) : glued O f x = f i x := by
  have h : ∃ i, x ∈ O i := ⟨i, hx⟩
  rw [glued, dite_eq_left h]
  by_cases hne : h.choose = i
  · rw [hne]
  · exact absurd hx (disjoint_left.1 (hd hne) h.choose_spec)

lemma glued_of_notMem (f : ι → Plane → Plane) {x : Plane} (hx : ∀ i, x ∉ O i) : glued O f x = 0 :=
  dite_eq_right (by simpa using hx)

lemma lipschitz_glued (hd : Pairwise (Function.onFun Disjoint O)) {f : ι → Plane → Plane} {L : ℝ≥0}
    (hf : ∀ i, LipschitzWith L (f i)) (h0 : ∀ i, ∀ x ∉ O i, f i x = 0) :
    LipschitzWith (2 * L) (glued O f) := by
  have hL : (0 : ℝ) ≤ L := L.2
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h2 : ∀ i, dist (f i x) (f i y) ≤ L * dist x y := fun i => (hf i).dist_le_mul x y
  have hxy : 0 ≤ L * dist x y := by positivity
  push_cast
  by_cases hx : ∃ i, x ∈ O i <;> by_cases hy : ∃ j, y ∈ O j
  · obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    rw [glued_of_mem hd f hi, glued_of_mem hd f hj]
    by_cases hij : i = j
    · subst hij; linarith [h2 i]
    · have e1 : f i y = 0 := h0 i y fun h => disjoint_left.1 (hd hij) h hj
      have e2 : f j x = 0 := h0 j x fun h => disjoint_left.1 (hd hij) hi h
      have a := h2 i
      have b := h2 j
      rw [e1] at a; rw [e2] at b
      calc dist (f i x) (f j y) ≤ dist (f i x) 0 + dist 0 (f j y) := dist_triangle _ _ _
        _ ≤ _ := by linarith
  · obtain ⟨i, hi⟩ := hx
    push Not at hy
    rw [glued_of_mem hd f hi, glued_of_notMem f hy, ← h0 i y (hy i)]; linarith [h2 i]
  · obtain ⟨j, hj⟩ := hy
    push Not at hx
    rw [glued_of_mem hd f hj, glued_of_notMem f hx, ← h0 j x (hx j)]; linarith [h2 j]
  · push Not at hx hy
    rw [glued_of_notMem f hx, glued_of_notMem f hy, dist_self]; linarith

lemma cover_ae {Ω : Set Plane} (hsub : ∀ i, O i ⊆ Ω) (hcov : volume (Ω \ ⋃ i, O i) = 0) :
    (⋃ i, O i) =ᵐ[volume] Ω :=
  Filter.EventuallySubset.antisymm
    (eventuallySubset_iff.2 (Eventually.of_forall fun _ h => iUnion_subset hsub h)) (ae_subset.2 hcov)

lemma hasSum_volume [Countable ι] {Ω : Set Plane} (hb : Bornology.IsBounded Ω)
    (hO : ∀ i, IsOpen (O i)) (hsub : ∀ i, O i ⊆ Ω) (hd : Pairwise (Function.onFun Disjoint O))
    (hcov : volume (Ω \ ⋃ i, O i) = 0) :
    HasSum (fun i => volume.real (O i)) (volume.real Ω) := by
  have hae := cover_ae hsub hcov
  have hm : ∀ i, MeasurableSet (O i) := fun i => (hO i).measurableSet
  have hfin : volume (⋃ i, O i) ≠ ∞ := by rw [measure_congr hae]; exact measure_ne_top_of_bdd hb
  have hne : ∀ i, volume (O i) ≠ ∞ := fun i =>
    ne_top_of_le_ne_top hfin (measure_mono (subset_iUnion O i))
  have := ENNReal.hasSum_toReal (f := fun i => volume (O i)) (by rwa [← measure_iUnion hd hm])
  rwa [← ENNReal.tsum_toReal_eq hne, ← measure_iUnion hd hm, measure_congr hae] at this

/-- The integral over a countable union, up to a relative error. -/
lemma glue_int [Countable ι] {Ω : Set Plane} (hb : Bornology.IsBounded Ω)
    (hO : ∀ i, IsOpen (O i)) (hsub : ∀ i, O i ⊆ Ω) (hd : Pairwise (Function.onFun Disjoint O))
    (hcov : volume (Ω \ ⋃ i, O i) = 0) {f : Plane → E} (hf : IntegrableOn f Ω) {m : ι → E} {T : E}
    (hT : HasSum (fun i => volume.real (O i) • m i) T) {ε : ℝ}
    (h : ∀ i, ‖(∫ x in O i, f x) - volume.real (O i) • m i‖ ≤ ε * volume.real (O i)) :
    ‖(∫ x in Ω, f x) - T‖ ≤ ε * volume.real Ω := by
  have h1 := hasSum_integral_iUnion (fun i => (hO i).measurableSet) hd
    (hf.mono_set (iUnion_subset hsub))
  rw [setIntegral_congr_set (cover_ae hsub hcov)] at h1
  have h2 := hasSum_volume hb hO hsub hd hcov
  exact ((h1.sub hT).norm_le_of_bounded (h2.mul_left ε) h)

/-- **Gluing.** Local perturbations `f i` on disjoint open sets `O i` that cover almost all of `Ω`, on
which the map `h₀` is affine, with gradient `N i`. -/
lemma glue [Countable ι] {S C : Set Mat} {G : Mat → E} (hG : LocBounded S G) (hC : C ⊆ S)
    (hCc : IsCompact C) {Ω : Set Plane} (hb : Bornology.IsBounded Ω)
    (hO : ∀ i, IsOpen (O i)) (hsub : ∀ i, O i ⊆ Ω) (hd : Pairwise (Function.onFun Disjoint O))
    (hcov : volume (Ω \ ⋃ i, O i) = 0) {h₀ : Plane → Plane} {L₀ L : ℝ≥0} (hl : LipschitzWith L₀ h₀)
    (h00 : ∀ x ∉ Ω, h₀ x = 0) {N : ι → Mat} (hN : ∀ i, ∀ x ∈ O i, HasFDerivAt h₀ (N i) x)
    {Z : Mat} {m : ι → E} {T : E} {ε : ℝ} {f : ι → Plane → Plane}
    (hf : ∀ i, Fill C G (Z + N i) (m i) ε L (O i) (f i))
    (hT : HasSum (fun i => volume.real (O i) • m i) (volume.real Ω • T)) :
    ∃ h, Fill C G Z T ε (L₀ + 2 * L) Ω h := by
  set h : Plane → Plane := h₀ + glued O f
  have hder : ∀ i, ∀ x ∈ O i, DifferentiableAt ℝ (f i) x →
      HasFDerivAt h (N i + fderiv ℝ (f i) x) x := by
    intro i x hx hdx
    refine (hN i x hx).add (hdx.hasFDerivAt.congr_of_eventuallyEq ?_)
    filter_upwards [(hO i).mem_nhds hx] with y hy using glued_of_mem hd f hy
  have hjac : ∀ i, ∀ᵐ x ∂(volume.restrict (O i)), DifferentiableAt ℝ h x ∧
      fderiv ℝ h x = N i + fderiv ℝ (f i) x ∧ Z + fderiv ℝ h x ∈ C := by
    intro i
    filter_upwards [(hf i).jac, ae_restrict_mem (hO i).measurableSet] with x hx hxO
    have := hder i x hxO hx.1
    refine ⟨this.differentiableAt, this.fderiv, ?_⟩
    rw [this.fderiv, ← add_assoc]; exact hx.2
  have hj : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ h x ∧ Z + fderiv ℝ h x ∈ C := by
    have h1 : ∀ᵐ x ∂(volume.restrict (⋃ i, O i)), DifferentiableAt ℝ h x ∧ Z + fderiv ℝ h x ∈ C :=
      (ae_restrict_iUnion_iff _ _).2 fun i => (hjac i).mono fun x hx => ⟨hx.1, hx.2.2⟩
    have hae := cover_ae hsub hcov
    rwa [Measure.restrict_congr_set hae] at h1
  refine ⟨h, hl.add (lipschitz_glued hd (fun i => (hf i).lip) fun i => (hf i).zero), fun x hx => ?_,
    hj, ?_⟩
  · simp only [h, Pi.add_apply, h00 x hx, zero_add]
    exact glued_of_notMem f fun i hi => hx (hsub i hi)
  · refine glue_int hb hO hsub hd hcov (integrableOn_G hG hC hCc hb (hj.mono fun x hx => hx.2)) hT
      fun i => ?_
    have := (hf i).int
    have e : ∫ x in O i, G (Z + fderiv ℝ h x) = ∫ x in O i, G (Z + N i + fderiv ℝ (f i) x) := by
      refine integral_congr_ae ((hjac i).mono fun x hx => ?_)
      simp only [hx.2.1, add_assoc]
    rw [← e] at this; exact this

end glue

/-! ### Small copies of a cell -/

/-- The homothety that sends the cell `c + r P` to `P`. -/
noncomputable def homo (c : Plane) (r : ℝ) (hr : r ≠ 0) : Plane ≃ₜ Plane :=
  (Homeomorph.subRight c).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr))

lemma homo_apply (c : Plane) (r : ℝ) (hr : r ≠ 0) (x : Plane) : homo c r hr x = r⁻¹ • (x - c) := rfl

lemma map_homo (c : Plane) {r : ℝ} (hr : r ≠ 0) :
    Measure.map (homo c r hr) (volume : Measure Plane) = ENNReal.ofReal (r ^ 2) • volume := by
  have h : (homo c r hr : Plane → Plane) = (fun x => r⁻¹ • x) ∘ fun x => x - c := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), (measurePreserving_sub_right volume c).map_eq,
    Measure.map_addHaar_smul _ (inv_ne_zero hr)]
  congr 2
  simp

lemma volume_homo_preimage (c : Plane) {r : ℝ} (hr : r ≠ 0) (A : Set Plane) :
    volume (homo c r hr ⁻¹' A) = ENNReal.ofReal (r ^ 2) * volume A := by
  rw [← (homo c r hr).measurableEmbedding.map_apply, map_homo]; rfl

lemma map_restrict_homo (c : Plane) {r : ℝ} (hr : r ≠ 0) (A : Set Plane) :
    Measure.map (homo c r hr) (volume.restrict (homo c r hr ⁻¹' A)) =
      ENNReal.ofReal (r ^ 2) • volume.restrict A := by
  rw [← (homo c r hr).measurableEmbedding.restrict_map, map_homo, Measure.restrict_smul]

lemma Fill.scaled {C : Set Mat} {G : Mat → E} {Z : Mat} {m : E} {ε : ℝ} {L : ℝ≥0} {P : Set Plane}
    {h : Plane → Plane} (H : Fill C G Z m ε L P h) (c : Plane) {r : ℝ} (hr : 0 < r) :
    Fill C G Z m ε L (homo c r hr.ne' ⁻¹' P) (fun x => r • h (homo c r hr.ne' x)) := by
  have hj := ae_of_ae_map (homo c r hr.ne').continuous.aemeasurable
    (p := fun x => DifferentiableAt ℝ h x ∧ Z + fderiv ℝ h x ∈ C) (by
      rw [map_restrict_homo]; exact Measure.ae_smul_measure H.jac _)
  have hder : ∀ x, DifferentiableAt ℝ h (homo c r hr.ne' x) →
      HasFDerivAt (fun x => r • h (homo c r hr.ne' x)) (fderiv ℝ h (homo c r hr.ne' x)) x := by
    intro x hx
    have h1 : HasFDerivAt (homo c r hr.ne') (r⁻¹ • ContinuousLinearMap.id ℝ Plane) x :=
      ((hasFDerivAt_id x).sub_const c).const_smul r⁻¹
    refine ((hx.hasFDerivAt.comp x h1).const_smul r).congr_fderiv ?_
    ext <;> simp [hr.ne']
  refine ⟨LipschitzWith.of_dist_le_mul fun x y => ?_, fun x hx => ?_, ?_, ?_⟩
  · have := H.lip.dist_le_mul (homo c r hr.ne' x) (homo c r hr.ne' y)
    rw [dist_smul₀, Real.norm_of_nonneg hr.le]
    rw [homo_apply, homo_apply, dist_smul₀, dist_sub_right, norm_inv, Real.norm_of_nonneg hr.le] at this
    calc _ ≤ r * (L * (r⁻¹ * dist x y)) := by gcongr; exact this
      _ = _ := by field_simp
  · rw [H.zero _ hx, smul_zero]
  · filter_upwards [hj] with x hx
    rw [(hder x hx.1).fderiv]
    exact ⟨(hder x hx.1).differentiableAt, hx.2⟩
  · have e : ∫ x in homo c r hr.ne' ⁻¹' P, G (Z + fderiv ℝ (fun x => r • h (homo c r hr.ne' x)) x) =
        r ^ 2 • ∫ x in P, G (Z + fderiv ℝ h x) := by
      have : ∫ x in homo c r hr.ne' ⁻¹' P, G (Z + fderiv ℝ h (homo c r hr.ne' x)) =
          r ^ 2 • ∫ x in P, G (Z + fderiv ℝ h x) := by
        rw [← (homo c r hr.ne').measurableEmbedding.integral_map (g := fun x => G (Z + fderiv ℝ h x)),
          map_restrict_homo, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
      rw [← this]
      refine integral_congr_ae (hj.mono fun x hx => ?_)
      simp only [(hder x hx.1).fderiv]
    have e2 : volume.real (homo c r hr.ne' ⁻¹' P) = r ^ 2 * volume.real P := by
      rw [measureReal_def, volume_homo_preimage, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), measureReal_def]
    rw [e, e2, mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ r ^ 2 * (ε * volume.real P) := by gcongr; exact H.int
      _ = _ := by ring

/-- A solution on one cell gives solutions on all bounded open sets (Vitali covering theorem). -/
lemma Fill.exists_of_cell {S C : Set Mat} {G : Mat → E} (hG : LocBounded S G) (hC : C ⊆ S)
    (hCc : IsCompact C) {Z : Mat} {m : E} {ε : ℝ} {L : ℝ≥0} {P : Set Plane} {h : Plane → Plane}
    (H : Fill C G Z m ε L P h) (hPo : IsOpen P) (hPn : P.Nonempty) (hPb : Bornology.IsBounded P)
    (hPf : volume (frontier P) = 0) {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ h', Fill C G Z m ε (2 * L) Ω h' := by
  obtain ⟨R₀, hR₀⟩ := hPb.closure.subset_closedBall (0 : Plane)
  set R := max R₀ 1
  have hR : 0 < R := lt_max_of_lt_right one_pos
  have hPR : closure P ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hvP : volume (closure P) ≠ 0 :=
    ((hPo.measure_pos volume hPn).trans_le (measure_mono subset_closure)).ne'
  have hvP' : volume (closure P) ≠ ∞ := measure_ne_top_of_bdd hPb.closure
  have hball : ∀ (c : Plane) (r : ℝ) (hr : 0 < r) (R : ℝ),
      homo c r hr.ne' ⁻¹' closedBall 0 R = closedBall c (r * R) := by
    intro c r hr R
    ext x
    rw [mem_preimage, homo_apply, mem_closedBall, mem_closedBall, dist_zero_right, norm_smul,
      norm_inv, Real.norm_of_nonneg hr.le, dist_eq_norm, inv_mul_le_iff₀ hr]
  let I := {a : Plane × ℝ // 0 < a.2}
  let B : I → Set Plane := fun a => homo a.1.1 a.1.2 a.2.ne' ⁻¹' closure P
  obtain ⟨u, hut, huc, hud, hu0⟩ := Vitali.exists_disjoint_covering_ae (volume : Measure Plane) Ω
    {a : I | B a ⊆ Ω} (volume (closedBall (0 : Plane) (3 * R)) / volume (closure P)).toNNReal
    (fun a => a.1.2 * R) (fun a => a.1.1) B
    (fun a _ => (preimage_mono hPR).trans (hball _ _ a.2 _).subset)
    (fun a _ => by
      have e : closedBall a.1.1 (3 * (a.1.2 * R)) =
          homo a.1.1 a.1.2 a.2.ne' ⁻¹' closedBall 0 (3 * R) := by
        rw [hball _ _ a.2]; congr 1; ring
      rw [e, volume_homo_preimage, volume_homo_preimage, ENNReal.coe_toNNReal
        (ENNReal.div_ne_top (by exact isCompact_closedBall _ _ |>.measure_lt_top.ne) hvP),
        mul_left_comm, ENNReal.div_mul_cancel hvP hvP'])
    (fun a _ => by
      refine Set.Nonempty.mono (interior_maximal (preimage_mono subset_closure)
        (hPo.preimage (homo _ _ _).continuous)) (hPn.preimage (homo _ _ _).surjective))
    (fun a _ => isClosed_closure.preimage (homo _ _ _).continuous)
    (fun x hx ε hε => by
      obtain ⟨δ, hδ, hball'⟩ := Metric.isOpen_iff.1 hΩ x hx
      have hr : 0 < min ε (δ / 2) / R := by positivity
      refine ⟨⟨(x, min ε (δ / 2) / R), hr⟩, ?_, ?_, rfl⟩
      · refine ((preimage_mono hPR).trans (hball _ _ hr _).subset).trans
          (Subset.trans (closedBall_subset_ball ?_) hball')
        show min ε (δ / 2) / R * R < δ
        rw [div_mul_cancel₀ _ hR.ne']
        exact (min_le_right _ _).trans_lt (by linarith)
      · change min ε (δ / 2) / R * R ≤ ε
        rw [div_mul_cancel₀ _ hR.ne']; exact min_le_left _ _)
  have : Countable u := huc.to_subtype
  let O : u → Set Plane := fun a => homo a.1.1.1 a.1.1.2 a.1.2.ne' ⁻¹' P
  have hOB : ∀ a : u, O a ⊆ B a := fun a => preimage_mono subset_closure
  have hO : ∀ a, IsOpen (O a) := fun a => hPo.preimage (homo _ _ _).continuous
  have hsub : ∀ a, O a ⊆ Ω := fun a => (hOB a).trans (hut a.2)
  have hd : Pairwise (Function.onFun Disjoint O) := fun a b hab =>
    (hud a.2 b.2 fun h => hab (Subtype.ext h)).mono (hOB a) (hOB b)
  have hcov : volume (Ω \ ⋃ a, O a) = 0 := by
    refine measure_mono_null (t := (Ω \ ⋃ a ∈ u, B a) ∪ ⋃ a : u, (B a \ O a)) ?_
      (measure_union_null hu0 (measure_iUnion_null fun a => ?_))
    · rintro x ⟨hx, hx'⟩
      by_cases h : x ∈ ⋃ a ∈ u, B a
      · right
        obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 h
        exact mem_iUnion.2 ⟨⟨a, ha⟩, hxa, fun h' => hx' (mem_iUnion.2 ⟨⟨a, ha⟩, h'⟩)⟩
      · exact Or.inl ⟨hx, h⟩
    · have : B a \ O a = homo a.1.1.1 a.1.1.2 a.1.2.ne' ⁻¹' frontier P := by
        rw [hPo.frontier_eq]; rfl
      rw [this, volume_homo_preimage, hPf, mul_zero]
  have := glue (Z := Z) (h₀ := fun _ => 0) (L₀ := 0) (N := fun _ => 0) (m := fun _ => m) (T := m)
    hG hC hCc hb hO hsub hd hcov (LipschitzWith.const 0) (fun _ _ => rfl)
    (fun _ x _ => hasFDerivAt_const 0 x)
    (fun a => by rw [add_zero]; exact H.scaled a.1.1.1 a.1.2)
    ((hasSum_volume hb hO hsub hd hcov).smul_const m)
  simpa using this

/-! ### Elementary properties of realizable values -/

lemma realizable_self [CompleteSpace E] {S : Set Mat} (G : Mat → E) {Z : Mat} (hZ : Z ∈ S) :
    Realizable S G Z (G Z) := by
  intro ε hε
  refine ⟨{Z}, by simpa using hZ, isCompact_singleton, 0, fun Ω hΩ hb => ⟨fun _ => 0, ?_⟩⟩
  refine ⟨LipschitzWith.const 0, fun _ _ => rfl, ae_of_all _ fun x => ?_, ?_⟩
  · simp
  · simp only [fderiv_fun_const, Pi.zero_apply, add_zero, setIntegral_const, sub_self, norm_zero]
    positivity

lemma Realizable.of_approx {S : Set Mat} {G : Mat → E} {Z : Mat} {m : E}
    (h : ∀ ε > 0, ∃ m', ‖m' - m‖ ≤ ε ∧ Realizable S G Z m') : Realizable S G Z m := by
  intro ε hε
  obtain ⟨m', h1, h2⟩ := h (ε / 2) (by positivity)
  obtain ⟨C, hC, hCc, L, hL⟩ := h2 (ε / 2) (by positivity)
  refine ⟨C, hC, hCc, L, fun Ω hΩ hb => ?_⟩
  obtain ⟨f, hf⟩ := hL Ω hΩ hb
  refine ⟨f, hf.lip, hf.zero, hf.jac, ?_⟩
  have h3 : 0 ≤ volume.real Ω := measureReal_nonneg
  calc _ = ‖((∫ x in Ω, G (Z + fderiv ℝ f x)) - volume.real Ω • m') + volume.real Ω • (m' - m)‖ := by
        rw [smul_sub]; congr 1; abel
    _ ≤ ε / 2 * volume.real Ω + volume.real Ω * (ε / 2) := by
        refine (norm_add_le _ _).trans (add_le_add hf.int ?_)
        rw [norm_smul, Real.norm_of_nonneg h3]; gcongr
    _ = _ := by ring

/-- A cell cut into finitely many pieces, on which a map with the boundary values `Z x` is affine. -/
lemma Realizable.of_cell {ι : Type*} [Fintype ι] {S : Set Mat} {G : Mat → E} (hG : LocBounded S G)
    {Z : Mat} {m : E} {P : Set Plane} (hPo : IsOpen P) (hPn : P.Nonempty)
    (hPb : Bornology.IsBounded P) (hPf : volume (frontier P) = 0) {O : ι → Set Plane}
    (hO : ∀ i, IsOpen (O i)) (hsub : ∀ i, O i ⊆ P) (hd : Pairwise (Function.onFun Disjoint O))
    (hcov : volume (P \ ⋃ i, O i) = 0) {h₀ : Plane → Plane} {L₀ : ℝ≥0} (hl : LipschitzWith L₀ h₀)
    (h00 : ∀ x ∉ P, h₀ x = 0) {N : ι → Mat} (hN : ∀ i, ∀ x ∈ O i, HasFDerivAt h₀ (N i) x)
    {m' : ι → E} (hr : ∀ i, Realizable S G (Z + N i) (m' i))
    (hT : ∑ i, volume.real (O i) • m' i = volume.real P • m) : Realizable S G Z m := by
  intro ε hε
  choose C hC hCc L hL using fun i => hr i ε hε
  have hCS : (⋃ i, C i) ⊆ S := iUnion_subset hC
  have hCK : IsCompact (⋃ i, C i) := isCompact_iUnion hCc
  set L' : ℝ≥0 := ∑ i, L i
  have hLL : ∀ i, L i ≤ L' := fun i =>
    Finset.single_le_sum (f := L) (fun _ _ => zero_le) (Finset.mem_univ i)
  choose f hf using fun i => hL i (O i) (hO i) (hPb.subset (hsub i))
  obtain ⟨h, hh⟩ := glue (C := ⋃ i, C i) (L := L') (m := m') (T := m) (f := f) hG hCS hCK hPb hO hsub
    hd hcov hl h00 hN (fun i => ⟨(hf i).lip.weaken (hLL i), (hf i).zero, (hf i).jac.mono fun x hx =>
      ⟨hx.1, mem_iUnion.2 ⟨i, hx.2⟩⟩, (hf i).int⟩) (hT ▸ hasSum_fintype _)
  exact ⟨_, hCS, hCK, _, fun Ω hΩ hb => hh.exists_of_cell hG hCS hCK hPo hPn hPb hPf hΩ hb⟩

/-! ### Pyramids -/

lemma dual_apply (n : Plane →L[ℝ] ℝ) (x : Plane) : n x = n (1, 0) * x.1 + n (0, 1) * x.2 := by
  have : x = x.1 • ((1, 0) : Plane) + x.2 • ((0, 1) : Plane) := by ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

lemma volume_line {n : Plane →L[ℝ] ℝ} (hn : n ≠ 0) (c : ℝ) : volume {x : Plane | n x = c} = 0 := by
  let s : AffineSubspace ℝ Plane :=
    { carrier := {x | n x = c}
      smul_vsub_vadd_mem' := by
        intro t p q r hp hq hr
        simp only [mem_ofPred_eq] at *
        simp [hp, hq, hr] }
  refine Measure.addHaar_affineSubspace volume s fun h => hn ?_
  have h0 : ∀ x, n x = c := fun x => by
    have : x ∈ s := by rw [h]; trivial
    exact this
  have hc : c = 0 := by simpa using (h0 0).symm
  ext <;> simp [h0, hc]

/-- A set on which two independent linear forms are bounded is bounded. -/
lemma bounded_of_two {n₁ n₂ : Plane →L[ℝ] ℝ}
    (hd : n₁ (1, 0) * n₂ (0, 1) - n₁ (0, 1) * n₂ (1, 0) ≠ 0) {s : Set Plane} {C : ℝ}
    (h : ∀ x ∈ s, |n₁ x| ≤ C ∧ |n₂ x| ≤ C) : Bornology.IsBounded s := by
  set D := n₁ (1, 0) * n₂ (0, 1) - n₁ (0, 1) * n₂ (1, 0) with hD
  set K := (C * (|n₁ (1, 0)| + |n₁ (0, 1)| + |n₂ (1, 0)| + |n₂ (0, 1)|)) / |D|
  have hD0 : 0 < |D| := abs_pos.2 hd
  refine (isBounded_iff_forall_norm_le.2 ⟨K, fun x hx => ?_⟩)
  obtain ⟨h1, h2⟩ := h x hx
  have hC : 0 ≤ C := (abs_nonneg _).trans h1
  have e1 : x.1 * D = n₁ x * n₂ (0, 1) - n₂ x * n₁ (0, 1) := by
    rw [dual_apply n₁ x, dual_apply n₂ x, hD]; ring
  have e2 : x.2 * D = n₂ x * n₁ (1, 0) - n₁ x * n₂ (1, 0) := by
    rw [dual_apply n₁ x, dual_apply n₂ x, hD]; ring
  have key : ∀ a b p q : ℝ, |a| ≤ C → |b| ≤ C → |a * p - b * q| ≤ C * (|p| + |q|) := by
    intro a b p q ha hb
    calc |a * p - b * q| ≤ |a * p| + |b * q| := abs_sub _ _
      _ = |a| * |p| + |b| * |q| := by rw [abs_mul, abs_mul]
      _ ≤ C * |p| + C * |q| := by gcongr
      _ = _ := by ring
  have p1 := abs_nonneg (n₁ (1, 0))
  have p2 := abs_nonneg (n₁ (0, 1))
  have p3 := abs_nonneg (n₂ (1, 0))
  have p4 := abs_nonneg (n₂ (0, 1))
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs, le_div_iff₀ hD0, ← abs_mul, e1]
    refine (key _ _ _ _ h1 h2).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  · rw [Real.norm_eq_abs, le_div_iff₀ hD0, ← abs_mul, e2]
    refine (key _ _ _ _ h2 h1).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hC

section pyramid

variable {ι : Type*} (c : ι → ℝ) (n : ι → Plane →L[ℝ] ℝ)

/-- The polygon `{c i + n i x > 0}`. -/
def poly : Set Plane := {x | ∀ i, 0 < c i + n i x}

/-- The piece of the polygon over which the roof is `c i + n i x`. -/
def piece (i : ι) : Set Plane := {x | x ∈ poly c n ∧ ∀ j ≠ i, c i + n i x < c j + n j x}

variable [Fintype ι]

lemma isOpen_poly : IsOpen (poly c n) := by
  have : poly c n = ⋂ i, {x | 0 < c i + n i x} := by ext; simp [poly]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop)

lemma isOpen_piece (i : ι) : IsOpen (piece c n i) := by
  have : piece c n i = poly c n ∩ ⋂ j, ⋂ (_ : j ≠ i), {x | c i + n i x < c j + n j x} := by
    ext; simp [piece]
  rw [this]
  exact (isOpen_poly c n).inter (isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop))

omit [Fintype ι] in
lemma convex_poly : Convex ℝ (poly c n) := by
  intro x hx y hy a b ha hb hab i
  have h1 := hx i
  have h2 := hy i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have e : c i + (a * n i x + b * n i y) = a * (c i + n i x) + b * (c i + n i y) := by
    linear_combination (-(c i)) * hab
  rw [e]
  rcases ha.eq_or_lt with rfl | ha
  · have : b = 1 := by linarith
    subst this; linarith
  · nlinarith [mul_pos ha h1, mul_nonneg hb h2.le]

omit [Fintype ι] in
lemma disjoint_piece : Pairwise (Function.onFun Disjoint (piece c n)) := by
  intro i j hij
  refine disjoint_left.2 fun x hx hy => ?_
  linarith [hx.2 j hij.symm, hy.2 i hij]

variable [Nonempty ι]

lemma cover_piece (hn : Function.Injective n) :
    volume (poly c n \ ⋃ i, piece c n i) = 0 := by
  refine measure_mono_null (t := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {x : Plane | (n i - n j) x = c j - c i}) ?_
    (measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij =>
      volume_line (sub_ne_zero.2 (hn.ne hij)) _)
  rintro x ⟨hx, hx'⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => c i + n i x) Finset.univ_nonempty
  have : ¬ ∀ j ≠ i, c i + n i x < c j + n j x := fun h => hx' (mem_iUnion.2 ⟨i, hx, h⟩)
  push Not at this
  obtain ⟨j, hj, hj'⟩ := this
  refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj.symm, ?_⟩⟩⟩
  have := hi j (Finset.mem_univ _)
  simp only [mem_ofPred_eq, sub_apply]
  linarith

/-- The roof `min (c i + n i x)`. -/
noncomputable def roof (x : Plane) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => c i + n i x

lemma lipschitz_roof : LipschitzWith (∑ i, ‖n i‖₊) (roof c n) := by
  refine LipschitzWith.of_le_add_mul _ fun x y => ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => c i + n i y
  have h1 : roof c n x ≤ c i + n i x := Finset.inf'_le _ (Finset.mem_univ i)
  have h2 : roof c n y = c i + n i y := hi
  have h3 : n i x - n i y ≤ ‖n i‖ * dist x y := by
    rw [← map_sub, dist_eq_norm]; exact (le_abs_self _).trans ((n i).le_opNorm _)
  have h4 : ‖n i‖ ≤ ((∑ i, ‖n i‖₊ : ℝ≥0) : ℝ) := by
    push_cast
    exact Finset.single_le_sum (f := fun i => ‖n i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have h5 := mul_le_mul_of_nonneg_right h4 (dist_nonneg (x := x) (y := y))
  linarith

lemma roof_eq {i : ι} {x : Plane} (hx : x ∈ piece c n i) : roof c n x = c i + n i x := by
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ i)) (Finset.le_inf' _ _ fun j _ => ?_)
  by_cases h : j = i
  · rw [h]
  · exact (hx.2 j h).le

/-- **The pyramid.** If the values `m' i` are realizable at the matrices `Z + r ⊗ nᵢ`, their mean with the
weights `|piece i|` is realizable at `Z`. -/
lemma Realizable.of_pyramid {S : Set Mat} {G : Mat → E} (hG : LocBounded S G) {Z : Mat} {m : E}
    (hc : ∀ i, 0 < c i) (hn : Function.Injective n) (hb : Bornology.IsBounded (poly c n)) (r : Plane)
    {m' : ι → E} (hr : ∀ i, Realizable S G (Z + (n i).smulRight r) (m' i))
    (hT : ∑ i, volume.real (piece c n i) • m' i = volume.real (poly c n) • m) :
    Realizable S G Z m := by
  have hl : LipschitzWith (‖r‖₊ * ∑ i, ‖n i‖₊) fun x => max 0 (roof c n x) • r := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have := ((lipschitz_roof c n).const_max 0).dist_le_mul x y
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnNorm]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right this (norm_nonneg r)
      _ = _ := by ring
  refine Realizable.of_cell hG (isOpen_poly c n) ⟨0, fun i => by simpa using hc i⟩ hb
    ((convex_poly c n).addHaar_frontier volume) (isOpen_piece c n) (fun _ _ hx => hx.1)
    (disjoint_piece c n) (cover_piece c n hn) hl (fun x hx => ?_) (N := fun i => (n i).smulRight r)
    (fun i x hx => ?_) hr hT
  · have : ¬ ∀ i, 0 < c i + n i x := hx
    push Not at this
    obtain ⟨i, hi⟩ := this
    have : roof c n x ≤ 0 := (Finset.inf'_le _ (Finset.mem_univ i)).trans hi
    rw [max_eq_left this, zero_smul]
  · have h1 : HasFDerivAt (fun x => (c i + n i x) • r) ((n i).smulRight r) x := by
      have := ((n i).hasFDerivAt (x := x)).const_add (c i)
      exact this.smul_const r
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_piece c n i).mem_nhds hx] with y hy
    rw [roof_eq c n hy, max_eq_right (hy.1 i).le]

lemma sum_volume_piece (hn : Function.Injective n) (hb : Bornology.IsBounded (poly c n)) :
    ∑ i, volume.real (piece c n i) = volume.real (poly c n) :=
  (hasSum_fintype _).unique (hasSum_volume hb (isOpen_piece c n) (fun _ _ hx => hx.1)
    (disjoint_piece c n) (cover_piece c n hn))

end pyramid

/-! ### Matrices close to `𝒦`: three-piece pyramids -/

/-- Open neighbourhood used below: the sign conditions, and the weight in the interior of `I`. -/
lemma eventually_mem_KSet {I : Set ℝ} {A : Mat} (hA : A ∈ KSet (interior I)) :
    ∀ᶠ Z in 𝓝 A, calib Z = 0 → Z ∈ KSet I := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := hA
  filter_upwards [continuous_su.continuousAt.eventually (lt_mem_nhds h1),
    continuous_sv.continuousAt.eventually (lt_mem_nhds h2),
    continuous_yu.continuousAt.eventually (lt_mem_nhds h3),
    continuous_yv.continuousAt.eventually (gt_mem_nhds h4),
    continuous_weight.continuousAt.eventually (isOpen_interior.mem_nhds h6)] with Z a b c d e f
  exact ⟨a, b, c, d, f, interior_subset e⟩

/-- The linear form `x ↦ p x₁ + q x₂`. -/
noncomputable def form (p q : ℝ) : Plane →L[ℝ] ℝ :=
  p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] lemma form_apply (p q : ℝ) (x : Plane) : form p q x = p * x.1 + q * x.2 := by simp [form]

/-- `D = ad + bc`, `κ = r₁ r₂`, `T = √(F / (κ ϑ))`, and the three forms. -/
noncomputable def triN (D κ F ϑ : ℝ) : Fin 3 → Plane →L[ℝ] ℝ :=
  ![form 0 (F / D),
    form (√(F / (κ * ϑ))) (ϑ * √(F / (κ * ϑ)) - F / (D + 2 * κ * √(F / (κ * ϑ)))),
    form (-√(F / (κ * ϑ))) (-(ϑ * √(F / (κ * ϑ))) - F / (D - 2 * κ * √(F / (κ * ϑ))))]

/-- The matrix `Z + r ⊗ nᵢ`, `r = (s_v + ϑ s_u, - y_v - ϑ y_u)`. -/
noncomputable def triMat (ϑ : ℝ) (i : Fin 3) (Z : Mat) : Mat :=
  Z + (triN (sv Z * yu Z - su Z * yv Z) ((sv Z + ϑ * su Z) * (-yv Z - ϑ * yu Z)) (-calib Z) ϑ i).smulRight
    (sv Z + ϑ * su Z, -yv Z - ϑ * yu Z)

lemma continuousAt_triN {ϑ : ℝ} (hϑ : ϑ ≠ 0) {A : Mat} {D κ F : Mat → ℝ} (cD : ContinuousAt D A)
    (cκ : ContinuousAt κ A) (cF : ContinuousAt F A) (hF : F A = 0) (hD : D A ≠ 0) (hκ : κ A ≠ 0)
    (i : Fin 3) : ContinuousAt (fun Z => triN (D Z) (κ Z) (F Z) ϑ i) A := by
  have hf : ∀ {p q : Mat → ℝ}, ContinuousAt p A → ContinuousAt q A →
      ContinuousAt (fun Z => form (p Z) (q Z)) A := by
    intro p q hp hq; unfold form; fun_prop
  have cT : ContinuousAt (fun Z => √(F Z / (κ Z * ϑ))) A :=
    Real.continuous_sqrt.continuousAt.comp (cF.div (cκ.mul_const ϑ) (mul_ne_zero hκ hϑ))
  have c1 : ContinuousAt (fun Z => F Z / (D Z + 2 * κ Z * √(F Z / (κ Z * ϑ)))) A :=
    cF.div (by fun_prop) (by simpa [hF] using hD)
  have c2 : ContinuousAt (fun Z => F Z / (D Z - 2 * κ Z * √(F Z / (κ Z * ϑ)))) A :=
    cF.div (by fun_prop) (by simpa [hF] using hD)
  fin_cases i
  · exact hf continuousAt_const (cF.div cD hD)
  · exact hf cT ((cT.const_mul ϑ).sub c1)
  · exact hf cT.neg ((cT.const_mul ϑ).neg.sub c2)

lemma continuousAt_triMat {ϑ : ℝ} (hϑ : ϑ ≠ 0) {A : Mat} (h0 : calib A = 0)
    (hD : sv A * yu A - su A * yv A ≠ 0) (hκ : (sv A + ϑ * su A) * (-yv A - ϑ * yu A) ≠ 0)
    (i : Fin 3) : Tendsto (triMat ϑ i) (𝓝 A) (𝓝 A) := by
  have key : ContinuousAt (triMat ϑ i) A := by
    have cD : ContinuousAt (fun Z : Mat => sv Z * yu Z - su Z * yv Z) A := by fun_prop
    have cκ : ContinuousAt (fun Z : Mat => (sv Z + ϑ * su Z) * (-yv Z - ϑ * yu Z)) A := by fun_prop
    have cF : ContinuousAt (fun Z : Mat => -calib Z) A := by fun_prop
    have cr : ContinuousAt (fun Z : Mat => (sv Z + ϑ * su Z, -yv Z - ϑ * yu Z)) A := by fun_prop
    have hF0 : -calib A = 0 := by rw [h0, neg_zero]
    have := continuousAt_triN hϑ cD cκ cF hF0 hD hκ i
    have hs := ((ContinuousLinearMap.smulRightL ℝ Plane Plane).continuous.continuousAt.comp
      this).clm_apply cr
    exact continuousAt_id.add hs
  have : triMat ϑ i A = A := by
    unfold triMat
    rw [h0]
    fin_cases i <;> simp [triN, form]
  simpa [ContinuousAt, this] using key

lemma calib_add_form (Z : Mat) (ϑ p q : ℝ) :
    calib (Z + (form p q).smulRight (sv Z + ϑ * su Z, -yv Z - ϑ * yu Z)) =
      -(-calib Z + (sv Z * yu Z - su Z * yv Z) * (ϑ * p - q) -
        2 * ((sv Z + ϑ * su Z) * (-yv Z - ϑ * yu Z)) * p * q) := by
  simp only [calib, su_add, sv_add, yu_add, yv_add, su_smulRight, sv_smulRight, yu_smulRight,
    yv_smulRight, form_apply]
  ring

/-- The three matrices satisfy the calibration constraint exactly. -/
lemma calib_triMat {Z : Mat} {ϑ D κ F T : ℝ} (hD : D = sv Z * yu Z - su Z * yv Z)
    (hκ : κ = (sv Z + ϑ * su Z) * (-yv Z - ϑ * yu Z)) (hF : F = -calib Z)
    (hT : T = √(F / (κ * ϑ))) (h1 : 0 < κ) (h2 : 0 < F / ϑ) (h3 : 0 < D) (h4 : 0 < D + 2 * κ * T)
    (h5 : 0 < D - 2 * κ * T) (i : Fin 3) : calib (triMat ϑ i Z) = 0 := by
  have hϑ : ϑ ≠ 0 := by rintro rfl; simp at h2
  have hT2 : κ * ϑ * T ^ 2 = F := by
    rw [hT, Real.sq_sqrt]
    · field_simp
    · rw [mul_comm, ← div_div]; positivity
  have key : ∀ p q, F + D * (ϑ * p - q) - 2 * κ * p * q = 0 →
      calib (Z + (form p q).smulRight (sv Z + ϑ * su Z, -yv Z - ϑ * yu Z)) = 0 := by
    intro p q h
    rw [calib_add_form, ← hD, ← hκ, ← hF, h, neg_zero]
  unfold triMat
  rw [← hD, ← hκ, ← hF]
  fin_cases i
  · refine key 0 (F / D) ?_
    field_simp; ring
  · refine key (√(F / (κ * ϑ))) (ϑ * √(F / (κ * ϑ)) - F / (D + 2 * κ * √(F / (κ * ϑ)))) ?_
    rw [← hT]
    have : F / (D + 2 * κ * T) * (D + 2 * κ * T) = F := div_mul_cancel₀ _ h4.ne'
    linear_combination this - 2 * hT2
  · refine key (-√(F / (κ * ϑ))) (-(ϑ * √(F / (κ * ϑ))) - F / (D - 2 * κ * √(F / (κ * ϑ)))) ?_
    rw [← hT]
    have : F / (D - 2 * κ * T) * (D - 2 * κ * T) = F := div_mul_cancel₀ _ h5.ne'
    linear_combination this - 2 * hT2

lemma injective_triN {D κ F ϑ : ℝ} (hT : 0 < √(F / (κ * ϑ))) :
    Function.Injective (triN D κ F ϑ) := by
  intro i j h
  have h := congrArg (fun n : Plane →L[ℝ] ℝ => n (1, 0)) h
  fin_cases i <;> fin_cases j <;> simp [triN] at h ⊢ <;> linarith

lemma bounded_triN {D κ F ϑ : ℝ} (hF : F ≠ 0) (hT : 0 < √(F / (κ * ϑ))) (h3 : 0 < D)
    (h4 : 0 < D + 2 * κ * √(F / (κ * ϑ))) (h5 : 0 < D - 2 * κ * √(F / (κ * ϑ))) :
    Bornology.IsBounded (poly (fun _ => 1) (triN D κ F ϑ)) := by
  set T := √(F / (κ * ϑ))
  set l := D * (1 / (D + 2 * κ * T) + 1 / (D - 2 * κ * T))
  have hl : 0 < l := by positivity
  refine bounded_of_two (n₁ := triN D κ F ϑ 0) (n₂ := triN D κ F ϑ 1) (C := 1 + 2 / l + l) ?_ ?_
  · have : F / D * T ≠ 0 := mul_ne_zero (div_ne_zero hF h3.ne') hT.ne'
    simpa [triN] using this
  · intro x hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have hrel : l * triN D κ F ϑ 0 x + triN D κ F ϑ 1 x + triN D κ F ϑ 2 x = 0 := by
      simp only [triN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, form_apply, l]
      have : √(F / (κ * ϑ)) = T := rfl
      simp only [this]
      field_simp
      ring
    have h6 : triN D κ F ϑ 0 x < 2 / l := by rw [lt_div_iff₀ hl]; linarith
    have h7 : 0 < 2 / l := by positivity
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, ?_⟩⟩
    nlinarith [mul_pos hl h0]

/-- **Realization near `𝒦`.** Near a matrix `A ∈ 𝒦` whose weight is in the interior of `I`, some value
of `G` is realizable at every matrix, with a uniform bound. -/
lemma realizable_near [CompleteSpace E] {I : Set ℝ} {G : Mat → E} (hG : LocBounded (KSet I) G)
    {A : Mat} (hA : A ∈ KSet (interior I)) :
    ∃ M, ∀ᶠ Z in 𝓝 A, ∃ m, ‖m‖ ≤ M ∧ Realizable (KSet I) G Z m := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (eventually_mem_KSet hA)
  set C₀ : Set Mat := closedBall A ρ ∩ {Z | calib Z = 0}
  have hC₀ : IsCompact C₀ := (isCompact_closedBall A ρ).inter_right
    (isClosed_eq continuous_calib continuous_const)
  have hC₀S : C₀ ⊆ KSet I := fun Z hZ => hball hZ.1 hZ.2
  obtain ⟨M, hM⟩ := hG.bdd C₀ hC₀S hC₀
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hA
  have h4' : 0 < -yv A := by linarith
  set ϑ₀ := min (sv A / (2 * su A)) (-yv A / (2 * yu A)) with hϑ₀
  have hϑ : 0 < ϑ₀ := by positivity
  have e1 : ϑ₀ * su A ≤ sv A / 2 := by
    calc _ ≤ sv A / (2 * su A) * su A := by gcongr; exact min_le_left _ _
      _ = _ := by field_simp
  have e2 : ϑ₀ * yu A ≤ -yv A / 2 := by
    calc _ ≤ -yv A / (2 * yu A) * yu A := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have hD : 0 < sv A * yu A - su A * yv A := by nlinarith [mul_pos h2 h3, mul_pos h1 h4']
  have p1 := mul_pos hϑ h1
  have p2 := mul_pos hϑ h3
  -- the conditions for one value of `ϑ`
  have main : ∀ ϑ : ℝ, ϑ = ϑ₀ ∨ ϑ = -ϑ₀ → ∀ᶠ Z in 𝓝 A, 0 < -calib Z / ϑ →
      ∃ m, ‖m‖ ≤ M ∧ Realizable (KSet I) G Z m := by
    intro ϑ hϑ'
    have hϑ0 : ϑ ≠ 0 := by rcases hϑ' with h | h <;> rw [h] <;> [exact hϑ.ne'; exact neg_ne_zero.2 hϑ.ne']
    have k1 : 0 < sv A + ϑ * su A := by rcases hϑ' with h | h <;> rw [h] <;> linarith
    have k2 : 0 < -yv A - ϑ * yu A := by rcases hϑ' with h | h <;> rw [h] <;> linarith
    have cT : ContinuousAt (fun Z : Mat => √(-calib Z / ((sv Z + ϑ * su Z) * (-yv Z - ϑ * yu Z) * ϑ)))
        A := Real.continuous_sqrt.continuousAt.comp (ContinuousAt.div (f := fun Z : Mat => -calib Z)
        (g := fun Z : Mat => (sv Z + ϑ * su Z) * (-yv Z - ϑ * yu Z) * ϑ) (by fun_prop) (by fun_prop)
        (mul_ne_zero (mul_pos k1 k2).ne' hϑ0))
    have cp : ContinuousAt (fun Z : Mat => sv Z * yu Z - su Z * yv Z + 2 * ((sv Z + ϑ * su Z) *
        (-yv Z - ϑ * yu Z)) * √(-calib Z / ((sv Z + ϑ * su Z) * (-yv Z - ϑ * yu Z) * ϑ))) A := by
      fun_prop
    have cm : ContinuousAt (fun Z : Mat => sv Z * yu Z - su Z * yv Z - 2 * ((sv Z + ϑ * su Z) *
        (-yv Z - ϑ * yu Z)) * √(-calib Z / ((sv Z + ϑ * su Z) * (-yv Z - ϑ * yu Z) * ϑ))) A := by
      fun_prop
    have c1 : ContinuousAt (fun Z : Mat => sv Z + ϑ * su Z) A := by fun_prop
    have c2 : ContinuousAt (fun Z : Mat => -yv Z - ϑ * yu Z) A := by fun_prop
    have c3 : ContinuousAt (fun Z : Mat => sv Z * yu Z - su Z * yv Z) A := by fun_prop
    have hmat : ∀ᶠ Z in 𝓝 A, ∀ i, triMat ϑ i Z ∈ closedBall A ρ := eventually_all.2 fun i =>
      (continuousAt_triMat hϑ0 h5 hD.ne' (mul_pos k1 k2).ne' i).eventually (closedBall_mem_nhds A hρ)
    filter_upwards [hmat, c1.eventually (lt_mem_nhds k1), c2.eventually (lt_mem_nhds k2),
      c3.eventually (lt_mem_nhds hD), cp.eventually (lt_mem_nhds (a := (0 : ℝ)) (by
        simp only [h5, neg_zero, zero_div, Real.sqrt_zero, mul_zero, add_zero]; exact hD)),
      cm.eventually (lt_mem_nhds (a := (0 : ℝ)) (by
        simp only [h5, neg_zero, zero_div, Real.sqrt_zero, mul_zero, sub_zero]; exact hD))] with Z q1 q2 q3 q4 q5 q6 q7
    have hκ := mul_pos q2 q3
    have hF : -calib Z ≠ 0 := by intro h; rw [h, zero_div] at q7; exact lt_irrefl _ q7
    have hT : 0 < √(-calib Z / ((sv Z + ϑ * su Z) * (-yv Z - ϑ * yu Z) * ϑ)) := by
      rw [Real.sqrt_pos, mul_comm _ ϑ, ← div_div]; positivity
    set n := triN (sv Z * yu Z - su Z * yv Z) ((sv Z + ϑ * su Z) * (-yv Z - ϑ * yu Z)) (-calib Z) ϑ
      with hn
    have hinj : Function.Injective n := injective_triN hT
    have hbd := bounded_triN hF hT q4 q5 q6
    have hmem : ∀ i, triMat ϑ i Z ∈ C₀ := fun i =>
      ⟨q1 i, calib_triMat rfl rfl rfl rfl hκ q7 q4 q5 q6 i⟩
    have hP : 0 < volume.real (poly (fun _ => 1) n) :=
      ENNReal.toReal_pos ((isOpen_poly _ n).measure_pos volume ⟨0, fun i => by simp⟩).ne'
        (measure_ne_top_of_bdd hbd)
    refine ⟨(volume.real (poly (fun _ => 1) n))⁻¹ •
      ∑ i, volume.real (piece (fun _ => 1) n i) • G (triMat ϑ i Z), ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hP.le, inv_mul_le_iff₀ hP]
      calc _ ≤ ∑ i, volume.real (piece (fun _ => 1) n i) * M := by
            refine norm_sum_le_of_le _ fun i _ => ?_
            rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg]
            gcongr
            exact hM _ (hmem i)
        _ = _ := by rw [← Finset.sum_mul, sum_volume_piece _ _ hinj hbd]
    · refine Realizable.of_pyramid _ n hG (fun _ => one_pos) hinj hbd _
        (fun i => realizable_self G (hC₀S (hmem i))) ?_
      rw [smul_inv_smul₀ hP.ne']; rfl
  refine ⟨M, ?_⟩
  filter_upwards [main ϑ₀ (Or.inl rfl), main (-ϑ₀) (Or.inr rfl), closedBall_mem_nhds A hρ]
    with Z a b hZ
  rcases lt_trichotomy (calib Z) 0 with h | h | h
  · exact a (div_pos (by linarith) hϑ)
  · exact ⟨G Z, hM Z ⟨hZ, h⟩, realizable_self G (hC₀S ⟨hZ, h⟩)⟩
  · exact b (div_pos_of_neg_of_neg (by linarith) (by linarith))

/-! ### Splitting along a segment of rank one -/

lemma det_mat (a b c d : ℝ) : (mat a b c d).det = a * d - b * c := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

lemma det_eq (Z : Mat) : Z.det = su Z * yv Z - sv Z * yu Z := by
  rw [← mat_eta Z, det_mat]; simp

/-- The dilation of ratio `1 + s` in the direction dual to `n`. -/
noncomputable def dil (n : Plane →L[ℝ] ℝ) (s : ℝ) : Mat :=
  ContinuousLinearMap.id ℝ Plane +
    n.smulRight ((s / (n (1, 0) ^ 2 + n (0, 1) ^ 2)) • ((n (1, 0), n (0, 1)) : Plane))

lemma sq_add_pos {n : Plane →L[ℝ] ℝ} (hn : n ≠ 0) : 0 < n (1, 0) ^ 2 + n (0, 1) ^ 2 := by
  by_contra h
  have h1 : n (1, 0) = 0 := by nlinarith [sq_nonneg (n (1, 0)), sq_nonneg (n (0, 1))]
  have h2 : n (0, 1) = 0 := by nlinarith [sq_nonneg (n (1, 0)), sq_nonneg (n (0, 1))]
  exact hn (by ext <;> simp [h1, h2])

lemma det_dil {n : Plane →L[ℝ] ℝ} (hn : n ≠ 0) (s : ℝ) : (dil n s).det = 1 + s := by
  have := (sq_add_pos hn).ne'
  rw [det_eq]
  simp only [dil, su_add, sv_add, yu_add, yv_add, su_smulRight, sv_smulRight, yu_smulRight,
    yv_smulRight]
  simp only [su, sv, yu, yv, ContinuousLinearMap.id_apply, Prod.smul_mk, smul_eq_mul]
  field_simp
  ring

lemma self_dil {n : Plane →L[ℝ] ℝ} (hn : n ≠ 0) (s : ℝ) (x : Plane) :
    n (dil n s x) = (1 + s) * n x := by
  have h := (sq_add_pos hn).ne'
  have e : n (n (1, 0), n (0, 1)) = n (1, 0) ^ 2 + n (0, 1) ^ 2 := by rw [dual_apply]; ring
  simp only [dil, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul, e]
  field_simp

lemma other_dil {n l : Plane →L[ℝ] ℝ} (hl : l (n (1, 0), n (0, 1)) = 0) (s : ℝ) (x : Plane) :
    l (dil n s x) = l x := by
  simp only [dil, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul, hl, mul_zero, add_zero]

lemma volume_preimage_dil {n : Plane →L[ℝ] ℝ} (hn : n ≠ 0) {s : ℝ} (hs : 1 + s ≠ 0) (b : Plane)
    (A : Set Plane) :
    volume ((fun x => dil n s x + b) ⁻¹' A) = ENNReal.ofReal |(1 + s)⁻¹| * volume A := by
  have : (fun x => dil n s x + b) ⁻¹' A = dil n s ⁻¹' ((fun x => x + b) ⁻¹' A) := rfl
  have hd : LinearMap.det (dil n s : Plane →ₗ[ℝ] Plane) = 1 + s := det_dil hn s
  rw [this, Measure.addHaar_preimage_continuousLinearMap _ (by rwa [hd]), hd,
    measure_preimage_add_right]

/-- The ends of a long strip have a small area. -/
lemma volume_end_le {n l : Plane →L[ℝ] ℝ} (hl : l ≠ 0) (hnl : n (l (1, 0), l (0, 1)) = 0)
    {J : Set ℝ} {δ ℓ : ℝ} (hδ : δ ≠ 0) (hℓ : 0 < ℓ) :
    ENNReal.ofReal ℓ * volume {x : Plane | n x ∈ J ∧ 0 < ℓ + δ * l x ∧ ℓ + δ * l x < 1} ≤
      volume {x : Plane | n x ∈ J ∧ 0 < ℓ + δ * l x ∧ ℓ + δ * l x < ℓ} := by
  have h := (sq_add_pos hl).ne'
  have e : l (l (1, 0), l (0, 1)) = l (1, 0) ^ 2 + l (0, 1) ^ 2 := by rw [dual_apply]; ring
  have h1 := volume_preimage_dil hl (s := ℓ⁻¹ - 1) (by simp [hℓ.ne'])
    (((1 - ℓ) / δ / (l (1, 0) ^ 2 + l (0, 1) ^ 2)) • ((l (1, 0), l (0, 1)) : Plane))
    {x : Plane | n x ∈ J ∧ 0 < ℓ + δ * l x ∧ ℓ + δ * l x < 1}
  rw [add_sub_cancel, inv_inv, abs_of_pos hℓ] at h1
  rw [← h1]
  refine measure_mono fun x hx => ?_
  simp only [mem_preimage, mem_ofPred_eq, map_add, map_smul, self_dil hl, other_dil hnl, hnl, e,
    smul_eq_mul, mul_zero, add_zero] at hx ⊢
  have e2 : ℓ + δ * ((1 + (ℓ⁻¹ - 1)) * l x + (1 - ℓ) / δ / (l (1, 0) ^ 2 + l (0, 1) ^ 2) *
      (l (1, 0) ^ 2 + l (0, 1) ^ 2)) = (ℓ + δ * l x) / ℓ := by field_simp; ring
  rw [e2] at hx
  refine ⟨hx.1, ?_, ?_⟩
  · have := mul_pos hx.2.1 hℓ; rwa [div_mul_cancel₀ _ hℓ.ne'] at this
  · have := hx.2.2; rwa [div_lt_one hℓ] at this

/-- The form dual to `n`, transversal to it. -/
noncomputable def rot (n : Plane →L[ℝ] ℝ) : Plane →L[ℝ] ℝ := form (-n (0, 1)) (n (1, 0))

lemma rot_fst (n : Plane →L[ℝ] ℝ) : rot n (1, 0) = -n (0, 1) := by simp [rot]
lemma rot_snd (n : Plane →L[ℝ] ℝ) : rot n (0, 1) = n (1, 0) := by simp [rot]

lemma rot_ne {n : Plane →L[ℝ] ℝ} (hn : n ≠ 0) : rot n ≠ 0 := by
  have hN := sq_add_pos hn
  intro h
  have hl1 := rot_fst n
  have hl2 := rot_snd n
  rw [h] at hl1 hl2
  simp only [zero_apply] at hl1 hl2
  rw [← hl2, neg_eq_zero.1 hl1.symm] at hN
  simp at hN

lemma apply_rot (n : Plane →L[ℝ] ℝ) : n (rot n (1, 0), rot n (0, 1)) = 0 := by
  rw [dual_apply, rot_fst, rot_snd]; ring

lemma rot_apply (n : Plane →L[ℝ] ℝ) : rot n (n (1, 0), n (0, 1)) = 0 := by
  rw [dual_apply, rot_fst, rot_snd]; ring

/-- The four constants of the pyramid over a long strip. -/
def stripC (ℓ : ℝ) : Fin 4 → ℝ := ![1, 1, ℓ, ℓ]

/-- The four forms of the pyramid over a long strip. -/
noncomputable def stripN (n : Plane →L[ℝ] ℝ) (θ δ : ℝ) : Fin 4 → Plane →L[ℝ] ℝ :=
  ![(-(1 - θ)) • n, θ • n, δ • rot n, (-δ) • rot n]

section strip

variable {n : Plane →L[ℝ] ℝ} {θ δ ℓ : ℝ}

lemma stripN_injective (hn : n ≠ 0) (h0 : 0 < θ) (h1' : 0 < 1 - θ) (hδ : 0 < δ) :
    Function.Injective (stripN n θ δ) := by
  have hN := sq_add_pos hn
  have e1 : n (n (1, 0), n (0, 1)) = n (1, 0) ^ 2 + n (0, 1) ^ 2 := by rw [dual_apply]; ring
  have e2 : rot n (rot n (1, 0), rot n (0, 1)) = n (1, 0) ^ 2 + n (0, 1) ^ 2 := by
    rw [dual_apply, rot_fst, rot_snd]; ring
  intro i j hij
  have a1 := congrArg (fun f : Plane →L[ℝ] ℝ => f (n (1, 0), n (0, 1))) hij
  have a2 := congrArg (fun f : Plane →L[ℝ] ℝ => f (rot n (1, 0), rot n (0, 1))) hij
  have p1 : ∀ i, stripN n θ δ i (n (1, 0), n (0, 1)) = ![-(1 - θ), θ, 0, 0] i *
      (n (1, 0) ^ 2 + n (0, 1) ^ 2) := by
    intro i; fin_cases i <;> simp [stripN, e1, rot_apply]
  have p2 : ∀ i, stripN n θ δ i (rot n (1, 0), rot n (0, 1)) = ![0, 0, δ, -δ] i *
      (n (1, 0) ^ 2 + n (0, 1) ^ 2) := by
    intro i; fin_cases i <;> simp [stripN, e2, apply_rot]
  simp only [p1, p2] at a1 a2
  have a1 := mul_right_cancel₀ hN.ne' a1
  have a2 := mul_right_cancel₀ hN.ne' a2
  clear p1 p2 e1 e2 hij
  fin_cases i <;> fin_cases j <;> simp at a1 a2 ⊢ <;> linarith

lemma mem_strip (h0 : 0 < θ) (h1' : 0 < 1 - θ) (x : Plane) : x ∈ poly (stripC ℓ) (stripN n θ δ) ↔
    n x ∈ Ioo (-1 / θ) (1 / (1 - θ)) ∧ 0 < ℓ + δ * rot n x ∧ 0 < ℓ + (-δ) * rot n x := by
  simp only [poly, mem_ofPred_eq, Fin.forall_fin_succ, stripC, stripN]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, smul_apply, smul_eq_mul, mem_Ioo,
    IsEmpty.forall_iff, and_true, div_lt_iff₀ h0, lt_div_iff₀ h1']
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, c, d⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨by linarith, by linarith, c, d⟩

lemma bounded_strip (hn : n ≠ 0) (h0 : 0 < θ) (h1' : 0 < 1 - θ) (hδ : 0 < δ) (hℓ0 : 0 < ℓ) :
    Bornology.IsBounded (poly (stripC ℓ) (stripN n θ δ)) := by
  have hN := sq_add_pos hn
  refine bounded_of_two (n₁ := n) (n₂ := rot n) (C := 1 / θ + 1 / (1 - θ) + ℓ / δ) ?_ fun x hx => ?_
  · rw [rot_fst, rot_snd]; intro h; nlinarith
  · obtain ⟨⟨a, b⟩, c, d⟩ := (mem_strip h0 h1' x).1 hx
    have p1 : 0 < 1 / θ := by positivity
    have p2 : 0 < 1 / (1 - θ) := by positivity
    have p3 : 0 < ℓ / δ := by positivity
    have p4 : rot n x < ℓ / δ := by rw [lt_div_iff₀ hδ]; linarith
    have p5 : -(ℓ / δ) < rot n x := by rw [← neg_div, div_lt_iff₀ hδ]; linarith
    rw [neg_div] at a
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

lemma mem_strip_zero (h0 : 0 < θ) (h1' : 0 < 1 - θ) (x : Plane) :
    x ∈ piece (stripC ℓ) (stripN n θ δ) 0 ↔ 0 < n x ∧ (1 - θ) * n x < 1 ∧
      1 - (1 - θ) * n x < ℓ + δ * rot n x ∧ 1 - (1 - θ) * n x < ℓ - δ * rot n x := by
  simp only [piece, mem_strip h0 h1', mem_ofPred_eq]
  simp only [Fin.forall_fin_succ, stripC, stripN]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, smul_apply, smul_eq_mul, mem_Ioo,
    IsEmpty.forall_iff, and_true, div_lt_iff₀ h0, lt_div_iff₀ h1']
  simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_and, Fin.succ_ne_zero,
    not_false_eq_true, forall_const]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c, d⟩, e, f, g⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c, d⟩
    have : 0 < n x * θ := by positivity
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith,
      by linarith⟩

lemma mem_strip_one (h0 : 0 < θ) (h1' : 0 < 1 - θ) (x : Plane) :
    x ∈ piece (stripC ℓ) (stripN n θ δ) 1 ↔ n x < 0 ∧ -(θ * n x) < 1 ∧
      1 + θ * n x < ℓ + δ * rot n x ∧ 1 + θ * n x < ℓ - δ * rot n x := by
  simp only [piece, mem_strip h0 h1', mem_ofPred_eq]
  have e : (∀ j ≠ 1, stripC ℓ 1 + stripN n θ δ 1 x < stripC ℓ j + stripN n θ δ j x) ↔
      stripC ℓ 1 + stripN n θ δ 1 x < stripC ℓ 0 + stripN n θ δ 0 x ∧
      stripC ℓ 1 + stripN n θ δ 1 x < stripC ℓ 2 + stripN n θ δ 2 x ∧
      stripC ℓ 1 + stripN n θ δ 1 x < stripC ℓ 3 + stripN n θ δ 3 x :=
    ⟨fun h => ⟨h 0 (by decide), h 2 (by decide), h 3 (by decide)⟩, fun h j hj => by
      fin_cases j
      exacts [h.1, absurd rfl hj, h.2.1, h.2.2]⟩
  rw [e]
  simp only [stripC, stripN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    smul_apply, smul_eq_mul, mem_Ioo, div_lt_iff₀ h0, lt_div_iff₀ h1']
  constructor
  · rintro ⟨⟨⟨a, b⟩, c, d⟩, e, f, g⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c, d⟩
    have : n x * (1 - θ) < 0 := mul_neg_of_neg_of_pos a h1'
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith,
      by linarith⟩

/-- The two main pieces are in the ratio `θ : 1 - θ`. -/
lemma strip_ratio (hn : n ≠ 0) (h0 : 0 < θ) (h1' : 0 < 1 - θ) :
    (1 - θ) * volume.real (piece (stripC ℓ) (stripN n θ δ) 0) =
      θ * volume.real (piece (stripC ℓ) (stripN n θ δ) 1) := by
  have e : piece (stripC ℓ) (stripN n θ δ) 0 = (fun x => dil n (-(1 - θ) / θ - 1) x + 0) ⁻¹'
      piece (stripC ℓ) (stripN n θ δ) 1 := by
    ext x
    have e1 : θ * n (dil n (-(1 - θ) / θ - 1) x) = -((1 - θ) * n x) := by
      rw [self_dil hn]; field_simp; ring
    have e2 := other_dil (rot_apply n) (-(1 - θ) / θ - 1) x
    rw [mem_preimage, add_zero, mem_strip_zero h0 h1', mem_strip_one h0 h1', e1, e2, neg_neg]
    have s1 : 0 < n x ↔ n (dil n (-(1 - θ) / θ - 1) x) < 0 := by
      constructor <;> intro h <;> by_contra h' <;> push Not at h' <;> nlinarith
    rw [s1]; rfl
  have e2 := volume_preimage_dil hn (s := -(1 - θ) / θ - 1)
    (by rw [add_sub_cancel]; exact div_ne_zero (neg_ne_zero.2 h1'.ne') h0.ne') 0
    (piece (stripC ℓ) (stripN n θ δ) 1)
  rw [← e, add_sub_cancel] at e2
  have e3 : |(-(1 - θ) / θ)⁻¹| = θ / (1 - θ) := by
    rw [neg_div, inv_neg, abs_neg, inv_div, abs_of_pos (by positivity)]
  simp only [measureReal_def]
  rw [e2, e3, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  field_simp

lemma strip_end (hn : n ≠ 0) (h0 : 0 < θ) (h1' : 0 < 1 - θ) (hδ : 0 < δ) (hℓ1 : 1 ≤ ℓ) {δ' : ℝ}
    (hδ' : δ' = δ ∨ δ' = -δ) {i : Fin 4}
    (hi : ∀ x, stripC ℓ i + stripN n θ δ i x = ℓ + δ' * rot n x) (i0 : i ≠ 0) (i1 : i ≠ 1) :
    ℓ * volume.real (piece (stripC ℓ) (stripN n θ δ) i) ≤
      volume.real (poly (stripC ℓ) (stripN n θ δ)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hδ0 : δ' ≠ 0 := by rcases hδ' with rfl | rfl <;> [exact hδ.ne'; exact neg_ne_zero.2 hδ.ne']
  have h2 := volume_end_le (J := Ioo (-1 / θ) (1 / (1 - θ))) (rot_ne hn) (apply_rot n) hδ0 hℓ0
  have h3 : ENNReal.ofReal ℓ * volume (piece (stripC ℓ) (stripN n θ δ) i) ≤
      volume (poly (stripC ℓ) (stripN n θ δ)) := by
    refine (mul_le_mul_right (measure_mono fun x hx => ?_) _).trans
      (h2.trans (measure_mono fun x hx => ?_))
    · have a := (mem_strip h0 h1' x).1 hx.1
      have b := hx.1 i
      have c := hx.2 0 (Ne.symm i0)
      have d := hx.2 1 (Ne.symm i1)
      rw [hi] at b c d
      refine ⟨a.1, b, ?_⟩
      simp only [stripC, stripN, Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply,
        smul_eq_mul] at c d
      rcases le_total 0 (n x) with h | h
      · exact c.trans_le (by nlinarith)
      · exact d.trans_le (by nlinarith)
    · obtain ⟨a, b, d⟩ := hx
      rw [mem_strip h0 h1']
      rcases hδ' with rfl | rfl
      · exact ⟨a, b, by linarith⟩
      · exact ⟨a, by linarith, b⟩
  have h4 := ENNReal.toReal_mono (measure_ne_top_of_bdd (bounded_strip hn h0 h1' hδ hℓ0)) h3
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hℓ0.le] at h4

end strip

/-- **Splitting.** If `A = θ B + (1 - θ) C` belongs to `𝒦`, with a weight in the interior of `I`, and
`C - B` has rank one, then realizable values at `B` and at `C` give the mean value at `A`. -/
theorem Realizable.split [CompleteSpace E] {I : Set ℝ} {G : Mat → E} (hG : LocBounded (KSet I) G)
    {A B C : Mat} (hA : A ∈ KSet (interior I)) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hbar : A = θ • B + (1 - θ) • C) (hrank : IsRankOne (C - B)) {mB mC : E}
    (hB : Realizable (KSet I) G B mB) (hC : Realizable (KSet I) G C mC) :
    Realizable (KSet I) G A (θ • mB + (1 - θ) • mC) := by
  rcases h0.eq_or_lt with rfl | h0
  · have : A = C := by simp [hbar]
    simpa [this] using hC
  rcases h1.eq_or_lt with rfl | h1
  · have : A = B := by simp [hbar]
    simpa [this] using hB
  obtain ⟨n, r, hn, hr⟩ : ∃ (n : Plane →L[ℝ] ℝ) (r : Plane), n ≠ 0 ∧ C - B = n.smulRight r := by
    obtain ⟨n, r, h⟩ := hrank
    by_cases hn : n = 0
    · refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, 0, fun h => ?_, ?_⟩
      · have := congrArg (fun f : Plane →L[ℝ] ℝ => f (1, 0)) h
        simp at this
      · rw [h, hn]; ext <;> simp
    · exact ⟨n, r, hn, h⟩
  have hBA : A + ((-(1 - θ)) • n).smulRight r = B := by
    have : ((-(1 - θ)) • n).smulRight r = (-(1 - θ)) • (C - B) := by
      rw [hr]; ext <;> simp [mul_assoc]
    rw [this, hbar]; module
  have hCA : A + (θ • n).smulRight r = C := by
    have : (θ • n).smulRight r = θ • (C - B) := by rw [hr]; ext <;> simp [mul_assoc]
    rw [this, hbar]; module
  -- the small transversal slope
  obtain ⟨M, hM⟩ := realizable_near hG hA
  obtain ⟨δ, hδ, ⟨m₃, hm₃, hr₃⟩, m₄, hm₄, hr₄⟩ : ∃ δ : ℝ, 0 < δ ∧
      (∃ m, ‖m‖ ≤ M ∧ Realizable (KSet I) G (A + (δ • rot n).smulRight r) m) ∧
      ∃ m, ‖m‖ ≤ M ∧ Realizable (KSet I) G (A + ((-δ) • rot n).smulRight r) m := by
    have c1 : Tendsto (fun δ : ℝ => A + (δ • rot n).smulRight r) (𝓝 0) (𝓝 A) := by
      have h : ∀ δ : ℝ, A + (δ • rot n).smulRight r = A + δ • (rot n).smulRight r := fun δ => by
        congr 1; ext <;> simp [mul_assoc]
      simp only [h]
      have : ContinuousAt (fun δ : ℝ => A + δ • (rot n).smulRight r) 0 := by fun_prop
      simpa [ContinuousAt] using this
    have c2 : Tendsto (fun δ : ℝ => A + ((-δ) • rot n).smulRight r) (𝓝 0) (𝓝 A) := by
      have : Tendsto (fun δ : ℝ => -δ) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℝ)).tendsto 0
      exact c1.comp this
    have := ((c1.eventually hM).and (c2.eventually hM)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨δ, h, h'⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨δ, h', h.1, h.2⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hm₃
  set m := θ • mB + (1 - θ) • mC with hm
  refine Realizable.of_approx fun ε hε => ?_
  set ℓ : ℝ := 1 + 2 * (M + ‖m‖) / ε with hℓ
  have hℓ1 : 1 ≤ ℓ := by simp only [hℓ]; linarith [(by positivity : 0 ≤ 2 * (M + ‖m‖) / ε)]
  have hℓ0 : 0 < ℓ := by linarith
  have h1' : 0 < 1 - θ := by linarith
  set c : Fin 4 → ℝ := stripC ℓ with hc
  set N := stripN n θ δ with hNd
  have hc0 : ∀ i, 0 < c i := by intro i; fin_cases i <;> simp [hc, stripC, hℓ0]
  have hinj : Function.Injective N := stripN_injective hn h0 h1' hδ
  have hbd : Bornology.IsBounded (poly c N) := bounded_strip hn h0 h1' hδ hℓ0
  have hP : 0 < volume.real (poly c N) :=
    ENNReal.toReal_pos ((isOpen_poly c N).measure_pos volume ⟨0, fun i => by simpa using hc0 i⟩).ne'
      (measure_ne_top_of_bdd hbd)
  set v : Fin 4 → ℝ := fun i => volume.real (piece c N i) with hv
  have hratio : (1 - θ) * v 0 = θ * v 1 := strip_ratio hn h0 h1'
  have hv2 : ℓ * v 2 ≤ volume.real (poly c N) := strip_end hn h0 h1' hδ hℓ1 (Or.inl rfl)
    (fun x => by simp [stripC, stripN]) (by decide) (by decide)
  have hv3 : ℓ * v 3 ≤ volume.real (poly c N) := strip_end hn h0 h1' hδ hℓ1 (Or.inr rfl)
    (fun x => by simp [stripC, stripN]) (by decide) (by decide)
  have hv0 : ∀ i, 0 ≤ v i := fun i => measureReal_nonneg
  have hsum : v 0 + v 1 + v 2 + v 3 = volume.real (poly c N) := by
    rw [← sum_volume_piece c N hinj hbd, Fin.sum_univ_four]
  set V := volume.real (poly c N)
  refine ⟨V⁻¹ • (v 0 • mB + v 1 • mC + v 2 • m₃ + v 3 • m₄), ?_, ?_⟩
  · have w0 : v 0 = θ * (V - v 2 - v 3) := by linear_combination hratio + θ * hsum
    have w1 : v 1 = (1 - θ) * (V - v 2 - v 3) := by
      linear_combination (-1 : ℝ) * hratio + (1 - θ) * hsum
    have e : V⁻¹ • (v 0 • mB + v 1 • mC + v 2 • m₃ + v 3 • m₄) - m =
        V⁻¹ • (v 2 • (m₃ - m) + v 3 • (m₄ - m)) := by
      have : m = V⁻¹ • V • m := (inv_smul_smul₀ hP.ne' _).symm
      conv_lhs => rw [this]
      rw [← smul_sub, w0, w1]
      congr 1
      rw [hm]; module
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hP.le, inv_mul_le_iff₀ hP]
    have b3 : ‖m₃ - m‖ ≤ M + ‖m‖ := (norm_sub_le _ _).trans (by gcongr)
    have b4 : ‖m₄ - m‖ ≤ M + ‖m‖ := (norm_sub_le _ _).trans (by gcongr)
    have hK : 0 ≤ M + ‖m‖ := by positivity
    calc _ ≤ v 2 * (M + ‖m‖) + v 3 * (M + ‖m‖) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hv0 2), Real.norm_of_nonneg (hv0 3)]
          gcongr
      _ ≤ V * ε := by
          have q1 : 2 * (M + ‖m‖) = (ℓ - 1) * ε := by simp only [hℓ]; field_simp; ring
          have q2 : (v 2 + v 3) * ℓ ≤ 2 * V := by linarith
          have q3 : 0 ≤ v 2 + v 3 := add_nonneg (hv0 2) (hv0 3)
          have q4 : (v 2 + v 3) * ((ℓ - 1) * ε) ≤ 2 * V * ε := by
            calc _ ≤ (v 2 + v 3) * ℓ * ε := by nlinarith [mul_nonneg q3 hε.le]
              _ ≤ _ := by gcongr
          nlinarith
  · refine Realizable.of_pyramid c N hG hc0 hinj hbd r (m' := ![mB, mC, m₃, m₄]) (fun i => ?_) ?_
    · fin_cases i
      · change Realizable (KSet I) G (A + ((-(1 - θ)) • n).smulRight r) mB
        rw [hBA]; exact hB
      · change Realizable (KSet I) G (A + (θ • n).smulRight r) mC
        rw [hCA]; exact hC
      · exact hr₃
      · exact hr₄
    · rw [smul_inv_smul₀ hP.ne', Fin.sum_univ_four]; rfl

/-- **Realization of laminates by exact solutions** (Lemma 8.18 of the article, for general open
sets). Let `ν` be a laminate of finite order with barycenter `A`, supported in `𝒦_I`, whose split
matrices belong to `𝒦` with weights in the interior of `I`; let `G` be a measurable functional, bounded
on the compact subsets of `𝒦_I`. For every `ε > 0` there are a compact `C ⊆ 𝒦_I` and a constant `L` such
that on every bounded open `Ω` there is an `L`-Lipschitz map `h`, zero outside `Ω`, with
`A + Dh ∈ C` almost everywhere in `Ω` and `|∫_Ω G (A + Dh) - |Ω| ∫ G dν| ≤ ε |Ω|`. -/
theorem realization [CompleteSpace E] {I : Set ℝ} {G : Mat → E} (hG : LocBounded (KSet I) G)
    {A : Mat} {ν : Measure Mat} (hν : IsLaminate (KSet (interior I)) (KSet I) A ν) :
    Realizable (KSet I) G A (∫ Z, G Z ∂ν) := by
  induction hν with
  | dirac hA => rw [integral_dirac]; exact realizable_self G hA
  | split hA h0 h1 hb hr hB hC ih1 ih2 =>
    rw [integral_add_measure ((hB.integrable G).smul_measure ENNReal.ofReal_ne_top)
      ((hC.integrable G).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
    exact Realizable.split hG hA h0 h1 hb hr ih1 ih2

end EntropicTime.Laminate
