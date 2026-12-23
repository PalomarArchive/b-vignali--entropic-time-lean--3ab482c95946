module

public import Mathlib
public import EntropicTime.RankConst
public import EntropicTime.RankProfile
public import EntropicTime.RankLayer
public import EntropicTime.RankBlocks

/-!
# Boosted lattices in a small cube

A chart is a linear map that preserves the causal order and the volume, with its bounds. The points
are seen in the coordinates `Chart.co w`, in which the cells have side one.
* `block_mean`: the mean log-volume of the marked points of one column is `colG`.
* `isBlock_column`: the envelopes are admissible bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace EntropicTime.RankLimit
variable {d : ℕ}

/-- A linear map that preserves the causal order and the volume. -/
structure Chart (d : ℕ) (C : ℝ) where
  φ : Pt d ≃L[ℝ] Pt d
  causal : ∀ v, Causal (split (φ v)) ↔ Causal (split v)
  vol : ∀ S, volume (φ '' S) = volume S
  le : ∀ v, ‖φ v‖ ≤ C * ‖v‖
  symm_le : ∀ v, ‖φ.symm v‖ ≤ C * ‖v‖

namespace Chart
variable {C : ℝ} (𝒞 : Chart d C) {w : ℝ}

/-- The point with coordinates `v`, at the scale `w`. -/
noncomputable def pt (w : ℝ) (v : Pt d) : Pt d := 𝒞.φ (w • v)

/-- The coordinates of a point, at the scale `w`. -/
noncomputable def co (w : ℝ) (x : Pt d) : Pt d := w⁻¹ • 𝒞.φ.symm x

lemma pt_co (hw : 0 < w) (x : Pt d) : 𝒞.pt w (𝒞.co w x) = x := by
  simp [pt, co, smul_smul, hw.ne']

lemma co_pt (hw : 0 < w) (v : Pt d) : 𝒞.co w (𝒞.pt w v) = v := by
  simp [pt, co, smul_smul, hw.ne']

lemma pt_add (v v' : Pt d) : 𝒞.pt w (v + v') = 𝒞.pt w v + 𝒞.pt w v' := by simp [pt]
lemma pt_sub (v v' : Pt d) : 𝒞.pt w (v - v') = 𝒞.pt w v - 𝒞.pt w v' := by simp [pt, smul_sub]
lemma co_add (v v' : Pt d) : 𝒞.co w (v + v') = 𝒞.co w v + 𝒞.co w v' := by simp [co]
lemma co_sub (v v' : Pt d) : 𝒞.co w (v - v') = 𝒞.co w v - 𝒞.co w v' := by simp [co, smul_sub]

lemma causalLE_pt (hw : 0 < w) (v v' : Pt d) : CausalLE (𝒞.pt w v) (𝒞.pt w v') ↔ CausalLE v v' := by
  unfold CausalLE
  rw [← pt_sub, pt, 𝒞.causal, split_smul, causal_smul hw]

lemma causalLE_co (hw : 0 < w) (x x' : Pt d) : CausalLE (𝒞.co w x) (𝒞.co w x') ↔ CausalLE x x' := by
  rw [← 𝒞.causalLE_pt hw, 𝒞.pt_co hw, 𝒞.pt_co hw]

@[fun_prop] lemma continuous_co : Continuous (𝒞.co w) := by unfold co; fun_prop
@[fun_prop] lemma continuous_pt : Continuous (𝒞.pt w) := by unfold pt; fun_prop

lemma volume_co (hw : 0 < w) (S : Set (Pt d)) :
    volume (𝒞.co w ⁻¹' S) = ENNReal.ofReal (w ^ (d + 1)) * volume S := by
  have h : 𝒞.co w ⁻¹' S = 𝒞.φ '' (w • S) := by
    ext x
    simp only [mem_preimage, mem_image, mem_smul_set]
    constructor
    · intro h
      exact ⟨_, ⟨_, h, rfl⟩, 𝒞.pt_co hw x⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rwa [show 𝒞.φ (w • v) = 𝒞.pt w v from rfl, 𝒞.co_pt hw]
  rw [h, 𝒞.vol, Measure.addHaar_smul]
  simp [abs_of_pos hw]

end Chart

lemma causalLE_sub (x y u : Pt d) : CausalLE (x - u) (y - u) ↔ CausalLE x y := by
  unfold CausalLE; rw [sub_sub_sub_cancel_right]

/-! ### Marked points -/

/-- The law of a point with an independent uniform mark. -/
noncomputable abbrev marked (ρ : Pt d → ℝ) : Measure (Pt d × ℝ) :=
  (mass ρ).prod (volume.restrict (Icc (0 : ℝ) 1))

/-- The points of `T` which are kept: the density becomes the constant `r`. -/
def kept (ρ : Pt d → ℝ) (T : Set (Pt d)) (r : ℝ) : Set (Pt d × ℝ) :=
  {z | z.1 ∈ T ∧ z.2 * ρ z.1 ≤ r}

lemma measurableSet_kept {ρ : Pt d → ℝ} (hρ : Measurable ρ) {T : Set (Pt d)} (hT : MeasurableSet T)
    (r : ℝ) : MeasurableSet (kept ρ T r) :=
  (measurable_fst hT).inter
    (measurableSet_le (measurable_snd.mul (hρ.comp measurable_fst)) measurable_const)

lemma kept_map {ρ : Pt d → ℝ} (hρ : Measurable ρ) {T : Set (Pt d)} (hT : MeasurableSet T)
    (hTb : T ⊆ box d) {r : ℝ} (hr : 0 < r) (h : ∀ x ∈ T, r ≤ ρ x) :
    ((marked ρ).restrict (kept ρ T r)).map Prod.fst = ENNReal.ofReal r • volume.restrict T := by
  ext E hE
  have h1 : Prod.fst ⁻¹' E ∩ kept ρ T r = kept ρ (E ∩ T) r := by
    ext z; simp [kept, and_assoc]
  have hET := hE.inter hT
  have h2 : ∀ x, volume.restrict (Icc (0 : ℝ) 1) (Prod.mk x ⁻¹' kept ρ (E ∩ T) r) =
      (E ∩ T).indicator (fun x => ENNReal.ofReal (r / ρ x)) x := by
    intro x
    by_cases hx : x ∈ E ∩ T
    · have h3 : r ≤ ρ x := h x hx.2
      have h4 : 0 < ρ x := hr.trans_le h3
      rw [indicator_of_mem hx, Measure.restrict_apply' measurableSet_Icc]
      have : Prod.mk x ⁻¹' kept ρ (E ∩ T) r ∩ Icc 0 1 = Icc 0 (r / ρ x) := by
        ext t
        simp only [kept, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Icc]
        rw [le_div_iff₀ h4]
        refine ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h => ⟨⟨hx, h.2⟩, h.1, ?_⟩⟩
        exact le_of_mul_le_mul_right (by linarith [h.2]) h4
      rw [this, Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' kept ρ (E ∩ T) r = ∅ := by
        ext t
        simp only [kept, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hx h.1
      rw [this, measure_empty]
  rw [Measure.map_apply measurable_fst hE, Measure.restrict_apply (measurable_fst hE), h1,
    Measure.prod_apply (measurableSet_kept hρ hET r)]
  simp only [h2]
  have hm : Measurable fun x => ENNReal.ofReal (r / ρ x) := (measurable_const.div hρ).ennreal_ofReal
  rw [mass, lintegral_withDensity_eq_lintegral_mul _ hρ.ennreal_ofReal (hm.indicator hET)]
  have h3 : (fun x => ENNReal.ofReal (ρ x)) * (E ∩ T).indicator (fun x => ENNReal.ofReal (r / ρ x))
      =
      (E ∩ T).indicator fun _ => ENNReal.ofReal r := by
    ext x
    rw [Pi.mul_apply]
    by_cases hx : x ∈ E ∩ T
    · have h4 : 0 < ρ x := hr.trans_le (h x hx.2)
      rw [indicator_of_mem hx, indicator_of_mem hx, ← ENNReal.ofReal_mul h4.le,
        mul_div_cancel₀ _ h4.ne']
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  rw [h3, lintegral_indicator hET, lintegral_const, Measure.restrict_apply_univ,
    Measure.restrict_apply hET, inter_eq_left.2 (inter_subset_right.trans hTb), smul_apply,
    Measure.restrict_apply hE, smul_eq_mul]

lemma marked_kept {ρ : Pt d → ℝ} (hρ : Measurable ρ) {T : Set (Pt d)} (hT : MeasurableSet T)
    (hTb : T ⊆ box d) {r : ℝ} (hr : 0 < r) (h : ∀ x ∈ T, r ≤ ρ x) :
    marked ρ (kept ρ T r) = ENNReal.ofReal r * volume T := by
  have h1 := congrArg (fun μ => μ univ) (kept_map hρ hT hTb hr h)
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h1

/-! ### One column -/

variable {C : ℝ} (𝒞 : Chart d C) {w δ : ℝ} {k e : ℕ}

lemma volume_col (d k e : ℕ) : volume (col d k e) = ENNReal.ofReal (k * (2 * e + 1) ^ d) := by
  have h : fullCol d k e = univ.pi fun i => Ico ((Fin.cons 0 fun _ => -(e : ℝ) - 1 / 2 : Pt d) i)
      ((Fin.cons k fun _ => (e : ℝ) + 1 / 2 : Pt d) i) := by
    ext v; simp [fullCol, Fin.forall_fin_succ]
  rw [measure_congr (col_ae_eq d k e), h, Real.volume_pi_Ico, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by have : (0 : ℝ) ≤ e := Nat.cast_nonneg e; linarith),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 3; ring

/-- The points whose coordinates are in the column with center `u`. -/
def colSet (𝒞 : Chart d C) (w : ℝ) (k e : ℕ) (u : Pt d) : Set (Pt d) :=
    {x | 𝒞.co w x - u ∈ col d k e}

lemma measurableSet_colSet (u : Pt d) : MeasurableSet (colSet 𝒞 w k e u) :=
  ((isOpen_col d k e).preimage (by fun_prop : Continuous fun x => 𝒞.co w x - u)).measurableSet

lemma volume_preimage_sub (hw : 0 < w) (u : Pt d) (S : Set (Pt d)) :
    volume ((fun x => 𝒞.co w x - u) ⁻¹' S) = ENNReal.ofReal (w ^ (d + 1)) * volume S := by
  have : (fun x => 𝒞.co w x - u) ⁻¹' S = 𝒞.co w ⁻¹' ((fun v => v - u) ⁻¹' S) := rfl
  rw [this, 𝒞.volume_co hw]
  congr 1
  simp only [sub_eq_add_neg]
  exact measure_preimage_add_right _ _ _

/-- The mass of the marked points of a column. -/
noncomputable def colMass (d k e : ℕ) (w r : ℝ) : ℝ := r * (w ^ (d + 1) * (k * (2 * e + 1) ^ d))

lemma marked_col (hw : 0 < w) {ρ : Pt d → ℝ} (hρ : Measurable ρ) {u : Pt d}
    (hT : colSet 𝒞 w k e u ⊆ box d) {r : ℝ} (hr : 0 < r) (h : ∀ x ∈ colSet 𝒞 w k e u, r ≤ ρ x) :
    marked ρ (kept ρ (colSet 𝒞 w k e u) r) = ENNReal.ofReal (colMass d k e w r) := by
  rw [marked_kept hρ (measurableSet_colSet 𝒞 u) hT hr h, colSet,
    show {x | 𝒞.co w x - u ∈ col d k e} = (fun x => 𝒞.co w x - u) ⁻¹' col d k e from rfl,
    volume_preimage_sub 𝒞 hw, volume_col, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hr.le, colMass]

lemma isBlock_column (hw : 0 < w) {φ : (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ} (hφ : φ ∈ admSet d k e δ)
    {ρ : Pt d → ℝ} (hρ : Measurable ρ) (u : Pt d) (r : ℝ) :
    IsBlock Prod.fst δ (kept ρ (colSet 𝒞 w k e u) r) (fun z => lo k e φ (𝒞.co w z.1 - u))
      fun z => up k e φ (𝒞.co w z.1 - u) := by
  classical
  have hc : Measurable fun z : Pt d × ℝ => 𝒞.co w z.1 - u :=
    ((by fun_prop : Continuous fun x => 𝒞.co w x - u).measurable).comp measurable_fst
  have hle : ∀ z z' : Pt d × ℝ, CausalLE z.1 z'.1 → CausalLE (𝒞.co w z.1 - u) (𝒞.co w z'.1 - u) :=
    fun z z' h => (causalLE_sub _ _ _).2 ((𝒞.causalLE_co hw _ _).2 h)
  refine ⟨measurableSet_kept hρ (measurableSet_colSet 𝒞 u) r, (measurable_lo k e φ).comp hc,
    (measurable_up k e φ).comp hc, fun z _ z' _ h => ⟨lo_mono
        (fun x hx => (hφ.1 x hx).1) (hle z z' h),
      up_mono (fun x hx => (hφ.1 x hx).2) (hle z z' h)⟩, ?_, fun z hz => env_sub_le hφ hz.1⟩
  obtain ⟨h1, θ, h2, h3⟩ := hφ
  refine ⟨fun z => θ (𝒞.co w z.1 - u), fun z hz z' hz' h => h2 _ hz.1 _ hz'.1 (hle z z' h),
    fun z hz => ?_⟩
  have hz1 : 𝒞.co w z.1 - u ∈ col d k e := hz.1
  obtain ⟨x', hx', hc⟩ := hz1
  constructor
  · refine Finset.sup'_le (cells_nonempty d e) _ fun x hx => ?_
    split_ifs with h
    · obtain ⟨v, hv, hvy⟩ := h
      exact (h3 x hx v hv).1.trans (h2 v ⟨x, hx, hv⟩ _ hz.1 hvy)
    · exact (h1 x' hx').1.trans (h3 x' hx' _ hc).1
  · refine Finset.le_inf' (cells_nonempty d e) _ fun x hx => ?_
    split_ifs with h
    · obtain ⟨v, hv, hvy⟩ := h
      exact (add_le_add (h2 _ hz.1 v ⟨x, hx, hv⟩ hvy) le_rfl).trans (h3 x hx v hv).2
    · exact (h3 x' hx' _ hc).2.trans (h1 x' hx').2

/-- The kept points of a column are uniform. -/
lemma cond_map_unif (hw : 0 < w) (hk : 0 < k) {ρ : Pt d → ℝ} (hρ : Measurable ρ) {u : Pt d}
    (hT : colSet 𝒞 w k e u ⊆ box d) {r : ℝ} (hr : 0 < r) (h : ∀ x ∈ colSet 𝒞 w k e u, r ≤ ρ x) :
    ((marked ρ)[|kept ρ (colSet 𝒞 w k e u) r]).map (fun z => 𝒞.co w z.1 - u) = unif d k e := by
  have hc : Measurable fun x : Pt d => 𝒞.co w x - u :=
    (by fun_prop : Continuous fun x => 𝒞.co w x - u).measurable
  have h1 : ((marked ρ)[|kept ρ (colSet 𝒞 w k e u) r]).map (fun z => 𝒞.co w z.1 - u) =
      (marked ρ (kept ρ (colSet 𝒞 w k e u) r))⁻¹ • (ENNReal.ofReal r •
        volume.restrict (colSet 𝒞 w k e u)).map fun x => 𝒞.co w x - u := by
    rw [← kept_map hρ (measurableSet_colSet 𝒞 u) hT hr h, Measure.map_map hc measurable_fst,
      ProbabilityTheory.cond]
    exact Measure.map_smul _ (hc.comp measurable_fst).aemeasurable
  have hv0 := volume_col_ne_zero (d := d) (e := e) hk
  have hvt := volume_col_ne_top d k e
  have hw' : ENNReal.ofReal (w ^ (d + 1)) ≠ 0 := by simpa using pow_pos hw _
  have hr' : ENNReal.ofReal r ≠ 0 := by simpa using hr
  ext E hE
  rw [h1, smul_apply, Measure.map_smul, smul_apply, Measure.map_apply hc hE,
    Measure.restrict_apply (hc hE), marked_kept hρ (measurableSet_colSet 𝒞 u) hT hr h,
    show colSet 𝒞 w k e u = (fun x => 𝒞.co w x - u) ⁻¹' col d k e from rfl, ← preimage_inter,
    volume_preimage_sub 𝒞 hw, volume_preimage_sub 𝒞 hw, unif,
    ProbabilityTheory.cond_apply (isOpen_col d k e).measurableSet, inter_comm E, smul_eq_mul,
    smul_eq_mul, ← mul_assoc (ENNReal.ofReal r), ← mul_assoc (ENNReal.ofReal r),
    ← ENNReal.div_eq_inv_mul, ← ENNReal.div_eq_inv_mul,
    ENNReal.mul_div_mul_left _ _ (mul_ne_zero hr' hw')
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  exact hc.aemeasurable

/-- **Mean of the log-volume of one column.** -/
theorem block_mean (hw : 0 < w) (hk : 0 < k) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {φ : (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ} (hφ : φ ∈ admSet d k e δ)
    {ρ : Pt d → ℝ} (hρ : Measurable ρ) [IsProbabilityMeasure (mass ρ)] {u : Pt d}
    (hT : colSet 𝒞 w k e u ⊆ box d) {r : ℝ} (hr : 0 < r) (h : ∀ x ∈ colSet 𝒞 w k e u, r ≤ ρ x)
    (N : ℕ) :
    ∫ x : Fin N → Pt d × ℝ, lvolOn (rel (markR Prod.fst) x) {i | x i ∈ kept ρ (colSet 𝒞 w k e u) r}
        ((fun z => lo k e φ (𝒞.co w z.1 - u)) ∘ x) ((fun z => up k e φ (𝒞.co w z.1 - u)) ∘ x)
        ∂(Measure.pi fun _ => marked ρ) = colG k e N (colMass d k e w r) φ := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hb := isBlock_column 𝒞 hw hφ hρ u r
  have hR : MeasurableSet (markR (Prod.fst : Pt d × ℝ → Pt d)) :=
    (measurableSet_minkR d).preimage
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hm : 0 ≤ colMass d k e w r := by unfold colMass; positivity
  have hP : (marked ρ).real (kept ρ (colSet 𝒞 w k e u) r) = colMass d k e w r := by
    rw [Measure.real, marked_col 𝒞 hw hρ hT hr h, ENNReal.toReal_ofReal hm]
  have hc : Measurable fun z : Pt d × ℝ => 𝒞.co w z.1 - u :=
    ((by fun_prop : Continuous fun x => 𝒞.co w x - u).measurable).comp measurable_fst
  have hprob : IsProbabilityMeasure ((marked ρ)[|kept ρ (colSet 𝒞 w k e u) r]) := by
    refine cond_isProbabilityMeasure ?_
    rw [marked_kept hρ (measurableSet_colSet 𝒞 u) hT hr h]
    refine mul_ne_zero (by simpa using hr) ?_
    rw [show colSet 𝒞 w k e u = (fun x => 𝒞.co w x - u) ⁻¹' col d k e from rfl,
      volume_preimage_sub 𝒞 hw]
    exact mul_ne_zero (by simpa using pow_pos hw _) (volume_col_ne_zero hk)
  rw [integral_lvolOn (marked ρ) hR hb.meas hb.measA hb.measB N, hP, colG]
  · refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    have hmp : MeasurePreserving (fun z : Pt d × ℝ => 𝒞.co w z.1 - u)
        ((marked ρ)[|kept ρ (colSet 𝒞 w k e u) r]) (unif d k e) :=
      ⟨hc, cond_map_unif 𝒞 hw hk hρ hT hr h⟩
    have : IsProbabilityMeasure (unif d k e) := isProbabilityMeasure_unif hk
    have hmp' := measurePreserving_pi (fun _ : Fin n => (marked ρ)[|kept ρ (colSet 𝒞 w k e u) r])
      (fun _ => unif d k e) fun _ => hmp
    rw [colMean, ← hmp'.map_eq, integral_map hmp'.measurable.aemeasurable
      (measurable_colVol k e φ n).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    refine lvolOn_congr (fun i _ j _ => ?_) (fun _ _ => rfl) fun _ _ => rfl
    simp only [rel, markR, minkR, mem_ofPred_eq, causalLE_sub, 𝒞.causalLE_co hw]
    refine and_congr_right fun _ => not_congr ⟨fun h => by rw [h], fun h => ?_⟩
    have := sub_left_injective h
    rw [← 𝒞.pt_co hw (y i).1, this, 𝒞.pt_co hw]
  · refine ⟨N * Real.log ((N + 2) / δ) + N * Real.log 2, fun n hn y => ?_⟩
    have : IsStrictOrder (Fin n) (rel (markR Prod.fst) y) := isStrictOrder_minkR Prod.fst y
    have h1 := (lvolOn_mem hδ hδ1 one_le_two (hb.admissible y (s :=
        {i | y i ∈ kept ρ (colSet 𝒞 w k e u) r})
      fun i hi => hi)
      fun i hi => hb.width _ hi).2
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h2 : (1 : ℝ) ≤ (n + 2) / δ := by rw [le_div_iff₀ hδ]; linarith
    have h3 : n * Real.log ((n + 2) / δ) ≤ N * Real.log ((N + 2) / δ) := by
      refine mul_le_mul hn' (Real.log_le_log (by linarith) (by gcongr)) (Real.log_nonneg h2) (by
          linarith)
    have h4 : n * Real.log 2 ≤ N * Real.log 2 :=
      mul_le_mul_of_nonneg_right hn' (Real.log_nonneg one_le_two)
    have h5 : 0 ≤ n * Real.log ((n + 2) / δ) := mul_nonneg hn0 (Real.log_nonneg h2)
    have h6 : 0 ≤ n * Real.log 2 := mul_nonneg hn0 (Real.log_nonneg one_le_two)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

end EntropicTime.RankLimit
