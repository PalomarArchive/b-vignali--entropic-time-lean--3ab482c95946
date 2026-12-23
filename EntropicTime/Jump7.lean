module

public import Mathlib
public import EntropicTime.Jump6

/-!
# A jump without defect, part 7: the density on the cylinder and its current

The density of part 2 extends to the covering of the cylinder. Its current `ρ A(du)` has no defect: it
is the current of the trajectories.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump

variable {L c : ℝ} {U Ut Ur g gr : ℝ × ℝ → ℝ}

/-- The conditions on the weight `a` of the labels: a positive continuous function on `(0, L)`, of
integral `1`, such that `log (q (du))` is integrable for the measure of the trajectories. -/
structure IsWeight (h : StripData L U Ut Ur g gr) (a : ℝ → ℝ) : Prop where
  cont : ContinuousOn a (Ioo 0 L)
  pos : ∀ y ∈ Ioo 0 L, 0 < a y
  int : ∫⁻ y in Ioo 0 L, ENNReal.ofReal (a y) = 1
  log : ∫⁻ x in cutSlab L, ENNReal.ofReal (dens h a (toS x)) *
    ‖Real.log (Ut (toS x) * (Ut (toS x) - 2 * Ur (toS x)))‖ₑ < ⊤

/-- **The density of the example** on the covering of the cylinder, for the weight `a`, with the value
`e` on the null segment. -/
noncomputable def rhoJ (h : StripData L U Ut Ur g gr) (a : ℝ → ℝ) (e : ℝ)
    (x : Fin (1 + 1) → ℝ) : ℝ :=
  if red L (x 1 - x 0) = 0 then e else dens h a (x 0, red L (x 1 - x 0))

section
variable (hJ : JumpData L c U Ut Ur g gr) {a : ℝ → ℝ} (hw : IsWeight hJ.toStripData a) (e : ℝ)
include hJ hw

lemma dens_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < dens hJ.toStripData a z :=
  div_pos (mul_pos (hw.pos _ (lab_mem _ hz.1 hz.2)) (hJ.sp_pos hz)) (jac_pos _ _ _)

lemma rhoJ_eq {n : ℤ} {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) (hn : x ∈ stripN L n) :
    rhoJ hJ.toStripData a e x = dens hJ.toStripData a (loc L n x) := by
  have hm := loc_mem hx hn
  rw [rhoJ, red_loc hJ hn, ite_eq_right hm.2.1.ne']; rfl

lemma rhoJ_null {x : Fin (1 + 1) → ℝ} (hx : x ∈ nullSeg L) : rhoJ hJ.toStripData a e x = e := by
  obtain ⟨-, n, hn⟩ := hx
  have : red L (x 1 - x 0) = 0 := by
    rw [red_eq (n := n) hJ.pos hn.ge (by linarith [hJ.pos])]; linarith
  rw [rhoJ, ite_eq_left this]

lemma rhoJ_pos {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) (hn : x ∉ nullSeg L) :
    0 < rhoJ hJ.toStripData a e x := by
  obtain ⟨n, h1⟩ := exists_open_strip hJ.pos hx hn
  rw [rhoJ_eq hJ hw e hx h1]; exact dens_pos hJ hw (loc_mem hx h1)

lemma rhoJ_periodic : PeriodicL L (rhoJ hJ.toStripData a e) := fun x _ n => by
  have : x 1 + n * L - x 0 = x 1 - x 0 + n * L := by ring
  simp only [rhoJ, Pi.add_apply, shiftL_zero, shiftL_one, add_zero, this, red_add hJ.pos]

/-- The density is continuous off the null segment. -/
lemma continuousWithinAt_rhoJ {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) (hn : x ∉ nullSeg L) :
    ContinuousWithinAt (rhoJ hJ.toStripData a e) (slab 1) x := by
  obtain ⟨n, h1⟩ := exists_open_strip hJ.pos hx hn
  have h2 : ContinuousOn (fun y => dens hJ.toStripData a (loc L n y)) (slab 1 ∩ stripN L n) :=
    (continuousOn_dens hJ.toStripData hw.cont).comp (contDiff_loc L n).continuous.continuousOn
      fun y hy => loc_mem hy.1 hy.2
  have h3 : ContinuousWithinAt (rhoJ hJ.toStripData a e) (slab 1 ∩ stripN L n) x :=
    (h2 x ⟨hx, h1⟩).congr (fun y hy => rhoJ_eq hJ hw e hy.1 hy.2) (rhoJ_eq hJ hw e hx h1)
  exact h3.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((isOpen_stripN L n).mem_nhds h1)))

omit hJ hw in
lemma measurableSet_cell : MeasurableSet (cell L) :=
  (measurableSet_Icc.preimage (measurable_pi_apply 0)).inter
    (measurableSet_Ico.preimage (measurable_pi_apply 1))

omit hJ hw in
lemma measurableSet_nullSeg : MeasurableSet (nullSeg L) := by
  have : nullSeg L = slab 1 ∩ ⋃ n : ℤ, {x : Fin (1 + 1) → ℝ | x 1 - x 0 = n * L} := by
    ext x; simp [nullSeg]
  rw [this]
  refine (measurableSet_Icc.preimage (measurable_pi_apply 0)).inter (MeasurableSet.iUnion fun n => ?_)
  exact measurableSet_eq_fun (by fun_prop) (by fun_prop)

lemma aemeasurable_rhoJ {S : Set (Fin (1 + 1) → ℝ)} (hS : MeasurableSet S) (hs : S ⊆ slab 1) :
    AEMeasurable (rhoJ hJ.toStripData a e) (volume.restrict S) := by
  have h1 : (S \ nullSeg L : Set _) =ᵐ[volume] S := sdiff_null_ae_eq_self (volume_nullSeg hJ.pos)
  rw [← Measure.restrict_congr_set h1]
  refine ContinuousOn.aemeasurable (fun x hx => ?_) (hS.diff measurableSet_nullSeg)
  exact (continuousWithinAt_rhoJ hJ hw e (hs hx.1) hx.2).mono (sdiff_subset.trans hs)

/-! ### On the cut cylinder -/

omit hJ hw in
lemma cutSlab_sub {x : Fin (1 + 1) → ℝ} (hx : x ∈ cutSlab L) :
    x ∈ slab 1 ∧ x ∈ stripN L 0 ∧ loc L 0 x = toS x :=
  ⟨Ioo_subset_Icc_self hx.1, ⟨by simpa using hx.2.1, by simpa using hx.2.2⟩, by simp [loc, toS]⟩

lemma rhoJ_cut {x : Fin (1 + 1) → ℝ} (hx : x ∈ cutSlab L) :
    rhoJ hJ.toStripData a e x = dens hJ.toStripData a (toS x) := by
  obtain ⟨h1, h2, h3⟩ := cutSlab_sub hx
  rw [rhoJ_eq hJ hw e h1 h2, h3]

omit hw in
lemma grad_cut {x : Fin (1 + 1) → ℝ} (hx : x ∈ cutSlab L) :
    grad (uJ L U) x = cov (Ut (toS x)) (Ur (toS x)) := by
  obtain ⟨h1, h2, h3⟩ := cutSlab_sub hx
  rw [grad_uJ hJ h1 h2, h3]

/-- The labels carry a probability. -/
lemma isProbabilityMeasure_labels : IsProbabilityMeasure (labels L a) :=
  ⟨by rw [labels, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hw.int]⟩

lemma integrable_weight : IntegrableOn a (Ioo 0 L) := by
  refine ⟨hw.cont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioo
    (g := fun y => ENNReal.ofReal (a y)) fun y hy => by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hw.pos y hy)], hw.int]
  exact ENNReal.one_lt_top

lemma ae_rhoJ_nonneg : 0 ≤ᵐ[volume.restrict (cell L)] rhoJ hJ.toStripData a e := by
  have h0 : ∀ᵐ x ∂(volume.restrict (cell L)), x ∉ nullSeg L :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (volume_nullSeg hJ.pos))
  filter_upwards [h0, ae_restrict_mem measurableSet_cell] with x hx hx2
  exact (rhoJ_pos hJ hw e hx2.1 hx).le

/-- The mass of the density is `1`. -/
lemma integral_rhoJ : ∫ x in cell L, rhoJ hJ.toStripData a e x = 1 := by
  have h1 : ∫⁻ x in cell L, ENNReal.ofReal (rhoJ hJ.toStripData a e x) = 1 := by
    rw [lintegral_cell hJ.pos fun x hx n => by
      rw [rhoJ_periodic hJ hw e x ⟨hx.1.le, hx.2.le⟩ n]]
    have h2 := lintegral_traj hJ.toStripData hw.cont hw.pos (f := fun _ => 1) measurable_const
    rw [setLIntegral_congr_fun isOpen_cutSlab.measurableSet
      (fun x hx => by rw [rhoJ_cut hJ hw e hx] :
        EqOn _ (fun x => ENNReal.ofReal (dens hJ.toStripData a (toS x))) _)]
    simp only [mul_one] at h2
    rw [← h2]
    simpa using hw.int
  rw [integral_eq_lintegral_of_nonneg_ae (ae_rhoJ_nonneg hJ hw e)
    (aemeasurable_rhoJ hJ hw e measurableSet_cell fun x hx => hx.1).aestronglyMeasurable, h1]
  rfl

end

/-! ### The flux of the current -/

lemma current_cut {ρ : (Fin (1 + 1) → ℝ) → ℝ} {b e : ℝ} {x : Fin (1 + 1) → ℝ} {u : (Fin (1 + 1) → ℝ) → ℝ}
    (hg : grad u x = cov b e) (h1 : 0 < b) (h2 : 0 < b - 2 * e) :
    current ρ u x = (ρ x / (b * (b - 2 * e) / (b - e))) • vec (1, -b / (b - e)) := by
  have h3 : 0 < b - e := by linarith
  have e1 := h1.ne'
  have e2 := h2.ne'
  have e3 := h3.ne'
  rw [current, hg, A, q_cov]
  ext i
  fin_cases i
  · simp [vec, unsplit, sharp, cov]; field_simp
  · simp [vec, unsplit, sharp, cov]; field_simp; ring

section
variable (hJ : JumpData L c U Ut Ur g gr) {a : ℝ → ℝ} (hw : IsWeight hJ.toStripData a) (e : ℝ)
include hJ hw

/-- **The current `ρ A(du)` is the current of the trajectories**: its flux against `dφ` is the
difference of the integrals of `φ` at the ends of the trajectories. -/
theorem flux_cut {φ : (Fin (1 + 1) → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab 1)) :
    ∫ x in cutSlab L, fderivWithin ℝ φ (slab 1) x (current (rhoJ hJ.toStripData a e) (uJ L U) x) =
      ∫ y in Ioo 0 L, a y * (φ (vec (1, flow hJ.toFlowData 1 y)) - φ (vec (0, y))) := by
  have h := hJ.toStripData
  set ψ := flow h.toFlowData
  set S := sp Ut Ur
  have hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => Ioo_subset_Icc_self ht
  let V : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ φ (slab 1) (vec z) (vec (1, g z))
  let O : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L
  have hOm : MeasurableSet O := measurableSet_Ioo.prod measurableSet_Ioo
  have hOs : O ⊆ strip L := prod_mono Ioo_subset_Icc_self le_rfl
  have hOv : volume O < ⊤ := by
    simp only [O, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hvs : ∀ z ∈ strip L, vec z ∈ slab 1 := fun z hz => by simpa [slab, vec] using hz.1
  -- the function `V` is bounded and continuous
  have hdc := hφ.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl
  have hVc : ContinuousOn V (strip L) := by
    have h1 : ContinuousOn (fun z => vec (1, g z)) (strip L) :=
      continuous_vec.comp_continuousOn (continuousOn_const.prodMk h.cont)
    exact (hdc.comp continuous_vec.continuousOn hvs).clm_apply h1
  obtain ⟨B, hB⟩ : ∃ B, ∀ z ∈ strip L, |V z| ≤ B := by
    have hK : IsCompact (vec '' (Icc (0 : ℝ) 1 ×ˢ Icc 0 L)) :=
      (isCompact_Icc.prod isCompact_Icc).image continuous_vec
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hdc.mono (by
      rintro _ ⟨z, hz, rfl⟩; simpa [slab, vec] using hz.1))
    refine ⟨B * 2, fun z hz => ?_⟩
    have h1 := hB (vec z) ⟨z, ⟨hz.1, Ioo_subset_Icc_self hz.2⟩, rfl⟩
    have h2 : ‖vec (1, g z)‖ ≤ 2 := by
      have h3 := h.field_gt hz
      have h4 := h.neg z.1 hz.1 z.2 hz.2
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i
      · simp [vec]
      · simp only [vec, Real.norm_eq_abs]
        change |1 + g z| ≤ 2
        rw [abs_le]; constructor <;> linarith
    exact ((fderivWithin ℝ φ (slab 1) (vec z)).le_opNorm _).trans
      (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (1 / 2, L / 2)
    ⟨by constructor <;> norm_num, by constructor <;> linarith [hJ.pos]⟩)
  -- the integrand in the coordinates `(t, r)`
  have e1 : ∫ x in cutSlab L, fderivWithin ℝ φ (slab 1) x (current (rhoJ hJ.toStripData a e) (uJ L U) x) =
      ∫ z in O, dens h a z / S z * V z := by
    have h1 := measurePreserving_vec.setIntegral_preimage_emb vecEquiv.measurableEmbedding
      (fun x => fderivWithin ℝ φ (slab 1) x (current (rhoJ hJ.toStripData a e) (uJ L U) x)) (cutSlab L)
    rw [← h1]
    have h2 : vec ⁻¹' cutSlab L = O := by ext z; exact vec_mem_cutSlab
    rw [h2]
    refine setIntegral_congr_fun hOm fun z hz => ?_
    have hx : vec z ∈ cutSlab L := vec_mem_cutSlab.2 hz
    have hg := grad_cut hJ hx
    rw [toS_vec] at hg
    rw [current_cut hg (h.posT z (hOs hz)) (h.posU z (hOs hz)), map_smul, smul_eq_mul,
      rhoJ_cut hJ hw e hx, toS_vec, ← h.field z (hOs hz)]
    rfl
  have cS : ContinuousOn (fun z => dens h a z / S z * V z) (strip L) :=
    ((continuousOn_dens h hw.cont).div h.cont_sp fun z hz => (h.sp_pos hz).ne').mul hVc
  -- the change of variables in the label
  have e2 : ∀ t ∈ Ioo (0 : ℝ) 1, ∫ r in Ioo 0 L, dens h a (t, r) / S (t, r) * V (t, r) =
      ∫ y in Ioo 0 L, a y * V (t, ψ t y) := by
    intro t ht
    have him : (fun y => ψ t y) '' Ioo 0 L = Ioo 0 L :=
      Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact flow_mem _ (hIoo t ht) hy)
        (flow_surjOn _ (hIoo t ht))
    conv_lhs => rw [← him]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun y hy => (hasDerivAt_flow h.toFlowData (hIoo t ht) hy).hasDerivWithinAt)
      (flow_strictMono _ (hIoo t ht)).injOn]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have h1 := dens_flow h (a := a) (hIoo t ht) hy
    have h2 : S (t, ψ t y) ≠ 0 := (h.sp_pos (h.mem_strip (hIoo t ht) hy)).ne'
    simp only [smul_eq_mul]
    rw [abs_of_pos (jac_pos _ _ _), ← mul_assoc, ← mul_div_assoc, h1, mul_div_assoc,
      div_self h2, mul_one]
  have cA : ContinuousOn (fun w : ℝ × ℝ => a w.2) (strip L) :=
    hw.cont.comp continuousOn_snd fun w hw' => hw'.2
  have cV : ContinuousOn (fun w : ℝ × ℝ => a w.2 * V (w.1, ψ w.1 w.2)) (strip L) :=
    cA.mul
      (hVc.comp (continuousOn_fst.prodMk (continuousOn_flow h.toFlowData))
        fun w hw' => h.mem_strip hw'.1 hw'.2)
  have hai := integrable_weight hJ hw
  have hprob : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have i2 : Integrable (Function.uncurry fun t y => a y * V (t, ψ t y))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 L))) := by
    have h0 : Integrable (fun w : ℝ × ℝ => a w.2 * B)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 L))) :=
      (Integrable.comp_snd (f := a) hai (volume.restrict (Ioo (0 : ℝ) 1))).mul_const B
    rw [Measure.prod_restrict] at h0 ⊢
    refine h0.mono' ((cV.mono hOs).aestronglyMeasurable hOm) ?_
    refine (ae_restrict_iff' hOm).2 (ae_of_all _ fun z hz => ?_)
    rw [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_pos (hw.pos _ hz.2)]
    exact mul_le_mul_of_nonneg_left (hB _ (h.mem_strip (hIoo _ hz.1) hz.2)) (hw.pos _ hz.2).le
  have e2' : ∀ t ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun r => dens h a (t, r) / S (t, r) * V (t, r))
      (Ioo 0 L) ∧ ∫ r in Ioo 0 L, ‖dens h a (t, r) / S (t, r) * V (t, r)‖ ≤ B := by
    intro t ht
    have him : (fun y => ψ t y) '' Ioo 0 L = Ioo 0 L :=
      Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact flow_mem _ (hIoo t ht) hy)
        (flow_surjOn _ (hIoo t ht))
    have hder : ∀ y ∈ Ioo 0 L, HasDerivWithinAt (fun y => ψ t y) (jac h.toFlowData t y) (Ioo 0 L) y :=
      fun y hy => (hasDerivAt_flow h.toFlowData (hIoo t ht) hy).hasDerivWithinAt
    have hinj := (flow_strictMono h.toFlowData (hIoo t ht)).injOn
    have hpt : ∀ y ∈ Ioo 0 L, |jac h.toFlowData t y| * (dens h a (t, ψ t y) / S (t, ψ t y)) = a y := by
      intro y hy
      have h1 := dens_flow h (a := a) (hIoo t ht) hy
      have h2 : S (t, ψ t y) ≠ 0 := (h.sp_pos (h.mem_strip (hIoo t ht) hy)).ne'
      rw [abs_of_pos (jac_pos _ _ _), ← mul_div_assoc, h1, mul_div_assoc, div_self h2, mul_one]
    have hVt : ContinuousOn (fun y => a y * V (t, ψ t y)) (Ioo 0 L) :=
      cV.comp (f := fun y => (t, y)) (by fun_prop) fun y hy => ⟨hIoo t ht, hy⟩
    have hbd : ∀ y ∈ Ioo 0 L, ‖a y * V (t, ψ t y)‖ ≤ a y * B := fun y hy => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw.pos y hy)]
      exact mul_le_mul_of_nonneg_left (hB _ (h.mem_strip (hIoo t ht) hy)) (hw.pos y hy).le
    have hi : IntegrableOn (fun y => a y * V (t, ψ t y)) (Ioo 0 L) :=
      (hai.mul_const B).mono' (hVt.aestronglyMeasurable measurableSet_Ioo)
        ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hbd))
    constructor
    · rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hinj]
      refine hi.congr_fun (fun y hy => ?_) measurableSet_Ioo
      simp only [smul_eq_mul]
      rw [← mul_assoc, hpt y hy]
    · conv_lhs => rw [← him]
      rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj]
      have ha1 : ∫ y in Ioo 0 L, a y = 1 := by
        rw [integral_eq_lintegral_of_nonneg_ae
          ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => (hw.pos y hy).le))
          hai.aestronglyMeasurable, hw.int]; rfl
      calc _ ≤ ∫ y in Ioo 0 L, a y * B := by
            have hq : ∀ y ∈ Ioo 0 L, |jac h.toFlowData t y| • ‖dens h a (t, ψ t y) / S (t, ψ t y) *
                V (t, ψ t y)‖ = ‖a y * V (t, ψ t y)‖ := fun y hy => by
              rw [← hpt y hy, smul_eq_mul, mul_assoc, norm_mul |_|, Real.norm_eq_abs |_|, abs_abs]
            have hi' : IntegrableOn (fun y => ‖a y * V (t, ψ t y)‖) (Ioo 0 L) := hi.norm
            refine setIntegral_mono_on (hi'.congr_fun (fun y hy => (hq y hy).symm) measurableSet_Ioo)
              (hai.mul_const B) measurableSet_Ioo fun y hy => ?_
            exact (hq y hy).le.trans (hbd y hy)
        _ = B := by rw [MeasureTheory.integral_mul_const, ha1, one_mul]
  have i1 : IntegrableOn (fun z => dens h a z / S z * V z) O (volume.prod volume) := by
    have hms : AEStronglyMeasurable (fun z => dens h a z / S z * V z)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 L))) := by
      rw [Measure.prod_restrict]
      exact (cS.mono hOs).aestronglyMeasurable hOm
    rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hms]
    refine ⟨(ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => (e2' t ht).1), ?_⟩
    refine (integrable_const B).mono' hms.norm.integral_prod_right'
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (e2' t ht).2
  -- the fundamental theorem of calculus on each trajectory
  have e3 : ∀ y ∈ Ioo 0 L, ∫ t in Ioo (0 : ℝ) 1, a y * V (t, ψ t y) =
      a y * (φ (vec (1, ψ 1 y)) - φ (vec (0, y))) := by
    intro y hy
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have hd : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t => φ (vec (t, ψ t y))) (V (t, ψ t y)) (Icc 0 1) t := by
      intro t ht
      have h1 := (hφ.differentiableOn (by simp) _ (hvs _ (h.mem_strip ht hy))).hasFDerivWithinAt
      have h2 : HasDerivWithinAt (fun t => vec (t, ψ t y)) (vec (1, g (t, ψ t y)))
          (Icc 0 1) t := by
        rw [hasDerivWithinAt_pi]
        intro i
        fin_cases i
        · exact hasDerivWithinAt_id t _
        · exact (hasDerivWithinAt_id t _).add (flow_deriv h.toFlowData ht hy)
      exact h1.comp_hasDerivWithinAt t h2 fun s hs => hvs _ (h.mem_strip hs hy)
    have hcV : ContinuousOn (fun t => V (t, ψ t y)) (Icc 0 1) :=
      hVc.comp (f := fun t => (t, ψ t y))
        (continuousOn_id.prodMk (flow_isSol h.toFlowData hy).continuousOn)
        fun t ht => h.mem_strip ht hy
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (fun t ht => (hd t ht).continuousWithinAt)
        (fun t ht => (hd t (hIoo t ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        (hcV.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable]
    simp only [ψ, flow_zero h.toFlowData hy]
  rw [e1, Measure.volume_eq_prod, setIntegral_prod _ i1,
    setIntegral_congr_fun measurableSet_Ioo e2, integral_integral_swap i2,
    setIntegral_congr_fun measurableSet_Ioo e3]

end

end EntropicTime.Jump
