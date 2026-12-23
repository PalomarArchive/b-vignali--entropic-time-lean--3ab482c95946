module

public import Mathlib
public import EntropicTime.Jump2

/-!
# A jump without defect, part 3: the measure foliated by the trajectories

The density of part 2 is transported to the covering `ℝ × ℝ` of the cylinder, in the coordinates of
`Duality.lean`, and the criterion `IsFoliated` of `Trajectories.lean` is checked.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Jump

variable {L : ℝ} {U Ut Ur g gr : ℝ × ℝ → ℝ}

/-- The point `(t, x)` with `x - t = r`. -/
def vec (z : ℝ × ℝ) : Fin (1 + 1) → ℝ := ![z.1, z.1 + z.2]

/-- The coordinates `(t, x - t)`. -/
def toS (x : Fin (1 + 1) → ℝ) : ℝ × ℝ := (x 0, x 1 - x 0)

/-- The open cylinder of circumference `L` cut along the null segment `x = t`: the points `(t, x)` with
`0 < t < 1` and `t < x < t + L`. -/
def cutSlab (L : ℝ) : Set (Fin (1 + 1) → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 - x 0 ∈ Ioo 0 L}

@[simp] lemma toS_vec (z : ℝ × ℝ) : toS (vec z) = z := by ext <;> simp [toS, vec]

@[simp] lemma vec_toS (x : Fin (1 + 1) → ℝ) : vec (toS x) = x := by
  ext i; fin_cases i <;> simp [toS, vec]

@[fun_prop] lemma continuous_vec : Continuous vec := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [vec] <;> [exact continuous_fst; exact continuous_fst.add continuous_snd]

@[fun_prop] lemma continuous_toS : Continuous toS := by unfold toS; fun_prop

lemma isOpen_cutSlab : IsOpen (cutSlab L) :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : Fin (1 + 1) → ℝ => x 1 - x 0))

lemma vec_mem_cutSlab {z : ℝ × ℝ} : vec z ∈ cutSlab L ↔ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L := by
  simp [cutSlab, vec, mem_prod]

lemma toS_mem_strip {x : Fin (1 + 1) → ℝ} (hx : x ∈ cutSlab L) : toS x ∈ strip L :=
  ⟨Ioo_subset_Icc_self hx.1, hx.2⟩

/-- `vec` as a measurable equivalence. -/
def vecEquiv : ℝ × ℝ ≃ᵐ (Fin (1 + 1) → ℝ) where
  toFun := vec
  invFun := toS
  left_inv := toS_vec
  right_inv := vec_toS
  measurable_toFun := continuous_vec.measurable
  measurable_invFun := continuous_toS.measurable

lemma measurePreserving_vec : MeasurePreserving vec volume volume := by
  have h1 : MeasurePreserving (fun z : ℝ × ℝ => (z.1, z.1 + z.2)) volume volume :=
    measurePreserving_prod_add volume volume
  have h2 := (volume_preserving_finTwoArrow ℝ).symm.comp h1
  convert h2 using 1
  ext z i
  fin_cases i <;> rfl

/-- Integration on the cut cylinder in the coordinates `(t, r)`. -/
lemma lintegral_cutSlab {W : (Fin (1 + 1) → ℝ) → ℝ≥0∞} :
    ∫⁻ x in cutSlab L, W x = ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L, W (vec z) := by
  have := measurePreserving_vec.setLIntegral_comp_preimage_emb vecEquiv.measurableEmbedding W
    (cutSlab L)
  rw [← this]
  congr 2
  ext z; exact vec_mem_cutSlab (L := L)

/-- The density on the strip with weight `a` on the labels. -/
noncomputable def dens (h : StripData L U Ut Ur g gr) (a : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  a (lab h.toFlowData z.1 z.2) * sp Ut Ur z / jac h.toFlowData z.1 (lab h.toFlowData z.1 z.2)

/-- The trajectories, with their label and the value of `U` as parameters. -/
noncomputable def traj (h : StripData L U Ut Ur g gr) (w : ℝ × ℝ) : Fin (1 + 1) → ℝ :=
  (Ioo 0 L ×ˢ Ioo (0 : ℝ) 1).indicator
    (fun w => vec (tim h w.1 w.2, flow h.toFlowData (tim h w.1 w.2) w.1)) w

/-- The probability of density `a` on the labels. -/
noncomputable def labels (L : ℝ) (a : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 L)).withDensity fun y => ENNReal.ofReal (a y)

section
variable (h : StripData L U Ut Ur g gr) {a : ℝ → ℝ}

lemma traj_of_mem {y s : ℝ} (hy : y ∈ Ioo 0 L) (hs : s ∈ Ioo (0 : ℝ) 1) :
    traj h (y, s) = vec (tim h y s, flow h.toFlowData (tim h y s) y) :=
  indicator_of_mem (show (y, s) ∈ Ioo 0 L ×ˢ Ioo (0 : ℝ) 1 from ⟨hy, hs⟩) _

lemma continuousOn_flow_tim :
    ContinuousOn (fun w : ℝ × ℝ => (tim h w.1 w.2, flow h.toFlowData (tim h w.1 w.2) w.1))
      (Ioo 0 L ×ˢ Ioo 0 1) := by
  have h1 := h.continuousOn_tim
  refine h1.prodMk ?_
  exact (continuousOn_flow h.toFlowData).comp (h1.prodMk continuousOn_fst)
    fun w hw => ⟨Ioo_subset_Icc_self (h.tim_mem hw.1 hw.2), hw.1⟩

lemma measurable_traj : Measurable (traj h) := by
  classical
  have h1 : traj h = (Ioo 0 L ×ˢ Ioo (0 : ℝ) 1).piecewise
      (fun w => vec (tim h w.1 w.2, flow h.toFlowData (tim h w.1 w.2) w.1)) 0 := by
    ext1 w; by_cases hw : w ∈ Ioo 0 L ×ˢ Ioo (0 : ℝ) 1 <;> simp [traj, hw]
  rw [h1]
  exact ContinuousOn.measurable_piecewise
    (continuous_vec.comp_continuousOn (continuousOn_flow_tim h)) continuousOn_const
    (measurableSet_Ioo.prod measurableSet_Ioo)

lemma dens_flow {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo 0 L) :
    jac h.toFlowData t y * dens h a (t, flow h.toFlowData t y) =
      a y * sp Ut Ur (t, flow h.toFlowData t y) := by
  have := (jac_pos h.toFlowData t y).ne'
  simp only [dens, lab_flow h.toFlowData ht hy]
  field_simp

lemma continuousOn_dens (ha : ContinuousOn a (Ioo 0 L)) : ContinuousOn (dens h a) (strip L) := by
  have h1 : ContinuousOn (fun z : ℝ × ℝ => lab h.toFlowData z.1 z.2) (strip L) :=
    continuousOn_lab h.toFlowData
  have h2 : ContinuousOn (fun z : ℝ × ℝ => jac h.toFlowData z.1 (lab h.toFlowData z.1 z.2))
      (strip L) :=
    (continuousOn_jac h.toFlowData).comp (f := fun z : ℝ × ℝ => (z.1, lab h.toFlowData z.1 z.2))
      (continuousOn_fst.prodMk h1) fun z hz => ⟨hz.1, lab_mem h.toFlowData hz.1 hz.2⟩
  have h3 : ContinuousOn (fun z : ℝ × ℝ => a (lab h.toFlowData z.1 z.2)) (strip L) :=
    ha.comp h1 fun z hz => lab_mem h.toFlowData hz.1 hz.2
  exact (h3.mul h.cont_sp).div h2 fun z _ => (jac_pos _ _ _).ne'

/-- **The change of variables**: labels and values of `U` against the points of the cylinder. -/
lemma lintegral_traj (ha : ContinuousOn a (Ioo 0 L)) (ha0 : ∀ y ∈ Ioo 0 L, 0 < a y)
    {f : (Fin (1 + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in Ioo 0 L, ENNReal.ofReal (a y) * ∫⁻ s in Ioo (0 : ℝ) 1, f (traj h (y, s)) =
      ∫⁻ x in cutSlab L, ENNReal.ofReal (dens h a (toS x)) * f x := by
  set φ := flow h.toFlowData
  have hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => Ioo_subset_Icc_self ht
  -- the value of `U` against the time, on each trajectory
  have s1 : ∀ y ∈ Ioo 0 L, ENNReal.ofReal (a y) * ∫⁻ s in Ioo (0 : ℝ) 1, f (traj h (y, s)) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (a y * sp Ut Ur (t, φ t y)) * f (vec (t, φ t y)) := by
    intro y hy
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    conv_lhs => rw [← h.height_image hy]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun t ht => (h.deriv_height (hIoo t ht) hy).mono Ioo_subset_Icc_self)
      ((h.height_strictMono hy).injOn.mono Ioo_subset_Icc_self)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hs : U (t, φ t y) ∈ Ioo (0 : ℝ) 1 := by rw [← h.height_image hy]; exact ⟨t, ht, rfl⟩
    have hsp := h.sp_pos (h.mem_strip (hIoo t ht) hy)
    rw [traj_of_mem h hy hs, h.tim_U hy ht, abs_of_pos hsp, ENNReal.ofReal_mul (ha0 y hy).le]
    ring
  -- the label against the position, at each time
  have s2 : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∫⁻ y in Ioo 0 L, ENNReal.ofReal (a y * sp Ut Ur (t, φ t y)) * f (vec (t, φ t y)) =
      ∫⁻ r in Ioo 0 L, ENNReal.ofReal (dens h a (t, r)) * f (vec (t, r)) := by
    intro t ht
    have him : (fun y => φ t y) '' Ioo 0 L = Ioo 0 L :=
      Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact flow_mem _ (hIoo t ht) hy)
        (flow_surjOn _ (hIoo t ht))
    conv_rhs => rw [← him]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun y hy => (hasDerivAt_flow h.toFlowData (hIoo t ht) hy).hasDerivWithinAt)
      (flow_strictMono _ (hIoo t ht)).injOn]
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    rw [abs_of_pos (jac_pos _ _ _), ← mul_assoc, ← ENNReal.ofReal_mul (jac_pos _ _ _).le,
      dens_flow h (hIoo t ht) hy]
  have hsw : AEMeasurable (Function.uncurry fun y t =>
      ENNReal.ofReal (a y * sp Ut Ur (t, φ t y)) * f (vec (t, φ t y)))
      ((volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have hms : MeasurableSet (Ioo 0 L ×ˢ Ioo (0 : ℝ) 1) := measurableSet_Ioo.prod measurableSet_Ioo
    have c1 : ContinuousOn (fun w : ℝ × ℝ => (w.2, φ w.2 w.1)) (Ioo 0 L ×ˢ Ioo (0 : ℝ) 1) := by
      refine continuousOn_snd.prodMk ((continuousOn_flow h.toFlowData).comp
        (f := fun w : ℝ × ℝ => (w.2, w.1)) (by fun_prop) fun w hw => ⟨hIoo _ hw.2, hw.1⟩)
    have c0 : ContinuousOn (fun w : ℝ × ℝ => a w.1) (Ioo 0 L ×ˢ Ioo (0 : ℝ) 1) :=
      ha.comp continuousOn_fst fun w hw => hw.1
    have c2 : ContinuousOn (fun w : ℝ × ℝ => a w.1 * sp Ut Ur (w.2, φ w.2 w.1))
        (Ioo 0 L ×ˢ Ioo (0 : ℝ) 1) :=
      c0.mul (h.cont_sp.comp c1
        fun w hw => h.mem_strip (hIoo _ hw.2) hw.1)
    exact (c2.aemeasurable hms).ennreal_ofReal.mul
      (hf.comp_aemeasurable ((continuous_vec.comp_continuousOn c1).aemeasurable hms))
  have hW : AEMeasurable (fun z : ℝ × ℝ => ENNReal.ofReal (dens h a z) * f (vec z))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 L))) := by
    rw [Measure.prod_restrict]
    have hms : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L) := measurableSet_Ioo.prod measurableSet_Ioo
    exact (((continuousOn_dens h ha).mono (prod_mono Ioo_subset_Icc_self le_rfl)).aemeasurable
      hms).ennreal_ofReal.mul (hf.comp continuous_vec.measurable).aemeasurable
  rw [setLIntegral_congr_fun measurableSet_Ioo s1, lintegral_lintegral_swap hsw,
    setLIntegral_congr_fun measurableSet_Ioo s2, lintegral_cutSlab]
  simp only [toS_vec]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hW]

/-- The covector `du = (∂ₜu, ∂ₓu)` from the derivatives in the coordinates `(t, r)`. -/
noncomputable def cov (b c : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) := (b - c, WithLp.toLp 2 fun _ => c)

lemma norm_toLp_const (c : ℝ) : ‖(WithLp.toLp 2 fun _ : Fin 1 => c)‖ = |c| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

lemma timelike_cov {b c : ℝ} (h1 : 0 < b) (h2 : 0 < b - 2 * c) : Timelike (cov b c) := by
  simp only [Timelike, cov, norm_toLp_const, abs_lt]; constructor <;> linarith

lemma q_cov (b c : ℝ) : q (cov b c) = b * (b - 2 * c) := by
  simp only [q, cov, norm_toLp_const, sq_abs]; ring

/-- The measure carried by the trajectories is foliated by them. -/
theorem isFoliated (ha : ContinuousOn a (Ioo 0 L)) (ha0 : ∀ y ∈ Ioo 0 L, 0 < a y)
    {ρ : (Fin (1 + 1) → ℝ) → ℝ} (hρ : ∀ x ∈ cutSlab L, ρ x = dens h a (toS x))
    {p : (Fin (1 + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin 1)}
    (hp : ∀ x ∈ cutSlab L, p x = cov (Ut (toS x)) (Ur (toS x))) :
    IsFoliated (d := 1) ((volume.restrict (cutSlab L)).withDensity fun x => ENNReal.ofReal (ρ x)) p
      (labels L a) (traj h) := by
  have hae : ∀ {P : ℝ → Prop}, (∀ y ∈ Ioo 0 L, P y) → ∀ᵐ y ∂(labels L a), P y := fun H =>
    (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ H))
  have hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => Ioo_subset_Icc_self ht
  have hρm : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (volume.restrict (cutSlab L)) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable
      (ContinuousOn.aemeasurable ?_ isOpen_cutSlab.measurableSet)
    exact ((continuousOn_dens h ha).comp continuous_toS.continuousOn
      fun x hx => toS_mem_strip hx).congr hρ
  refine ⟨measurable_traj h, ?_, ?_, ?_, ?_⟩
  · refine Measure.ext_of_lintegral _ fun f hf => ?_
    have ham : AEMeasurable (fun y => ENNReal.ofReal (a y)) (volume.restrict (Ioo 0 L)) :=
      (ha.aemeasurable measurableSet_Ioo).ennreal_ofReal
    have : SFinite (labels L a) := by unfold labels; infer_instance
    rw [lintegral_map hf (measurable_traj h),
      lintegral_prod (fun w => f (traj h w)) (hf.comp (measurable_traj h)).aemeasurable, labels,
      lintegral_withDensity_eq_lintegral_mul₀ ham
        (g := fun y => ∫⁻ s in Ioo (0 : ℝ) 1, f (traj h (y, s)))
        ((hf.comp (measurable_traj h)).lintegral_prod_right' (ν := volume.restrict (Ioo 0 1))).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul₀ hρm hf.aemeasurable]
    simp only [Pi.mul_apply]
    rw [lintegral_traj h ha ha0 hf]
    exact setLIntegral_congr_fun isOpen_cutSlab.measurableSet fun x hx => by simp only [hρ x hx]
  · refine hae fun y hy s hs => ?_
    rw [traj_of_mem h hy hs]
    exact h.tim_mem hy hs
  · refine hae fun y hy s hs s' hs' hss => ?_
    rw [traj_of_mem h hy hs, traj_of_mem h hy hs']
    have ht := h.tim_mem hy hs
    have ht' := h.tim_mem hy hs'
    have htt := h.tim_mono hy hs hs' hss
    set t := tim h y s
    set t' := tim h y s'
    have a1 : flow h.toFlowData t' y ≤ flow h.toFlowData t y :=
      IsSol.antitoneOn h.toFlowData (flow_isSol _ hy) (hIoo _ ht) (hIoo _ ht') htt
    have a2 : MonotoneOn (fun t => flow h.toFlowData t y + 2 * t) (Icc 0 1) := by
      have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => flow h.toFlowData t y + 2 * t)
          (g (t, flow h.toFlowData t y) + 2 * 1) (Icc 0 1) t := fun t ht =>
        (flow_deriv _ ht hy).add ((hasDerivWithinAt_id t _).const_mul 2)
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun t ht => (hd t ht).continuousWithinAt)
        (f' := fun t => g (t, flow h.toFlowData t y) + 2 * 1) (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht ⊢
        exact (hd t (hIoo t ht)).mono Ioo_subset_Icc_self
      · rw [interior_Icc] at ht
        linarith [h.field_gt (h.mem_strip (hIoo t ht) hy)]
    have a3 := a2 (hIoo _ ht) (hIoo _ ht') htt
    simp only at a3
    have : split (vec (t', flow h.toFlowData t' y) - vec (t, flow h.toFlowData t y)) =
        (t' - t, WithLp.toLp 2 fun _ : Fin 1 =>
          (t' + flow h.toFlowData t' y) - (t + flow h.toFlowData t y)) := by
      ext i
      · simp [split, vec]
      · fin_cases i; simp [split, vec]
    rw [CausalLE, this]
    simp only [Causal, norm_toLp_const, abs_le]
    constructor <;> linarith
  · refine hae fun y hy => (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => ?_)
    have ht := h.tim_mem hy hs
    have hz := h.mem_strip (hIoo _ ht) hy
    have hmem : traj h (y, s) ∈ cutSlab L := by
      rw [traj_of_mem h hy hs, vec_mem_cutSlab]; exact ⟨ht, hz.2⟩
    have h1 : HasDerivAt (fun s => vec (tim h y s, flow h.toFlowData (tim h y s) y))
        (vec ((sp Ut Ur (tim h y s, flow h.toFlowData (tim h y s) y))⁻¹,
          g (tim h y s, flow h.toFlowData (tim h y s) y) *
          (sp Ut Ur (tim h y s, flow h.toFlowData (tim h y s) y))⁻¹)) s := by
      have d1 := h.hasDerivAt_tim hy hs
      have d2 := ((flow_deriv h.toFlowData (hIoo _ ht) hy).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).comp s d1
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact d1
      · exact d1.add d2
    rw [hp _ hmem, traj_of_mem h hy hs, toS_vec]
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs' using traj_of_mem h hy hs'
    · set z := (tim h y s, flow h.toFlowData (tim h y s) y)
      have e1 := (h.posT z hz).ne'
      have e2 := (h.posU z hz).ne'
      have e3 := (h.posS hz).ne'
      rw [h.field z hz, A, q_cov, sp]
      ext i
      fin_cases i
      · simp [vec, unsplit, sharp, cov]; field_simp
      · simp [vec, unsplit, sharp, cov]; field_simp; ring

end

end EntropicTime.Jump
