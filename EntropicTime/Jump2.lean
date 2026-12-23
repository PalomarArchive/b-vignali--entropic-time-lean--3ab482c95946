module

public import Mathlib
public import EntropicTime.Jump

/-!
# A jump without defect, part 2: the density carried by the trajectories

The strip `[0, 1] × (0, L)`, with coordinates `t` and `r = x - t`, is the flat cylinder of
circumference `L` cut along the null segment `x = t`. A function `U` of `(t, r)`, equal to `0` and
`1` on the faces, with timelike differential, defines the scalar field `g` of its trajectories
(`dr/dt = g`). If they do not come near the null segment (the structure `FlowData`), every weight on
the labels gives a density on the strip which is foliated by the trajectories.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Jump

/-- The strip `[0, 1] × (0, L)` of the coordinates `(t, x - t)`. -/
def strip (L : ℝ) : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ioo 0 L

/-- A function `U` of `(t, r)`, `r = x - t`, with partial derivatives `Ut`, `Ur`, equal to `0` and `1`
on the faces. Since `∂ₜu = Ut - Ur` and `∂ₓu = Ur`, the differential is future timelike if and only if
`Ut > 0` and `Ut - 2 Ur > 0`. The field `g` is the velocity `dr/dt` of the trajectories. -/
structure StripData (L : ℝ) (U Ut Ur g gr : ℝ × ℝ → ℝ) : Prop extends FlowData L g gr where
  derivU : ∀ z ∈ strip L, HasFDerivAt U
    (Ut z • ContinuousLinearMap.fst ℝ ℝ ℝ + Ur z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  contT : ContinuousOn Ut (strip L)
  contR : ContinuousOn Ur (strip L)
  posT : ∀ z ∈ strip L, 0 < Ut z
  posU : ∀ z ∈ strip L, 0 < Ut z - 2 * Ur z
  bot : ∀ r ∈ Ioo 0 L, U (0, r) = 0
  top : ∀ r ∈ Ioo 0 L, U (1, r) = 1
  field : ∀ z ∈ strip L, g z = -Ut z / (Ut z - Ur z)

variable {L : ℝ} {U Ut Ur g gr : ℝ × ℝ → ℝ}

/-- The speed of `U` along its trajectories, with respect to the time `t`. -/
noncomputable def sp (Ut Ur : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Ut z * (Ut z - 2 * Ur z) / (Ut z - Ur z)

namespace StripData
variable (h : StripData L U Ut Ur g gr)
include h

lemma posS {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < Ut z - Ur z := by
  linarith [h.posT z hz, h.posU z hz]

lemma sp_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < sp Ut Ur z :=
  div_pos (mul_pos (h.posT z hz) (h.posU z hz)) (h.posS hz)

lemma cont_sp : ContinuousOn (sp Ut Ur) (strip L) :=
  (h.contT.mul (h.contT.sub (continuousOn_const.mul h.contR))).div (h.contT.sub h.contR)
    fun _ hz => (h.posS hz).ne'

lemma field_gt {z : ℝ × ℝ} (hz : z ∈ strip L) : -2 < g z := by
  rw [h.field z hz, lt_div_iff₀ (h.posS hz)]; linarith [h.posU z hz]

lemma mem_strip {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo 0 L) :
    (t, flow h.toFlowData t y) ∈ strip L := ⟨ht, flow_mem h.toFlowData ht hy⟩

/-- The value of `U` along the trajectory of label `y`. -/
lemma deriv_height {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo 0 L) :
    HasDerivWithinAt (fun t => U (t, flow h.toFlowData t y))
      (sp Ut Ur (t, flow h.toFlowData t y)) (Icc 0 1) t := by
  have hz := h.mem_strip ht hy
  have h1 := (h.derivU _ hz).comp_hasDerivWithinAt t
    ((hasDerivWithinAt_id t (Icc 0 1)).prodMk (flow_deriv h.toFlowData ht hy))
  refine h1.congr_deriv ?_
  change Ut _ * 1 + Ur _ * g _ = _
  rw [h.field _ hz, sp]
  have := (h.posS hz).ne'
  field_simp
  ring

lemma height_strictMono {y : ℝ} (hy : y ∈ Ioo 0 L) :
    StrictMonoOn (fun t => U (t, flow h.toFlowData t y)) (Icc 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
    (fun t ht => (h.deriv_height ht hy).continuousWithinAt)
    (f' := fun t => sp Ut Ur (t, flow h.toFlowData t y)) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Icc] at ht ⊢
    exact (h.deriv_height (Ioo_subset_Icc_self ht) hy).mono Ioo_subset_Icc_self
  · rw [interior_Icc] at ht
    exact h.sp_pos (h.mem_strip (Ioo_subset_Icc_self ht) hy)

lemma height_zero {y : ℝ} (hy : y ∈ Ioo 0 L) : U (0, flow h.toFlowData 0 y) = 0 :=
  h.bot _ (flow_mem h.toFlowData (by simp) hy)

lemma height_one {y : ℝ} (hy : y ∈ Ioo 0 L) : U (1, flow h.toFlowData 1 y) = 1 :=
  h.top _ (flow_mem h.toFlowData (by simp) hy)

lemma height_mem {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo 0 L) :
    U (t, flow h.toFlowData t y) ∈ Icc (0 : ℝ) 1 := by
  have hm := (h.height_strictMono hy).monotoneOn
  constructor
  · have := hm (left_mem_Icc.2 zero_le_one) ht ht.1
    simpa only [h.height_zero hy] using this
  · have := hm ht (right_mem_Icc.2 zero_le_one) ht.2
    simpa only [h.height_one hy] using this

lemma height_image {y : ℝ} (hy : y ∈ Ioo 0 L) :
    (fun t => U (t, flow h.toFlowData t y)) '' Ioo 0 1 = Ioo 0 1 := by
  have hm := h.height_strictMono hy
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have ht' := Ioo_subset_Icc_self ht
    have a1 := hm h0 ht' ht.1
    have a2 := hm ht' h1 ht.2
    simp only [h.height_zero hy, h.height_one hy] at a1 a2
    exact ⟨a1, a2⟩
  · have := intermediate_value_Ioo zero_le_one
      (f := fun t => U (t, flow h.toFlowData t y))
      (fun t ht => (h.deriv_height ht hy).continuousWithinAt)
    simpa only [h.height_zero hy, h.height_one hy] using this

/-- Every point of the strip has a value in `[0, 1]`. -/
lemma U_mem {z : ℝ × ℝ} (hz : z ∈ strip L) : U z ∈ Icc (0 : ℝ) 1 := by
  have := h.height_mem hz.1 (lab_mem h.toFlowData hz.1 hz.2)
  rwa [flow_lab h.toFlowData hz.1 hz.2] at this

end StripData

/-- The time at which the trajectory of label `y` meets the level `s`. -/
noncomputable def tim (h : StripData L U Ut Ur g gr) (y s : ℝ) : ℝ :=
  Function.invFunOn (fun t => U (t, flow h.toFlowData t y)) (Ioo 0 1) s

namespace StripData
variable (h : StripData L U Ut Ur g gr)

lemma tim_mem {y s : ℝ} (hy : y ∈ Ioo 0 L) (hs : s ∈ Ioo (0 : ℝ) 1) : tim h y s ∈ Ioo (0 : ℝ) 1 :=
  Function.invFunOn_mem (by rw [← h.height_image hy] at hs; exact hs)

lemma U_tim {y s : ℝ} (hy : y ∈ Ioo 0 L) (hs : s ∈ Ioo (0 : ℝ) 1) :
    U (tim h y s, flow h.toFlowData (tim h y s) y) = s :=
  Function.invFunOn_eq (f := fun t => U (t, flow h.toFlowData t y))
    (by rw [← h.height_image hy] at hs; exact hs)

lemma tim_U {y t : ℝ} (hy : y ∈ Ioo 0 L) (ht : t ∈ Ioo (0 : ℝ) 1) :
    tim h y (U (t, flow h.toFlowData t y)) = t := by
  have hs : U (t, flow h.toFlowData t y) ∈ Ioo (0 : ℝ) 1 := by
    rw [← h.height_image hy]; exact ⟨t, ht, rfl⟩
  exact (h.height_strictMono hy).injOn (Ioo_subset_Icc_self (h.tim_mem hy hs))
    (Ioo_subset_Icc_self ht) (h.U_tim hy hs)

lemma tim_mono {y s s' : ℝ} (hy : y ∈ Ioo 0 L) (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    (hss : s ≤ s') : tim h y s ≤ tim h y s' := by
  refine (h.height_strictMono hy).le_iff_le (Ioo_subset_Icc_self (h.tim_mem hy hs))
    (Ioo_subset_Icc_self (h.tim_mem hy hs')) |>.1 ?_
  simp only [h.U_tim hy hs, h.U_tim hy hs', hss]

lemma continuousOn_height :
    ContinuousOn (fun z : ℝ × ℝ => U (z.1, flow h.toFlowData z.1 z.2)) (strip L) := by
  have hU : ContinuousOn U (strip L) := fun z hz => (h.derivU z hz).continuousAt.continuousWithinAt
  exact hU.comp (continuousOn_fst.prodMk (continuousOn_flow h.toFlowData))
    fun z hz => h.mem_strip hz.1 hz.2

lemma continuousOn_tim :
    ContinuousOn (fun z : ℝ × ℝ => tim h z.1 z.2) (Ioo 0 L ×ˢ Ioo 0 1) := by
  rintro ⟨y₀, s₀⟩ ⟨hy₀, hs₀⟩
  simp only at hy₀ hs₀
  have hm := h.tim_mem hy₀ hs₀
  have hc : ∀ b ∈ Ioo (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ => z.2 - U (b, flow h.toFlowData b z.1))
      (𝓝[Ioo 0 L ×ˢ Ioo 0 1] (y₀, s₀)) (𝓝 (s₀ - U (b, flow h.toFlowData b y₀))) := fun b hb => by
    refine (continuous_snd.continuousAt.continuousWithinAt.tendsto).sub ?_
    have h1 : ContinuousOn (fun y => U (b, flow h.toFlowData b y)) (Ioo 0 L) :=
      h.continuousOn_height.comp (f := fun y => (b, y)) (by fun_prop)
        fun y hy => ⟨Ioo_subset_Icc_self hb, hy⟩
    exact (h1 y₀ hy₀).tendsto.comp (tendsto_fst_within hy₀)
  have hlt : ∀ y ∈ Ioo 0 L, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1,
      (tim h y s < b ↔ s < U (b, flow h.toFlowData b y)) := fun y hy s hs b hb => by
    have := (h.height_strictMono hy).lt_iff_lt (Ioo_subset_Icc_self (h.tim_mem hy hs))
      (Ioo_subset_Icc_self hb)
    simp only [h.U_tim hy hs] at this
    exact this.symm
  have hgt : ∀ y ∈ Ioo 0 L, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1,
      (b < tim h y s ↔ U (b, flow h.toFlowData b y) < s) := fun y hy s hs b hb => by
    have := (h.height_strictMono hy).lt_iff_lt (Ioo_subset_Icc_self hb)
      (Ioo_subset_Icc_self (h.tim_mem hy hs))
    simp only [h.U_tim hy hs] at this
    exact this.symm
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a', ha', ha''⟩ := exists_between (max_lt ha hm.1)
    have ha0 : a' ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_right _ _).trans_lt ha', ha''.trans hm.2⟩
    have h1 := (hgt y₀ hy₀ s₀ hs₀ a' ha0).1 ha''
    filter_upwards [self_mem_nhdsWithin, (hc a' ha0).eventually (lt_mem_nhds (sub_pos.2 h1))]
      with z hz hz'
    exact ((le_max_left _ _).trans_lt ha').trans ((hgt _ hz.1 _ hz.2 a' ha0).2 (sub_pos.1 hz'))
  · obtain ⟨b', hb', hb''⟩ := exists_between (lt_min hb hm.2)
    have hb0 : b' ∈ Ioo (0 : ℝ) 1 := ⟨hm.1.trans hb', hb''.trans_le (min_le_right _ _)⟩
    have h1 := (hlt y₀ hy₀ s₀ hs₀ b' hb0).1 hb'
    filter_upwards [self_mem_nhdsWithin, (hc b' hb0).eventually (gt_mem_nhds (sub_neg.2 h1))]
      with z hz hz'
    exact ((hlt _ hz.1 _ hz.2 b' hb0).2 (sub_neg.1 hz')).trans (hb''.trans_le (min_le_left _ _))

lemma hasDerivAt_tim {y s : ℝ} (hy : y ∈ Ioo 0 L) (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (tim h y) (sp Ut Ur (tim h y s, flow h.toFlowData (tim h y s) y))⁻¹ s := by
  have hm := h.tim_mem hy hs
  have h1 : ContinuousAt (tim h y) s := by
    have : ContinuousOn (tim h y) (Ioo 0 1) :=
      h.continuousOn_tim.comp (f := fun s => (y, s)) (by fun_prop) fun s hs => ⟨hy, hs⟩
    exact this.continuousAt (Ioo_mem_nhds hs.1 hs.2)
  refine HasDerivAt.of_local_left_inverse h1
    ((h.deriv_height (Ioo_subset_Icc_self hm) hy).hasDerivAt (Icc_mem_nhds hm.1 hm.2))
    (h.sp_pos (h.mem_strip (Ioo_subset_Icc_self hm) hy)).ne' ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s hs using h.U_tim hy hs

end StripData

/-! ### The weight on the labels -/

/-- For every function `m ≥ 0`, continuous on the strip, there is a continuous weight on the labels
`(0, L)`, positive, of integral `1`, vanishing at the ends, whose product by `m` is bounded and tends
to zero at the ends. -/
lemma exists_weight (hL : 0 < L) {m : ℝ × ℝ → ℝ} (hm : ContinuousOn m (strip L))
    (hm0 : ∀ z ∈ strip L, 0 ≤ m z) :
    ∃ a : ℝ → ℝ, Continuous a ∧ (∀ y ∈ Ioo 0 L, 0 < a y) ∧ (∀ y ∉ Ioo 0 L, a y = 0) ∧
      ∫ y in Ioo 0 L, a y = 1 ∧
      ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ioo 0 L, a y * m (t, y) ≤ C * (y * (L - y)) := by
  let F : Ioo 0 L → Icc (0 : ℝ) 1 → ℝ := fun y t => m (t, y)
  have hF : Continuous (↿F) :=
    hm.comp_continuous (f := fun w : Ioo 0 L × Icc (0 : ℝ) 1 => ((w.2 : ℝ), (w.1 : ℝ)))
      (by fun_prop) fun w => ⟨w.2.2, w.1.2⟩
  let M : Ioo 0 L → ℝ := fun y => sSup (F y '' univ)
  have hM : Continuous M := isCompact_univ.continuous_sSup hF
  have hle : ∀ y t, F y t ≤ M y := fun y t =>
    le_csSup (isCompact_univ.image (by fun_prop : Continuous (F y))).bddAbove ⟨t, mem_univ _, rfl⟩
  have hM0 : ∀ y, 0 ≤ M y := fun y => (hm0 (0, y) ⟨by simp, y.2⟩).trans (hle y ⟨0, by simp⟩)
  classical
  let b : ℝ → ℝ := fun y => if hy : y ∈ Ioo 0 L then y * (L - y) / (1 + M ⟨y, hy⟩) else 0
  have hbin : ∀ y (hy : y ∈ Ioo 0 L), b y = y * (L - y) / (1 + M ⟨y, hy⟩) := fun y hy => by
    simp only [b, hy, dite_true]
  have hbout : ∀ y ∉ Ioo 0 L, b y = 0 := fun y hy => by simp only [b, hy, dite_false]
  have hbpos : ∀ y ∈ Ioo 0 L, 0 < b y := fun y hy => by
    rw [hbin y hy]
    exact div_pos (mul_pos hy.1 (sub_pos.2 hy.2)) (by linarith [hM0 ⟨y, hy⟩])
  have hbabs : ∀ y, |b y| ≤ |y * (L - y)| := fun y => by
    by_cases hy : y ∈ Ioo 0 L
    · have h1 : 0 < y * (L - y) := mul_pos hy.1 (sub_pos.2 hy.2)
      rw [abs_of_pos (hbpos y hy), abs_of_pos h1, hbin y hy]
      exact div_le_self h1.le (by linarith [hM0 ⟨y, hy⟩])
    · rw [hbout y hy, abs_zero]; exact abs_nonneg _
  have hbc : Continuous b := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ Ioo 0 L
    · have : ContinuousOn b (Ioo 0 L) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : (Ioo 0 L).domRestrict b = fun y : Ioo 0 L => (y : ℝ) * (L - y) / (1 + M y) := by
          ext y; exact hbin y y.2
        rw [this]
        exact (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)).div
          (continuous_const.add hM) fun y => (add_pos_of_pos_of_nonneg one_pos (hM0 y)).ne'
      exact this.continuousAt (isOpen_Ioo.mem_nhds hy)
    · have hz : (b y = 0) := hbout y hy
      by_cases hy2 : y ∈ Icc 0 L
      · have h0 : y * (L - y) = 0 := by
          by_contra hne
          exact hy ⟨lt_of_le_of_ne hy2.1 fun e => hne (by simp [← e]),
            lt_of_le_of_ne hy2.2 fun e => hne (by simp [e])⟩
        rw [ContinuousAt, hz]
        refine squeeze_zero_norm hbabs ?_
        have : Continuous fun y => |y * (L - y)| := by fun_prop
        simpa [h0] using this.tendsto y
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy2] with x hx
        exact (hbout x fun h => hx (Ioo_subset_Icc_self h)).symm
  have hbi : IntegrableOn b (Ioo 0 L) :=
    (hbc.integrableOn_Icc (a := 0) (b := L)).mono_set Ioo_subset_Icc_self
  have hZ : 0 < ∫ y in Ioo 0 L, b y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => (hbpos y hy).le)) hbi]
    have : Function.support b ∩ Ioo 0 L = Ioo 0 L :=
      inter_eq_right.2 fun y hy => (hbpos y hy).ne'
    rw [this, Real.volume_Ioo]; simpa using hL
  set Z := ∫ y in Ioo 0 L, b y
  refine ⟨fun y => Z⁻¹ * b y, by fun_prop, fun y hy => mul_pos (inv_pos.2 hZ) (hbpos y hy),
    fun y hy => by simp [hbout y hy], ?_, Z⁻¹, inv_pos.2 hZ, fun t ht y hy => ?_⟩
  · rw [MeasureTheory.integral_const_mul]; exact inv_mul_cancel₀ hZ.ne'
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hZ).le
    have h1 : m (t, y) ≤ M ⟨y, hy⟩ := hle ⟨y, hy⟩ ⟨t, ht⟩
    have h2 := hM0 ⟨y, hy⟩
    have h3 : 0 < y * (L - y) := mul_pos hy.1 (sub_pos.2 hy.2)
    rw [hbin y hy, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) h3.le

end EntropicTime.Jump
