module

public import Mathlib
public import EntropicTime.JumpLowA2
public import EntropicTime.JumpLowMain

/-!
# The density of Theorem 10.7, complements 3: the exact range of `L^p`

The density of `JumpLowMain.lean` is in `L^p` of the cylinder if and only if `p < 12 / 11`. In particular
`ρ log ρ` is integrable.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump.Low

/-! ### The integrals of the model `pk` -/

lemma pk_rpow {t r p : ℝ} (ht : t ≤ 1) (hr : 0 < r) :
    pk t r ^ p = r ^ (2 * p) * (1 - t + r ^ 5) ^ (-(3 / 2 * p)) := by
  have h5 : 0 < r ^ 5 := by positivity
  have hx : 0 < 1 - t + r ^ 5 := by linarith
  have e : (1 - t + r ^ 5) * √(1 - t + r ^ 5) = (1 - t + r ^ 5) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    nth_rewrite 1 [← Real.rpow_one (1 - t + r ^ 5)]
    rw [← Real.rpow_add hx]; norm_num
  rw [pk, e, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le, Real.rpow_neg hx.le,
    ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, div_eq_mul_inv]
  norm_num

lemma measurable_pk (p : ℝ) : Measurable fun z : ℝ × ℝ => pk z.1 z.2 ^ p := by
  unfold pk; fun_prop

lemma pow_five_rpow {r s : ℝ} (hr : 0 < r) : (r ^ 5) ^ s = r ^ (5 * s) := by
  rw [← Real.rpow_natCast r 5, ← Real.rpow_mul hr.le]; norm_num

lemma lintegral_pk_inner {p r : ℝ} (h1 : 1 ≤ p) (hr : 0 < r) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (pk t r ^ p) ≤
      ENNReal.ofReal ((3 / 2 * p - 1)⁻¹ * r ^ (5 - 11 / 2 * p)) := by
  have h5 : 0 < r ^ 5 := by positivity
  set a := 3 / 2 * p with ha
  have ha1 : 1 < a := by linarith
  have hi := integrableOn_Ioi_rpow_of_lt (a := -a) (by linarith) h5
  calc ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (pk t r ^ p)
      ≤ ∫⁻ t : ℝ, (Ioi (r ^ 5)).indicator (fun x => ENNReal.ofReal (r ^ (2 * p) * x ^ (-a)))
          (1 + r ^ 5 - t) := by
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_mono fun t => ?_
        by_cases h : t ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem h, indicator_of_mem (show 1 + r ^ 5 - t ∈ Ioi (r ^ 5) by
            simp only [mem_Ioi]; linarith [h.2]), pk_rpow h.2.le hr]
          rw [show 1 + r ^ 5 - t = 1 - t + r ^ 5 by ring]
        · rw [indicator_of_notMem h]; exact zero_le
    _ = ∫⁻ x in Ioi (r ^ 5), ENNReal.ofReal (r ^ (2 * p) * x ^ (-a)) := by
        rw [lintegral_sub_left_eq_self (μ := volume)
          ((Ioi (r ^ 5)).indicator fun x => ENNReal.ofReal (r ^ (2 * p) * x ^ (-a))),
          lintegral_indicator measurableSet_Ioi]
    _ = ENNReal.ofReal (r ^ (2 * p) * (-(r ^ 5) ^ (-a + 1) / (-a + 1))) := by
        rw [← integral_Ioi_rpow_of_lt (by linarith) h5, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have : 0 < x := h5.trans hx
        simp only [Pi.zero_apply]; positivity
    _ = _ := by
        congr 1
        rw [pow_five_rpow hr]
        have e : r ^ (5 - 11 / 2 * p) = r ^ (2 * p) * r ^ (5 * (-a + 1)) := by
          rw [← Real.rpow_add hr]; congr 1; rw [ha]; ring
        rw [e]
        have : -a + 1 ≠ 0 := by linarith
        have : a - 1 ≠ 0 := by linarith
        rw [neg_div, ← div_neg]
        have e2 : -(-a + 1) = a - 1 := by ring
        rw [e2]; field_simp

/-- The model is in `L^p` for `p < 12 / 11`. -/
lemma lintegral_pk_lt {p : ℝ} (h1 : 1 ≤ p) (h2 : p < 12 / 11) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (pk t r ^ p) < ⊤ := by
  refine (setLIntegral_mono' measurableSet_Ioo fun r hr => lintegral_pk_inner h1 hr.1).trans_lt ?_
  have hi : IntegrableOn (fun r : ℝ => r ^ (5 - 11 / 2 * p)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)
  exact (hi.const_mul _).lintegral_lt_top

/-- The model is not in `L^p` for `p ≥ 12 / 11`. -/
lemma lintegral_pk_top {p ε : ℝ} (hp : 12 / 11 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1 / 20) :
    ∫⁻ r in Ioo (0 : ℝ) ε, ∫⁻ t in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (pk t r ^ p) = ⊤ := by
  set a := 3 / 2 * p with ha
  have ha0 : 0 < a := by linarith
  have key : ∀ r ∈ Ioo (0 : ℝ) ε, ENNReal.ofReal (2 ^ (-a) * r ^ (5 - 11 / 2 * p)) ≤
      ∫⁻ t in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (pk t r ^ p) := fun r hr => by
    have h0 := hr.1
    have h5 : 0 < r ^ 5 := by positivity
    have h6 : r ^ 5 ≤ 1 / 2 := by
      have : r ^ 5 ≤ r := pow_le_of_le_one h0.le (by linarith [hr.2]) (by norm_num)
      linarith [hr.2]
    calc ENNReal.ofReal (2 ^ (-a) * r ^ (5 - 11 / 2 * p))
        = ∫⁻ _ in Ioo (1 - r ^ 5) 1, ENNReal.ofReal (r ^ (2 * p) * (2 * r ^ 5) ^ (-a)) := by
          rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by norm_num) h5.le, pow_five_rpow h0]
          have e : r ^ (5 - 11 / 2 * p) = r ^ (2 * p) * r ^ (5 * -a) * r ^ (5 : ℝ) := by
            rw [← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1; rw [ha]; ring
          rw [e, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ ∫⁻ t in Ioo (1 - r ^ 5) 1, ENNReal.ofReal (pk t r ^ p) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ENNReal.ofReal_le_ofReal ?_
          rw [pk_rpow ht.2.le h0]
          have h7 : 0 < 1 - t + r ^ 5 := by linarith [ht.2]
          have : (2 * r ^ 5) ^ (-a) ≤ (1 - t + r ^ 5) ^ (-a) :=
            Real.rpow_le_rpow_of_nonpos h7 (by linarith [ht.1]) (by linarith)
          gcongr
      _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo_left (by linarith))
  refine top_le_iff.1 (le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_Ioo key))
  by_contra h
  have hm : Measurable fun r : ℝ => 2 ^ (-a) * r ^ (5 - 11 / 2 * p) := by fun_prop
  have h1 : IntegrableOn (fun r : ℝ => 2 ^ (-a) * r ^ (5 - 11 / 2 * p)) (Ioo 0 ε) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact lt_top_iff_ne_top.2 (Ne.symm h)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have := hr.1
      simp only [Pi.zero_apply]; positivity
  have h2 : IntegrableOn (fun r : ℝ => r ^ (5 - 11 / 2 * p)) (Ioo 0 ε) := by
    refine (h1.const_mul (2 ^ (-a))⁻¹).congr (ae_of_all _ fun r => ?_)
    have : (2 : ℝ) ^ (-a) ≠ 0 := by positivity
    simp only; field_simp
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hε).1 h2
  linarith

/-- An integral on the cut cylinder in the coordinates of the strip. -/
lemma lintegral_toS (L : ℝ) (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ x in cutSlab L, G (toS x) = ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L, G z := by
  have h := measurePreserving_vec.setLIntegral_comp_preimage_emb vecEquiv.measurableEmbedding
    (fun x => G (toS x)) (cutSlab L)
  have e : vec ⁻¹' cutSlab L = Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L := by ext z; exact vec_mem_cutSlab
  rw [e] at h
  simpa using h.symm

lemma lintegral_prod_swap {s t : Set ℝ} {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z in s ×ˢ t, G z = ∫⁻ r in t, ∫⁻ x in s, G (x, r) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm' _ hG]

section
variable {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
include hL hc

/-- The density in the strip. -/
noncomputable def ds (z : ℝ × ℝ) : ℝ := dens (jumpData hL hc).toStripData (wn hL hc) z

/-- The position at the time `1/2` of the trajectory through a point. -/
noncomputable def mid (z : ℝ × ℝ) : ℝ := fl hL hc (1 / 2) (lab (flowData hL hc) z.1 z.2)

/-- The density at a point, along the trajectory of this point. -/
lemma ds_eq {z : ℝ × ℝ} (hz : z ∈ strip L) : ∃ R, IsSol L (vel L c) 0 1 R ∧ R z.1 = z.2 ∧
    R (1 / 2) = mid hL hc z ∧ ds hL hc z = (tot hL hc).toReal⁻¹ * (rat L c R z.1)⁻¹ := by
  have hy := lab_mem (flowData hL hc) hz.1 hz.2
  have e1 : fl hL hc z.1 (lab (flowData hL hc) z.1 z.2) = z.2 := flow_lab (flowData hL hc) hz.1 hz.2
  refine ⟨_, fl_sol hL hc hy, e1, rfl, ?_⟩
  have e2 := dens_wt hL hc hz.1 hy
  rw [e1] at e2
  exact (dens_wn hL hc z).trans (congrArg _ e2)

lemma ds_pos {z : ℝ × ℝ} (hz : z ∈ strip L) : 0 < ds hL hc z :=
  dens_pos (jumpData hL hc) (isWeight hL hc) hz

lemma mid_mem {z : ℝ × ℝ} (hz : z ∈ strip L) : mid hL hc z ∈ Ioo 0 L :=
  flow_mem (flowData hL hc) (hh hL hc) (lab_mem (flowData hL hc) hz.1 hz.2)

lemma continuousOn_mid : ContinuousOn (mid hL hc) (strip L) :=
  (continuousOn_flow (flowData hL hc)).comp (f := fun z : ℝ × ℝ => ((1 / 2 : ℝ), lab (flowData hL hc) z.1 z.2))
    (continuousOn_const.prodMk (continuousOn_lab (flowData hL hc)))
    fun _ hz => ⟨hh hL hc, lab_mem (flowData hL hc) hz.1 hz.2⟩

/-- The upper bound of the density in the strip. -/
lemma ds_le : ∃ C > 0, ∀ z ∈ strip L, ds hL hc z ≤ C ∨
    (z.2 ≤ 1 / 20 ∧ ds hL hc z ≤ C * pk z.1 z.2) ∨
    (L - z.2 ≤ 1 / 20 ∧ ds hL hc z ≤ C * pk (1 - z.1) (L - z.2)) ∨
    ds hL hc z ≤ C / (mid hL hc z * √(mid hL hc z)) ∨
    ds hL hc z ≤ C / ((L - mid hL hc z) * √(L - mid hL hc z)) := by
  obtain ⟨C, hC, H⟩ := all_le hL hc
  have hk := inv_pos.2 (totR_pos hL hc)
  refine ⟨(tot hL hc).toReal⁻¹ * C, by positivity, fun z hz => ?_⟩
  obtain ⟨R, hR, e1, e2, e3⟩ := ds_eq hL hc hz
  have := H R hR z.1 hz.1
  rw [e1, e2] at this
  rw [e3]
  have m := fun {x y : ℝ} (h : x ≤ y) => mul_le_mul_of_nonneg_left h hk.le
  rcases this with h | ⟨h0, h⟩ | ⟨h0, h⟩ | h | h
  · exact Or.inl (m h)
  · exact Or.inr (Or.inl ⟨h0, by rw [mul_assoc]; exact m h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h0, by rw [mul_assoc]; exact m h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [mul_div_assoc]; exact m h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [mul_div_assoc]; exact m h))))

omit hc in
/-- The power used on the trajectories. -/
lemma low_power {p C D x : ℝ} (h1 : 1 ≤ p) (h2 : p < 12 / 11) (hC : 0 < C) (hD : 0 < D) (hx : 0 < x)
    (hxL : x < L) (h : D ≤ C / (x * √x)) :
    D ^ p ≤ D * (C ^ (p - 1) * L ^ (1 / 4 - 3 / 2 * (p - 1)) * x ^ (-(1 / 4) : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have e : x * √x = x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    nth_rewrite 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]; norm_num
  have h3 : D ^ (p - 1) ≤ C ^ (p - 1) * x ^ (-(3 / 2 * (p - 1))) := by
    refine (Real.rpow_le_rpow hD.le h (by linarith)).trans (le_of_eq ?_)
    rw [e, Real.div_rpow hC.le (by positivity), ← Real.rpow_mul hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
  have h4 : x ^ (-(3 / 2 * (p - 1))) = x ^ (1 / 4 - 3 / 2 * (p - 1)) * x ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have h5 : x ^ (1 / 4 - 3 / 2 * (p - 1)) ≤ L ^ (1 / 4 - 3 / 2 * (p - 1)) :=
    Real.rpow_le_rpow hx.le hxL.le (by linarith)
  have h6 : D ^ p = D * D ^ (p - 1) := by
    nth_rewrite 2 [← Real.rpow_one D]
    rw [← Real.rpow_add hD]; congr 1; ring
  rw [h6]
  refine mul_le_mul_of_nonneg_left (h3.trans ?_) hD.le
  rw [h4, mul_assoc]
  gcongr

/-- **The density is in `L^p` for `1 ≤ p < 12 / 11`.** -/
theorem lintegral_ds_lt {p : ℝ} (h1 : 1 ≤ p) (h2 : p < 12 / 11) :
    ∫⁻ x in cutSlab L, ENNReal.ofReal (ds hL hc (toS x) ^ p) < ⊤ := by
  classical
  have hL0 : 0 < L := by linarith
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨C, hC, HC⟩ := ds_le hL hc
  have hJ := (jumpData hL hc).toStripData
  have hw := isWeight hL hc
  set K := C ^ p with hK
  have hK0 : 0 < K := by positivity
  set B := C ^ (p - 1) * L ^ (1 / 4 - 3 / 2 * (p - 1)) with hB
  have hB0 : 0 < B := by positivity
  -- the four terms
  set Q : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 with hQ
  have hQm : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  set g : ℝ × ℝ → ℝ≥0∞ := Q.indicator fun z => ENNReal.ofReal (K * pk z.1 z.2 ^ p) with hg
  have hgm0 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (K * pk z.1 z.2 ^ p) :=
    ((measurable_pk p).const_mul K).ennreal_ofReal
  have hgm : Measurable g := hgm0.indicator hQm
  have hgi : ∫⁻ z, g z < ⊤ := by
    rw [hg, lintegral_indicator hQm, hQ, lintegral_prod_swap hgm0]
    simp only [ENNReal.ofReal_mul hK0.le]
    have e : ∀ r : ℝ, ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal K * ENNReal.ofReal (pk t r ^ p) =
        ENNReal.ofReal K * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (pk t r ^ p) := fun r =>
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_pk_lt h1 h2)
  set s : ℝ × ℝ → ℝ × ℝ := fun z => (1 - z.1, L - z.2) with hs
  have hsm : MeasurePreserving s volume volume :=
    (Measure.measurePreserving_sub_left volume (1 : ℝ)).prod (Measure.measurePreserving_sub_left volume L)
  set H : (Fin (1 + 1) → ℝ) → ℝ := fun x => B * (mid hL hc (toS x) ^ (-(1 / 4) : ℝ) +
    (L - mid hL hc (toS x)) ^ (-(1 / 4) : ℝ)) with hH
  set f : (Fin (1 + 1) → ℝ) → ℝ≥0∞ := (cutSlab L).piecewise (fun x => ENNReal.ofReal (H x)) 0 with hf
  have hfm : Measurable f := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const isOpen_cutSlab.measurableSet
    refine ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)
    have h3 : ContinuousOn (fun x => mid hL hc (toS x)) (cutSlab L) :=
      (continuousOn_mid hL hc).comp (Continuous.continuousOn (by unfold toS; fun_prop))
        fun x hx => toS_mem_strip hx
    refine (h3.rpow_const fun x hx => Or.inl (mid_mem hL hc (toS_mem_strip hx)).1.ne').add
      ((continuousOn_const.sub h3).rpow_const fun x hx => Or.inl ?_)
    exact (sub_pos.2 (mid_mem hL hc (toS_mem_strip hx)).2).ne'
  have hle : ∀ x ∈ cutSlab L, ENNReal.ofReal (ds hL hc (toS x) ^ p) ≤
      ((ENNReal.ofReal K + g (toS x)) + g (s (toS x))) + ENNReal.ofReal (ds hL hc (toS x)) * f x := by
    intro x hx
    have hz := toS_mem_strip hx
    have hz1 : (toS x).1 ∈ Ioo (0 : ℝ) 1 := hx.1
    have hd := ds_pos hL hc hz
    have hm := mid_mem hL hc hz
    have hm' := sub_pos.2 hm.2
    have hfx : f x = ENNReal.ofReal (H x) := by rw [hf, piecewise_eq_of_mem _ _ _ hx]
    have q1 : 0 < mid hL hc (toS x) ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos hm.1 _
    have q2 : 0 < (L - mid hL hc (toS x)) ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos hm' _
    rcases HC _ hz with h | ⟨h0, h⟩ | ⟨h0, h⟩ | h | h
    · refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hd.le h hp0)).trans ?_
      rw [add_assoc, add_assoc]; exact le_self_add
    · have hq := pk_nonneg hz1.2.le hz.2.1
      have h3 : ENNReal.ofReal (ds hL hc (toS x) ^ p) ≤ g (toS x) := by
        rw [hg, indicator_of_mem (show toS x ∈ Q from ⟨hz1, hz.2.1, by linarith⟩)]
        refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow hd.le h hp0).trans (le_of_eq ?_))
        rw [Real.mul_rpow hC.le hq]
      calc _ ≤ g (toS x) := h3
        _ ≤ ENNReal.ofReal K + g (toS x) := le_add_self
        _ ≤ ENNReal.ofReal K + g (toS x) + g (s (toS x)) := le_self_add
        _ ≤ _ := le_self_add
    · have hr := sub_pos.2 hz.2.2
      have hq := pk_nonneg (t := 1 - (toS x).1) (by linarith [hz1.1]) hr
      have h3 : ENNReal.ofReal (ds hL hc (toS x) ^ p) ≤ g (s (toS x)) := by
        rw [hg, indicator_of_mem (show s (toS x) ∈ Q from
          ⟨⟨by simp only [hs]; linarith [hz1.2], by simp only [hs]; linarith [hz1.1]⟩, hr,
            by simp only [hs]; linarith⟩)]
        refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow hd.le h hp0).trans (le_of_eq ?_))
        rw [Real.mul_rpow hC.le hq]
      calc _ ≤ g (s (toS x)) := h3
        _ ≤ ENNReal.ofReal K + g (toS x) + g (s (toS x)) := le_add_self
        _ ≤ _ := le_self_add
    all_goals
      refine le_trans ?_ le_add_self
      rw [hfx, ← ENNReal.ofReal_mul hd.le]
      refine ENNReal.ofReal_le_ofReal ?_
    · refine (low_power hL h1 h2 hC hd hm.1 hm.2 h).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
      exact mul_le_mul_of_nonneg_left (by linarith) hB0.le
    · refine (low_power hL h1 h2 hC hd hm' (by linarith [hm.1]) h).trans
        (mul_le_mul_of_nonneg_left ?_ hd.le)
      exact mul_le_mul_of_nonneg_left (by linarith) hB0.le
  have mS : Measurable toS := by unfold toS; fun_prop
  have i2 : ∫⁻ x in cutSlab L, g (toS x) < ⊤ := by
    rw [lintegral_toS]; exact (setLIntegral_le_lintegral _ _).trans_lt hgi
  have i3 : ∫⁻ x in cutSlab L, g (s (toS x)) < ⊤ := by
    rw [lintegral_toS L fun z => g (s z)]
    refine (setLIntegral_le_lintegral _ _).trans_lt ?_
    rw [hsm.lintegral_comp hgm]; exact hgi
  have i1 : ∫⁻ _ in cutSlab L, ENNReal.ofReal K < ⊤ := by
    have h3 := lintegral_toS L fun _ => ENNReal.ofReal K
    rw [h3, setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have i4 : ∫⁻ x in cutSlab L, ENNReal.ofReal (ds hL hc (toS x)) * f x < ⊤ := by
    have h3 := lintegral_traj hJ hw.cont hw.pos hfm
    refine lt_of_le_of_lt h3.symm.le ?_
    have hk := totR_pos hL hc
    refine lt_of_le_of_lt (setLIntegral_mono' (g := fun y => ENNReal.ofReal (wt hL hc y *
      ((tot hL hc).toReal⁻¹ * B * (fl hL hc (1 / 2) y ^ (-(1 / 4) : ℝ) +
        (L - fl hL hc (1 / 2) y) ^ (-(1 / 4) : ℝ))))) measurableSet_Ioo fun y hy => ?_)
      (lintegral_wt_lt hL hc ((tot hL hc).toReal⁻¹ * B) (by positivity))
    have h4 : ∫⁻ s in Ioo (0 : ℝ) 1, f (traj hJ (y, s)) ≤
        ENNReal.ofReal (B * (fl hL hc (1 / 2) y ^ (-(1 / 4) : ℝ) +
          (L - fl hL hc (1 / 2) y) ^ (-(1 / 4) : ℝ))) := by
      calc _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (B * (fl hL hc (1 / 2) y ^ (-(1 / 4) : ℝ) +
          (L - fl hL hc (1 / 2) y) ^ (-(1 / 4) : ℝ))) := by
            refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
            have ht := hJ.tim_mem hy hs
            have hmem : traj hJ (y, s) ∈ cutSlab L := by
              rw [traj_of_mem hJ hy hs, vec_mem_cutSlab]
              exact ⟨ht, (hJ.mem_strip (Ioo_subset_Icc_self ht) hy).2⟩
            have e : mid hL hc (toS (traj hJ (y, s))) = fl hL hc (1 / 2) y := by
              rw [traj_of_mem hJ hy hs, toS_vec, mid]
              congr 1
              exact lab_flow (flowData hL hc) (Ioo_subset_Icc_self ht) hy
            rw [hf, piecewise_eq_of_mem _ _ _ hmem, hH]
            simp only [e]; exact le_rfl
        _ = _ := by rw [setLIntegral_const]; simp
    calc _ ≤ ENNReal.ofReal (wn hL hc y) * ENNReal.ofReal (B * (fl hL hc (1 / 2) y ^ (-(1 / 4) : ℝ) +
          (L - fl hL hc (1 / 2) y) ^ (-(1 / 4) : ℝ))) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (hw.pos y hy).le]
        congr 1; unfold wn; ring
  refine (setLIntegral_mono' isOpen_cutSlab.measurableSet hle).trans_lt ?_
  have m1 : Measurable fun x : Fin (1 + 1) → ℝ => g (toS x) := hgm.comp mS
  have m2 : Measurable fun x : Fin (1 + 1) → ℝ => g (s (toS x)) := hgm.comp (hsm.measurable.comp mS)
  have m0 : Measurable fun _ : Fin (1 + 1) → ℝ => ENNReal.ofReal K := measurable_const
  have m3 : Measurable fun x : Fin (1 + 1) → ℝ => ENNReal.ofReal K + g (toS x) := m0.add m1
  have m4 : Measurable fun x : Fin (1 + 1) → ℝ => ENNReal.ofReal K + g (toS x) + g (s (toS x)) := m3.add m2
  rw [lintegral_add_left m4, lintegral_add_left m3, lintegral_add_left m0]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨i1, i2⟩, i3⟩, i4⟩

/-- **The density is not in `L^p` for `p ≥ 12 / 11`.** -/
theorem lintegral_ds_top {p : ℝ} (hp : 12 / 11 ≤ p) :
    ∫⁻ x in cutSlab L, ENNReal.ofReal (ds hL hc (toS x) ^ p) = ⊤ := by
  have hL0 : 0 < L := by linarith
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨ε, hε, k, hk, H⟩ := all_ge hL hc
  have hq := inv_pos.2 (totR_pos hL hc)
  set K := (tot hL hc).toReal⁻¹ * k with hK
  have hK0 : 0 < K := by positivity
  set η := min ε (1 / 20) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 20 := min_le_right _ _
  have hgm0 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (K ^ p * pk z.1 z.2 ^ p) :=
    ((measurable_pk p).const_mul (K ^ p)).ennreal_ofReal
  have hKp : 0 < K ^ p := by positivity
  have hS : Ioo (1 / 2 : ℝ) 1 ×ˢ Ioo 0 η ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L :=
    prod_mono (Ioo_subset_Ioo_left (by norm_num)) (Ioo_subset_Ioo_right (by linarith))
  rw [lintegral_toS L fun z => ENNReal.ofReal (ds hL hc z ^ p), ← top_le_iff]
  calc (⊤ : ℝ≥0∞) = ∫⁻ z in Ioo (1 / 2 : ℝ) 1 ×ˢ Ioo 0 η, ENNReal.ofReal (K ^ p * pk z.1 z.2 ^ p) := by
        rw [lintegral_prod_swap hgm0]
        simp only [ENNReal.ofReal_mul hKp.le]
        have e : ∀ r : ℝ, ∫⁻ t in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (K ^ p) * ENNReal.ofReal (pk t r ^ p) =
            ENNReal.ofReal (K ^ p) * ∫⁻ t in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (pk t r ^ p) := fun r =>
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        simp only [e]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_pk_top hp hη0 hη1,
          ENNReal.mul_top (ENNReal.ofReal_pos.2 hKp).ne']
    _ ≤ ∫⁻ z in Ioo (1 / 2 : ℝ) 1 ×ˢ Ioo 0 η, ENNReal.ofReal (ds hL hc z ^ p) := by
        refine setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun z hz =>
          ENNReal.ofReal_le_ofReal ?_
        have hz' := hS hz
        have hzs : z ∈ strip L := ⟨Ioo_subset_Icc_self hz'.1, hz'.2⟩
        obtain ⟨R, hR, e1, -, e3⟩ := ds_eq hL hc hzs
        have h3 := H R hR z.1 (Ioo_subset_Icc_self hz.1)
          (by rw [e1]; exact hz.2.2.trans_le (min_le_left _ _))
        rw [e1] at h3
        have hpk := pk_nonneg hz.1.2.le hz.2.1
        rw [← Real.mul_rpow hK0.le hpk]
        refine Real.rpow_le_rpow (by positivity) ?_ hp0
        rw [e3, hK, mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 hq.le
    _ ≤ _ := lintegral_mono_set hS

end

end EntropicTime.Jump.Low
