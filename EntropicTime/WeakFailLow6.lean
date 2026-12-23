module

public import Mathlib
public import EntropicTime.WeakFailLow5
public import EntropicTime.WeakGrad

/-!
# A density bounded below: integrability
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.WeakFail.Low

/-- The half-cell of the second example. -/
noncomputable def A₀ : Half := flow.toHalf

lemma A₀_dens : A₀.dens = dens := rfl

/-! ## From the half-cell to the box -/

lemma quasi_toNull (C : Cell) : QuasiMeasurePreserving C.toNull volume volume := by
  refine ⟨C.continuous_toNull.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h => ?_⟩
  rw [Measure.map_apply C.continuous_toNull.measurable hs]
  have h1 := C.lintegral_toNull (F := s.indicator fun _ => 1) (measurable_const.indicator hs)
  rw [lintegral_indicator_const hs, h, mul_zero] at h1
  have h2 : ∫⁻ z : Fin 2 → ℝ, s.indicator (fun _ => (1 : ℝ≥0∞)) (C.toNull z) = 0 := by
    by_contra h3
    exact (mul_ne_zero (by norm_num) h3) h1.symm
  have h3 : (fun z : Fin 2 → ℝ => s.indicator (fun _ => (1 : ℝ≥0∞)) (C.toNull z)) =
      (C.toNull ⁻¹' s).indicator fun _ => 1 := by funext z; rfl
  rwa [h3, lintegral_indicator_const (hs.preimage C.continuous_toNull.measurable), one_mul] at h2

lemma ae_cells : ∀ᵐ z : Fin 2 → ℝ, ∀ j h, (cell j h).toNull z ∈ K → (cell j h).toNull z ∈ Reg lab := by
  have h1 : ∀ᵐ w : ℝ × ℝ, w ∈ K → w ∈ Reg lab := by
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) null_reg
    by_contra h
    exact hw fun hK => by_contra fun h' => h ⟨hK, h'⟩
  rw [ae_all_iff]; intro j
  rw [ae_all_iff]; intro h
  exact QuasiMeasurePreserving.ae (quasi_toNull _) h1

lemma ae_exists_cell : ∀ᵐ z ∂(volume.restrict (box 1)), ∃ j h, (cell j h).toNull z ∈ K := by
  filter_upwards [ae_restrict_of_ae A₀.ρ_pos_ae, ae_restrict_mem measurableSet_box,
    ae_box_interior (d := 1)] with z h1 h2 h3
  have h4 := h1 h3.2
  by_contra h
  push Not at h
  have h5 := A₀.indicator_ρ z
  rw [indicator_of_mem h2] at h5
  have h6 : ∀ j h, A₀.densK ((cell j h).toNull z) = 0 := fun j h' => indicator_of_notMem (h j h') _
  simp only [h6] at h5
  linarith

lemma memLp_toNull {F : ℝ × ℝ → ℝ} {P : ℝ} (hP : 0 < P) (hF : Measurable F)
    (h : MemLp F (ENNReal.ofReal P) volume) (C : Cell) :
    MemLp (fun z => F (C.toNull z)) (ENNReal.ofReal P) volume := by
  have h0 : ENNReal.ofReal P ≠ 0 := by simpa using hP
  have hm := (hF.comp C.continuous_toNull.measurable).aestronglyMeasurable (μ := volume)
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top h0 ENNReal.ofReal_ne_top hm).2 ?_
  have h1 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top h0 ENNReal.ofReal_ne_top
    hF.aestronglyMeasurable).1 h
  rw [C.lintegral_toNull (F := fun w => ‖F w‖ₑ ^ (ENNReal.ofReal P).toReal)
    (hF.enorm.pow_const _)] at h1
  exact ENNReal.lt_top_of_mul_ne_top_right h1.ne (by norm_num)

/-! ## Powers of `p` in the half-cell -/

/-- The power `p ^ (-a)` in the half-cell, divided by `p` for `b < 0`. -/
noncomputable def Qw (a : ℝ) : ℝ × ℝ → ℝ := K.indicator fun z => z.1 ^ (-a) / wt z
/-- The power `p ^ (-a)` in the half-cell. -/
noncomputable def Q (a : ℝ) : ℝ × ℝ → ℝ := K.indicator fun z => z.1 ^ (-a)

lemma measurable_wt : Measurable wt :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_fst measurable_const

lemma measurable_Qw (a : ℝ) : Measurable (Qw a) :=
  ((measurable_fst.pow_const _).div measurable_wt).indicator measurableSet_K
lemma measurable_Q (a : ℝ) : Measurable (Q a) := (measurable_fst.pow_const _).indicator measurableSet_K

lemma wt_pos {z : ℝ × ℝ} (h : z ∈ K) : 0 < wt z := by
  unfold wt; split_ifs
  · exact h.1
  · exact one_pos

lemma Q_nonneg (a : ℝ) (z : ℝ × ℝ) : 0 ≤ Q a z :=
  indicator_nonneg (fun z (hz : z ∈ K) => Real.rpow_nonneg hz.1.le _) z
lemma Qw_nonneg (a : ℝ) (z : ℝ × ℝ) : 0 ≤ Qw a z :=
  indicator_nonneg (fun z (hz : z ∈ K) => div_nonneg (Real.rpow_nonneg hz.1.le _) (wt_pos hz).le) z

lemma integrable_pow {s : ℝ} (hs : s < 1) :
    Integrable ((Ioo (0 : ℝ) 8).indicator fun x => x ^ (-s)) := by
  have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 8) (by linarith : -1 < -s)).1
  exact (h1.mono_set Ioo_subset_Ioc_self).integrable_indicator measurableSet_Ioo

lemma integrable_pow_neg {s : ℝ} (hs : s < 1) :
    Integrable fun x : ℝ => (Ioo (0 : ℝ) 8).indicator (fun x => x ^ (-s)) (-x) :=
  (integrable_pow hs).comp_neg

lemma memLp_of_bound {F : ℝ × ℝ → ℝ} (hF : Measurable F) {P : ℝ} (hP : 0 < P) {G : ℝ × ℝ → ℝ}
    (hG : Integrable G) (h : ∀ z, |F z| ^ P ≤ G z) : MemLp F (ENNReal.ofReal P) volume := by
  have h0 : ENNReal.ofReal P ≠ 0 := by simpa using hP
  rw [← integrable_norm_rpow_iff hF.aestronglyMeasurable h0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hP.le]
  refine hG.mono' (hF.norm.pow_const _).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact h z

/-- `p ^ (-a)` is in `L^r` of the half-cell for `a r < 1`. -/
lemma memLp_Q {a r : ℝ} (hr : 0 < r) (h : a * r < 1) : MemLp (Q a) (ENNReal.ofReal r) volume := by
  have h1 : Integrable fun z : ℝ × ℝ => (Ioo (0 : ℝ) 8).indicator (fun x => x ^ (-(a * r))) z.1 *
      (Ioo (-8 : ℝ) 8).indicator (fun _ => (1 : ℝ)) z.2 :=
    (integrable_pow h).mul_prod ((integrable_indicator_iff measurableSet_Ioo).2 (by simp))
  refine memLp_of_bound (measurable_Q a) hr h1 fun z => ?_
  by_cases hz : z ∈ K
  · have hz' := hz
    obtain ⟨k1, k2, k3, k4⟩ := hz'
    rw [Q, indicator_of_mem hz, indicator_of_mem (show z.1 ∈ Ioo (0 : ℝ) 8 from ⟨k1, by linarith⟩),
      indicator_of_mem (show z.2 ∈ Ioo (-8 : ℝ) 8 from ⟨by linarith, by linarith⟩), abs_of_nonneg (Real.rpow_nonneg k1.le _),
      ← Real.rpow_mul k1.le, mul_one, neg_mul]
  · rw [Q, indicator_of_notMem hz, abs_zero, Real.zero_rpow hr.ne']
    refine mul_nonneg (indicator_nonneg (fun x (hx : x ∈ Ioo (0 : ℝ) 8) => Real.rpow_nonneg hx.1.le _) _)
      (indicator_nonneg (fun _ _ => zero_le_one) _)

lemma memLp_Qw {a r : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (h : (1 + a) * r < 2) (h' : a * r < 1) :
    MemLp (Qw a) (ENNReal.ofReal r) volume := by
  set s := (1 + a) * r / 2 with hs
  have h1 : Integrable fun z : ℝ × ℝ => (Ioo (0 : ℝ) 8).indicator (fun x => x ^ (-(a * r))) z.1 *
      (Ioo (-8 : ℝ) 8).indicator (fun _ => (1 : ℝ)) z.2 :=
    (integrable_pow h').mul_prod ((integrable_indicator_iff measurableSet_Ioo).2 (by simp))
  have h2 : Integrable fun z : ℝ × ℝ => (Ioo (0 : ℝ) 8).indicator (fun x => x ^ (-s)) z.1 *
      (Ioo (0 : ℝ) 8).indicator (fun x => x ^ (-s)) (-z.2) :=
    (integrable_pow (by linarith)).mul_prod (integrable_pow_neg (by linarith))
  have n1 : ∀ s x : ℝ, 0 ≤ (Ioo (0 : ℝ) 8).indicator (fun x => x ^ (-s)) x := fun s x =>
    indicator_nonneg (fun x (hx : x ∈ Ioo (0 : ℝ) 8) => Real.rpow_nonneg hx.1.le _) _
  have n2 : ∀ x : ℝ, 0 ≤ (Ioo (-8 : ℝ) 8).indicator (fun _ => (1 : ℝ)) x := fun x =>
    indicator_nonneg (fun _ _ => zero_le_one) _
  refine memLp_of_bound (measurable_Qw a) hr (h1.add h2) fun z => ?_
  simp only [Pi.add_apply]
  by_cases hz : z ∈ K
  · have hz' := hz
    obtain ⟨k1, k2, k3, k4⟩ := hz'
    rw [Qw, indicator_of_mem hz, abs_of_nonneg (div_nonneg (Real.rpow_nonneg k1.le _) (wt_pos hz).le)]
    by_cases hb : z.2 < 0
    · refine le_add_of_nonneg_of_le (mul_nonneg (n1 _ _) (n2 _)) ?_
      rw [indicator_of_mem (show z.1 ∈ Ioo (0 : ℝ) 8 from ⟨k1, by linarith⟩),
        indicator_of_mem (show -z.2 ∈ Ioo (0 : ℝ) 8 from ⟨by linarith, by linarith⟩), wt,
        ite_eq_left hb]
      have e1 : z.1 ^ (-a) / z.1 = z.1 ^ (-(1 + a)) := by
        rw [show -(1 + a) = -a - 1 by ring, Real.rpow_sub k1, Real.rpow_one]
      have e2 : (z.1 ^ (-(1 + a))) ^ r = z.1 ^ (-s) * z.1 ^ (-s) := by
        rw [← Real.rpow_mul k1.le, ← Real.rpow_add k1, hs]; congr 1; ring
      rw [e1, e2]
      have hs0 : -s ≤ 0 := by rw [hs]; nlinarith
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < -z.2)
        (by linarith) hs0) (Real.rpow_nonneg k1.le _)
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (n1 _ _) (n1 _ _))
      rw [indicator_of_mem (show z.1 ∈ Ioo (0 : ℝ) 8 from ⟨k1, by linarith⟩), indicator_of_mem (show z.2 ∈ Ioo (-8 : ℝ) 8 from ⟨by linarith, by linarith⟩), wt,
        ite_eq_right hb, div_one, ← Real.rpow_mul k1.le, mul_one, neg_mul]
  · rw [Qw, indicator_of_notMem hz, abs_zero, Real.zero_rpow hr.ne']
    exact add_nonneg (mul_nonneg (n1 _ _) (n2 _)) (mul_nonneg (n1 _ _) (n1 _ _))

/-! ## The estimates in the half-cell -/

lemma dΦ_bound {a : ℝ} (ha : 0 < a) : ∃ C, 0 < C ∧ ∀ z ∈ Reg lab, dΦ (ζ z.1 z.2) ≤ C * z.1 ^ (-a) := by
  have hC := one_le_C₀
  have hζ₀ := one_le_ζ₀
  refine ⟨(3 + 2 / (a / 2)) ^ 2 * ζ₀ ^ (a / 2) * (C₀⁻¹) ^ (-(a / 2)), ?_, fun z hz => ?_⟩
  · have : 0 < ζ₀ := by linarith
    have : 0 < C₀ := by linarith
    positivity
  obtain ⟨_, _, _, _, -, -, -, -, -, -, h1, -⟩ := deriv_N hz
  have hp := hz.1.1
  have h2 : C₀⁻¹ * z.1 ^ 2 ≤ ζ z.1 z.2 := by
    rw [inv_mul_le_iff₀ (by linarith)]; exact h1
  refine (dΦ_le (half_pos ha) hζ₀ (ζ_pos hz.1) (ζ_le hz.1)).trans ?_
  have h3 : ζ z.1 z.2 ^ (-(a / 2)) ≤ (C₀⁻¹ * z.1 ^ 2) ^ (-(a / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by have : 0 < C₀ := by linarith
                                    positivity) h2 (by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast z.1 2, ← Real.rpow_mul hp.le,
    show ((2 : ℕ) : ℝ) * -(a / 2) = -a by push_cast; ring] at h3
  rw [mul_assoc _ _ (z.1 ^ (-a))]
  have : 0 < ζ₀ := by linarith
  gcongr

lemma dens_lower {z : ℝ × ℝ} (hz : z ∈ Reg lab) : 1 / (C₀ * Φ ζ₀) ≤ dens z := by
  obtain ⟨ζp, ζr, lp, lb, -, -, -, -, -, -, -, -, -, -, h1, -, h2⟩ := deriv_N hz
  have hC := one_le_C₀
  have hΦ := Φ₀_pos
  rw [h2, div_le_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ C₀ * (dΦ (ζ z.1 z.2) * (lp * ζr)) := h1
    _ = _ := by field_simp

lemma dens_upper {a : ℝ} (ha : 0 < a) : ∃ C, 0 < C ∧ ∀ z ∈ Reg lab, dens z ≤ C * Qw a z := by
  obtain ⟨C, hC, h⟩ := dΦ_bound ha
  have hC₀ := one_le_C₀
  have hΦ := Φ₀_pos
  refine ⟨C * C₀ / Φ ζ₀, by positivity, fun z hz => ?_⟩
  obtain ⟨ζp, ζr, lp, lb, -, -, -, h0, h0', -, -, -, -, -, -, h1, h2⟩ := deriv_N hz
  have hw := wt_pos hz.1
  have h3 := h z hz
  have hp := Real.rpow_nonneg hz.1.1.le (-a)
  rw [h2, Qw, indicator_of_mem hz.1]
  have h4 : lp * ζr ≤ C₀ / wt z := by rw [le_div_iff₀ hw]; exact h1
  have h5 := dΦ_pos (ζ_pos hz.1)
  calc lp * (dΦ (ζ z.1 z.2) * ζr / Φ ζ₀) = dΦ (ζ z.1 z.2) * (lp * ζr) / Φ ζ₀ := by ring
    _ ≤ (C * z.1 ^ (-a)) * (C₀ / wt z) / Φ ζ₀ := by gcongr
    _ = _ := by ring

/-- The derivatives of `low` at a regular point. -/
lemma low_deriv {a : ℝ} (ha : 0 < a) : ∃ C, 0 < C ∧ ∀ z ∈ Reg lab, ∃ Lp Lb : ℝ,
    HasFDerivAt A₀.low (Lp • ContinuousLinearMap.fst ℝ ℝ ℝ + Lb • ContinuousLinearMap.snd ℝ ℝ ℝ) z ∧
    |Lp| ≤ C * Q a z ∧ |Lb| ≤ C * Q a z := by
  obtain ⟨C, hC, h⟩ := dΦ_bound ha
  have hC₀ := one_le_C₀
  have hΦ := Φ₀_pos
  refine ⟨C * C₀ / Φ ζ₀, by positivity, fun z hz => ?_⟩
  obtain ⟨ζp, ζr, lp, lb, d1, -, h0, h0', -, -, -, -, h1, h2, -⟩ := deriv_N hz
  have h3 := h z hz
  have h5 := dΦ_pos (ζ_pos hz.1)
  have hp := Real.rpow_nonneg hz.1.1.le (-a)
  refine ⟨-(dΦ (ζ z.1 z.2) * ζp / Φ ζ₀) / 2, dΦ (ζ z.1 z.2) * ζr / Φ ζ₀ / 2, ?_, ?_, ?_⟩
  · have hK : ∀ᶠ w in 𝓝 z, w ∈ K := isOpen_K.mem_nhds hz.1
    refine ((d1.const_sub 1).mul_const (1 / 2 : ℝ)).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
    · refine ContinuousLinearMap.ext fun v => ?_
      simp; ring
    · filter_upwards [hK] with w hw
      have : A₀.M w.1 w.2 = N w.1 w.2 := flow.M_eq hw
      simp only [Half.low, this]; ring
  · rw [Q, indicator_of_mem hz.1, abs_div, abs_neg, abs_of_pos (by positivity), abs_two]
    calc dΦ (ζ z.1 z.2) * ζp / Φ ζ₀ / 2 ≤ dΦ (ζ z.1 z.2) * ζp / Φ ζ₀ := half_le_self (by positivity)
      _ ≤ (C * z.1 ^ (-a)) * C₀ / Φ ζ₀ := by gcongr
      _ = _ := by ring
  · rw [Q, indicator_of_mem hz.1, abs_of_pos (by positivity)]
    calc dΦ (ζ z.1 z.2) * ζr / Φ ζ₀ / 2 ≤ dΦ (ζ z.1 z.2) * ζr / Φ ζ₀ := half_le_self (by positivity)
      _ ≤ (C * z.1 ^ (-a)) * C₀ / Φ ζ₀ := by gcongr
      _ = _ := by ring

/-! ## The density -/

/-- `ρ` is bounded below by a positive constant in the box. -/
lemma ρ_lower_box : ∀ᵐ z ∂(volume.restrict (box 1)), 64 / (C₀ * Φ ζ₀) ≤ A₀.ρ z := by
  filter_upwards [ae_restrict_of_ae ae_cells, ae_exists_cell, ae_restrict_mem measurableSet_box]
    with z h1 h2 h3
  obtain ⟨j, h, h4⟩ := h2
  have h5 := dens_lower (h1 j h h4)
  have h6 : A₀.densK ((cell j h).toNull z) = dens ((cell j h).toNull z) := indicator_of_mem h4 _
  rw [← indicator_of_mem h3 A₀.ρ, A₀.indicator_ρ]
  have n := fun j h => A₀.densK_nonneg ((cell j h).toNull z)
  have n1 := n false false
  have n2 := n true false
  have n3 := n false true
  have n4 := n true true
  rw [show 64 / (C₀ * Φ ζ₀) = 64 * (1 / (C₀ * Φ ζ₀)) by ring]
  cases j <;> cases h <;> linarith

/-- A periodic property that holds almost everywhere in the box holds almost everywhere in the slab. -/
lemma ae_slab_of_box {f : (Fin 2 → ℝ) → ℝ} (hf : Periodic (d := 1) f) {c : ℝ}
    (h : ∀ᵐ z ∂(volume.restrict (box 1)), c ≤ f z) : ∀ᵐ z ∂(volume.restrict (slab 1)), c ≤ f z := by
  have h1 : ∀ᵐ z : Fin 2 → ℝ, z ∈ box 1 → c ≤ f z := (ae_restrict_iff' measurableSet_box).1 h
  have h2 : ∀ᵐ z : Fin 2 → ℝ, ∀ k : ℤ, z + shift (d := 1) (fun _ => k) ∈ box 1 →
      c ≤ f (z + shift (d := 1) (fun _ => k)) := by
    rw [ae_all_iff]; intro k
    exact (measurePreserving_add_right volume (shift (d := 1) fun _ => k)).quasiMeasurePreserving.ae h1
  have hms : MeasurableSet (slab 1) := measurable_pi_apply 0 measurableSet_Icc
  rw [ae_restrict_iff' hms]
  filter_upwards [h2] with z hz hs
  have e0 : (z + shift (d := 1) (fun _ => -⌊z 1⌋)) 0 = z 0 := by simp [shift]
  have e1 : (z + shift (d := 1) (fun _ => -⌊z 1⌋)) 1 = Int.fract (z 1) := by
    change z 1 + ((-⌊z 1⌋ : ℤ) : ℝ) = _
    push_cast; exact (sub_eq_add_neg _ _).symm
  have h3 := hz (-⌊z 1⌋) ⟨Fin.forall_fin_two.2 ⟨by rw [e0]; exact hs.1, by rw [e1]; exact Int.fract_nonneg _⟩,
    Fin.forall_fin_two.2 ⟨by rw [e0]; exact hs.2, by rw [e1]; exact (Int.fract_lt_one _).le⟩⟩
  rwa [hf z hs] at h3

/-- `ρ` is in `L^p` for `1 ≤ p < 2`. -/
lemma memLp_ρ {P : ℝ} (hP : 1 ≤ P) (hP2 : P < 2) :
    MemLp A₀.ρ (ENNReal.ofReal P) (volume.restrict (box 1)) := by
  have hP0 : 0 < P := by linarith
  set a := (2 - P) / (2 * P) with ha
  have ha0 : 0 < a := by have : 0 < 2 - P := by linarith
                         positivity
  have e1 : a * P = (2 - P) / 2 := by rw [ha]; field_simp
  obtain ⟨C, hC, hb⟩ := dens_upper ha0
  have hQ := memLp_Qw hP0 ha0.le (by linarith [e1, add_mul 1 a P]) (by linarith)
  have hF : MemLp (fun z => C * 64 * (Qw a ((cell false false).toNull z) + Qw a ((cell true false).toNull z) +
      (Qw a ((cell false true).toNull z) + Qw a ((cell true true).toNull z))))
      (ENNReal.ofReal P) (volume.restrict (box 1)) := by
    have h1 := fun j h => (memLp_toNull hP0 (measurable_Qw a) hQ (cell j h)).restrict (box 1)
    exact (((h1 _ _).add (h1 _ _)).add ((h1 _ _).add (h1 _ _))).const_mul (C * 64)
  refine hF.mono A₀.measurable_ρ.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae ae_cells, ae_restrict_mem measurableSet_box] with z h1 h3
  have h6 : ∀ j h, A₀.densK ((cell j h).toNull z) ≤ C * Qw a ((cell j h).toNull z) := fun j h => by
    by_cases h4 : (cell j h).toNull z ∈ K
    · have : A₀.densK ((cell j h).toNull z) = dens ((cell j h).toNull z) := indicator_of_mem h4 _
      rw [this]; exact hb _ (h1 j h h4)
    · have : A₀.densK ((cell j h).toNull z) = 0 := indicator_of_notMem h4 _
      rw [this]; exact mul_nonneg hC.le (Qw_nonneg _ _)
  have n := fun j h => Qw_nonneg a ((cell j h).toNull z)
  have n' : 0 ≤ Qw a ((cell false false).toNull z) + Qw a ((cell true false).toNull z) +
      (Qw a ((cell false true).toNull z) + Qw a ((cell true true).toNull z)) :=
    add_nonneg (add_nonneg (n _ _) (n _ _)) (add_nonneg (n _ _) (n _ _))
  rw [Real.norm_of_nonneg (A₀.ρ_nonneg z), Real.norm_of_nonneg (by positivity),
    ← indicator_of_mem h3 A₀.ρ, A₀.indicator_ρ]
  linarith [h6 false false, h6 true false, h6 false true, h6 true true]

/-! ## The differential of the time -/

/-- At almost every point, `u` is differentiable, with an explicit bound of its differential. -/
lemma grad_bound {a : ℝ} (ha : 0 < a) : ∃ C, 0 < C ∧ ∀ z : Fin 2 → ℝ, ∀ j h,
    (cell j h).toNull z ∈ Reg lab → DifferentiableAt ℝ A₀.u z ∧
      Sobolev.normGrad (d := 1) A₀.u z ≤ C * Q a ((cell j h).toNull z) := by
  obtain ⟨C, hC, hb⟩ := low_deriv ha
  refine ⟨32 * C, by positivity, fun z j h hz => ?_⟩
  obtain ⟨Lp, Lb, hL, l1, l2⟩ := hb _ hz
  have hQ := Q_nonneg a ((cell j h).toNull z)
  constructor
  · have hev : A₀.u =ᶠ[𝓝 z] fun z => (cell j h).c₀ + (cell j h).κ * A₀.low ((cell j h).toNull z) :=
      mem_of_superset ((isOpen_K.preimage (cell j h).continuous_toNull).mem_nhds hz.1)
        fun w hw => (A₀.u_cell j h hw).2
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have h1 : DifferentiableAt ℝ (cell j h).toNull z := by unfold Cell.toNull; fun_prop
    exact ((hL.differentiableAt.comp z h1).const_mul _).const_add _
  · rw [Sobolev.normGrad, A₀.grad_u_cell j h hz.1 hL]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e : ‖(WithLp.toLp 2 fun _ => 8 * ((cell j h).κ * (cell j h).e) * (Lp + Lb) :
        EuclideanSpace ℝ (Fin 1))‖ ^ 2 = (8 * (Lp + Lb)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, Real.norm_eq_abs,
        sq_abs]
      linear_combination (64 * (Lp + Lb) ^ 2) * ((cell j h).κ_sq * ((cell j h).e * (cell j h).e) +
        (cell j h).e_sq)
    rw [e]
    have k1 := abs_le.1 l1
    have k2 := abs_le.1 l2
    have k3 : Lp ^ 2 ≤ (C * Q a ((cell j h).toNull z)) ^ 2 := sq_le_sq' k1.1 k1.2
    have k4 : Lb ^ 2 ≤ (C * Q a ((cell j h).toNull z)) ^ 2 := sq_le_sq' k2.1 k2.2
    nlinarith

/-- The differential of `u` is in `L^r` of the box for every finite `r`. -/
lemma memLp_grad {r : ℝ} (hr : 1 ≤ r) :
    MemLp (Sobolev.normGrad (d := 1) A₀.u) (ENNReal.ofReal r) (volume.restrict (box 1)) := by
  have hr0 : 0 < r := by linarith
  have ha0 : 0 < 1 / (2 * r) := by positivity
  obtain ⟨C, hC, hb⟩ := grad_bound ha0
  have hQ := memLp_Q (a := 1 / (2 * r)) hr0 (by
    rw [show 1 / (2 * r) * r = 1 / 2 by field_simp]; norm_num)
  set a := 1 / (2 * r)
  have hF : MemLp (fun z => C * (Q a ((cell false false).toNull z) + Q a ((cell true false).toNull z) +
      (Q a ((cell false true).toNull z) + Q a ((cell true true).toNull z))))
      (ENNReal.ofReal r) (volume.restrict (box 1)) := by
    have h1 := fun j h => (memLp_toNull hr0 (measurable_Q a) hQ (cell j h)).restrict (box 1)
    exact (((h1 _ _).add (h1 _ _)).add ((h1 _ _).add (h1 _ _))).const_mul C
  have hm : AEStronglyMeasurable (Sobolev.normGrad (d := 1) A₀.u) (volume.restrict (box 1)) := by
    have h1 : Measurable fun x => √((A₀.du x).1 ^ 2 + ‖(A₀.du x).2‖ ^ 2) :=
      ((A₀.measurable_du.fst.pow_const 2).add (A₀.measurable_du.snd.norm.pow_const 2)).sqrt
    refine h1.aestronglyMeasurable.congr ?_
    filter_upwards [ae_box_interior (d := 1)] with x hx
    rw [Half.du, indicator_of_mem (show x ∈ openSlab 1 from hx.2)]; rfl
  refine hF.mono hm ?_
  filter_upwards [ae_restrict_of_ae ae_cells, ae_exists_cell] with z h1 h2
  obtain ⟨j, h, h4⟩ := h2
  have h5 := (hb z j h (h1 j h h4)).2
  have n := fun j h => Q_nonneg a ((cell j h).toNull z)
  have n1 := n false false
  have n2 := n true false
  have n3 := n false true
  have n4 := n true true
  rw [Real.norm_of_nonneg (show 0 ≤ Sobolev.normGrad (d := 1) A₀.u z from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  cases j <;> cases h <;> linarith

end EntropicTime.WeakFail.Low
