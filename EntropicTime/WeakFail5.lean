module

public import Mathlib
public import EntropicTime.WeakFail4

/-!
# The weak Euler-Lagrange equation can fail (Theorem 10.1): `ρ` is foliated by the trajectories of `A (du)`
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.WeakFail

lemma isOpen_K : IsOpen K := by
  simp only [K, ofPred_and]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

lemma toNull_ff (z : Fin 2 → ℝ) :
    (cell false false).toNull z = (2 - 8 * z 0 + 8 * z 1, -2 + 8 * z 0 + 8 * z 1) := by
  simp [Cell.toNull, cell]
lemma toNull_tf (z : Fin 2 → ℝ) :
    (cell true false).toNull z = (-2 + 8 * z 0 - 8 * z 1, 10 - 8 * z 0 - 8 * z 1) := by
  simp only [Cell.toNull, cell]; ext <;> simp only <;> ring
lemma toNull_ft (z : Fin 2 → ℝ) :
    (cell false true).toNull z = (10 - 8 * z 0 - 8 * z 1, 6 + 8 * z 0 - 8 * z 1) := by
  simp only [Cell.toNull, cell]; ext <;> simp only <;> ring
lemma toNull_tt (z : Fin 2 → ℝ) :
    (cell true true).toNull z = (-10 + 8 * z 0 + 8 * z 1, 2 - 8 * z 0 + 8 * z 1) := by
  simp only [Cell.toNull, cell]; ext <;> simp only <;> ring

lemma u_lower {z : Fin 2 → ℝ} (h : 0 ≤ nullP z) : u z = low (nullP z, nullB z) := by
  rw [u, Mfun_of_nonpos (show -nullP z ≤ 0 by linarith), low, add_zero]
lemma u_upper {z : Fin 2 → ℝ} (h : nullP z ≤ 0) : u z = 1 - low (-nullP z, 8 - nullB z) := by
  rw [u, Mfun_of_nonpos h, low]; ring

/-- In the image of the half-cell by a symmetry, `u` is given by `low`. -/
lemma u_cell (j h : Bool) {z : Fin 2 → ℝ} (hz : (cell j h).toNull z ∈ K) :
    z 0 ∈ Ioo (0 : ℝ) 1 ∧
      u z = (cell j h).c₀ + (cell j h).κ * low ((cell j h).toNull z) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  cases j <;> cases h
  · rw [toNull_ff] at *
    simp only at h1 h2 h3 h4
    have hd : dist0 (z 1) = z 1 := dist0_of_le_half (by linarith) (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [u_lower (by unfold nullP; linarith), nullP, nullB, hd]
    simp only [cell, zero_add, one_mul]
    congr 2; ring
  · rw [toNull_ft] at *
    simp only at h1 h2 h3 h4
    have hd : dist0 (z 1) = 1 - z 1 := dist0_of_half_le (by linarith) (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [u_lower (by unfold nullP; linarith), nullP, nullB, hd]
    simp only [cell, zero_add, one_mul]
    congr 2 <;> ring
  · rw [toNull_tf] at *
    simp only at h1 h2 h3 h4
    have hd : dist0 (z 1) = z 1 := dist0_of_le_half (by linarith) (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [u_upper (by unfold nullP; linarith), nullP, nullB, hd]
    simp only [cell, neg_one_mul, ← sub_eq_add_neg]
    congr 3 <;> ring
  · rw [toNull_tt] at *
    simp only at h1 h2 h3 h4
    have hd : dist0 (z 1) = 1 - z 1 := dist0_of_half_le (by linarith) (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [u_upper (by unfold nullP; linarith), nullP, nullB, hd]
    simp only [cell, neg_one_mul, ← sub_eq_add_neg]
    congr 3 <;> ring

/-- The differential of `u` in a cell. -/
lemma grad_u_cell (j h : Bool) {z : Fin 2 → ℝ} {Lp Lb : ℝ} (hz : (cell j h).toNull z ∈ K)
    (hL : HasFDerivAt low (Lp • ContinuousLinearMap.fst ℝ ℝ ℝ + Lb • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((cell j h).toNull z)) :
    grad (d := 1) u z = (8 * (Lb - Lp),
      WithLp.toLp 2 fun _ => 8 * ((cell j h).κ * (cell j h).e) * (Lp + Lb)) := by
  have hz0 := (u_cell j h hz).1
  have hev : u =ᶠ[𝓝 z] fun z => (cell j h).c₀ + (cell j h).κ * low ((cell j h).toNull z) :=
    mem_of_superset ((isOpen_K.preimage (cell j h).continuous_toNull).mem_nhds hz)
      fun w hw => (u_cell j h hw).2
  generalize cell j h = C at *
  have p0 : HasFDerivAt (fun z : Fin 2 → ℝ => z 0) (ContinuousLinearMap.proj (R := ℝ) 0) z :=
    hasFDerivAt_apply (𝕜 := ℝ) 0 z
  have p1 : HasFDerivAt (fun z : Fin 2 → ℝ => z 1) (ContinuousLinearMap.proj (R := ℝ) 1) z :=
    hasFDerivAt_apply (𝕜 := ℝ) 1 z
  have a := ((p0.const_mul C.κ).const_add C.c₀).const_mul 8
  have b := ((p1.const_mul C.e).const_add C.e₀).const_mul 8
  have hN := (((a.const_sub 2).add b)).prodMk ((a.const_add (-2)).add b)
  have hu := (((hL.comp z hN).const_mul C.κ).const_add C.c₀).congr_of_eventuallyEq hev
  have hk := C.κ_sq
  unfold grad
  rw [fderivWithin_of_mem_nhds (slab_mem_nhds (d := 1) hz0), hu.fderiv]
  refine Prod.ext ?_ ?_
  · simp
    linear_combination (8 * (Lb - Lp)) * hk
  · simp only
    congr 1
    funext i
    have hi : i.succ = (1 : Fin 2) := by fin_cases i; rfl
    rw [hi]
    simp
    ring

/-- The vector `A (du)` in a cell. -/
lemma A_grad_u {κe Lp Lb : ℝ} (hκe : κe = 1 ∨ κe = -1) (h1 : Lp < 0) (h2 : 0 < Lb)
    {G₀ : ℝ × EuclideanSpace ℝ (Fin 1)}
    (hG : G₀ = (8 * (Lb - Lp), WithLp.toLp 2 fun _ => 8 * κe * (Lp + Lb))) :
    Timelike G₀ ∧ q G₀ = 256 * (-Lp * Lb) ∧
      unsplit (A G₀) = ![(1 / Lb - 1 / Lp) / 32, κe * (1 / Lp + 1 / Lb) / 32] := by
  have hn : ‖G₀.2‖ = |8 * κe * (Lp + Lb)| := by
    rw [hG]; simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hκ2 : κe ^ 2 = 1 := by rcases hκe with h | h <;> rw [h] <;> norm_num
  have hq : q G₀ = 256 * (-Lp * Lb) := by
    rw [q, hn, sq_abs, hG]; simp only; linear_combination (-64 * (Lp + Lb) ^ 2) * hκ2
  refine ⟨?_, hq, ?_⟩
  · rw [Timelike, hn, hG, abs_lt]
    simp only
    rcases hκe with h | h <;> rw [h] <;> constructor <;> linarith
  · have h3 : q G₀ ≠ 0 := by rw [hq]; nlinarith [mul_pos (neg_pos.2 h1) h2]
    have h1' := h1.ne
    have h2' := h2.ne'
    funext i
    fin_cases i
    · simp only [A, hq]
      simp [unsplit, sharp, hG]
      field_simp
      ring
    · simp only [A, hq]
      rw [hG]
      change ((256 * (-Lp * Lb))⁻¹ * -(8 * κe * (Lp + Lb))) = κe * (1 / Lp + 1 / Lb) / 32
      field_simp
      ring

/-- The curves of the foliation in one cell. -/
noncomputable def arc (j h : Bool) (ω s : ℝ) : Fin 2 → ℝ :=
  (cell j h).pt (traj ((cell j h).c₀ + (cell j h).κ * ω) ((cell j h).c₀ + (cell j h).κ * s))

lemma arc_false (h : Bool) (ω s : ℝ) : arc false h ω s = (cell false h).pt (traj ω s) := by
  cases h <;> simp [arc, cell]
lemma arc_true (h : Bool) (ω s : ℝ) :
    arc true h ω s = (cell true h).pt (traj (1 - ω) (1 - s)) := by
  cases h <;> simp [arc, cell, sub_eq_add_neg]

/-- What is needed of a curve of the foliation at almost every time. -/
lemma arc_ode (j h : Bool) {ω s : ℝ}
    (hS : ((cell j h).c₀ + (cell j h).κ * ω, (cell j h).c₀ + (cell j h).κ * s) ∈ S)
    (hc : CharAt ((cell j h).c₀ + (cell j h).κ * ω) ((cell j h).c₀ + (cell j h).κ * s)) :
    HasDerivAt (fun s => arc j h ω s) (unsplit (A (grad (d := 1) u (arc j h ω s)))) s ∧
      Timelike (grad (d := 1) u (arc j h ω s)) ∧ u (arc j h ω s) = s ∧
      256 * (Real.exp (-20) * (1 - 2 * ((cell j h).c₀ + (cell j h).κ * s)) ^ 2) ≤
        q (grad (d := 1) u (arc j h ω s)) ∧
      q (grad (d := 1) u (arc j h ω s)) ≤ 256 * Real.exp 20 := by
  obtain ⟨Lp, Lb, p', b', hL, hp, hb, e1, e2, l1, l2, q1, q2, hlow⟩ := hc
  have hK := traj_mem_K hS
  have hK' : (cell j h).toNull (arc j h ω s) ∈ K := by rw [arc, Cell.toNull_pt]; exact hK
  have hg := grad_u_cell j h hK' (by rw [arc, Cell.toNull_pt]; exact hL)
  have hu := (u_cell j h hK').2
  have hcc : (cell j h).c₀ + (cell j h).κ * (cell j h).c₀ = 0 := by
    cases j <;> cases h <;> simp [cell]
  rw [arc, Cell.toNull_pt, hlow, ← arc] at hu
  have hκe : (cell j h).κ * (cell j h).e = 1 ∨ (cell j h).κ * (cell j h).e = -1 := by
    rcases (cell j h).hκ with h1 | h1 <;> rcases (cell j h).he with h2 | h2 <;> rw [h1, h2] <;>
      norm_num
  obtain ⟨t1, t2, t3⟩ := A_grad_u hκe l1 l2 hg
  refine ⟨?_, t1, ?_, by rw [t2]; linarith, by rw [t2]; linarith⟩
  · rw [t3]
    unfold arc
    generalize cell j h = C at *
    have hk := C.κ_sq
    have hs : HasDerivAt (fun s : ℝ => C.c₀ + C.κ * s) C.κ s := by
      simpa using ((hasDerivAt_id s).const_mul C.κ).const_add C.c₀
    have hp2 : HasDerivAt (fun s => (traj (C.c₀ + C.κ * ω) (C.c₀ + C.κ * s)).1) (p' * C.κ) s :=
      HasDerivAt.comp (h₂ := fun r => (traj (C.c₀ + C.κ * ω) r).1) s hp hs
    have hb2 : HasDerivAt (fun s => (traj (C.c₀ + C.κ * ω) (C.c₀ + C.κ * s)).2) (b' * C.κ) s :=
      HasDerivAt.comp (h₂ := fun r => (traj (C.c₀ + C.κ * ω) r).2) s hb hs
    have ep : p' = 1 / 2 * (1 / Lp) := by field_simp [l1.ne]; linarith
    have eb : b' = 1 / 2 * (1 / Lb) := by field_simp [l2.ne']; linarith
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have := ((((hp2.const_sub 4).add hb2).div_const 16).sub_const C.c₀).const_mul C.κ
      refine (this.congr_deriv ?_)
      rw [ep, eb]
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      linear_combination ((1 / Lb - 1 / Lp) / 32) * hk
    · have := (((hp2.add hb2).div_const 16).sub_const C.e₀).const_mul C.e
      refine (this.congr_deriv ?_)
      rw [ep, eb]
      simp only [Fin.mk_one, Matrix.cons_val_one]
      simp only [Matrix.cons_val_fin_one]
      ring
  · rw [hu]
    linear_combination hcc + s * (cell j h).κ_sq

/-! ## The foliation -/

/-- The trajectories: `Γ ((ω, h), s)`, with the label `ω ∈ (0, 1)`, the half `h` of the circle and the time
`s ∈ (0, 1)`, which is the value of `u`. -/
noncomputable def Γ (z : (ℝ × Bool) × ℝ) : Fin 2 → ℝ :=
  if z.2 ≤ 1 / 2 then arc false z.1.2 z.1.1 z.2 else arc true z.1.2 z.1.1 z.2

/-- The probability on the labels. -/
noncomputable def α : Measure (ℝ × Bool) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).prod ((1 / 2 : ℝ≥0∞) • Measure.count)

lemma measurable_arc (j h : Bool) : Measurable fun w : ℝ × ℝ => arc j h w.1 w.2 :=
  (cell j h).continuous_pt.measurable.comp (measurable_traj.comp (f := fun w : ℝ × ℝ =>
    ((cell j h).c₀ + (cell j h).κ * w.1, (cell j h).c₀ + (cell j h).κ * w.2)) (by fun_prop))

lemma measurable_arc' (j : Bool) : Measurable fun z : (ℝ × Bool) × ℝ => arc j z.1.2 z.1.1 z.2 := by
  have : (fun z : (ℝ × Bool) × ℝ => arc j z.1.2 z.1.1 z.2) =
      fun z => if z.1.2 = true then arc j true z.1.1 z.2 else arc j false z.1.1 z.2 := by
    funext z
    rcases h : z.1.2 <;> simp
  rw [this]
  refine Measurable.ite ((measurableSet_singleton true).preimage (measurable_snd.comp measurable_fst))
    ((measurable_arc j true).comp (f := fun z : (ℝ × Bool) × ℝ => (z.1.1, z.2)) (by fun_prop))
    ((measurable_arc j false).comp (f := fun z : (ℝ × Bool) × ℝ => (z.1.1, z.2)) (by fun_prop))

lemma measurable_Γ : Measurable Γ :=
  Measurable.ite (measurableSet_le measurable_snd measurable_const) (measurable_arc' false)
    (measurable_arc' true)

instance : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • (Measure.count : Measure Bool)) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.count_univ]
  simp [ENNReal.inv_mul_cancel]

instance : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

instance : IsProbabilityMeasure α := by unfold α; infer_instance

lemma setLIntegral_reflect (F : ℝ → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ x in Ioo (1 - b) (1 - a), F (1 - x) = ∫⁻ x in Ioo a b, F x := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_left_eq_self _ (1 : ℝ)]
  congr 1; funext x
  by_cases h : x ∈ Ioo a b
  · have h2 : 1 - x ∈ Ioo (1 - b) (1 - a) := ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [indicator_of_mem h, indicator_of_mem h2, sub_sub_cancel]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h
      ⟨by linarith [h'.2], by linarith [h'.1]⟩]

lemma lintegral_S {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w in S, F w = ∫⁻ ω in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo (0 : ℝ) (1 / 2), F (ω, s) := by
  rw [S, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hF.aemeasurable]

/-- The image of the measure `dω ds` by the curves of one cell. -/
lemma lintegral_cell (j h : Bool) {F : (Fin 2 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w in S, F ((cell j h).pt (traj w.1 w.2)) =
      128 * ∫⁻ z, ENNReal.ofReal (densK ((cell j h).toNull z)) * F z := by
  have hm : Measurable fun w => ENNReal.ofReal (densK w) * F ((cell j h).pt w) :=
    measurable_densK.ennreal_ofReal.mul (hF.comp (cell j h).continuous_pt.measurable)
  rw [lintegral_traj (fun w => F ((cell j h).pt w)), ← lintegral_indicator measurableSet_K]
  have : K.indicator (fun w => ENNReal.ofReal (dens w) * F ((cell j h).pt w)) =
      fun w => ENNReal.ofReal (densK w) * F ((cell j h).pt w) := by
    funext w
    by_cases hw : w ∈ K
    · rw [indicator_of_mem hw, densK, indicator_of_mem hw]
    · rw [indicator_of_notMem hw, densK, indicator_of_notMem hw]; simp
  rw [this, (cell j h).lintegral_toNull hm]
  simp only [Cell.pt_toNull]

/-- **The foliation carries the product measure to `ρ dt dx`.** -/
lemma map_Γ : Measure.map Γ (α.prod (volume.restrict (Ioo (0 : ℝ) 1))) = mass (d := 1) ρ := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFΓ : Measurable fun z => F (Γ z) := hF.comp measurable_Γ
  rw [lintegral_map hF measurable_Γ, lintegral_prod _ hFΓ.aemeasurable]
  have hin : Measurable fun w : ℝ × Bool => ∫⁻ s in Ioo (0 : ℝ) 1, F (Γ (w, s)) :=
    hFΓ.lintegral_prod_right'
  rw [α, lintegral_prod _ hin.aemeasurable]
  -- the two halves of the time
  have hsplit : ∀ (h : Bool) (ω : ℝ), ∫⁻ s in Ioo (0 : ℝ) 1, F (Γ ((ω, h), s)) =
      (∫⁻ s in Ioo (0 : ℝ) (1 / 2), F ((cell false h).pt (traj ω s))) +
        ∫⁻ s in Ioo (0 : ℝ) (1 / 2), F ((cell true h).pt (traj (1 - ω) s)) := by
    intro h ω
    have h1 : Ioo (0 : ℝ) 1 = Ioc 0 (1 / 2) ∪ Ioo (1 / 2) 1 :=
      (Ioc_union_Ioo_eq_Ioo (by norm_num) (by norm_num)).symm
    rw [h1, lintegral_union measurableSet_Ioo (by
      rw [Set.disjoint_left]; rintro x ⟨_, h2⟩ ⟨h3, _⟩; linarith)]
    congr 1
    · rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      simp only [Γ, ite_eq_left hs.2.le, arc_false]
    · rw [← setLIntegral_reflect (fun s => F ((cell true h).pt (traj (1 - ω) s)))]
      norm_num only
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      simp only [Γ, ite_eq_right (not_le.2 (show 1 / 2 < s by linarith [hs.1])), arc_true]
  have hhalf : ∀ h : Bool, ∫⁻ ω in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo (0 : ℝ) 1, F (Γ ((ω, h), s)) =
      128 * ∫⁻ z, ENNReal.ofReal (densK ((cell false h).toNull z)
        + densK ((cell true h).toNull z)) * F z := by
    intro h
    have hm : ∀ j, Measurable fun w : ℝ × ℝ => F ((cell j h).pt (traj w.1 w.2)) := fun j =>
      hF.comp ((cell j h).continuous_pt.measurable.comp measurable_traj)
    have hm1 : Measurable fun ω : ℝ => ∫⁻ s in Ioo (0 : ℝ) (1 / 2), F ((cell false h).pt (traj ω s)) :=
      (hm false).lintegral_prod_right'
    have hr := setLIntegral_reflect (fun ω => ∫⁻ s in Ioo (0 : ℝ) (1 / 2),
      F ((cell true h).pt (traj ω s))) 0 1
    norm_num only at hr
    simp_rw [hsplit h]
    rw [lintegral_add_left hm1, hr, ← lintegral_S (hm false), ← lintegral_S (hm true),
      lintegral_cell false h hF, lintegral_cell true h hF, ← mul_add, ← lintegral_add_left]
    · congr 2; funext z
      rw [ENNReal.ofReal_add (densK_nonneg _) (densK_nonneg _), add_mul]
    · exact ((measurable_densK.comp (cell false h).continuous_toNull.measurable).ennreal_ofReal).mul hF
  have hsum : ∀ ω : ℝ, ∫⁻ h : Bool, (∫⁻ s in Ioo (0 : ℝ) 1, F (Γ ((ω, h), s)))
      ∂((1 / 2 : ℝ≥0∞) • (Measure.count : Measure Bool)) =
      (1 / 2 : ℝ≥0∞) * ((∫⁻ s in Ioo (0 : ℝ) 1, F (Γ ((ω, false), s))) +
        ∫⁻ s in Ioo (0 : ℝ) 1, F (Γ ((ω, true), s))) := by
    intro ω
    rw [lintegral_smul_measure, lintegral_count, tsum_fintype, Fintype.sum_bool, smul_eq_mul, add_comm]
  simp_rw [hsum]
  have hmh : ∀ h : Bool, Measurable fun ω : ℝ => ∫⁻ s in Ioo (0 : ℝ) 1, F (Γ ((ω, h), s)) := fun h =>
    hin.comp (f := fun ω : ℝ => (ω, h)) (by fun_prop)
  have hm2 : Measurable fun ω : ℝ => (∫⁻ s in Ioo (0 : ℝ) 1, F (Γ ((ω, false), s))) +
      ∫⁻ s in Ioo (0 : ℝ) 1, F (Γ ((ω, true), s)) := (hmh false).add (hmh true)
  rw [lintegral_const_mul _ hm2, lintegral_add_left (hmh false), hhalf, hhalf,
    mass, lintegral_withDensity_eq_lintegral_mul _ measurable_ρ.ennreal_ofReal hF,
    ← lintegral_indicator measurableSet_box]
  have hd : ∀ j h, Measurable fun z => densK ((cell j h).toNull z) := fun j h =>
    measurable_densK.comp (cell j h).continuous_toNull.measurable
  have hd2 : ∀ h, Measurable fun z => ENNReal.ofReal (densK ((cell false h).toNull z) +
      densK ((cell true h).toNull z)) * F z := fun h =>
    ((hd false h).add (hd true h)).ennreal_ofReal.mul hF
  have hd3 : Measurable fun z => ENNReal.ofReal (densK ((cell false false).toNull z) +
      densK ((cell true false).toNull z)) * F z + ENNReal.ofReal (densK ((cell false true).toNull z) +
      densK ((cell true true).toNull z)) * F z := (hd2 false).add (hd2 true)
  rw [← mul_add, ← mul_assoc, ← lintegral_add_left (hd2 false), ← lintegral_const_mul _ hd3]
  · refine lintegral_congr fun z => ?_
    have hi := indicator_ρ z
    have hc : (1 / 2 : ℝ≥0∞) * 128 = ENNReal.ofReal 64 := by
      rw [show (64 : ℝ) = 1 / 2 * 128 by norm_num, ENNReal.ofReal_mul (by norm_num)]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    have h1 : (box 1).indicator ((fun x => ENNReal.ofReal (ρ x)) * F) z =
        ENNReal.ofReal ((box 1).indicator ρ z) * F z := by
      by_cases hz : z ∈ box 1
      · rw [indicator_of_mem hz, indicator_of_mem hz]; rfl
      · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
    have n := fun j h => densK_nonneg ((cell j h).toNull z)
    rw [h1, hi, hc, ENNReal.ofReal_mul (by norm_num), ← add_mul, ← ENNReal.ofReal_add
      (add_nonneg (n _ _) (n _ _)) (add_nonneg (n _ _) (n _ _)), mul_assoc]

end EntropicTime.WeakFail
