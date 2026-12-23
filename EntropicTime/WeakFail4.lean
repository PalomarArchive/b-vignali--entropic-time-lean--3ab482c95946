module

public import Mathlib
public import EntropicTime.WeakFail3

/-!
# The weak Euler-Lagrange equation can fail (Theorem 10.1): the foliation

The trajectories below the front are copied by the symmetries of the example (reflection `x ↦ 1 - x`, and the
point reflection `(t, y) ↦ (1 - t, 1/2 - y)` that exchanges `u` and `1 - u`). The result `Γ` is a foliation of
the density `ρ` by trajectories of `A (du)`; those with label in `(1/3, 2/3)` jump from `P` to `Q`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.WeakFail

/-! ## More on the trajectories below the front -/

lemma traj_mem_K {ω s : ℝ} (h : (ω, s) ∈ S) : traj ω s ∈ K := by
  rw [S_eq] at h
  rw [K_eq]
  rcases h with h | h | h
  · have := traj_of_S1 h
    simp only at this
    rw [this]; exact Or.inl (sector1_right h).1
  · have := traj_of_S2 h
    simp only at this
    rw [this]; exact Or.inr (Or.inl (sector2_right h).1)
  · have := traj_of_S3 h
    simp only at this
    rw [this]; exact Or.inr (Or.inr (sector3_right h).1)

lemma continuous_traj (ω : ℝ) : Continuous (traj ω) := by
  have hG := continuous_G
  have hH := continuous_H
  have hr := continuous_rt
  have h3 : Continuous (traj3 ω) := by unfold traj3; fun_prop
  have h2 : Continuous (traj2 (18 * ω - 12)) := by unfold traj2; fun_prop
  have h1 : Continuous (traj1 (18 * ω - 12)) := by unfold traj1; fun_prop
  unfold traj
  split_ifs with h
  · exact h3
  · refine Continuous.if_le h2 h1 continuous_const (by fun_prop) fun s hs => ?_
    have h0 : 0 < 18 * ω - 12 := by linarith
    have hg := G_pos h0
    rw [traj1, traj2, ← hs, Real.sqrt_mul_self hg.le, div_self hg.ne', Real.sqrt_one, mul_one,
      H_exp (by norm_num)]
    ext
    · simp
    · norm_num

lemma measurable_traj : Measurable fun w : ℝ × ℝ => traj w.1 w.2 := by
  have hG := continuous_G.measurable
  have hH := continuous_H.measurable
  have hr := continuous_rt.measurable
  have hs := Real.continuous_sqrt.measurable
  have he := Real.measurable_exp
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_
    (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) ?_ ?_)
  · unfold traj3; fun_prop
  · unfold traj2; fun_prop
  · unfold traj1
    refine Measurable.prodMk (hH.comp (measurable_const.mul (hs.comp ?_)))
      (measurable_const.sub (hH.comp (measurable_const.mul (hs.comp ?_)))) <;> fun_prop

lemma traj_half {ω : ℝ} : traj ω (1 / 2) = if ω ≤ 2 / 3 then (0, 0) else (0, 8) := by
  unfold traj
  split_ifs with h h'
  · rw [traj3, rt_half]; simp [H_zero]
  · rw [rt_half] at h'; linarith
  · rw [traj1, rt_half]; simp [H_zero, G_zero]

lemma traj_zero {ω : ℝ} (h0 : 0 < ω) (h1 : ω < 1) : (traj ω 0).1 - (traj ω 0).2 = 4 := by
  unfold traj
  split_ifs with h h'
  · simp only [traj3, rt_zero, mul_one]
    rw [H_exp (by linarith), H_exp (by linarith)]; ring
  · rw [rt_zero] at h'
    simp only [traj2, rt_zero]
    rw [G_of_ge (by linarith), ← Real.exp_add, H_exp (by linarith)]; ring
  · rw [rt_zero] at h'
    rw [traj1_eq (by linarith) (by norm_num), rt_zero]
    simp only
    rw [lG_of_ge (by linarith), lG_of_ge (by linarith), H_exp (by linarith), H_exp (by linarith)]
    ring

lemma traj2_mono {η s s' : ℝ} (h : s ≤ s') : (traj2 η s').1 ≤ (traj2 η s).1 ∧
    (traj2 η s).2 ≤ (traj2 η s').2 := by
  have h1 := rt_anti h
  refine ⟨H_strictMono.monotone (mul_le_mul_of_nonneg_left (G_strictMono.monotone (by linarith))
    (Real.exp_pos _).le), ?_⟩
  simp only [traj2]; linarith

lemma traj1_mono {η s s' : ℝ} (hη : 0 < η) (h : s ≤ s') : (traj1 η s').1 ≤ (traj1 η s).1 ∧
    (traj1 η s).2 ≤ (traj1 η s').2 := by
  have h1 := rt_anti h
  have h2 := G_pos hη
  have h3 := G_strictMono.monotone (show 2 * rt s' ≤ 2 * rt s by linarith)
  constructor
  · refine H_strictMono.monotone (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
      (Real.exp_pos _).le)
    exact mul_le_mul_of_nonneg_right h3 h2.le
  · refine sub_le_sub_left (H_strictMono.monotone (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
      (Real.exp_pos _).le)) _
    exact div_le_div_of_nonneg_right h3 h2.le

lemma traj_mono (ω : ℝ) {s s' : ℝ} (h : s ≤ s') : (traj ω s').1 ≤ (traj ω s).1 ∧
    (traj ω s).2 ≤ (traj ω s').2 := by
  have h1 := rt_anti h
  unfold traj
  split_ifs with h0 h2 h3 h3
  · refine ⟨H_strictMono.monotone (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le),
      neg_le_neg (H_strictMono.monotone (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le))⟩
  · exact traj2_mono h
  · linarith
  · -- comparison at the change of sector
    have hη : 0 < 18 * ω - 12 := by linarith
    have hG := G_pos hη
    have h4 := G_strictMono.monotone (show 2 * rt s' ≤ 18 * ω - 12 by linarith)
    constructor
    · refine H_strictMono.monotone (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      calc √(G (2 * rt s') * G (18 * ω - 12)) ≤ √(G (18 * ω - 12) * G (18 * ω - 12)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h4 hG.le)
        _ = G (18 * ω - 12) := Real.sqrt_mul_self hG.le
        _ ≤ _ := G_strictMono.monotone (by linarith)
    · have h5 : H (Real.exp 7 * √(G (2 * rt s') / G (18 * ω - 12))) ≤ 8 := by
        have h6 : √(G (2 * rt s') / G (18 * ω - 12)) ≤ 1 := by
          rw [Real.sqrt_le_one]; exact (div_le_one hG).2 h4
        have h7 := H_strictMono.monotone (mul_le_mul_of_nonneg_left h6 (Real.exp_pos 7).le)
        rw [mul_one, H_exp (by norm_num)] at h7
        linarith
      simp only [traj1, traj2]; linarith
  · exact traj1_mono (by linarith) h

lemma traj_bounds {ω s : ℝ} (h : s ≤ 1 / 2) : 0 ≤ (traj ω s).1 ∧ (traj ω s).2 ≤ 8 ∧
    (ω ≤ 2 / 3 → (traj ω s).2 ≤ 0) := by
  have h1 := traj_mono ω h
  rw [traj_half] at h1
  split_ifs at h1 with h2
  · exact ⟨h1.1, h1.2.trans (by norm_num), fun _ => h1.2⟩
  · exact ⟨h1.1, h1.2, fun h3 => absurd h3 h2⟩

/-! ## The four symmetric cells -/

/-- An affine symmetry of the example: `t' = c₀ + κ t`, `y = e₀ + e x`. -/
structure Cell where
  /-- sign of the time -/
  κ : ℝ
  /-- sign of the space coordinate -/
  e : ℝ
  /-- translation of the time -/
  c₀ : ℝ
  /-- translation of the space coordinate -/
  e₀ : ℝ
  hκ : κ = 1 ∨ κ = -1
  he : e = 1 ∨ e = -1

/-- The cells: `false, _` below the front, `true, _` above; `_, false` for `x < 1/2`, `_, true` for
`x > 1/2`. -/
noncomputable def cell : Bool → Bool → Cell
  | false, false => ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl⟩
  | false, true => ⟨1, -1, 0, 1, Or.inl rfl, Or.inr rfl⟩
  | true, false => ⟨-1, -1, 1, 1 / 2, Or.inr rfl, Or.inr rfl⟩
  | true, true => ⟨-1, 1, 1, -1 / 2, Or.inr rfl, Or.inl rfl⟩

/-- Null coordinates `(p, b)` of the image of `z` in the half-cell below the front. -/
noncomputable def Cell.toNull (C : Cell) (z : Fin 2 → ℝ) : ℝ × ℝ :=
  (2 - 8 * (C.c₀ + C.κ * z 0) + 8 * (C.e₀ + C.e * z 1),
    -2 + 8 * (C.c₀ + C.κ * z 0) + 8 * (C.e₀ + C.e * z 1))

/-- The inverse map of `Cell.toNull`. -/
noncomputable def Cell.pt (C : Cell) (w : ℝ × ℝ) : Fin 2 → ℝ :=
  ![C.κ * ((4 - w.1 + w.2) / 16 - C.c₀), C.e * ((w.1 + w.2) / 16 - C.e₀)]

lemma Cell.κ_sq (C : Cell) : C.κ * C.κ = 1 := by rcases C.hκ with h | h <;> rw [h] <;> norm_num
lemma Cell.e_sq (C : Cell) : C.e * C.e = 1 := by rcases C.he with h | h <;> rw [h] <;> norm_num

lemma Cell.pt_toNull (C : Cell) (z : Fin 2 → ℝ) : C.pt (C.toNull z) = z := by
  funext i
  fin_cases i
  · simp only [Cell.pt, Cell.toNull]
    simp; linear_combination (z 0) * C.κ_sq
  · simp only [Cell.pt, Cell.toNull]
    simp; linear_combination (z 1) * C.e_sq

lemma Cell.toNull_pt (C : Cell) (w : ℝ × ℝ) : C.toNull (C.pt w) = w := by
  have h1 := C.κ_sq
  have h2 := C.e_sq
  refine Prod.ext ?_ ?_
  · simp only [Cell.pt, Cell.toNull, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-8 * ((4 - w.1 + w.2) / 16 - C.c₀)) * h1 +
      8 * ((w.1 + w.2) / 16 - C.e₀) * h2
  · simp only [Cell.pt, Cell.toNull, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (8 * ((4 - w.1 + w.2) / 16 - C.c₀)) * h1 +
      8 * ((w.1 + w.2) / 16 - C.e₀) * h2

lemma Cell.continuous_pt (C : Cell) : Continuous C.pt := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [Cell.pt]; simp; fun_prop
  · simp only [Cell.pt]; simp; fun_prop

lemma Cell.continuous_toNull (C : Cell) : Continuous C.toNull := by
  unfold Cell.toNull; fun_prop

/-- Change of variables for a cell. -/
lemma Cell.lintegral_toNull (C : Cell) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w = 128 * ∫⁻ z : Fin 2 → ℝ, F (C.toNull z) := by
  let T : ℝ × ℝ → ℝ × ℝ := fun z =>
    (2 - 8 * (C.c₀ + C.κ * z.1) + 8 * (C.e₀ + C.e * z.2),
      -2 + 8 * (C.c₀ + C.κ * z.1) + 8 * (C.e₀ + C.e * z.2))
  have h0 : ∫⁻ z : Fin 2 → ℝ, F (C.toNull z) = ∫⁻ z : ℝ × ℝ, F (T z) := by
    have h := (volume_preserving_finTwoArrow ℝ).lintegral_comp (f := fun z => F (T z))
      (hF.comp (by fun_prop))
    rw [← h]; rfl
  have hT : ∀ z ∈ (univ : Set (ℝ × ℝ)), HasFDerivWithinAt T
      (mat (-(8 * C.κ)) (8 * C.e) (8 * C.κ) (8 * C.e)) univ z := by
    intro z _
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
    have a := ((h1.const_mul C.κ).const_add C.c₀).const_mul 8
    have b := ((h2.const_mul C.e).const_add C.e₀).const_mul 8
    refine HasFDerivAt.hasFDerivWithinAt (((((a.const_sub 2).add b)).prodMk
      ((a.const_add (-2)).add b)).congr_fderiv ?_)
    ext <;> simp [mat]
  have hTi : ∀ z z', T z = T z' → z = z' := by
    intro z z' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [T] at h1 h2
    refine Prod.ext ?_ ?_
    · linear_combination (-(z.1 - z'.1)) * C.κ_sq + C.κ * (h2 - h1) / 16
    · linear_combination (-(z.2 - z'.2)) * C.e_sq + C.e * (h2 + h1) / 16
  have hTs : T '' univ = univ := by
    refine eq_univ_of_forall fun w => ⟨(C.pt w 0, C.pt w 1), mem_univ _, ?_⟩
    exact C.toNull_pt w
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ hT
    (fun z _ z' _ h => hTi z z' h) F
  rw [hTs, setLIntegral_univ, setLIntegral_univ] at key
  have hdet : |(mat (-(8 * C.κ)) (8 * C.e) (8 * C.κ) (8 * C.e)).det| = 128 := by
    rw [det_mat]
    rcases C.hκ with h | h <;> rcases C.he with h' | h' <;> rw [h, h'] <;> norm_num
  have hm : Measurable fun z => F (T z) := hF.comp (by fun_prop)
  rw [key, h0, hdet, lintegral_const_mul _ hm]
  norm_num

/-! ## The density -/

/-- `dens`, extended by `0` outside the half-cell. -/
noncomputable def densK : ℝ × ℝ → ℝ := K.indicator dens

lemma measurableSet_K : MeasurableSet K := by
  rw [K_eq]; exact measurableSet_K1.union (measurableSet_K2.union measurableSet_K3)

lemma measurable_densK : Measurable densK := measurable_dens.indicator measurableSet_K
lemma densK_nonneg (w : ℝ × ℝ) : 0 ≤ densK w := indicator_nonneg (fun w _ => dens_nonneg w) w
lemma densK_le (w : ℝ × ℝ) : densK w ≤ Real.exp 14 :=
  indicator_apply_le' (fun h => dens_le h) (fun _ => (Real.exp_pos _).le)

/-- The density of the example. Below the front it is `64 dens (p, b)`, that is

* `(64/3) e⁻² G' (p) G' (-b)` in the fan at `P`,
* `(16/9) (g p - b) g' (p)` in the next sector,
* `(16/9) ζ (H ∘ exp)' (log ζ₁) (H ∘ exp)' (log η₁) (log G)' (p) (log G)' (8 - b)` in the sector at `Q`,

and it is extended by the symmetries of `u`. -/
noncomputable def ρ (z : Fin 2 → ℝ) : ℝ :=
  64 * (densK (nullP z, nullB z) + densK (-nullP z, 8 - nullB z))

lemma measurable_dist0 : Measurable dist0 := by
  have : Continuous dist0 := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h : LipschitzWith 1 dist0 := LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq] using dist0_lip x y
    exact h.continuous.continuousAt
  exact this.measurable

lemma measurable_ρ : Measurable ρ := by
  have h1 := measurable_dist0
  have h2 : Measurable nullP := by unfold nullP; fun_prop
  have h3 : Measurable nullB := by unfold nullB; fun_prop
  exact ((measurable_densK.comp (h2.prodMk h3)).add
    (measurable_densK.comp (h2.neg.prodMk (measurable_const.sub h3)))).const_mul 64

lemma ρ_nonneg (z : Fin 2 → ℝ) : 0 ≤ ρ z :=
  mul_nonneg (by norm_num) (add_nonneg (densK_nonneg _) (densK_nonneg _))

lemma ρ_le (z : Fin 2 → ℝ) : ρ z ≤ 128 * Real.exp 14 := by
  have h1 := densK_le (nullP z, nullB z)
  have h2 := densK_le (-nullP z, 8 - nullB z)
  unfold ρ; linarith

lemma ρ_periodic : Periodic (d := 1) ρ := by
  intro z _ k
  obtain ⟨h0, h1⟩ := dist0_shift z k
  simp only [ρ, nullP, nullB, h0, h1]

lemma ρ_pos {z : Fin 2 → ℝ} (h0 : z 0 ∈ Ioo (0 : ℝ) 1) (h1 : 0 < dist0 (z 1))
    (h2 : dist0 (z 1) < 1 / 2) (h3 : nullP z ≠ 0) : 0 < ρ z := by
  obtain ⟨h4, h5⟩ := h0
  have hk : ∀ w ∈ K, 0 < densK w := fun w hw => by
    rw [densK, indicator_of_mem hw]; exact dens_pos hw
  have a1 := densK_nonneg (nullP z, nullB z)
  have a2 := densK_nonneg (-nullP z, 8 - nullB z)
  rcases lt_or_gt_of_ne h3 with h | h
  · have := hk (-nullP z, 8 - nullB z) ⟨by simp only; linarith,
      by simp only [nullP, nullB]; linarith, by simp only [nullP, nullB]; linarith,
      by simp only [nullP, nullB]; linarith⟩
    unfold ρ; linarith
  · have := hk (nullP z, nullB z) ⟨h,
      by simp only [nullP, nullB]; linarith, by simp only [nullP, nullB]; linarith,
      by simp only [nullP, nullB]; linarith⟩
    unfold ρ; linarith

/-- In the box, `ρ` is the sum of the contributions of the four cells. -/
lemma indicator_ρ (z : Fin 2 → ℝ) : (box 1).indicator ρ z =
    64 * ((densK ((cell false false).toNull z) + densK ((cell true false).toNull z)) +
      (densK ((cell false true).toNull z) + densK ((cell true true).toNull z))) := by
  have hbox : z ∈ box 1 ↔ (0 ≤ z 0 ∧ z 0 ≤ 1) ∧ (0 ≤ z 1 ∧ z 1 ≤ 1) := by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1 0, h2 0⟩, h1 1, h2 1⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨Fin.forall_fin_two.2 ⟨h1, h3⟩, Fin.forall_fin_two.2 ⟨h2, h4⟩⟩
  have hz : ∀ w : ℝ × ℝ, (w ∈ K → False) → densK w = 0 := fun w h => indicator_of_notMem h _
  have e1 : (cell false false).toNull z = (2 - 8 * z 0 + 8 * z 1, -2 + 8 * z 0 + 8 * z 1) := by
    simp [Cell.toNull, cell]
  have e2 : (cell true false).toNull z = (-2 + 8 * z 0 - 8 * z 1, 10 - 8 * z 0 - 8 * z 1) := by
    simp only [Cell.toNull, cell]; ext <;> simp only <;> ring
  have e3 : (cell false true).toNull z = (10 - 8 * z 0 - 8 * z 1, 6 + 8 * z 0 - 8 * z 1) := by
    simp only [Cell.toNull, cell]; ext <;> simp only <;> ring
  have e4 : (cell true true).toNull z = (-10 + 8 * z 0 + 8 * z 1, 2 - 8 * z 0 + 8 * z 1) := by
    simp only [Cell.toNull, cell]; ext <;> simp only <;> ring
  rw [e1, e2, e3, e4]
  by_cases hb : z ∈ box 1
  · rw [indicator_of_mem hb]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hbox.1 hb
    rcases le_total (z 1) (1 / 2) with h | h
    · rw [hz (10 - 8 * z 0 - 8 * z 1, _) (by rintro ⟨_, _, h', _⟩; simp only at h'; linarith),
        hz (-10 + 8 * z 0 + 8 * z 1, _) (by rintro ⟨_, h', _, _⟩; simp only at h'; linarith),
        ρ, nullP, nullB, dist0_of_le_half h3 h]
      ring_nf
    · rw [hz (2 - 8 * z 0 + 8 * z 1, _) (by rintro ⟨_, _, h', _⟩; simp only at h'; linarith),
        hz (-2 + 8 * z 0 - 8 * z 1, _) (by rintro ⟨_, h', _, _⟩; simp only at h'; linarith),
        ρ, nullP, nullB, dist0_of_half_le h h4]
      ring_nf
  · rw [indicator_of_notMem hb]
    rw [hz (2 - 8 * z 0 + 8 * z 1, _), hz (-2 + 8 * z 0 - 8 * z 1, _),
      hz (10 - 8 * z 0 - 8 * z 1, _), hz (-10 + 8 * z 0 + 8 * z 1, _)]
    · ring
    all_goals
      rintro ⟨h1, h2, h3, h4⟩
      simp only at h1 h2 h3 h4
      exact hb (hbox.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)

end EntropicTime.WeakFail
