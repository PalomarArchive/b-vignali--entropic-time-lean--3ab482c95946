module

public import Mathlib
public import EntropicTime.ThresholdExist

/-!
# The map of the trajectories

`Γ x` is the position at time `x 0` of the trajectory which starts at `(0, x 1, …)`. It is a bijection of
the open box without the axis, with a Jacobian bounded above and below.
-/

@[expose] public section

open Real Set Filter Topology SmoothFlow
open scoped ContDiff

namespace EntropicTime.Threshold
variable {k : ℕ}

namespace Prof
variable (P : Prof k) {γ : ℝ → Sp k} {T : ℝ}

open MeasureTheory in
/-- **The integral of the divergence along the trajectories is bounded.** -/
theorem int_bound : ∃ C : ℝ, ∀ (γ : ℝ → Sp k) (T : ℝ), 0 ≤ T → Sol P.XX (Oo k) γ T → -1 ≤ P.G (γ 0) →
    P.G (γ 0) + 2 * T ≤ 1 → |∫ t in (0 : ℝ)..T, divergence P.XX (γ t)| ≤ C := by
  obtain ⟨L, W, Y, B, hC⟩ := P.exists_ctrl
  -- first part: from `v ≥ 0`
  have h1 : ∀ (γ : ℝ → Sp k) (T : ℝ), 0 ≤ T → Sol P.XX (Oo k) γ T → -1 ≤ P.G (γ 0) →
      P.G (γ 0) + 2 * T ≤ 1 → ∀ a ∈ Icc 0 T, 0 ≤ VV (γ a) →
      |∫ t in a..T, divergence P.XX (γ t)| ≤ 4 * B := by
    intro γ T hT h h0 h1 a ha hv
    rcases ha.2.eq_or_lt with e | e
    · rw [e, intervalIntegral.integral_same, abs_zero]; linarith [hC.pos]
    have hii : IntegrableOn (fun t => divergence P.XX (γ t)) (uIcc T a) := by
      rw [uIcc_of_ge ha.2]
      exact ((P.div_cont h).mono (Icc_subset_Icc ha.1 le_rfl)).integrableOn_Icc
    have hc := (intervalIntegral.continuousOn_primitive_interval hii).abs
    rw [uIcc_of_ge ha.2] at hc
    have h2 : Tendsto (fun a' => |∫ t in T..a', divergence P.XX (γ t)|) (𝓝[>] a)
        (𝓝 |∫ t in T..a, divergence P.XX (γ t)|) :=
      (hc a ⟨le_rfl, ha.2⟩).mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT e)
        fun s hs => ⟨hs.1.le, hs.2.le⟩))
    rw [intervalIntegral.integral_symm, abs_neg]
    refine le_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT e] with a' ha'
    rw [intervalIntegral.integral_symm, abs_neg]
    refine P.int_pos hC h (ha.1.trans ha'.1.le) ha'.2.le le_rfl (fun t ht => ?_) fun t ht =>
      P.abs_G h h0 h1 t ⟨ha.1.trans (ha'.1.le.trans ht.1), ht.2⟩
    exact hv.trans_lt (P.sol_V h ha.1 (ha'.1.trans_le ht.1) ht.2)
  refine ⟨8 * B, fun γ T hT h h0 h2 => ?_⟩
  have hVc : ContinuousOn (fun t => VV (γ t)) (Icc 0 T) :=
    contDiff_VV.continuous.comp_continuousOn h.cont
  obtain ⟨τ, hτ, a1, a2⟩ := exists_split (c := 0) hT hVc
  have hii : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      IntervalIntegrable (fun t => divergence P.XX (γ t)) volume a b := fun a b ha hb hab => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (P.div_cont h).mono (Icc_subset_Icc ha.1 hb.2)
  have b2 : |∫ t in τ..T, divergence P.XX (γ t)| ≤ 4 * B := by
    rcases a2 with a2 | a2
    · exact h1 γ T hT h h0 h2 τ hτ a2
    · rw [a2, intervalIntegral.integral_same, abs_zero]; linarith [hC.pos]
  have b1 : |∫ t in (0 : ℝ)..τ, divergence P.XX (γ t)| ≤ 4 * B := by
    rcases a1 with a1 | a1
    swap
    · rw [← a1, intervalIntegral.integral_same, abs_zero]; linarith [hC.pos]
    have hr := P.sol_reverse (h.mono hτ.2) hτ.1
    have hGτ := P.sol_G h hτ
    have h3 := h1 _ τ hτ.1 hr (by rw [P.G_refl, sub_zero, hGτ]; linarith [hτ.2])
      (by rw [P.G_refl, sub_zero, hGτ]; linarith [hτ.2]) 0 ⟨le_rfl, hτ.1⟩
      (by rw [VV_refl, sub_zero]; linarith)
    have e : ∫ t in (0 : ℝ)..τ, divergence P.XX (refl (γ (τ - t))) =
        -∫ t in (0 : ℝ)..τ, divergence P.XX (γ t) := by
      have : ∫ t in (0 : ℝ)..τ, divergence P.XX (refl (γ (τ - t))) =
          ∫ t in (0 : ℝ)..τ, -divergence P.XX (γ (τ - t)) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hτ.1] at ht
        exact P.div_refl (h.mem _ ⟨by linarith [ht.2], by linarith [ht.1, hτ.2]⟩)
      rw [this, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left (fun t => divergence P.XX (γ t))]
      simp
    rwa [e, abs_neg] at h3
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 τ ⟨le_rfl, hT⟩ hτ hτ.1)
    (hii τ T hτ ⟨hT, le_rfl⟩ hτ.2)]
  refine (abs_add_le _ _).trans (by linarith)

/-! ### Values of `G` -/

lemma fp_close {u v s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) : |P.fp u v s - (u + v)| ≤ 1 / 4 := by
  have hA := P.A_nonneg u v s
  have hA' := (le_abs_self _).trans (P.A_small (i := 0) (j := 0) (l := 0) (by norm_num) (by norm_num)
      (by norm_num) u v s)
  rcases hs.eq_or_lt with h | h
  · subst h
    simp [fp, S]
    rw [abs_of_nonneg (by linarith)]; linarith
  · have h1 := P.hβ_mem (al v s)
    have h2 := P.eh_mem (t := P.ta v s) (P.y_nonneg (u := u) hv h) (P.p0_mem u v s)
    have hS := S_pos hv h
    have h3 : (1 - P.β (al v s)) * S v s * P.eh (P.y u v s) (P.p0 u v s) (P.ta v s) ≤
        P.A 0 0 0 u v s / 8 := by
      have e := P.y_mul_S (u := u) hv h
      have a1 := mul_le_mul_of_nonneg_left h2.2.2 hS.le
      have a2 := mul_nonneg hS.le h2.1
      nlinarith [mul_nonneg h1.1 a2]
    have h4 : 0 ≤ (1 - P.β (al v s)) * S v s * P.eh (P.y u v s) (P.p0 u v s) (P.ta v s) :=
      mul_nonneg (mul_nonneg (by linarith [h1.2]) hS.le) h2.1
    unfold fp
    exact abs_le.2 ⟨by linarith, by linarith⟩

lemma G_close (x : Sp k) : |P.G x - (UU x + VV x)| ≤ 1 / 4 := by
  unfold G
  split_ifs with h1 h2
  · exact P.fp_close h1 (ZZ_nonneg x)
  · have := P.fp_close (u := -UU x) (v := -VV x) (by linarith) (ZZ_nonneg x)
    rw [← abs_neg]; convert this using 2; ring
  · simp

lemma uv_eq (x : Sp k) : UU x + VV x = 2 * x 0 - 1 := by unfold UU VV; ring

/-- The faces and the interior of the slab are given by the values of `G`. -/
lemma G_lt_iff (x : Sp k) : (|P.G x| < 1 ↔ x 0 ∈ Ioo (0 : ℝ) 1) ∧ (P.G x = -1 ↔ x 0 = 0) := by
  by_cases hx : x ∈ Ext k
  · rw [P.G_ext hx, uv_eq, abs_lt]
    refine ⟨⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · unfold Ext at hx
    simp only [mem_ofPred_eq, not_or, not_lt] at hx
    have h1 := abs_le.1 hx.1; have h2 := abs_le.1 hx.2.1
    have h3 := abs_le.1 (P.G_close x)
    have h4 := uv_eq x
    refine ⟨⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => abs_lt.2 ⟨by linarith, by linarith⟩⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-! ### Base points -/

/-- The point with time coordinate replaced by `t`. -/
noncomputable def ti (t : ℝ) (x : Sp k) : Sp k := Function.update x 0 t

@[simp] lemma ti_zero (t : ℝ) (x : Sp k) : ti t x 0 = t := by simp [ti]
@[simp] lemma ti_succ (t : ℝ) (x : Sp k) (i : Fin (k + 1)) : ti t x i.succ = x i.succ := by
  simp [ti, Fin.succ_ne_zero]
@[simp] lemma ti_one (t : ℝ) (x : Sp k) : ti t x 1 = x 1 := ti_succ t x 0
@[simp] lemma ti_ti (t t' : ℝ) (x : Sp k) : ti t (ti t' x) = ti t x := by simp [ti]
lemma ti_self (x : Sp k) : ti (x 0) x = x := by simp [ti]
@[simp] lemma ZZ_ti (t : ℝ) (x : Sp k) : ZZ (ti t x) = ZZ x := by simp [ZZ]
lemma ti_mem {t : ℝ} {x : Sp k} : ti t x ∈ Oo k ↔ x ∈ Oo k := by simp [Oo]
lemma ti_eq (t : ℝ) (x : Sp k) : ti t x = x + (t - x 0) • (Pi.single 0 1 : Sp k) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp

/-- The cylinder which contains the perturbation. -/
def Cyl (k : ℕ) : Set (Sp k) := {x | |x 1 - 1 / 2| ≤ 1 / 8 ∧ ZZ x ≤ 1 / 8}

lemma ext_of_not_cyl {x : Sp k} (h : x ∉ Cyl k) : x ∈ Ext k := by
  by_contra hx
  unfold Ext at hx
  simp only [mem_ofPred_eq, not_or, not_lt] at hx
  refine h ⟨?_, hx.2.2⟩
  have h1 := abs_le.1 hx.1; have h2 := abs_le.1 hx.2.1
  unfold UU at h1; unfold VV at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma cyl_ti {t : ℝ} {x : Sp k} : ti t x ∈ Cyl k ↔ x ∈ Cyl k := by simp [Cyl]

lemma G_base (x : Sp k) : P.G (ti 0 x) = -1 := (P.G_lt_iff _).2.2 (by simp)

lemma ext_base (x : Sp k) : ti 0 x ∈ Ext k := by
  by_contra hx
  unfold Ext at hx
  simp only [mem_ofPred_eq, not_or, not_lt] at hx
  have h1 := abs_le.1 hx.1; have h2 := abs_le.1 hx.2.1
  have := uv_eq (ti 0 x)
  simp only [ti_zero] at this
  linarith

lemma exists_base (x : Sp k) (hx : x ∈ Oo k) : ∃ γ, γ 0 = ti 0 x ∧ Sol P.XX (Oo k) γ 1 :=
  P.exists_traj (ti_mem.2 hx) zero_le_one (P.G_base x).ge (by rw [P.G_base]; norm_num)

open Classical in
/-- The trajectory which starts at the base point of `x`. -/
noncomputable def tj (x : Sp k) : ℝ → Sp k :=
  if hx : x ∈ Oo k then (P.exists_base x hx).choose else fun _ => x

/-- **The map of the trajectories.** -/
noncomputable def Ga' (x : Sp k) : Sp k := P.tj x (x 0)

lemma tj_spec {x : Sp k} (hx : x ∈ Oo k) : P.tj x 0 = ti 0 x ∧ Sol P.XX (Oo k) (P.tj x) 1 := by
  unfold tj; rw [dite_eq_left hx]
  exact (P.exists_base x hx).choose_spec

lemma tj_unique {x : Sp k} (hx : x ∈ Oo k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {γ : ℝ → Sp k}
    (h : Sol P.XX (Oo k) γ t) (h0 : γ 0 = ti 0 x) : γ t = P.tj x t :=
  Sol.unique isOpen_Oo P.contDiffOn_XX h ((P.tj_spec hx).2.mono ht.2)
    (h0.trans (P.tj_spec hx).1.symm) ⟨ht.1, le_rfl⟩

lemma tj_G {x : Sp k} (hx : x ∈ Oo k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.G (P.tj x t) = 2 * t - 1 := by
  rw [P.sol_G (P.tj_spec hx).2 ht, (P.tj_spec hx).1, P.G_base]; ring

lemma tj_mem {x : Sp k} (hx : x ∈ Oo k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : P.tj x t ∈ Oo k :=
  (P.tj_spec hx).2.mem t ht

/-- Two trajectories that meet at the same time have the same origin. -/
lemma tj_inj {x y : Sp k} (hx : x ∈ Oo k) (hy : y ∈ Oo k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : P.tj x t = P.tj y t) : ti 0 x = ti 0 y := by
  have h1 := P.sol_reverse ((P.tj_spec hx).2.mono ht.2) ht.1
  have h2 := P.sol_reverse ((P.tj_spec hy).2.mono ht.2) ht.1
  have h3 := Sol.unique isOpen_Oo P.contDiffOn_XX h1 h2 (by simp only [sub_zero, h]) ⟨ht.1, le_rfl⟩
  simp only [sub_self, (P.tj_spec hx).1, (P.tj_spec hy).1] at h3
  have := congrArg refl h3
  rwa [refl_refl, refl_refl] at this

/-- Outside the cylinder the trajectories are vertical. -/
lemma tj_vert {x : Sp k} (hx : x ∈ Oo k) (hc : x ∉ Cyl k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.tj x t = ti t x := by
  have hs : Sol P.XX (Oo k) (fun t => ti t x) t := by
    have e : (fun t => ti t x) = fun t => x + (t - x 0) • (Pi.single 0 1 : Sp k) :=
      funext fun t => ti_eq t x
    refine ⟨by rw [e]; fun_prop, fun s _ => ti_mem.2 hx, fun s _ => ?_⟩
    rw [P.XX_ext (ext_of_not_cyl (mt cyl_ti.1 hc)), e]
    have := (((hasDerivAt_id s).sub_const (x 0)).smul_const (Pi.single 0 1 : Sp k)).const_add x
    exact (this.congr_deriv (one_smul ℝ _)).hasDerivWithinAt
  exact (P.tj_unique hx ht hs rfl).symm

end Prof
end EntropicTime.Threshold
