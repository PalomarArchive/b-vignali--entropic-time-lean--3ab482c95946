module

public import Mathlib

/-! The balanced oscillating profile: the one-dimensional part. -/

@[expose] public section

open Real MeasureTheory intervalIntegral Set Filter Topology
open scoped ContDiff

namespace Oscillating

/-- A primitive of a smooth function is smooth. -/
lemma contDiff_primitive {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t => ∫ s in (0 : ℝ)..t, g s) := by
  have hd : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, g s) (g t) t := fun t =>
    integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hd t).differentiableAt, ?_⟩
  rwa [show deriv (fun t => ∫ s in (0 : ℝ)..t, g s) = g from funext fun t => (hd t).deriv]

lemma hasDerivAt_primitive {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, g s) (g t) t :=
  integral_hasDerivAt_right (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _)
    hg.continuousAt

/-- A smooth periodic bump: one on `[0, ε/4]`, zero on `[ε/2, 1 - ε/2]`. -/
lemma exists_bump {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ Function.Periodic ψ 1 ∧ (∀ t, ψ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc 0 (ε / 4), ψ t = 1) ∧ (∀ t ∈ Icc (ε / 2) (1 - ε / 2), ψ t = 0) := by
  have hπ := pi_pos
  have hc : cos (π * ε) < cos (π * ε / 2) :=
    cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith [mul_pos hπ h0])
  set c₀ := cos (π * ε)
  set c₁ := cos (π * ε / 2)
  refine ⟨fun t => smoothTransition ((cos (2 * π * t) - c₀) / (c₁ - c₀)), ?_, ?_, ?_, ?_, ?_⟩
  · refine smoothTransition.contDiff.comp ?_
    fun_prop
  · intro t
    simp only
    rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, cos_add_two_pi]
  · exact fun t => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · intro t ht
    refine smoothTransition.one_of_one_le ?_
    rw [one_le_div (by linarith)]
    have : c₁ ≤ cos (2 * π * t) := by
      refine cos_le_cos_of_nonneg_of_le_pi (by have := ht.1; positivity) (by nlinarith) ?_
      nlinarith [mul_le_mul_of_nonneg_left ht.2 hπ.le]
    linarith
  · intro t ht
    refine smoothTransition.zero_of_nonpos ?_
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
    have : cos (2 * π * t) ≤ c₀ := by
      rcases le_total t (1 / 2) with h | h
      · refine cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) ?_
        nlinarith [mul_le_mul_of_nonneg_left ht.1 hπ.le]
      · rw [← cos_two_pi_sub]
        refine cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) ?_
        nlinarith [mul_le_mul_of_nonneg_left ht.2 hπ.le]
    linarith

/-- The integral over one period of a function that is controlled off the bump. -/
lemma split_integral {g : ℝ → ℝ} (hg : Continuous g) {ε : ℝ} :
    ∫ s in (0 : ℝ)..1, g s = (∫ s in (0 : ℝ)..(ε / 2), g s) +
      (∫ s in (ε / 2)..(1 - ε / 2), g s) + ∫ s in (1 - ε / 2)..1, g s := by
  rw [integral_add_adjacent_intervals, integral_add_adjacent_intervals] <;>
    exact hg.intervalIntegrable _ _

/-- The periodic solution of `P' + 2 P = ψ`. -/
lemma exists_periodic_solution {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hper : Function.Periodic ψ 1)
    (h01 : ∀ t, 0 ≤ ψ t) {δ : ℝ} (hδ : ∫ s in (0 : ℝ)..1, ψ s ≤ δ) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ Function.Periodic P 1 ∧ (∀ t, P t ∈ Icc 0 (9 * δ)) ∧
      ∀ t, HasDerivAt P (ψ t - 2 * P t) t := by
  set g : ℝ → ℝ := fun s => exp (2 * s) * ψ s with hg
  have hgs : ContDiff ℝ ∞ g := by
    have : ContDiff ℝ ∞ fun s : ℝ => exp (2 * s) := by fun_prop
    exact this.mul hψ
  have hgc := hgs.continuous
  set Q : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s with hQ
  have hg0 : ∀ s, 0 ≤ g s := fun s => mul_nonneg (exp_pos _).le (h01 s)
  have he : (7 : ℝ) < exp 2 := by
    have := exp_one_gt_d9
    have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [h2]; nlinarith
  have he' : exp 2 < 7.5 := by
    have := exp_one_lt_d9
    have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [h2]; nlinarith [exp_pos 1]
  set p₀ := Q 1 / (exp 2 - 1) with hp0
  have hQ1 : 0 ≤ Q 1 := integral_nonneg (by norm_num) fun s _ => hg0 s
  have hp0n : 0 ≤ p₀ := div_nonneg hQ1 (by linarith)
  have hQle : Q 1 ≤ exp 2 * δ := by
    calc Q 1 ≤ ∫ s in (0 : ℝ)..1, exp 2 * ψ s := by
          refine integral_mono_on (by norm_num) (hgc.intervalIntegrable _ _)
            ((continuous_const.mul hψ.continuous).intervalIntegrable _ _) fun s hs => ?_
          exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith [hs.2])) (h01 s)
      _ = exp 2 * ∫ s in (0 : ℝ)..1, ψ s := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by gcongr
  have hδ0 : 0 ≤ δ := (integral_nonneg (by norm_num) fun s _ => h01 s).trans hδ
  have hQper : ∀ t, Q (t + 1) = Q 1 + exp 2 * Q t := by
    intro t
    have h1 : Q (t + 1) = Q 1 + ∫ s in (1 : ℝ)..(t + 1), g s :=
      (integral_add_adjacent_intervals (hgc.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _)).symm
    have h2 : ∫ s in (1 : ℝ)..(t + 1), g s = ∫ s in (0 : ℝ)..t, g (s + 1) := by
      rw [integral_comp_add_right (fun s => g s) 1, zero_add]
    rw [h1, h2, hQ, ← intervalIntegral.integral_const_mul]
    congr 2
    ext s
    simp only [hg]
    rw [hper s, mul_add, exp_add]
    ring_nf
  set P : ℝ → ℝ := fun t => exp (-(2 * t)) * (Q t + p₀) with hP
  have hPper : Function.Periodic P 1 := by
    intro t
    simp only [hP]
    rw [hQper, show -(2 * (t + 1)) = -(2 * t) + -2 by ring, exp_add, mul_assoc]
    congr 1
    have h3 : exp (-2) * exp 2 = 1 := by rw [← exp_add]; norm_num
    have h4 : Q 1 + p₀ = exp 2 * p₀ := by
      have : exp 2 - 1 ≠ 0 := by linarith
      rw [hp0]; field_simp; ring
    calc exp (-2) * (Q 1 + exp 2 * Q t + p₀) = exp (-2) * (exp 2 * Q t + (Q 1 + p₀)) := by ring
      _ = (exp (-2) * exp 2) * (Q t + p₀) := by rw [h4]; ring
      _ = _ := by rw [h3, one_mul]
  refine ⟨P, ?_, hPper, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun t : ℝ => exp (-(2 * t)) := by fun_prop
    exact h1.mul ((contDiff_primitive hgs).add contDiff_const)
  · intro t
    obtain ⟨y, hy, hty⟩ := hPper.exists_mem_Ico₀ one_pos t
    rw [hty]
    have hQy : 0 ≤ Q y := integral_nonneg hy.1 fun s _ => hg0 s
    have hQy1 : Q y ≤ Q 1 := by
      have : Q 1 = Q y + ∫ s in y..1, g s :=
        (integral_add_adjacent_intervals (hgc.intervalIntegrable _ _)
          (hgc.intervalIntegrable _ _)).symm
      have h5 : 0 ≤ ∫ s in y..1, g s := integral_nonneg hy.2.le fun s _ => hg0 s
      linarith
    constructor
    · simp only [hP]; positivity
    · have h6 : p₀ ≤ exp 2 * δ / 6 := by
        rw [hp0]
        exact div_le_div₀ (by positivity) hQle (by norm_num) (by linarith)
      have h7 : exp (-(2 * y)) ≤ 1 := exp_le_one_iff.2 (by linarith [hy.1])
      calc P y ≤ 1 * (Q y + p₀) := by simp only [hP]; gcongr
        _ ≤ exp 2 * δ + exp 2 * δ / 6 := by linarith
        _ ≤ 9 * δ := by nlinarith
  · intro t
    have h1 : HasDerivAt (fun t : ℝ => exp (-(2 * t))) (exp (-(2 * t)) * (-(2 * 1))) t :=
      (((hasDerivAt_id t).const_mul 2).neg).exp
    have h2 : HasDerivAt (fun t => Q t + p₀) (g t) t := (hasDerivAt_primitive hgc t).add_const _
    refine (h1.mul h2).congr_deriv ?_
    simp only [hP, hg]
    have h3 : exp (-(2 * t)) * exp (2 * t) = 1 := by rw [← exp_add]; norm_num
    calc _ = -2 * (exp (-(2 * t)) * (Q t + p₀)) + (exp (-(2 * t)) * exp (2 * t)) * ψ t := by ring
      _ = _ := by rw [h3]; ring

/-- The exponent `V`: the zero of `∫ (2 + κ C) / (C - V)` over one period. -/
lemma exists_exponent {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hεκ : κ * ε = 1 / 100000)
    (hε1 : ε ≤ 1 / 100000) {C : ℝ → ℝ} (hCc : Continuous C) (hCl : ∀ t, -4 ≤ C t)
    (hCu : ∀ t, C t ≤ 1 / 5) (h4 : ∀ t ∈ Icc 0 (ε / 4), C t = -4)
    (h5 : ∀ t ∈ Icc (ε / 2) (1 - ε / 2), C t = 1 / 5) :
    ∃ V ∈ Ioo (-5) (-4), ∫ s in (0 : ℝ)..1, (2 + κ * C s) / (C s - V) = 0 := by
  have hκ0 : 0 < κ := by linarith
  set d : ℝ := ε / (2 * (2 + κ)) with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d < 1 := by
    rw [hd, div_lt_one (by positivity)]; linarith
  set J : ℝ → ℝ → ℝ := fun V s => (2 + κ * C s) / max (C s - V) d with hJ
  have hJc : Continuous (Function.uncurry J) := by
    refine Continuous.div ?_ ?_ fun x => (lt_of_lt_of_le hd0 (le_max_right _ _)).ne'
    · exact continuous_const.add (continuous_const.mul (hCc.comp continuous_snd))
    · exact ((hCc.comp continuous_snd).sub continuous_fst).max continuous_const
  have hJc' : ∀ V, Continuous (J V) := fun V => hJc.comp (by fun_prop : Continuous fun s => (V, s))
  have hIc : Continuous fun V => ∫ s in (0 : ℝ)..1, J V s :=
    continuous_parametric_intervalIntegral_of_continuous' hJc 0 1
  have hmax : ∀ V ≤ -4 - d, ∀ s, max (C s - V) d = C s - V := fun V hV s =>
    max_eq_left (by linarith [hCl s])
  have hneg : ∫ s in (0 : ℝ)..1, J (-4 - d) s ≤ 0 := by
    have e1 : ∫ s in (0 : ℝ)..(ε / 4), J (-4 - d) s ≤ ∫ s in (0 : ℝ)..(ε / 4), -(2 / d) := by
      refine integral_mono_on (by linarith) ((hJc' _).intervalIntegrable _ _) (by simp)
        fun s hs => ?_
      simp only [hJ]
      rw [hmax _ le_rfl]
      have : C s = -4 := h4 s hs
      rw [this, show (-4 : ℝ) - (-4 - d) = d by ring, ← neg_div]
      gcongr
      linarith
    have e2 : ∫ s in (ε / 4)..1, J (-4 - d) s ≤ ∫ s in (ε / 4)..1, (2 + κ) / 2 := by
      refine integral_mono_on (by linarith) ((hJc' _).intervalIntegrable _ _) (by simp)
        fun s hs => ?_
      simp only [hJ]
      rw [hmax _ le_rfl]
      have h1 := hCl s
      rcases le_total (2 + κ * C s) 0 with h | h
      · exact (div_nonpos_of_nonpos_of_nonneg h (by linarith)).trans (by positivity)
      · have h2 : -2 ≤ C s := by
          by_contra h3
          nlinarith
        refine div_le_div₀ (by positivity) ?_ (by norm_num) (by linarith)
        nlinarith [hCu s]
    rw [intervalIntegral.integral_const, smul_eq_mul] at e1 e2
    rw [← integral_add_adjacent_intervals ((hJc' (-4 - d)).intervalIntegrable 0 (ε / 4))
      ((hJc' (-4 - d)).intervalIntegrable _ _)]
    have e3 : (ε / 4 - 0) * -(2 / d) = -(2 + κ) := by
      rw [hd]; field_simp; ring
    have e4 : (1 - ε / 4) * ((2 + κ) / 2) ≤ (2 + κ) / 2 := by nlinarith
    linarith
  have hpos : 0 < ∫ s in (0 : ℝ)..1, J (-5) s := by
    rw [split_integral (hJc' _) (ε := ε)]
    have hlow : ∀ s, -(4 * κ) ≤ J (-5) s := by
      intro s
      simp only [hJ]
      rw [hmax _ (by linarith)]
      have h1 := hCl s
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have i1 : ∫ s in (0 : ℝ)..(ε / 2), -(4 * κ) ≤ ∫ s in (0 : ℝ)..(ε / 2), J (-5) s :=
      integral_mono_on (by linarith) (by simp) ((hJc' _).intervalIntegrable _ _) fun s _ => hlow s
    have i3 : ∫ s in (1 - ε / 2)..1, -(4 * κ) ≤ ∫ s in (1 - ε / 2)..1, J (-5) s :=
      integral_mono_on (by linarith) (by simp) ((hJc' _).intervalIntegrable _ _) fun s _ => hlow s
    have i2 : ∫ s in (ε / 2)..(1 - ε / 2), (1 / 3 : ℝ) ≤ ∫ s in (ε / 2)..(1 - ε / 2), J (-5) s := by
      refine integral_mono_on (by linarith) (by simp) ((hJc' _).intervalIntegrable _ _)
        fun s hs => ?_
      simp only [hJ]
      rw [hmax _ (by linarith)]
      have : C s = 1 / 5 := h5 s hs
      rw [this, le_div_iff₀ (by norm_num)]
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at i1 i2 i3
    nlinarith
  obtain ⟨V, hV, hV0⟩ : ∃ V ∈ Icc (-5) (-4 - d), ∫ s in (0 : ℝ)..1, J V s = 0 :=
    intermediate_value_Icc' (by linarith) hIc.continuousOn ⟨hneg, hpos.le⟩
  have hV5 : -5 < V := by
    refine lt_of_le_of_ne hV.1 fun h => ?_
    rw [← h] at hV0
    exact hpos.ne' hV0
  refine ⟨V, ⟨hV5, by linarith [hV.2]⟩, ?_⟩
  have : (fun s => (2 + κ * C s) / (C s - V)) = J V := by
    ext s
    simp only [hJ]
    rw [hmax V hV.2]
  rw [this]
  exact hV0

/-- **The balanced profile.** For `κ ≥ 1` (that is `k = κ + 2 ≥ 3` transverse dimensions, `D ≥ 5`)
there are a smooth periodic `b`, an exponent `V` and a smooth periodic positive solution `H` of
`((C - V) H)' + (2 + κ C) H = 0`, `C = 2 b + b'`, such that `2 (b + V b') - C²` is bounded above
and below by positive constants. -/
theorem exists_profile {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ (b H : ℝ → ℝ) (V : ℝ), ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ H ∧
      Function.Periodic b 1 ∧ Function.Periodic H 1 ∧ (∀ t, b t ∈ Icc (1 / 20) (1 / 10)) ∧
      V ∈ Ioo (-5) (-4) ∧ (∃ c > 0, ∃ C, ∀ t, H t ∈ Icc c C) ∧
      (∀ t, 0 < b t + V * deriv b t) ∧
      (∀ t, 2 * (b t + V * deriv b t) - (2 * b t + deriv b t) ^ 2 ∈ Icc (1 / 10) 50) ∧
      ∀ t, HasDerivAt (fun t => (2 * b t + deriv b t - V) * H t)
        (-((2 + κ * (2 * b t + deriv b t)) * H t)) t := by
  have hκ0 : 0 < κ := by linarith
  set ε : ℝ := 1 / (100000 * κ) with hε
  have hε0 : 0 < ε := by positivity
  have hεκ : κ * ε = 1 / 100000 := by rw [hε]; field_simp
  have hε1 : ε ≤ 1 / 100000 := by nlinarith
  obtain ⟨ψ, hψs, hψp, hψ01, hψ1, hψ0⟩ := exists_bump hε0 (by linarith)
  have hψc := hψs.continuous
  have hψint : ∫ s in (0 : ℝ)..1, ψ s ≤ ε := by
    rw [split_integral hψc (ε := ε)]
    have i1 : ∫ s in (0 : ℝ)..(ε / 2), ψ s ≤ ∫ s in (0 : ℝ)..(ε / 2), (1 : ℝ) :=
      integral_mono_on (by linarith) (hψc.intervalIntegrable _ _) (by simp) fun s _ => (hψ01 s).2
    have i3 : ∫ s in (1 - ε / 2)..1, ψ s ≤ ∫ s in (1 - ε / 2)..1, (1 : ℝ) :=
      integral_mono_on (by linarith) (hψc.intervalIntegrable _ _) (by simp) fun s _ => (hψ01 s).2
    have i2 : ∫ s in (ε / 2)..(1 - ε / 2), ψ s = 0 := by
      rw [integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro s hs
        rw [uIcc_of_le (by linarith)] at hs
        exact hψ0 s hs
    rw [intervalIntegral.integral_const, smul_eq_mul] at i1 i3
    linarith
  obtain ⟨P, hPs, hPp, hP01, hPd⟩ := exists_periodic_solution hψs hψp (fun t => (hψ01 t).1) hψint
  -- the function `C`
  set C : ℝ → ℝ := fun t => 1 / 5 - 21 / 5 * ψ t with hC
  have hCs : ContDiff ℝ ∞ C := contDiff_const.sub (contDiff_const.mul hψs)
  have hCc := hCs.continuous
  have hCp : Function.Periodic C 1 := fun t => by simp only [hC]; rw [hψp t]
  have hCl : ∀ t, -4 ≤ C t := fun t => by simp only [hC]; linarith [(hψ01 t).2]
  have hCu : ∀ t, C t ≤ 1 / 5 := fun t => by simp only [hC]; linarith [(hψ01 t).1]
  set b : ℝ → ℝ := fun t => 1 / 10 - 21 / 5 * P t with hb
  have hbd : ∀ t, HasDerivAt b (-(21 / 5 * (ψ t - 2 * P t))) t := fun t => by
    simpa using ((hPd t).const_mul (21 / 5)).const_sub (1 / 10)
  have hb' : ∀ t, deriv b t = -(21 / 5 * (ψ t - 2 * P t)) := fun t => (hbd t).deriv
  have hbC : ∀ t, 2 * b t + deriv b t = C t := fun t => by
    rw [hb']; simp only [hb, hC]; ring
  obtain ⟨V, ⟨hV5, hV4⟩, hV0⟩ := exists_exponent hκ hε0 hεκ hε1 hCc hCl hCu
    (fun s hs => by simp only [hC]; rw [hψ1 s hs]; norm_num)
    (fun s hs => by simp only [hC]; rw [hψ0 s hs]; norm_num)
  -- the solution `H`
  have hCV : ∀ t, 0 < C t - V := fun t => by linarith [hCl t]
  set q : ℝ → ℝ := fun t => (2 + κ * C t) / (C t - V) with hq
  have hqs : ContDiff ℝ ∞ q :=
    (contDiff_const.add (contDiff_const.mul hCs)).div (hCs.sub contDiff_const)
      fun t => (hCV t).ne'
  have hqp : Function.Periodic q 1 := fun t => by simp only [hq]; rw [hCp t]
  set E : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, q s with hE
  have hE1 : E 1 = 0 := hV0
  have hEp : Function.Periodic E 1 := by
    intro t
    have h1 : E (t + 1) = E 1 + ∫ s in (1 : ℝ)..(t + 1), q s :=
      (integral_add_adjacent_intervals (hqs.continuous.intervalIntegrable _ _)
        (hqs.continuous.intervalIntegrable _ _)).symm
    have h2 : ∫ s in (1 : ℝ)..(t + 1), q s = ∫ s in (0 : ℝ)..t, q (s + 1) := by
      rw [integral_comp_add_right (fun s => q s) 1, zero_add]
    rw [h1, h2, hE1, zero_add]
    exact integral_congr fun s _ => hqp s
  set H : ℝ → ℝ := fun t => exp (-E t) / (C t - V) with hH
  have hHs : ContDiff ℝ ∞ H :=
    ((contDiff_primitive hqs).neg.exp).div (hCs.sub contDiff_const) fun t => (hCV t).ne'
  have hHp : Function.Periodic H 1 := fun t => by simp only [hH]; rw [hEp t, hCp t]
  have hHpos : ∀ t, 0 < H t := fun t => div_pos (exp_pos _) (hCV t)
  have hP9 : ∀ t, P t ≤ 1 / 10000 := fun t => (hP01 t).2.trans (by linarith)
  refine ⟨b, H, V, contDiff_const.sub (contDiff_const.mul hPs), hHs,
    fun t => by simp only [hb]; rw [hPp t], hHp, ?_, ⟨hV5, hV4⟩, ?_, ?_, ?_, ?_⟩
  · intro t
    simp only [hb]
    exact ⟨by linarith [hP9 t], by linarith [(hP01 t).1]⟩
  · obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ))
      hHs.continuous.continuousOn
    obtain ⟨y, -, hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ))
      hHs.continuous.continuousOn
    refine ⟨H x, hHpos x, H y, fun t => ?_⟩
    obtain ⟨z, hz, hzt⟩ := hHp.exists_mem_Ico₀ one_pos t
    rw [hzt]
    exact ⟨hx (Ico_subset_Icc_self hz), hy (Ico_subset_Icc_self hz)⟩
  all_goals intro t
  · have h1 := hb' t
    have h2 := (hψ01 t).1
    have h3 := (hP01 t).1
    have h4 := hP9 t
    rw [h1]
    simp only [hb]
    nlinarith
  · have h1 := hb' t
    have h2 := (hψ01 t)
    have h3 := (hP01 t).1
    have h4 := hP9 t
    rw [hbC, h1]
    have hsq : C t ^ 2 ≤ 1 / 25 + 21 / 5 * ψ t * 4 := by
      simp only [hC]
      nlinarith [h2.1, h2.2, mul_nonneg h2.1 (sub_nonneg.2 h2.2)]
    have hVψ : 4 * ψ t ≤ -V * ψ t := by nlinarith [h2.1]
    have hVψ' : -V * ψ t ≤ 5 := by nlinarith [h2.1, h2.2]
    have hVP : -V * P t ≤ 1 / 2000 := by nlinarith
    have hVP' : 0 ≤ -V * P t := mul_nonneg (by linarith) h3
    simp only [hb]
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (C t)]
  · have h1 : (fun t => (2 * b t + deriv b t - V) * H t) = fun t => exp (-E t) := by
      ext s
      rw [hbC, hH]
      exact mul_div_cancel₀ _ (hCV s).ne'
    rw [h1, hbC]
    refine ((hasDerivAt_primitive hqs.continuous t).neg.exp).congr_deriv ?_
    have := (hCV t).ne'
    simp only [hH, hq]
    field_simp
    change -(exp (-E t) * _) = _
    ring

end Oscillating
