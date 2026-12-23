module

public import Mathlib
public import EntropicTime.ThresholdMap

/-!
# The map of the trajectories is a bijection of the box with bounded Jacobian
-/

@[expose] public section

open Real Set Filter Topology SmoothFlow
open scoped ContDiff

namespace EntropicTime.Threshold
variable {k : ℕ}

/-- The domain: the interior times, space in the unit cube, outside the axis. -/
def Dm (k : ℕ) : Set (Sp k) :=
  {x | x ∈ Oo k ∧ x 0 ∈ Ioo (0 : ℝ) 1 ∧ ∀ i : Fin (k + 1), x i.succ ∈ Icc (0 : ℝ) 1}

lemma cyl_box {x : Sp k} (hx : x ∈ Prof.Cyl k) (i : Fin (k + 1)) : x i.succ ∈ Icc (0 : ℝ) 1 := by
  have h1 := abs_le.1 hx.1
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.succ_zero_eq_one]
    exact ⟨by linarith, by linarith⟩
  · have h2 : (x j.succ.succ - 1 / 2) ^ 2 ≤ ZZ x :=
      Finset.single_le_sum (f := fun j : Fin k => (x j.succ.succ - 1 / 2) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h3 : (x j.succ.succ - 1 / 2) ^ 2 ≤ 1 / 8 := h2.trans hx.2
    exact ⟨by nlinarith, by nlinarith⟩

lemma measurableSet_Dm : MeasurableSet (Dm k) := by
  have : Dm k = Oo k ∩ ((fun x : Sp k => x 0) ⁻¹' Ioo (0 : ℝ) 1 ∩
      ⋂ i : Fin (k + 1), (fun x : Sp k => x i.succ) ⁻¹' Icc (0 : ℝ) 1) := by
    ext x; simp [Dm]; tauto
  rw [this]
  exact isOpen_Oo.measurableSet.inter ((measurable_pi_apply _ measurableSet_Ioo).inter
    (MeasurableSet.iInter fun i => measurable_pi_apply _ measurableSet_Icc))

namespace Prof
variable (P : Prof k)

lemma tj_ti {x : Sp k} (hx : x ∈ Oo k) (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P.tj (ti t x) s = P.tj x s := by
  have h1 := P.tj_spec (ti_mem (t := t).2 hx)
  exact P.tj_unique hx hs (h1.2.mono hs.2) (by rw [h1.1, ti_ti])

/-- The box is preserved. -/
lemma tj_box {x : Sp k} (hx : x ∈ Oo k) (hb : ∀ i : Fin (k + 1), x i.succ ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin (k + 1)) : P.tj x t i.succ ∈ Icc (0 : ℝ) 1 := by
  by_cases hc : x ∈ Cyl k
  · by_cases hc' : P.tj x t ∈ Cyl k
    · exact cyl_box hc' i
    · -- the trajectory through the point is vertical
      exfalso
      have hy := P.tj_mem hx ht
      have hv := P.tj_vert hy hc' ht
      have h0 : P.tj x t 0 = t := by
        have h1 := P.tj_G hx ht
        rw [P.G_ext (ext_of_not_cyl hc'), uv_eq] at h1; linarith
      have e : ti t (P.tj x t) = P.tj x t := by
        have := ti_self (P.tj x t); rwa [h0] at this
      rw [e] at hv
      have h2 := P.tj_inj hy hx ht hv
      exact hc' (cyl_ti.1 (h2 ▸ cyl_ti.2 hc))
  · rw [P.tj_vert hx hc ht, ti_succ]; exact hb i

lemma Ga'_mem {x : Sp k} (hx : x ∈ Dm k) : P.Ga' x ∈ Dm k := by
  have ht : x 0 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx.2.1
  refine ⟨P.tj_mem hx.1 ht, (P.G_lt_iff _).1.1 ?_, P.tj_box hx.1 hx.2.2 ht⟩
  unfold Ga'
  rw [P.tj_G hx.1 ht, abs_lt]
  exact ⟨by linarith [hx.2.1.1], by linarith [hx.2.1.2]⟩

lemma G_Ga' {x : Sp k} (hx : x ∈ Dm k) : P.G (P.Ga' x) = 2 * x 0 - 1 :=
  P.tj_G hx.1 (Ioo_subset_Icc_self hx.2.1)

lemma Ga'_inj : InjOn P.Ga' (Dm k) := by
  intro x hx y hy h
  have h0 : x 0 = y 0 := by
    have := congrArg P.G h
    rw [P.G_Ga' hx, P.G_Ga' hy] at this; linarith
  unfold Ga' at h
  rw [← h0] at h
  have h1 := P.tj_inj hx.1 hy.1 (Ioo_subset_Icc_self hx.2.1) h
  have := congrArg (ti (x 0)) h1
  rw [ti_ti, ti_ti, ti_self, h0, ti_self] at this
  exact this

lemma Ga'_surj {y : Sp k} (hy : y ∈ Dm k) : ∃ x ∈ Dm k, P.Ga' x = y := by
  have hG := abs_lt.1 ((P.G_lt_iff y).1.2 hy.2.1)
  set t := (1 + P.G y) / 2 with ht
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hG.1], by linarith [hG.2]⟩
  obtain ⟨γ, hγ, h⟩ := P.exists_traj_back hy.1 ht01.1.le hG.2.le (by linarith)
  have h0 : P.G (γ 0) = -1 := by
    have := P.sol_G h (t := t) ⟨ht01.1.le, le_rfl⟩
    rw [hγ] at this; linarith
  have h00 := (P.G_lt_iff _).2.1 h0
  have hm : γ 0 ∈ Oo k := h.mem 0 ⟨le_rfl, ht01.1.le⟩
  have hb : ti 0 (γ 0) = γ 0 := by have := ti_self (γ 0); rwa [h00] at this
  have e : P.tj (γ 0) t = y := by
    rw [← P.tj_unique hm (Ioo_subset_Icc_self ht01) h hb.symm, hγ]
  have e' : P.Ga' (ti t (γ 0)) = y := by
    unfold Ga'; rw [ti_zero, P.tj_ti hm t (Ioo_subset_Icc_self ht01), e]
  refine ⟨ti t (γ 0), ⟨ti_mem.2 hm, by simpa using ht01, fun i => ?_⟩, e'⟩
  rw [ti_succ]
  by_cases hc : γ 0 ∈ Cyl k
  · exact cyl_box hc i
  · rw [P.tj_vert hm hc (Ioo_subset_Icc_self ht01)] at e
    rw [← ti_succ t (γ 0) i, e]; exact hy.2.2 i

/-- **The derivative of the map**, with a determinant bounded above and below. -/
theorem Ga'_deriv : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Dm k, ∃ M : Sp k →L[ℝ] Sp k, HasFDerivAt P.Ga' M x ∧
    C⁻¹ ≤ |M.det| ∧ |M.det| ≤ C := by
  obtain ⟨C, hC⟩ := P.int_bound
  refine ⟨exp C, exp_pos _, fun x hx => ?_⟩
  obtain ⟨h0, hs⟩ := P.tj_spec hx.1
  have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx.2.1
  obtain ⟨Φ, a1, a2, a3, -, a5⟩ := local_flow isOpen_Oo P.contDiffOn_XX hs zero_le_one
  obtain ⟨M, m1, m2, m3⟩ := a5 (x 0) hx0
  rw [h0] at a2 m1 m2
  refine ⟨M, ?_, ?_⟩
  · -- near `x` the map is given by the local flow
    have hti : HasFDerivAt (fun z : Sp k => ti 0 z) (ContinuousLinearMap.id ℝ (Sp k) -
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0).smulRight (Pi.single 0 1 : Sp k)) x := by
      have e : (fun z : Sp k => ti 0 z) = fun z => z - z 0 • (Pi.single 0 1 : Sp k) := by
        funext z; rw [ti_eq]; simp [sub_eq_add_neg]
      rw [e]
      exact (hasFDerivAt_id x).fun_sub ((hasFDerivAt_apply (𝕜 := ℝ) 0 x).smul_const _)
    have h1 := HasFDerivAt.comp (f := fun z : Sp k => (z 0, ti 0 z)) x m1
      ((hasFDerivAt_apply (𝕜 := ℝ) 0 x).prodMk hti)
    have h2 : P.Ga' =ᶠ[𝓝 x] (fun p : ℝ × Sp k => Φ p.1 p.2) ∘ fun z : Sp k => (z 0, ti 0 z) := by
      have c1 : ∀ᶠ z : Sp k in 𝓝 x, z 0 ∈ Ioo (0 : ℝ) 1 :=
        ((continuous_apply 0).tendsto x).eventually (isOpen_Ioo.mem_nhds hx.2.1)
      have c2 := hti.continuousAt.eventually a2
      filter_upwards [c1, c2, isOpen_Oo.mem_nhds hx.1] with z hz1 hz2 hz3
      have hz1' : z 0 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hz1
      have hsol : Sol P.XX (Oo k) (fun t => Φ t (ti 0 z)) (z 0) :=
        ⟨fun t ht => (hz2 t ⟨ht.1, ht.2.trans hz1'.2⟩).2.continuousAt.continuousWithinAt,
          fun t ht => (hz2 t ⟨ht.1, ht.2.trans hz1'.2⟩).1,
          fun t ht => (hz2 t ⟨ht.1, ht.2.le.trans hz1'.2⟩).2.hasDerivWithinAt⟩
      exact (P.tj_unique hz3 hz1' hsol (a1 _)).symm
    refine (h1.congr_of_eventuallyEq h2).congr_fderiv ?_
    rw [P.XX_ext (ext_base x)] at m2
    refine ContinuousLinearMap.ext fun w => ?_
    simp [m2]
  · have hI := abs_le.1 (hC (P.tj x) (x 0) hx0.1 (hs.mono hx0.2) (by rw [h0, P.G_base])
      (by rw [h0, P.G_base]; linarith [hx0.2]))
    rw [m3, abs_of_pos (exp_pos _), ← Real.exp_neg]
    exact ⟨Real.exp_le_exp.2 hI.1, Real.exp_le_exp.2 hI.2⟩

/-! ### Causality of the trajectories -/

/-- The trajectories are causal. -/
lemma tj_causal {x : Sp k} (hx : x ∈ Oo k) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    CausalLE (P.tj x s) (P.tj x t) := by
  have h := (P.tj_spec hx).2
  set w := (split (P.tj x t - P.tj x s)).2 with hw
  set a := (split (P.tj x t - P.tj x s)).1 with ha
  set ℓ : Sp k →ₗ[ℝ] ℝ := {
    toFun := fun z => ‖w‖ * (split z).1 - inner ℝ w (split z).2
    map_add' := fun y z => by
      have : split (y + z) = split y + split z := by ext <;> simp [split]
      rw [this, Prod.fst_add, Prod.snd_add, inner_add_right]; ring
    map_smul' := fun c z => by
      rw [split_smul, Prod.smul_fst, Prod.smul_snd, inner_smul_right]; simp; ring } with hℓ
  have hd : ∀ z, HasFDerivAt (fun z => ℓ z) (LinearMap.toContinuousLinearMap ℓ) z := fun z =>
    (LinearMap.toContinuousLinearMap ℓ).hasFDerivAt
  have h1 := along_le (f := fun _ => (0 : ℝ)) (g := fun z => ℓ z) h hs hst ht
    (fun _ _ => by fun_prop) (fun r _ => (hd _).differentiableAt) (fun r hr => by
      have h2 : fderiv ℝ (fun _ : Sp k => (0 : ℝ)) (P.tj x r) (P.XX (P.tj x r)) = 0 := by simp
      rw [h2, (hd _).fderiv]
      show 0 ≤ ‖w‖ * (split (P.XX (P.tj x r))).1 - inner ℝ w (split (P.XX (P.tj x r))).2
      have h3 := P.timelike_XX (h.mem r ⟨hs.trans hr.1, hr.2.trans ht⟩)
      have h4 := real_inner_le_norm w (split (P.XX (P.tj x r))).2
      have h5 := mul_le_mul_of_nonneg_left h3.le (norm_nonneg w)
      linarith)
  have h6 : ℓ (P.tj x t) - ℓ (P.tj x s) = ‖w‖ * a - ‖w‖ ^ 2 := by
    rw [← map_sub]
    show ‖w‖ * a - inner ℝ w w = _
    rw [real_inner_self_eq_norm_sq]
  show ‖w‖ ≤ a
  have h7 := norm_nonneg w
  rcases h7.eq_or_lt with h8 | h8
  · rw [← h8]
    -- the time component increases
    have h9 := along_le (f := fun _ => (0 : ℝ)) (g := fun z : Sp k => z 0) h hs hst ht
      (fun _ _ => by fun_prop) (fun r _ => by fun_prop) (fun r hr => by
        have h2 : fderiv ℝ (fun _ : Sp k => (0 : ℝ)) (P.tj x r) (P.XX (P.tj x r)) = 0 := by simp
        rw [h2, (hasFDerivAt_apply (𝕜 := ℝ) 0 _).fderiv]
        exact (P.timelike_XX (h.mem r ⟨hs.trans hr.1, hr.2.trans ht⟩)).fst_pos.le)
    have : a = P.tj x t 0 - P.tj x s 0 := by rw [ha]; simp [split]
    rw [this]; linarith
  · nlinarith

end Prof
end EntropicTime.Threshold
