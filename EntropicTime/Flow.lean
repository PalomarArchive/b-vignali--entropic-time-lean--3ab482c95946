module

public import Mathlib

/-!
# The flow of a `C¹` vector field: dependence on the initial point and Liouville's formula

Mathlib has the Picard-Lindelöf theorem and Grönwall's inequality, but not the differentiability of
the solution with respect to the initial point. We prove it here for a `C¹` field on `ι → ℝ`, first for
a field with compact support, then for a field on an open set, near a given trajectory.
The Jacobian of the flow is `exp (∫ div X)` along the trajectory (Liouville).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal

namespace SmoothFlow

set_option linter.unusedSectionVars false

section Basic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A bounded Lipschitz field has a solution on `[-T, T]` from every point. -/
lemma exists_solution_Icc {X : E → E} {K L : ℝ≥0} (hK : LipschitzWith K X) (hL : ∀ x, ‖X x‖ ≤ L)
    (x : E) {T : ℝ} (hT : 0 < T) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt γ (X (γ t)) t := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hp : IsPicardLindelof (fun _ => X) (⟨0, h0⟩ : Icc (-T) T) x (L * ⟨T, hT.le⟩) 0 L K :=
    IsPicardLindelof.of_time_independent (fun y _ => hL y) hK.lipschitzOnWith
      (by simp; exact le_rfl)
  obtain ⟨γ, hγ0, hγ⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ, hγ0, fun t ht => (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- A bounded Lipschitz field has a global flow. -/
lemma exists_flow {X : E → E} {K L : ℝ≥0} (hK : LipschitzWith K X) (hL : ∀ x, ‖X x‖ ≤ L) :
    ∃ Φ : ℝ → E → E, (∀ x, Φ 0 x = x) ∧ ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t := by
  have h : ∀ (x : E) (n : ℕ), ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), HasDerivAt γ (X (γ t)) t := fun x n =>
    exists_solution_Icc hK hL x (by positivity)
  choose γ h0 hγ using h
  have huniq : ∀ x (m n : ℕ), m ≤ n → EqOn (γ x m) (γ x n) (Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1)) := by
    intro x m n hmn
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hm : (0 : ℝ) ≤ m := by positivity
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => X) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun t _ => hK.lipschitzOnWith) ⟨by linarith, by linarith⟩
      (fun t ht => ⟨hγ x m t ht, trivial⟩) (fun t ht => ⟨hγ x n t ?_, trivial⟩) (by rw [h0, h0])
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun t x => γ x ⌈|t|⌉₊ t, fun x => h0 _ _, fun x t => ?_⟩
  have hc : ∀ t : ℝ, t ∈ Ioo (-((⌈|t|⌉₊ : ℝ) + 1)) ((⌈|t|⌉₊ : ℝ) + 1) := fun t => by
    have := Nat.le_ceil |t|
    have h2 := abs_le.1 this
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  refine (hγ x _ t (hc t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (hc t).1 (hc t).2] with s hs
  rcases le_total ⌈|s|⌉₊ ⌈|t|⌉₊ with h | h
  · exact huniq x _ _ h (hc s)
  · exact (huniq x _ _ h hs).symm

variable {X : E → E} {Φ : ℝ → E → E} {K : ℝ≥0}

/-- The group property of the flow. -/
lemma flow_add (hK : LipschitzWith K X) (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t) (s t : ℝ) (x : E) :
    Φ (s + t) x = Φ s (Φ t x) := by
  have := ODE_solution_unique_univ (v := fun _ => X) (s := fun _ => univ) (K := K) (t₀ := 0)
    (f := fun s => Φ (s + t) x) (g := fun s => Φ s (Φ t x)) (fun t => hK.lipschitzOnWith)
    (fun s => ⟨(hΦ x (s + t)).comp_add_const s t, trivial⟩) (fun s => ⟨hΦ _ s, trivial⟩)
    (by simp [h0])
  exact congrFun this s

lemma flow_continuous (hΦ : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t) (x : E) :
    Continuous fun t => Φ t x := continuous_iff_continuousAt.2 fun t => (hΦ x t).continuousAt

lemma flow_dist (hK : LipschitzWith K X) (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t) {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    dist (Φ t x) (Φ t y) ≤ dist x y * Real.exp (K * t) := by
  have := dist_le_of_trajectories_ODE (v := fun _ => X) (K := K) (a := 0) (b := t)
    (δ := dist x y) (fun _ => hK) (flow_continuous hΦ x).continuousOn
    (fun s _ => (hΦ x s).hasDerivWithinAt) (flow_continuous hΦ y).continuousOn
    (fun s _ => (hΦ y s).hasDerivWithinAt) (by simp [h0]) t ⟨ht, le_rfl⟩
  simpa using this

end Basic

section Finite
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The divergence of a field on `ι → ℝ`. -/
noncomputable def divergence (X : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  ∑ i, fderiv ℝ X x (Pi.single i 1) i

/-- The derivative of the determinant at the identity is the trace. -/
lemma hasDerivWithinAt_det {N : ℝ → Matrix ι ι ℝ} {N' : Matrix ι ι ℝ} {s : Set ℝ} {t : ℝ}
    (h1 : N t = 1) (hN : ∀ i j, HasDerivWithinAt (fun r => N r i j) (N' i j) s t) :
    HasDerivWithinAt (fun r => (N r).det) (∑ i, N' i i) s t := by
  simp only [Matrix.det_apply]
  have h2 : ∀ σ : Equiv.Perm ι, HasDerivWithinAt
      (fun r => Equiv.Perm.sign σ • ∏ i, N r (σ i) i)
      (Equiv.Perm.sign σ • ∑ i, (∏ j ∈ Finset.univ.erase i, N t (σ j) j) • N' (σ i) i) s t := by
    intro σ
    exact (HasDerivWithinAt.fun_finsetProd (u := Finset.univ) fun i _ => hN (σ i) i).const_smul _
  refine (HasDerivWithinAt.fun_sum fun σ _ => h2 σ).congr_deriv ?_
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id, h1, Matrix.one_apply_eq,
      Finset.prod_const_one]
  · intro σ _ hσ
    rw [Finset.sum_eq_zero, smul_zero]
    intro i _
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra hcon
      push Not at hcon
      apply hσ
      ext j
      by_cases hji : j = i
      · subst hji
        by_contra h3
        have h4 := hcon (σ j) h3
        exact h3 (σ.injective h4)
      · simpa using hcon j hji
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj.1, Finset.mem_univ j⟩), zero_smul]
    rw [h1, Matrix.one_apply_ne hj.2]
  · simp

lemma det_eq_matrix (M : (ι → ℝ) →L[ℝ] (ι → ℝ)) :
    M.det = (Matrix.of fun i j => M (Pi.single j 1) i).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  rfl

/-- The derivative of the determinant of a curve of linear maps at the identity. -/
lemma hasDerivWithinAt_det_clm {M : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ)} {M' : (ι → ℝ) →L[ℝ] (ι → ℝ)}
    {s : Set ℝ} {t : ℝ} (h1 : M t = ContinuousLinearMap.id ℝ _) (hM : HasDerivWithinAt M M' s t) :
    HasDerivWithinAt (fun r => (M r).det) (∑ i, M' (Pi.single i 1) i) s t := by
  simp only [det_eq_matrix]
  refine hasDerivWithinAt_det (N := fun r => Matrix.of fun i j => M r (Pi.single j 1) i)
    (N' := Matrix.of fun i j => M' (Pi.single j 1) i) ?_ fun i j => ?_
  · ext i j
    simp [h1, Matrix.one_apply, Pi.single_apply]
  · have := (hM.clm_apply (hasDerivWithinAt_const t s (Pi.single j (1 : ℝ) : ι → ℝ)))
    simp only [map_zero, add_zero] at this
    exact (hasDerivWithinAt_pi.1 this) i

omit [DecidableEq ι] in
/-- A `C¹` field with compact support is uniformly differentiable. -/
lemma uniform_differentiable {X : (ι → ℝ) → (ι → ℝ)} (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y y', ‖y' - y‖ < δ → ‖X y' - X y - fderiv ℝ X y (y' - y)‖ ≤ ε * ‖y' - y‖ := by
  have huc : UniformContinuous (fderiv ℝ X) :=
    (hX.continuous_fderiv (by simp)).uniformContinuous_of_tendsto_cocompact
      (hc.fderiv ℝ).is_zero_at_infty
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 huc ε hε
  refine ⟨δ, hδ, fun y y' hy => ?_⟩
  refine (convex_ball y δ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun z _ => (hX.differentiable (by simp)) z) (fun z hz => ?_) (mem_ball_self hδ)
    (by simpa [dist_eq_norm] using hy)
  rw [← dist_eq_norm]
  exact (h hz).le

/-- Differentiability of the flow for small times. -/
lemma flow_small {X : (ι → ℝ) → (ι → ℝ)} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    {K : ℝ≥0} (hK : LipschitzWith K X) {Φ : ℝ → (ι → ℝ) → (ι → ℝ)} (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t) :
    ∃ T > 0, ∀ x, ∃ M : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ), M 0 = ContinuousLinearMap.id ℝ _ ∧
      (∀ t ∈ Icc 0 T, HasFDerivAt (Φ t) (M t) x) ∧
      HasDerivWithinAt M (fderiv ℝ X x) (Ici 0) 0 ∧
      ∀ t ∈ Icc 0 T, ‖M t - ContinuousLinearMap.id ℝ _‖ ≤ 2 * K * t := by
  set T : ℝ := 1 / (2 * (K + 1)) with hT
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hT0 : 0 < T := by positivity
  have hKT : 2 * K * T ≤ 1 := by
    rw [hT]; field_simp; linarith
  have hdX : ∀ y, ‖fderiv ℝ X y‖ ≤ K := fun y => norm_fderiv_le_of_lipschitz ℝ hK
  refine ⟨T, hT0, fun x => ?_⟩
  have hm : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT0.le⟩
  set f : ℝ → ((ι → ℝ) →L[ℝ] (ι → ℝ)) → ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    fun t M => (fderiv ℝ X (Φ t x)).comp M with hf
  have hid : ‖ContinuousLinearMap.id ℝ (ι → ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hball : ∀ M ∈ closedBall (ContinuousLinearMap.id ℝ (ι → ℝ)) ((1 : ℝ≥0) : ℝ), ‖M‖ ≤ 2 := by
    intro M hM
    have h1 : ‖M - ContinuousLinearMap.id ℝ (ι → ℝ)‖ ≤ 1 := by simpa [dist_eq_norm] using hM
    calc ‖M‖ = ‖(M - ContinuousLinearMap.id ℝ (ι → ℝ)) + ContinuousLinearMap.id ℝ (ι → ℝ)‖ := by simp
      _ ≤ _ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have hcA : Continuous fun t => fderiv ℝ X (Φ t x) :=
    (hX.continuous_fderiv (by simp)).comp (flow_continuous hΦ x)
  have hp : IsPicardLindelof f (⟨0, hm⟩ : Icc (-T) T) (ContinuousLinearMap.id ℝ (ι → ℝ)) 1 0
      (2 * K) K := by
    refine ⟨fun t _ => ?_, fun M _ => ?_, fun t _ M hM => ?_, ?_⟩
    · refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun M M' => ?_)
      rw [dist_eq_norm, dist_eq_norm, hf]
      simp only
      rw [← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hdX _) (norm_nonneg _))
    · exact (hcA.clm_comp continuous_const).continuousOn
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      push_cast
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul (hdX _) (hball M hM) (norm_nonneg _) hK0
    · simpa using hKT
  obtain ⟨M, hM0, hM⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hM0' : M 0 = ContinuousLinearMap.id ℝ (ι → ℝ) := hM0
  have hMc : ContinuousOn M (Icc 0 T) := fun t ht =>
    ((hM t ⟨by linarith [ht.1], ht.2⟩).continuousWithinAt).mono (Icc_subset_Icc (by linarith) le_rfl)
  have hMr : ∀ t ∈ Ico 0 T, HasDerivWithinAt M (f t (M t)) (Ici t) t := fun t ht =>
    ((hM t ⟨by linarith [ht.1], ht.2.le⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1]) ht.2)).hasDerivWithinAt
  -- the norm of `M`
  have hMn : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ Real.exp (K * t) := by
    intro t ht
    have := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 1) (K := K) (ε := 0) hMc hMr
      (by rw [hM0']; exact hid) (fun s _ => by
        rw [add_zero]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hdX _) (norm_nonneg _))) t ht
    simpa [gronwallBound_ε0] using this
  have he2 : ∀ t ∈ Icc 0 T, Real.exp (K * t) ≤ 2 := by
    intro t ht
    have h1 : K * t ≤ 1 / 2 := by nlinarith [ht.2, ht.1]
    have h2 := Real.exp_bound_div_one_sub_of_interval (x := K * t)
      (mul_nonneg hK0 ht.1) (by linarith)
    refine h2.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨M, hM0', fun t ht => ?_, ?_, fun t ht => ?_⟩
  · refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc0 => ?_)
    -- choose `ε`
    set ε : ℝ := c / 8 with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨δ, hδ, hu⟩ := uniform_differentiable hX hc hε0
    filter_upwards [ball_mem_nhds x (show 0 < δ / 2 by positivity)] with y hy
    have hy' : ‖y - x‖ < δ / 2 := by simpa [dist_eq_norm] using hy
    have hD : ∀ s ∈ Icc 0 T, ‖Φ s y - Φ s x‖ ≤ 2 * ‖y - x‖ := by
      intro s hs
      have := flow_dist hK h0 hΦ hs.1 y x
      rw [dist_eq_norm, dist_eq_norm] at this
      have h2 := he2 s hs
      nlinarith [norm_nonneg (y - x)]
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have key := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := t) (δ := 0) (K := K)
      (ε := ε * (2 * ‖y - x‖)) (f := fun s => Φ s y - Φ s x - M s (y - x))
      (f' := fun s => X (Φ s y) - X (Φ s x) - f s (M s) (y - x))
      (((flow_continuous hΦ y).continuousOn.sub (flow_continuous hΦ x).continuousOn).sub
        ((hMc.mono hsub).clm_apply continuousOn_const))
      (fun s hs => by
        have h1 := (hMr s ⟨hs.1, hs.2.trans_le ht.2⟩).clm_apply
          (hasDerivWithinAt_const s (Ici s) (y - x))
        simp only [map_zero, add_zero] at h1
        exact ((hΦ y s).hasDerivWithinAt.sub (hΦ x s).hasDerivWithinAt).sub h1)
      (by simp [h0, hM0'])
      (fun s hs => by
        have hs' : s ∈ Icc 0 T := hsub ⟨hs.1, hs.2.le⟩
        have h1 := hD s hs'
        have h2 := hu (Φ s x) (Φ s y) (by linarith)
        have e : X (Φ s y) - X (Φ s x) - f s (M s) (y - x) =
            (X (Φ s y) - X (Φ s x) - fderiv ℝ X (Φ s x) (Φ s y - Φ s x)) +
              fderiv ℝ X (Φ s x) (Φ s y - Φ s x - M s (y - x)) := by
          simp only [hf, ContinuousLinearMap.comp_apply, map_sub]
          abel
        rw [e]
        have h3 := ((fderiv ℝ X (Φ s x)).le_opNorm (Φ s y - Φ s x - M s (y - x))).trans
          (mul_le_mul_of_nonneg_right (hdX _) (norm_nonneg _))
        refine (norm_add_le _ _).trans ?_
        have h4 : ε * ‖Φ s y - Φ s x‖ ≤ ε * (2 * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left h1 hε0.le
        linarith) t ⟨ht.1, le_rfl⟩
    refine key.trans ?_
    rw [sub_zero]
    -- `gronwallBound 0 K e t ≤ 2 e t`
    have hgb : ∀ e : ℝ, 0 ≤ e → gronwallBound 0 K e t ≤ 2 * e := by
      intro e he
      have ht1 : t ≤ 1 := ht.2.trans (by rw [hT, div_le_one (by positivity)]; linarith)
      by_cases hk : (K : ℝ) = 0
      · rw [hk, gronwallBound_K0]
        simp only
        nlinarith [ht.1]
      · rw [gronwallBound_of_K_ne_0 hk]
        have hKp : (0 : ℝ) < K := lt_of_le_of_ne hK0 (Ne.symm hk)
        have h1 : Real.exp (K * t) - 1 ≤ 2 * K * t := by
          have h1 : K * t ≤ 1 / 2 := by nlinarith [ht.2, ht.1]
          have h2 := Real.exp_bound_div_one_sub_of_interval (x := K * t)
            (mul_nonneg hK0 ht.1) (by linarith)
          have h3 : 1 / (1 - K * t) ≤ 1 + 2 * K * t := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith [mul_nonneg hK0 ht.1]
          linarith
        have h2 : e / K * (Real.exp (K * t) - 1) ≤ e / K * (2 * K * t) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : e / K * (2 * K * t) = 2 * e * t := by field_simp
        simp only [zero_mul, zero_add]
        nlinarith
    refine (hgb _ (by positivity)).trans ?_
    rw [hε]
    nlinarith [norm_nonneg (y - x)]
  · have := hMr 0 ⟨le_rfl, hT0⟩
    simpa [hf, hM0', h0] using this
  · have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := M) (C := 2 * K) hMc hMr
      (fun s hs => by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul (hdX _) ((hMn s ⟨hs.1, hs.2.le⟩).trans (he2 s ⟨hs.1, hs.2.le⟩))
          (norm_nonneg _) hK0) t ht
    simpa [hM0'] using this

end Finite

section Global
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : (ι → ℝ) → (ι → ℝ)} {K : ℝ≥0}
  {Φ : ℝ → (ι → ℝ) → (ι → ℝ)}

lemma flow_comp_eq (hK : LipschitzWith K X) (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t) (s t : ℝ) :
    Φ (s + t) = Φ s ∘ Φ t := funext fun x => flow_add hK h0 hΦ s t x

/-- **The flow is differentiable with respect to the initial point.** -/
lemma flow_differentiable (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) (hK : LipschitzWith K X)
    (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t) {t : ℝ}
    (ht : 0 ≤ t) : Differentiable ℝ (Φ t) := by
  obtain ⟨T, hT, h⟩ := flow_small hX hc hK h0 hΦ
  have hs : ∀ t ∈ Icc 0 T, Differentiable ℝ (Φ t) := fun t ht x => by
    obtain ⟨M, -, hM, -⟩ := h x
    exact (hM t ht).differentiableAt
  have hn : ∀ n : ℕ, ∀ t ∈ Icc 0 ((n + 1 : ℝ) * T), Differentiable ℝ (Φ t) := by
    intro n
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      intro t ht
      by_cases h1 : t ≤ T
      · exact hs t ⟨ht.1, h1⟩
      · have e : t = T + (t - T) := by ring
        rw [e, flow_comp_eq hK h0 hΦ]
        refine (hs T ⟨hT.le, le_rfl⟩).comp (ih _ ⟨by linarith, ?_⟩)
        have := ht.2
        push_cast at this
        linarith
  obtain ⟨n, hn'⟩ := exists_nat_ge (t / T)
  refine hn n t ⟨ht, ?_⟩
  rw [div_le_iff₀ hT] at hn'
  linarith

lemma flow_fderiv_add (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) (hK : LipschitzWith K X)
    (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ι → ℝ) :
    fderiv ℝ (Φ (s + t)) x = (fderiv ℝ (Φ s) (Φ t x)).comp (fderiv ℝ (Φ t) x) := by
  rw [flow_comp_eq hK h0 hΦ]
  exact fderiv_comp x (flow_differentiable hX hc hK h0 hΦ hs _)
    (flow_differentiable hX hc hK h0 hΦ ht _)

lemma flow_fderiv_continuousOn (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (hK : LipschitzWith K X) (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t) (x : ι → ℝ) (R : ℝ) :
    ContinuousOn (fun t => fderiv ℝ (Φ t) x) (Icc 0 R) := by
  obtain ⟨T, hT, h⟩ := flow_small hX hc hK h0 hΦ
  have hsm : ∀ y, ∀ t ∈ Icc 0 T, ‖fderiv ℝ (Φ t) y - ContinuousLinearMap.id ℝ _‖ ≤ 2 * K * t := by
    intro y t ht
    obtain ⟨M, -, hM, -, hM2⟩ := h y
    rw [(hM t ht).fderiv]
    exact hM2 t ht
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hb : ∀ t ∈ Icc 0 R, ‖fderiv ℝ (Φ t) x‖ ≤ Real.exp (K * R) := by
    intro t ht
    refine norm_fderiv_le_of_lip' ℝ (Real.exp_pos _).le (Eventually.of_forall fun y => ?_)
    have := flow_dist hK h0 hΦ ht.1 y x
    rw [dist_eq_norm, dist_eq_norm, mul_comm] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK0)
  set B := 2 * K * Real.exp (K * R) with hB
  have hB0 : 0 ≤ B := by positivity
  have key : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, s ≤ t → t - s ≤ T →
      ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ s) x‖ ≤ B * (t - s) := by
    intro s hs t ht hst hT'
    have e : t = (t - s) + s := by ring
    have h1 : fderiv ℝ (Φ t) x - fderiv ℝ (Φ s) x =
        (fderiv ℝ (Φ (t - s)) (Φ s x) - ContinuousLinearMap.id ℝ _).comp (fderiv ℝ (Φ s) x) := by
      conv_lhs => rw [e]
      rw [flow_fderiv_add hX hc hK h0 hΦ (sub_nonneg.2 hst) hs.1, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.id_comp]
    rw [h1]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul (hsm (Φ s x) (t - s) ⟨sub_nonneg.2 hst, hT'⟩) (hb s hs) (norm_nonneg _)
      (mul_nonneg (by positivity) (sub_nonneg.2 hst))
    refine this.trans (le_of_eq ?_)
    rw [hB]; ring
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s => B * |s - t|) (𝓝[Icc 0 R] t) (𝓝 0) := by
    have : Continuous fun s : ℝ => B * |s - t| := by fun_prop
    simpa using (this.tendsto t).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hT)] with s hs hs'
  have hs'' : |s - t| < T := by simpa [Real.dist_eq] using hs'
  rcases le_total s t with h1 | h1
  · rw [abs_of_nonpos (by linarith)] at hs'' ⊢
    rw [norm_sub_rev]
    simpa using key s hs t ht h1 (by linarith)
  · rw [abs_of_nonneg (by linarith)] at hs'' ⊢
    exact key t ht s hs h1 (by linarith)

lemma continuous_divergence (hX : ContDiff ℝ 1 X) : Continuous (divergence X) := by
  unfold divergence
  have := hX.continuous_fderiv (by simp)
  fun_prop

/-- **Liouville's formula.** The Jacobian of the flow is `exp (∫ div X)` along the trajectory. -/
theorem flow_det (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) (hK : LipschitzWith K X)
    (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t) {t : ℝ}
    (ht : 0 ≤ t) (x : ι → ℝ) :
    (fderiv ℝ (Φ t) x).det = Real.exp (∫ s in (0 : ℝ)..t, divergence X (Φ s x)) := by
  obtain ⟨T, hT, h⟩ := flow_small hX hc hK h0 hΦ
  have hdc : Continuous fun s => divergence X (Φ s x) :=
    (continuous_divergence hX).comp (flow_continuous hΦ x)
  have hsm : ∀ y, HasDerivWithinAt (fun s => (fderiv ℝ (Φ s) y).det) (divergence X y) (Ici 0) 0 := by
    intro y
    obtain ⟨M, hM0, hM, hM1, -⟩ := h y
    refine (hasDerivWithinAt_det_clm hM0 hM1).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)] with s h1 h2
      rw [(hM s ⟨h1, le_of_lt h2⟩).fderiv]
    · rw [(hM 0 ⟨le_rfl, hT.le⟩).fderiv]
  set J : ℝ → ℝ := fun s => (fderiv ℝ (Φ s) x).det with hJ
  set I : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, divergence X (Φ r x) with hI
  have hIder : ∀ s, HasDerivAt I (divergence X (Φ s x)) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hdc.intervalIntegrable _ _)
      hdc.stronglyMeasurable.stronglyMeasurableAtFilter hdc.continuousAt
  have hJder : ∀ s, 0 ≤ s → HasDerivWithinAt J (divergence X (Φ s x) * J s) (Ici s) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun r => r - s) 1 (Ici s) s :=
      (hasDerivWithinAt_id s _).sub_const s
    have h2 : HasDerivWithinAt (fun r => (fderiv ℝ (Φ r) (Φ s x)).det) (divergence X (Φ s x))
        (Ici 0) (s - s) := by rw [sub_self]; exact hsm _
    have h3 := HasDerivWithinAt.comp (h := fun r => r - s) s h2 h1 (fun r hr => by
      change (0 : ℝ) ≤ r - s; exact sub_nonneg.2 hr)
    refine ((h3.mul_const (J s)).congr_deriv (by ring)).congr (fun r hr => ?_) ?_
    · have e : r = (r - s) + s := by ring
      simp only [hJ]
      conv_lhs => rw [e]
      rw [flow_fderiv_add hX hc hK h0 hΦ (sub_nonneg.2 hr) hs]
      exact LinearMap.det_comp _ _
    · have h4 : Φ 0 = id := funext h0
      simp only [Function.comp, sub_self, h4, fderiv_id]
      rw [ContinuousLinearMap.det]
      simp
  have hJc : ContinuousOn J (Icc 0 t) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (flow_fderiv_continuousOn hX hc hK h0 hΦ x t)
  have hIc : Continuous I := continuous_iff_continuousAt.2 fun s => (hIder s).continuousAt
  have hconst := constant_of_has_deriv_right_zero (f := fun s => J s * Real.exp (-I s)) (a := 0)
    (b := t) (hJc.mul (Real.continuous_exp.comp hIc.neg).continuousOn) (fun s hs => by
      have h1 := (hJder s hs.1).mul ((hIder s).neg.exp.hasDerivWithinAt (s := Ici s))
      exact h1.congr_deriv (by ring)) t ⟨ht, le_rfl⟩
  have hJ0 : J 0 = 1 := by
    have h4 : Φ 0 = id := funext h0
    simp only [hJ, h4, fderiv_id]
    rw [ContinuousLinearMap.det]
    simp
  have hI0 : I 0 = 0 := by simp [hI]
  simp only [hJ0, hI0, neg_zero, Real.exp_zero, mul_one] at hconst
  rw [Real.exp_neg, mul_inv_eq_iff_eq_mul₀ (Real.exp_ne_zero _), one_mul] at hconst
  exact hconst

/-- The derivative of the flow transports the field to itself. -/
lemma flow_fderiv_field (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) (hK : LipschitzWith K X)
    (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t) {t : ℝ}
    (ht : 0 ≤ t) (x : ι → ℝ) : fderiv ℝ (Φ t) x (X x) = X (Φ t x) := by
  have h1 : HasDerivAt (fun s => Φ t (Φ s x)) (fderiv ℝ (Φ t) x (X x)) 0 := by
    have h2 : HasFDerivAt (Φ t) (fderiv ℝ (Φ t) x) (Φ 0 x) := by
      rw [h0]; exact (flow_differentiable hX hc hK h0 hΦ ht x).hasFDerivAt
    have h3 := hΦ x 0
    rw [h0] at h3
    exact h2.comp_hasDerivAt 0 h3
  have h2 : HasDerivAt (fun s => Φ t (Φ s x)) (X (Φ t x)) 0 := by
    have h3 := hΦ (Φ t x) 0
    rw [h0] at h3
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only
    rw [← flow_add hK h0 hΦ, ← flow_add hK h0 hΦ, add_comm]
  exact h1.unique h2

/-- **The flow is differentiable jointly in the time and the initial point.** -/
lemma flow_hasFDerivAt (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) (hK : LipschitzWith K X)
    (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t) {t : ℝ}
    (ht : 0 ≤ t) (x : ι → ℝ) :
    HasFDerivAt (fun p : ℝ × (ι → ℝ) => Φ p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).smulRight (X (Φ t x)) +
        (fderiv ℝ (Φ t) x).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))) (t, x) := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hX.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  have hK0 : (0 : ℝ) ≤ K := K.2
  -- the time increment
  have ht1 : ∀ y s, ‖Φ s y - Φ t y‖ ≤ B * |s - t| := by
    intro y s
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => Φ r y)
      (f' := fun r => X (Φ r y)) (C := B) (fun r _ => (hΦ y r).hasDerivWithinAt)
      (fun r _ => hB _) (mem_univ t) (mem_univ s)
    simpa using this
  have ht2 : ∀ y s, ‖Φ s y - Φ t y - (s - t) • X (Φ t y)‖ ≤ K * (B * |s - t|) * |s - t| := by
    intro y s
    have h1 := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => Φ r y - (r - t) • X (Φ t y))
      (f' := fun r => X (Φ r y) - X (Φ t y)) (C := K * (B * |s - t|))
      (fun r _ => by
        have h2 := ((hasDerivAt_id r).sub_const t).smul_const (X (Φ t y))
        simp only [one_smul] at h2
        exact ((hΦ y r).sub h2).hasDerivWithinAt)
      (fun r hr => by
        have h3 := hK.dist_le_mul (Φ r y) (Φ t y)
        rw [dist_eq_norm, dist_eq_norm] at h3
        refine h3.trans (mul_le_mul_of_nonneg_left ((ht1 y r).trans ?_) hK0)
        exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hr) hB0)
      left_mem_uIcc right_mem_uIcc
    simp only [sub_self, zero_smul, sub_zero, Real.norm_eq_abs] at h1
    convert h1 using 2
    abel
  have hdiff := (flow_differentiable hX hc hK h0 hΦ ht x).hasFDerivAt
  have hcont : ContinuousAt (fun p : ℝ × (ι → ℝ) => X (Φ t p.2)) (t, x) := by
    have h1 : ContinuousAt (Φ t) x := hdiff.continuousAt
    exact ContinuousAt.comp (g := X) hX.continuous.continuousAt
      (ContinuousAt.comp (g := Φ t) h1 continuousAt_snd)
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc0 => ?_)
  have e1 : ∀ᶠ p in 𝓝 (t, x), ‖Φ t p.2 - Φ t x - fderiv ℝ (Φ t) x (p.2 - x)‖ ≤
      c / 3 * ‖p.2 - x‖ := by
    have h1 := Asymptotics.isLittleO_iff.1 hdiff.isLittleO (show 0 < c / 3 by positivity)
    exact (continuousAt_snd (p := (t, x))).eventually h1
  have e2 : ∀ᶠ p in 𝓝 (t, x), ‖X (Φ t p.2) - X (Φ t x)‖ < c / 3 := by
    have := Metric.continuousAt_iff'.1 hcont (c / 3) (by positivity)
    simpa [dist_eq_norm] using this
  have e3 : ∀ᶠ p in 𝓝 (t, x), K * (B * |p.1 - t|) < c / 3 := by
    have h1 : Continuous fun p : ℝ × (ι → ℝ) => K * (B * |p.1 - t|) := by fun_prop
    exact h1.continuousAt.eventually_lt continuousAt_const (by simp; positivity)
  filter_upwards [e1, e2, e3] with p h1 h2 h3
  have n1 : |p.1 - t| ≤ ‖p - (t, x)‖ := norm_fst_le (p - (t, x))
  have n2 : ‖p.2 - x‖ ≤ ‖p - (t, x)‖ := norm_snd_le (p - (t, x))
  have e : Φ p.1 p.2 - Φ t x - ((ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).smulRight (X (Φ t x)) +
        (fderiv ℝ (Φ t) x).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))) (p - (t, x)) =
      (Φ p.1 p.2 - Φ t p.2 - (p.1 - t) • X (Φ t p.2)) + (p.1 - t) • (X (Φ t p.2) - X (Φ t x)) +
        (Φ t p.2 - Φ t x - fderiv ℝ (Φ t) x (p.2 - x)) := by
    simp [smul_sub, sub_smul]
    abel
  rw [e]
  refine (norm_add₃_le).trans ?_
  have a1 := ht2 p.2 p.1
  have a2 : ‖(p.1 - t) • (X (Φ t p.2) - X (Φ t x))‖ ≤ c / 3 * |p.1 - t| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)
  have a3 : K * (B * |p.1 - t|) * |p.1 - t| ≤ c / 3 * |p.1 - t| :=
    mul_le_mul_of_nonneg_right h3.le (abs_nonneg _)
  nlinarith

end Global

section Local
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A `C¹` field on an open set agrees near a compact set with a `C¹` field with compact support. -/
lemma exists_cutoff {X : (ι → ℝ) → (ι → ℝ)} {O K : Set (ι → ℝ)} (hO : IsOpen O)
    (hX : ContDiffOn ℝ 1 X O) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ (Y : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ)), ContDiff ℝ 1 Y ∧ HasCompactSupport Y ∧
      IsOpen U ∧ K ⊆ U ∧ U ⊆ O ∧ EqOn Y X U := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨L', hL', hLL', hLO'⟩ := exists_compact_between hL hO hLO
  obtain ⟨f, hf, -, hfs, hf1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_interior (s := L')) hL.isClosed hLL'
  have hts : tsupport f ⊆ L' := by
    rw [tsupport, hfs]
    exact closure_minimal interior_subset hL'.isClosed
  refine ⟨fun x => f x • X x, interior L, ?_, ?_, isOpen_interior, hKL,
    interior_subset.trans hLO, fun x hx => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ L'
    · exact hf.contDiffAt.smul (hX.contDiffAt (hO.mem_nhds (hLO' hx)))
    · have h1 : (fun x => f x • X x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hL'.isClosed.isOpen_compl.mem_nhds hx] with y hy
        have : f y = 0 := by
          by_contra h
          exact hy (hts (subset_tsupport f h))
        simp [this]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  · refine HasCompactSupport.intro hL' fun x hx => ?_
    have : f x = 0 := by
      by_contra h
      exact hx (hts (subset_tsupport f h))
    simp [this]
  · have : f x = 1 := (hf1 x).1 (interior_subset hx)
    simp [this]

/-- `γ` is a trajectory of the field `X` on `[0, T]`, inside `O`. -/
structure Sol (X : (ι → ℝ) → (ι → ℝ)) (O : Set (ι → ℝ)) (γ : ℝ → (ι → ℝ)) (T : ℝ) : Prop where
  cont : ContinuousOn γ (Icc 0 T)
  mem : ∀ t ∈ Icc 0 T, γ t ∈ O
  deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (X (γ t)) (Ici t) t

variable {X : (ι → ℝ) → (ι → ℝ)} {O : Set (ι → ℝ)} {γ γ' : ℝ → (ι → ℝ)} {T : ℝ}

lemma Sol.mono (h : Sol X O γ T) {T' : ℝ} (hT : T' ≤ T) : Sol X O γ T' :=
  ⟨h.cont.mono (Icc_subset_Icc le_rfl hT), fun t ht => h.mem t ⟨ht.1, ht.2.trans hT⟩,
    fun t ht => h.deriv t ⟨ht.1, ht.2.trans_le hT⟩⟩

/-- Trajectories with the same origin are equal. -/
lemma Sol.unique (hO : IsOpen O) (hX : ContDiffOn ℝ 1 X O) (h : Sol X O γ T) (h' : Sol X O γ' T)
    (h0 : γ 0 = γ' 0) : EqOn γ γ' (Icc 0 T) := by
  obtain ⟨Y, U, hY, hYc, hU, hKU, -, hYX⟩ := exists_cutoff hO hX
    ((isCompact_Icc.image_of_continuousOn h.cont).union
      (isCompact_Icc.image_of_continuousOn h'.cont))
    (union_subset (by rintro _ ⟨t, ht, rfl⟩; exact h.mem t ht)
      (by rintro _ ⟨t, ht, rfl⟩; exact h'.mem t ht))
  obtain ⟨K, hK⟩ := hY.lipschitzWith_of_hasCompactSupport hYc (by simp)
  refine ODE_solution_unique (v := fun _ => Y) (fun _ => hK) h.cont (fun t ht => ?_) h'.cont
    (fun t ht => ?_) h0
  · rw [hYX (hKU (Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩))]; exact h.deriv t ht
  · rw [hYX (hKU (Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩))]; exact h'.deriv t ht

/-- **Local flow near a trajectory, with its Jacobian.** Let `X` be a `C¹` field on the open set `O`
and `γ` a trajectory in `O` on `[0, T]`. There is a flow `Φ` such that all points `y` near `γ 0` have
the trajectory `t ↦ Φ t y` in `O` on `[0, T]`; it is differentiable in `(t, y)` at `(t, γ 0)`, and the
determinant of its derivative `M` in `y` is `exp (∫₀ᵗ div X (γ s) ds)`. -/
theorem local_flow (hO : IsOpen O) (hX : ContDiffOn ℝ 1 X O) (h : Sol X O γ T) (hT : 0 ≤ T) :
    ∃ (Φ : ℝ → (ι → ℝ) → (ι → ℝ)), (∀ y, Φ 0 y = y) ∧
      (∀ᶠ y in 𝓝 (γ 0), ∀ t ∈ Icc 0 T, Φ t y ∈ O ∧ HasDerivAt (fun t => Φ t y) (X (Φ t y)) t) ∧
      (∀ t ∈ Icc 0 T, Φ t (γ 0) = γ t) ∧
      (∃ ε > 0, ∀ t ∈ Icc 0 (T + ε), Φ t (γ 0) ∈ O ∧
        HasDerivAt (fun t => Φ t (γ 0)) (X (Φ t (γ 0))) t) ∧
      ∀ t ∈ Icc 0 T, ∃ M : (ι → ℝ) →L[ℝ] (ι → ℝ),
        HasFDerivAt (fun p : ℝ × (ι → ℝ) => Φ p.1 p.2)
          ((ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).smulRight (X (γ t)) +
            M.comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))) (t, γ 0) ∧
        M (X (γ 0)) = X (γ t) ∧
        M.det = Real.exp (∫ s in (0 : ℝ)..t, divergence X (γ s)) := by
  obtain ⟨Y, U, hY, hYc, hU, hKU, hUO, hYX⟩ := exists_cutoff hO hX
    (isCompact_Icc.image_of_continuousOn h.cont)
    (by rintro _ ⟨t, ht, rfl⟩; exact h.mem t ht)
  obtain ⟨K, hK⟩ := hY.lipschitzWith_of_hasCompactSupport hYc (by simp)
  obtain ⟨B, hB⟩ := hYc.exists_bound_of_continuous hY.continuous
  obtain ⟨Φ, h0, hΦ⟩ := exists_flow (L := ⟨max B 0, le_max_right _ _⟩) hK
    fun x => (hB x).trans (le_max_left _ _)
  have hγU : ∀ t ∈ Icc 0 T, γ t ∈ U := fun t ht => hKU ⟨t, ht, rfl⟩
  have hγ : EqOn (fun t => Φ t (γ 0)) γ (Icc 0 T) := by
    refine ODE_solution_unique (v := fun _ => Y) (fun _ => hK)
      (flow_continuous hΦ _).continuousOn (fun t _ => (hΦ _ t).hasDerivWithinAt) h.cont
      (fun t ht => ?_) (h0 _)
    rw [hYX (hγU t (Ico_subset_Icc_self ht))]; exact h.deriv t ht
  have hdiv : ∀ t ∈ Icc 0 T, divergence Y (γ t) = divergence X (γ t) := by
    intro t ht
    have : Y =ᶠ[𝓝 (γ t)] X := by
      filter_upwards [hU.mem_nhds (hγU t ht)] with y hy using hYX hy
    simp only [divergence, this.fderiv_eq]
  refine ⟨Φ, h0, ?_, hγ, ?_, fun t ht => ⟨fderiv ℝ (Φ t) (γ 0), ?_, ?_, ?_⟩⟩
  · obtain ⟨ε, hε, hεU⟩ := (isCompact_Icc.image_of_continuousOn h.cont).exists_thickening_subset_open
      hU hKU
    have hE := Real.exp_pos (K * T)
    filter_upwards [ball_mem_nhds (γ 0) (show 0 < ε / Real.exp (K * T) by positivity)] with y hy t ht
    have h1 : Φ t y ∈ U := by
      refine hεU (mem_thickening_iff.2 ⟨γ t, ⟨t, ht, rfl⟩, ?_⟩)
      rw [← hγ ht]
      refine (flow_dist hK h0 hΦ ht.1 y (γ 0)).trans_lt ?_
      have h2 : dist y (γ 0) < ε / Real.exp (K * T) := hy
      rw [lt_div_iff₀ hE] at h2
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ dist_nonneg) h2
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 K.2)
    exact ⟨hUO h1, by rw [← hYX h1]; exact hΦ y t⟩
  · have h1 : ∀ᶠ t in 𝓝 T, Φ t (γ 0) ∈ U := by
      refine (flow_continuous hΦ (γ 0)).continuousAt.eventually (hU.mem_nhds ?_)
      have := hγ (right_mem_Icc.2 hT)
      simp only at this
      change Φ T (γ 0) ∈ U
      rw [this]; exact hγU T (right_mem_Icc.2 hT)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
    have h3 : Φ t (γ 0) ∈ U := by
      by_cases ht' : t ≤ T
      · have := hγ ⟨ht.1, ht'⟩
        simp only at this
        rw [this]; exact hγU t ⟨ht.1, ht'⟩
      · push Not at ht'
        refine h2 ?_
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [ht.2]
    exact ⟨hUO h3, by rw [← hYX h3]; exact hΦ _ t⟩
  · have h1 := flow_hasFDerivAt hY hYc hK h0 hΦ ht.1 (γ 0)
    have h2 := hγ ht
    simp only at h2
    rwa [h2, hYX (hγU t ht)] at h1
  · have h1 := flow_fderiv_field hY hYc hK h0 hΦ ht.1 (γ 0)
    have h2 := hγ ht
    simp only at h2
    rwa [h2, hYX (hγU t ht), hYX (hγU 0 ⟨le_rfl, hT⟩)] at h1
  · rw [flow_det hY hYc hK h0 hΦ ht.1 (γ 0)]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have h2 := hγ hs'
    simp only at h2 ⊢
    rw [h2, hdiv s hs']

/-- **Existence up to the time `R` if the trajectory cannot leave `O`.** Let `X` be a bounded `C¹`
field on the open set `O`. If every trajectory from `x₀` on `[0, T)`, `T ≤ R`, which has a limit at `T`
has this limit in `O`, then there is a trajectory from `x₀` on `[0, R]`. -/
theorem exists_sol (hO : IsOpen O) (hX : ContDiffOn ℝ 1 X O) {B : ℝ} (hB : ∀ x ∈ O, ‖X x‖ ≤ B)
    {x₀ : ι → ℝ} (hx : x₀ ∈ O) {R : ℝ} (hR : 0 ≤ R)
    (hesc : ∀ T ∈ Ioc 0 R, ∀ γ : ℝ → (ι → ℝ), γ 0 = x₀ → (∀ T' < T, Sol X O γ T') → ∀ p,
      Tendsto γ (𝓝[<] T) (𝓝 p) → p ∈ O) :
    ∃ γ, γ 0 = x₀ ∧ Sol X O γ R := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀ hx)
  set S : Set ℝ := {T | T ∈ Icc 0 R ∧ ∃ γ, γ 0 = x₀ ∧ Sol X O γ T} with hS
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hR⟩, fun _ => x₀, rfl, continuousOn_const, fun _ _ => hx, fun t ht => ?_⟩
    exact absurd ht.2 (not_lt.2 ht.1)
  have hSb : BddAbove S := ⟨R, fun T hT => hT.1.2⟩
  set T := sSup S with hTdef
  have hT0 : 0 ≤ T := le_csSup hSb h0S
  have hTR : T ≤ R := csSup_le ⟨0, h0S⟩ fun T hT => hT.1.2
  -- a trajectory on `[0, T]`
  obtain ⟨g, hg0, hg⟩ : ∃ g, g 0 = x₀ ∧ Sol X O g T := by
    rcases hT0.eq_or_lt with h | hTpos
    · rw [← h]; exact h0S.2
    have h1 : ∀ T' : ℝ, ∃ γ : ℝ → (ι → ℝ), T' < T → γ 0 = x₀ ∧ Sol X O γ T' := by
      intro T'
      by_cases h : T' < T
      · obtain ⟨T'', ⟨-, γ, hγ0, hγ⟩, hT''⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ h
        exact ⟨γ, fun _ => ⟨hγ0, hγ.mono hT''.le⟩⟩
      · exact ⟨fun _ => x₀, fun h' => absurd h' h⟩
    choose γ hγ using h1
    set g : ℝ → (ι → ℝ) := fun t => γ ((t + T) / 2) t with hgdef
    have hgg : ∀ T' < T, EqOn g (γ T') (Icc 0 T') := by
      intro T' hT' t ht
      have h2 : (t + T) / 2 < T := by linarith [ht.2]
      have hm : 0 ≤ t := ht.1
      have h3 := Sol.unique hO hX ((hγ _ h2).2.mono (min_le_left _ T'))
        ((hγ _ hT').2.mono (min_le_right ((t + T) / 2) _)) ((hγ _ h2).1.trans (hγ _ hT').1.symm)
      exact h3 ⟨ht.1, le_min (by linarith [ht.2]) ht.2⟩
    have hgS : ∀ T' < T, Sol X O g T' := by
      intro T' hT'
      have h2 := (hγ T' hT').2
      refine ⟨h2.cont.congr (hgg T' hT'), fun t ht => by rw [hgg T' hT' ht]; exact h2.mem t ht,
        fun t ht => ?_⟩
      have h3 := h2.deriv t ht
      rw [← hgg T' hT' (Ico_subset_Icc_self ht)] at h3
      refine h3.congr_of_eventuallyEq ?_ (hgg T' hT' (Ico_subset_Icc_self ht))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with s h4 h5
      exact hgg T' hT' ⟨ht.1.trans h4, le_of_lt h5⟩
    have hg00 : g 0 = x₀ := (hgg (T / 2) (by linarith) ⟨le_rfl, by linarith⟩).trans
      (hγ (T / 2) (by linarith)).1
    -- Lipschitz bound, limit
    have hlip : LipschitzOnWith ⟨B, hB0⟩ g (Ico 0 T) := by
      have key : ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, s ≤ t → ‖g t - g s‖ ≤ B * (t - s) := by
        intro s hs t ht hst
        have h2 := hgS t ht.2
        exact norm_image_sub_le_of_norm_deriv_right_le_segment
          (h2.cont.mono (Icc_subset_Icc hs.1 le_rfl))
          (fun r hr => h2.deriv r ⟨hs.1.trans hr.1, hr.2⟩)
          (fun r hr => hB _ (h2.mem r ⟨hs.1.trans hr.1, hr.2.le⟩)) t ⟨hst, le_rfl⟩
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      rcases le_total s t with h | h
      · rw [dist_comm, dist_comm s t, dist_eq_norm, Real.dist_eq, abs_of_nonneg (by linarith)]
        exact key s hs t ht h
      · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (by linarith)]
        exact key t ht s hs h
    obtain ⟨g', hg', hgg'⟩ := hlip.extend_pi
    have hlim : Tendsto g (𝓝[<] T) (𝓝 (g' T)) := by
      refine ((hg'.continuous.tendsto T).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hTpos)]
        with s h2 h3
      exact (hgg' ⟨le_of_lt h3, h2⟩).symm
    have hp := hesc T ⟨hTpos, hTR⟩ g hg00 hgS _ hlim
    have h00 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hTpos⟩
    refine ⟨g', by rw [← hgg' h00, hg00], hg'.continuous.continuousOn, fun t ht => ?_,
      fun t ht => ?_⟩
    · rcases ht.2.eq_or_lt with h | h
      · rw [h]; exact hp
      · rw [← hgg' ⟨ht.1, h⟩]; exact (hgS t h).mem t ⟨ht.1, le_rfl⟩
    · have h2 := (hgS ((t + T) / 2) (by linarith [ht.2])).deriv t ⟨ht.1, by linarith [ht.2]⟩
      rw [hgg' ht] at h2
      refine h2.congr_of_eventuallyEq ?_ (hgg' ht).symm
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with s h4 h5
      exact (hgg' ⟨ht.1.trans h4, h5⟩).symm
  rcases hTR.eq_or_lt with h | hlt
  · exact ⟨g, hg0, h ▸ hg⟩
  exfalso
  obtain ⟨Φ, h0, -, -, ⟨ε, hε, h2⟩, -⟩ := local_flow hO hX hg hT0
  rw [hg0] at h2
  have h3 : min (T + ε) R ∈ S := by
    refine ⟨⟨le_min (by linarith) hR, min_le_right _ _⟩, fun t => Φ t x₀, h0 _, ?_⟩
    refine Sol.mono (T := T + ε) ⟨fun t ht => (h2 t ht).2.continuousAt.continuousWithinAt,
      fun t ht => (h2 t ht).1, fun t ht => (h2 t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt⟩
      (min_le_left _ _)
  have h4 : min (T + ε) R ≤ T := le_csSup hSb h3
  rcases min_le_iff.1 h4 with h5 | h5 <;> linarith

end Local

end SmoothFlow
