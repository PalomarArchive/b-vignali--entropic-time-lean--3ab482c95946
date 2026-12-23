module

public import Mathlib
public import EntropicTime.RankPoisson

/-!
# A density that depends on space, with an explicit temporal solution; the stage constraint

The convergence theorems of `RankMain.lean` and `RankPoisson.lean` suppose that a temporal solution
exists. Here is an explicit one that depends on space, in every dimension `D ≥ 2`: a standing wave

`u = t + sin (2πt) cos (2πx₁) / (4π)`,
`ρ = (1 + cos (2π(t + x₁)) / 2) (1 + cos (2π(t - x₁)) / 2)`.

Since `u` solves the wave equation and `ρ = q(du)`, the current `ρ A(du)` is the Minkowski gradient
of `u`, whose divergence is zero. So the smoothed leaves converge for this density with no
hypothesis of existence (`wave_leaves`, `wave_leaves_poisson`).

`stage`: every temporal solution pushes `ρ dx` to the uniform law of `[0, 1]`. This is the stage
constraint in Al-Jiddah's conjecture; here it is a consequence of the equation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal

namespace EntropicTime.RankLimit.Wave

/-! ### The standing wave -/

variable {n : ℕ}

/-- `∂ₜ u` and `∂ₓ u`. -/
noncomputable def ut (z : Fin (n + 2) → ℝ) : ℝ := 1 +
    1 / 2 * (cos (2 * π * z 0) * cos (2 * π * z 1))
noncomputable def ux (z : Fin (n + 2) → ℝ) : ℝ := -(1 / 2 * (sin (2 * π * z 0) * sin (2 * π * z 1)))

noncomputable def u (z : Fin (n + 2) → ℝ) : ℝ :=
  z 0 + 1 / (4 * π) * (sin (2 * π * z 0) * cos (2 * π * z 1))

noncomputable def ρ (z : Fin (n + 2) → ℝ) : ℝ :=
  (1 + 1 / 2 * cos (2 * π * (z 0 + z 1))) * (1 + 1 / 2 * cos (2 * π * (z 0 - z 1)))

abbrev pr (i : Fin (n + 2)) : (Fin (n + 2) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

lemma hasFDerivAt_u (z : Fin (n + 2) → ℝ) : HasFDerivAt u (ut z • pr 0 + ux z • pr 1) z := by
  have h0 : HasFDerivAt (fun z : Fin (n + 2) → ℝ => z 0) (pr 0) z := (pr 0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : Fin (n + 2) → ℝ => z 1) (pr 1) z := (pr 1).hasFDerivAt
  have h := h0.add ((((h0.const_mul (2 * π)).sin).mul ((h1.const_mul (2 * π)).cos)).const_mul
    (1 / (4 * π)))
  refine h.congr_fderiv ?_
  ext v
  have := pi_ne_zero
  simp [ut, ux]
  field_simp
  ring

lemma contDiff_u : ContDiff ℝ 1 (u (n := n)) := by unfold u; fun_prop

lemma rho_eq (z : Fin (n + 2) → ℝ) : ρ z = ut z ^ 2 - ux z ^ 2 := by
  have h1 := sin_sq_add_cos_sq (2 * π * z 0)
  have h2 := sin_sq_add_cos_sq (2 * π * z 1)
  simp only [ρ, ut, ux, mul_add, mul_sub, cos_add, cos_sub]
  ring

lemma abs_ux_lt (z : Fin (n + 2) → ℝ) : |ux z| < ut z := by
  have h1 := neg_one_le_cos (2 * π * z 0 + 2 * π * z 1)
  have h2 := neg_one_le_cos (2 * π * z 0 - 2 * π * z 1)
  rw [cos_add] at h1
  rw [cos_sub] at h2
  rw [abs_lt]
  constructor <;> simp only [ux, ut] <;> linarith

lemma grad_u {z : Fin (n + 2) → ℝ} (hz : z ∈ slab (n + 1)) :
    grad u z = (ut z, EuclideanSpace.single 0 (ux z)) := by
  have h := (hasFDerivAt_u z).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_slab z hz)
  refine Prod.ext ?_ ?_
  · simp [grad, h]
  · ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [grad, h]
    · have : (1 : Fin (n + 2)) ≠ j.succ.succ := by simp [Fin.ext_iff]
      simp [grad, h, Pi.single_apply, this]

lemma timelike_u {z : Fin (n + 2) → ℝ} (hz : z ∈ slab (n + 1)) : Timelike (grad u z) := by
  rw [grad_u hz]; simpa [Timelike] using abs_ux_lt z

noncomputable def J (z : Fin (n + 2) → ℝ) : Fin (n + 2) → ℝ :=
  ut z • Pi.single 0 1 - ux z • Pi.single 1 1

lemma current_eq {z : Fin (n + 2) → ℝ} (hz : z ∈ slab (n + 1)) : current ρ u z = J z := by
  have hq : q (grad u z) = ρ z := by rw [grad_u hz, rho_eq]; simp [q]
  have hne : ρ z ≠ 0 := by rw [← hq]; exact (timelike_u hz).q_pos.ne'
  rw [current, A, hq, grad_u hz]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [unsplit, sharp, J, hne]
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp [unsplit, sharp, J, hne]
    · have : k.succ.succ ≠ (1 : Fin (n + 2)) := by simp [Fin.ext_iff]
      simp [unsplit, sharp, J, this]

lemma integral_box_prod (f g : ℝ → ℝ) : ∫ x in box (n + 1), f (x 0) * g (x 1) =
    (∫ t in (0 : ℝ)..1, f t) * ∫ t in (0 : ℝ)..1, g t := by
  have h1 : volume.restrict (box (n + 1)) =
      Measure.pi fun _ : Fin (n + 2) => (volume : Measure ℝ).restrict (Icc 0 1) := by
    rw [box, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]; rfl
  let F : Fin (n + 2) → ℝ → ℝ := Fin.cons f (Fin.cons g fun _ _ => 1)
  have h2 : ∀ x : Fin (n + 2) → ℝ, f (x 0) * g (x 1) = ∏ i, F i (x i) := fun x => by
    simp [Fin.prod_univ_succ, F]
  simp_rw [h1, h2]
  rw [integral_fintype_prod_eq_prod, Fin.prod_univ_succ, Fin.prod_univ_succ,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  simp [F]

lemma int_cos : ∫ t in (0 : ℝ)..1, cos (2 * π * t) = 0 := by
  have := pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) (by positivity)]
  simp

lemma int_cos_four : ∫ t in (0 : ℝ)..1, cos (4 * π * t) = 0 := by
  have := pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) (by positivity)]
  simp [show 4 * π = 2 * π + 2 * π by ring, sin_add]

lemma integral_rho : ∫ x in box (n + 1), ρ x = 1 := by
  have h : ∀ x : Fin (n + 2) → ℝ, ρ x = 1 + cos (2 * π * x 0) * cos (2 * π * x 1) +
      (1 / 8 * (cos (4 * π * x 0) * 1) + 1 / 8 * (1 * cos (4 * π * x 1))) := fun x => by
    have h1 := sin_sq_add_cos_sq (2 * π * x 0)
    have h2 := sin_sq_add_cos_sq (2 * π * x 1)
    rw [show 4 * π * x 0 = 2 * (2 * π * x 0) by ring, show 4 * π * x 1 = 2 * (2 * π * x 1) by ring,
      cos_two_mul, cos_two_mul, rho_eq, ut, ux]
    linear_combination (-(1 / 4) * sin (2 * π * x 1) ^ 2) * h1 +
      (-(1 / 4) + 1 / 4 * cos (2 * π * x 0) ^ 2) * h2
  have hi : ∀ f : (Fin (n + 2) → ℝ) → ℝ, Continuous f → IntegrableOn f (box (n + 1)) := fun f hf =>
    hf.continuousOn.integrableOn_compact isCompact_box
  have e1 := integral_box_prod (n := n) (fun t => cos (2 * π * t)) (fun t => cos (2 * π * t))
  have e2 := integral_box_prod (n := n) (fun t => cos (4 * π * t)) (fun _ => 1)
  have e3 := integral_box_prod (n := n) (fun _ => 1) (fun t => cos (4 * π * t))
  have e0 := integral_box_prod (n := n) (fun _ => 1) (fun _ => 1)
  simp only [int_cos, int_cos_four, zero_mul, mul_zero] at e1 e2 e3
  simp_rw [h]
  rw [integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)), integral_const_mul, integral_const_mul,
    e1, e2, e3]
  simpa using e0

theorem isDensity_rho : IsDensity (ρ (n := n)) where
  continuousOn := by unfold ρ; fun_prop
  periodic x _ k := by
    have h0 : (x + shift k) 0 = x 0 := by simp [shift]
    have h1 : (x + shift k) 1 = x 1 + k 0 := rfl
    simp only [ρ, h0, h1]
    rw [show 2 * π * (x 0 + (x 1 + k 0)) = 2 * π * (x 0 + x 1) + (k 0 : ℤ) * (2 * π) by ring,
      show 2 * π * (x 0 - (x 1 + k 0)) = 2 * π * (x 0 - x 1) - (k 0 : ℤ) * (2 * π) by ring,
      cos_add_int_mul_two_pi, cos_sub_int_mul_two_pi]
  pos x _ := by
    have h1 := neg_one_le_cos (2 * π * (x 0 + x 1))
    have h2 := neg_one_le_cos (2 * π * (x 0 - x 1))
    exact mul_pos (by linarith) (by linarith)
  integral_eq_one := integral_rho

lemma periodic_u : EntropicTime.Periodic (u (n := n)) := fun x _ k => by
  have h0 : (x + shift k) 0 = x 0 := by simp [shift]
  have h1 : (x + shift k) 1 = x 1 + k 0 := rfl
  simp only [u, h0, h1]
  rw [show 2 * π * (x 1 + k 0) = 2 * π * x 1 + (k 0 : ℤ) * (2 * π) by ring, cos_add_int_mul_two_pi]

lemma hasFDerivAt_J (z : Fin (n + 2) → ℝ) : ∃ L : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ),
    HasFDerivAt J L z ∧
    ∑ i, L (Pi.single i 1) i = 0 := by
  have h0 : HasFDerivAt (fun z : Fin (n + 2) → ℝ => z 0) (pr 0) z := (pr 0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : Fin (n + 2) → ℝ => z 1) (pr 1) z := (pr 1).hasFDerivAt
  have ht := ((((h0.const_mul (2 * π)).cos).mul ((h1.const_mul (2 * π)).cos)).const_mul
    (1 / 2 : ℝ)).const_add 1
  have hx := ((((h0.const_mul (2 * π)).sin).mul ((h1.const_mul (2 * π)).sin)).const_mul
    (1 / 2 : ℝ)).neg
  refine ⟨_, (ht.smul_const (Pi.single 0 1 : Fin (n + 2) → ℝ)).sub
    (hx.smul_const (Pi.single 1 1 : Fin (n + 2) → ℝ)), ?_⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h3 : ∀ k : Fin n, k.succ.succ ≠ (1 : Fin (n + 2)) := fun k => by simp [Fin.ext_iff]
  simp [h3]
  ring

theorem isTemporalSolution_u : IsTemporalSolution (ρ (n := n)) u := by
  have hev : ∀ x : Fin (n + 2) → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 → current ρ u =ᶠ[𝓝 x] J := fun x hx =>
    mem_of_superset (slab_mem_nhds hx) fun _ hy => current_eq hy
  refine ⟨contDiff_u.contDiffOn, periodic_u, fun x hx => timelike_u hx,
    fun x hx => by simp [u, hx], fun x hx => by simp [u, hx], ?_⟩
  refine weak_of_classical isDensity_rho contDiff_u.contDiffOn periodic_u (fun x hx => timelike_u
      hx)
    (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨L, hL, -⟩ := hasFDerivAt_J x
    exact (hL.congr_of_eventuallyEq (hev x hx)).differentiableAt
  · obtain ⟨L, hL, h⟩ := hasFDerivAt_J x
    rw [(hL.congr_of_eventuallyEq (hev x hx)).fderiv]; exact h

/-- The solution really depends on space. -/
theorem u_depends_on_space : u (n := n) (Pi.single 0 (1 / 4)) ≠
    u (n := n) (Pi.single 0 (1 / 4) + Pi.single 1 (1 / 2)) := by
  have h : 2 * π * (1 / 4) = π / 2 := by ring
  have := pi_pos
  simp [u, show 2 * π * 4⁻¹ = π / 2 by ring, show 2 * π * 2⁻¹ = π by ring]
  intro h
  have : 0 < π⁻¹ * 4⁻¹ := by positivity
  linarith

/-! ### Convergence for the standing wave -/

/-- For every density there are independent points of law `ρ dx`. -/
theorem exists_sample {d : ℕ} {ρ : Pt d → ℝ} (hρ : IsDensity ρ) :
    ∃ (P : Measure (ℕ → Pt d)) (_ : IsProbabilityMeasure P) (X : ℕ → (ℕ → Pt d) → Pt d),
      (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧ ∀ i, P.map (X i) = mass ρ := by
  have := isProbabilityMeasure_mass hρ
  refine ⟨Measure.infinitePi fun _ => mass ρ, inferInstance, fun i ω => ω i,
    fun i => measurable_pi_apply i, ?_, fun i => ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  · exact (measurePreserving_eval_infinitePi (fun _ => mass ρ) i).map_eq

/-- No hypothesis is left: for the standing wave, in every dimension `D ≥ 2`, the smoothed leaves
converge to the leaves of `u`, almost surely at an exponential rate. -/
theorem wave_leaves {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Pt (n + 1)} {K : ℝ → ℝ} {R η s : ℝ} {ε : ℕ → ℝ} (hK : Leaves.IsKernel K R)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = mass ρ)
    (hε : ∀ N, 0 < ε N) (hε0 : Tendsto ε atTop (𝓝 0))
    (hεN : Tendsto (fun N : ℕ => N * ε N ^ (n + 1 + 1) / Real.log N) atTop atTop)
    (hη : 0 < η) (hs : 0 < s) :
    ∃ θ > 0, ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      Leaves.leafDev K (ε N) u η s (fun i : Fin N => X i ω) ≤ Real.exp (-(θ * N)) :=
  (smoothed_leaves_converge' isDensity_rho isTemporalSolution_u hK hX hind hlaw hε hε0 hεN hη hs).2

/-- The same for a Poisson process of intensity `ν ρ dx`, outside an event of probability at most `1 / ν`. -/
theorem wave_leaves_poisson {K : ℝ → ℝ} {R η s : ℝ} {ε : ℝ≥0 → ℝ} (hK : Leaves.IsKernel K R)
    (hε : ∀ ν, 0 < ε ν) (hε0 : Tendsto ε atTop (𝓝 0))
    (hεν : Tendsto (fun ν : ℝ≥0 => ν * ε ν ^ (n + 1 + 1) / Real.log ν) atTop atTop)
    (hη : 0 < η) (hs : 0 < s) :
    ∃ θ > 0, ∀ᶠ ν : ℝ≥0 in atTop, poissonLaw (ρ (n := n)) ν
      {c | ¬ Leaves.leafDev K (ε ν) u η s c.2 ≤ Real.exp (-(θ * ν))} ≤ ENNReal.ofReal (1 / ν) :=
  (poisson_leaves_converge isDensity_rho isTemporalSolution_u hK hε hε0 hεν hη hs).1

/-! ### The stage constraint -/

/-- `u` pushes `ρ dx` to the uniform law of `[0, 1]`: the leaf `{u = h}` encloses the fraction `h`.
-/
theorem stage {d : ℕ} {ρ u : Pt d → ℝ} (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    {g : ℝ → ℝ} (hg : Continuous g) : ∫ x in box d, ρ x * g (u x) = ∫ t in (0 : ℝ)..1, g t := by
  set G : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, g t with hG
  have hGd : ∀ s, HasDerivAt G (g s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hGc : ContDiff ℝ 1 G := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s => (hGd s).differentiableAt, ?_⟩
    rwa [show deriv G = g from funext fun s => (hGd s).deriv]
  have h := hu.weak_eq (fun x => G (u x) - G 1 * u x)
    ((hGc.comp_contDiffOn hu.smooth).sub (contDiffOn_const.mul hu.smooth))
    (fun x hx k => by simp only [hu.periodic x hx k])
    (by rintro x (hx | hx)
        · simp [hu.bottom x hx, hG]
        · simp [hu.top x hx])
  have h1 : ∀ x ∈ box d, fderivWithin ℝ (fun x => G (u x) - G 1 * u x) (slab d) x (current ρ u x) =
      ρ x * g (u x) - G 1 * ρ x := fun x hx => by
    have hx' := box_subset_slab hx
    have hd := (hu.smooth.differentiableOn (by norm_num) x hx').hasFDerivWithinAt
    have h2 := ((hGd (u x)).comp_hasFDerivWithinAt x hd).sub (hd.const_mul (G 1))
    have h3 := h2.fderivWithin (uniqueDiffOn_slab x hx')
    have h4 : fderivWithin ℝ u (slab d) x (current ρ u x) = ρ x := by
      rw [fderivWithin_current, pair_A_self (hu.timelike x hx'), mul_one]
    change fderivWithin ℝ ((G ∘ u) - fun x => G 1 * u x) (slab d) x _ = _
    rw [show ((G ∘ u) - fun x => G 1 * u x) = fun x => (G ∘ u) x - G 1 * u x from rfl]
    erw [h3]
    simp [h4]; ring
  rw [setIntegral_congr_fun measurableSet_box h1] at h
  have hc : ContinuousOn (fun x => ρ x * g (u x)) (box d) :=
    (hρ.continuousOn.mul (hg.comp_continuousOn hu.smooth.continuousOn)).mono box_subset_slab
  rw [integral_sub (hc.integrableOn_compact isCompact_box)
    (((hρ.continuousOn.mono box_subset_slab).integrableOn_compact isCompact_box).const_mul _),
    integral_const_mul, hρ.integral_eq_one, mul_one] at h
  linarith

end EntropicTime.RankLimit.Wave
