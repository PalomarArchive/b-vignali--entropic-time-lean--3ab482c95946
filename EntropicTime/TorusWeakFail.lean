module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.TorusCurrent
public import EntropicTime.TorusLift
public import EntropicTime.WeakFail7
public import EntropicTime.WeakFailLow7

/-!
# The failure of the weak equation in every dimension `D ≥ 2` (Theorem 10.1)

The two examples of Theorem 10.1, on the flat slab `[0, 1] × ℝ / ℤ`, are multiplied by the torus `ℝ ^ k / ℤ ^ k`, so
that `D = k + 2`. The divergence of `ρ A(du)` becomes `(1/3) (δ_Q - δ_P) ⊗ dy` (Proposition 10.2(c)).

* `IsDefectExample k ρ u`: the conclusions on the entropic time `u` of `ρ`;
* `IsDefectExample.prod`: they pass from `D = 2` to every `D ≥ 2`;
* `weak_equation_can_fail_all`: the density bounded above, with a Lipschitz entropic time;
* `weak_equation_can_fail_low_all`: the density bounded below, with an entropic time in `C⁰ ∩ W^{1,r}`, `r < ∞`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace EntropicTime.Torus
open EntropicTime.Sobolev

variable {k : ℕ}

/-! ### The integrability of the current on the base -/

lemma pair_grad_time {d : ℕ} {g : ℝ → ℝ} {g' : ℝ} {x : Fin (d + 1) → ℝ} (hx : x ∈ slab d)
    (hg : HasDerivAt g g' (x 0)) (Z : ℝ × EuclideanSpace ℝ (Fin d)) :
    pair (grad (fun x => g (x 0)) x) Z = g' * Z.1 := by
  have h1 : HasFDerivAt (fun x : Fin (d + 1) → ℝ => x 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).hasFDerivAt
  have h2 := (hg.comp_hasFDerivAt x h1).hasFDerivWithinAt (s := slab d)
  have h3 : HasFDerivWithinAt (fun x : Fin (d + 1) → ℝ => g (x 0)) _ (slab d) x := h2
  have h4 := fderivWithin_eq_pair (fun x : Fin (d + 1) → ℝ => g (x 0)) x (unsplit Z)
  rw [split_unsplit, h3.fderivWithin (uniqueDiffOn_slab x hx)] at h4
  rw [← h4]
  simp [unsplit]

/-- For the measure `ρ dx`, an integral of a function is the integral of its product by `ρ`. -/
lemma integrable_mass_iff {d : ℕ} {ρ f : (Fin (d + 1) → ℝ) → ℝ} (hρm : AEMeasurable ρ (volume.restrict (box d)))
    (hρ0 : ∀ x, 0 ≤ ρ x) : Integrable f (mass ρ) ↔ IntegrableOn (fun x => ρ x * f x) (box d) := by
  rw [mass, integrable_withDensity_iff_integrable_smul₀' hρm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hρ0 _), smul_eq_mul, IntegrableOn]

lemma integral_mass {d : ℕ} {ρ f : (Fin (d + 1) → ℝ) → ℝ} (hρm : AEMeasurable ρ (volume.restrict (box d)))
    (hρ0 : ∀ x, 0 ≤ ρ x) : ∫ x, f x ∂(mass ρ) = ∫ x in box d, ρ x * f x := by
  rw [mass, integral_withDensity_eq_integral_toReal_smul₀ hρm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hρ0 _), smul_eq_mul]

/-- **The current is integrable** as soon as its fluxes through the test functions which vanish on the faces are:
two test functions, `t (1 - t)` and `t² (1 - t)`, control its time component, and the current is causal. -/
lemma integrable_A {d : ℕ} {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρm : AEMeasurable ρ (volume.restrict (box d)))
    (hρ0 : ∀ x, 0 ≤ ρ x) (h1 : entropy (mass ρ) (grad u) ≠ ⊥) (h2 : entropy (mass ρ) (grad u) ≠ ⊤)
    (h : ∀ φ : (Fin (d + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab d) → Periodic φ →
      (∀ x, x 0 = 0 ∨ x 0 = 1 → φ x = 0) →
      IntegrableOn (fun x => fderivWithin ℝ φ (slab d) x (current ρ u x)) (box d)) :
    Integrable (fun x => A (grad u x)) (mass ρ) := by
  have hac := Complement.mass_ac ρ
  have hbox : ∀ᵐ x ∂(mass ρ), x ∈ box d := mass_ae (ae_restrict_mem measurableSet_box)
  obtain ⟨ht, -, -⟩ := Complement.entropy_A hac h1 h2
  have hg := Complement.aesm_grad_ac hac u
  have hA : AEStronglyMeasurable (fun x => A (grad u x)) (mass ρ) :=
    ((aesm_q hg).inv.aestronglyMeasurable).smul (hg.fst.prodMk hg.snd.neg)
  have key : ∀ g g' : ℝ → ℝ, ContDiff ℝ 1 g → (∀ t, HasDerivAt g (g' t) t) → g 0 = 0 → g 1 = 0 →
      Integrable (fun x => g' (x 0) * (A (grad u x)).1) (mass ρ) := fun g g' hg1 hg2 h0 h3 => by
    have h4 := h (fun x => g (x 0)) (hg1.comp (by fun_prop)).contDiffOn
      (fun x _ m => by simp [shift]) (by rintro x (h | h) <;> simp only [h, h0, h3])
    rw [integrable_mass_iff hρm hρ0]
    refine h4.congr_fun (fun x hx => ?_) measurableSet_box
    simp only [fderivWithin_current, pair_grad_time (box_subset_slab hx) (hg2 (x 0))]
  have i1 := key (fun t => t * (1 - t)) (fun t => 1 - 2 * t) (by fun_prop)
    (fun t => by
      have := (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)
      exact this.congr_deriv (by ring)) (by simp) (by simp)
  have i2 := key (fun t => t ^ 2 * (1 - t)) (fun t => 2 * t - 3 * t ^ 2) (by fun_prop)
    (fun t => by
      have := (hasDerivAt_pow 2 t).mul ((hasDerivAt_id' t).const_sub 1)
      exact this.congr_deriv (by simp; ring)) (by simp) (by simp)
  refine Integrable.mono' ((i1.norm.add i2.norm).const_mul 8) hA ?_
  filter_upwards [ht, hbox] with x hx hb
  have hc := hx.causal
  have h0 := hc.fst_nonneg
  have h3 : ‖A (grad u x)‖ = (A (grad u x)).1 := by
    rw [Prod.norm_def, Real.norm_of_nonneg h0]; exact max_eq_left hc
  rw [h3]
  simp only [Pi.add_apply, norm_mul, Real.norm_of_nonneg h0]
  have h4 : 1 / 8 ≤ ‖1 - 2 * x 0‖ + ‖2 * x 0 - 3 * x 0 ^ 2‖ := by
    simp only [Real.norm_eq_abs]
    by_contra hcon
    push Not at hcon
    have a1 := abs_nonneg (1 - 2 * x 0)
    have a2 := abs_nonneg (2 * x 0 - 3 * x 0 ^ 2)
    obtain ⟨b1, b2⟩ := abs_lt.1 (show |1 - 2 * x 0| < 1 / 8 by linarith)
    obtain ⟨b3, b4⟩ := abs_lt.1 (show |2 * x 0 - 3 * x 0 ^ 2| < 1 / 8 by linarith)
    nlinarith
  nlinarith

/-! ### The structure and the products -/

lemma A_grad_lift {d : ℕ} (u : (Fin (d + 1) → ℝ) → ℝ) {z : Fin (d + k + 1) → ℝ} (hz : z ∈ slab (d + k)) :
    A (grad (fun z => u (base z)) z) = incl (A (grad u (base z))) := by rw [grad_lift u hz, A_incl]

/-- **The product of a failure of the weak equation by a flat torus**: from the properties of `ρ` and `u` for
`D = 2`, in the vocabulary of `WeakFail7.lean`, to every `D = k + 2`. -/
theorem IsDefectExample.prod {ρ u : (Fin (1 + 1) → ℝ) → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hu : Continuous u ∧ Periodic (d := 1) u ∧ IsIsotone (d := 1) u ∧
      (∀ x : Fin (1 + 1) → ℝ, x 0 = 0 → u x = 0) ∧ (∀ x : Fin (1 + 1) → ℝ, x 0 = 1 → u x = 1))
    (hmax : entropy (mass (d := 1) ρ) (grad (d := 1) u) ≠ ⊥ ∧
      entropy (mass (d := 1) ρ) (grad (d := 1) u) ≠ ⊤ ∧
      ∀ σ, IsIsotone (d := 1) σ →
        entropy (mass (d := 1) ρ) (grad (d := 1) σ) ≤ entropy (mass (d := 1) ρ) (grad (d := 1) u) ∧
        (entropy (mass (d := 1) ρ) (grad (d := 1) σ) = entropy (mass (d := 1) ρ) (grad (d := 1) u) ↔
          EqOn σ u (box 1)))
    (hdiv : ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → Periodic (d := 1) φ →
      (∀ x : Fin (1 + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) →
      IntegrableOn (fun x => fderivWithin ℝ φ (slab 1) x (current (d := 1) ρ u x)) (box 1) ∧
      ∫ x in box 1, fderivWithin ℝ φ (slab 1) x (current (d := 1) ρ u x) =
        1 / 3 * (φ ![1 / 4, 0] - φ ![3 / 4, 1 / 2]))
    (hfail : ∃ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x (k : ℤ), φ (x + ![0, (k : ℝ)]) = φ x) ∧
      (∀ x, φ x ≠ 0 → x 0 ∈ Icc (1 / 8 : ℝ) (3 / 8)) ∧
      ∫ x in box 1, fderivWithin ℝ φ (slab 1) x (current (d := 1) ρ u x) ≠ 0)
    (k : ℕ) : IsDefectExample k (fun z => ρ (base z)) (fun z => u (base z)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hu
  obtain ⟨m1, m2, m3⟩ := hmax
  have hρa : AEMeasurable ρ (volume.restrict (box 1)) := hρm.aemeasurable
  have hρa' : AEMeasurable (fun z : Fin (1 + k + 1) → ℝ => ρ (base z)) (volume.restrict (box (1 + k))) :=
    (hρm.comp continuous_base.measurable).aemeasurable
  have hbox : ∀ᵐ x ∂(mass ρ), x ∈ box 1 := mass_ae (ae_restrict_mem measurableSet_box)
  have eμ := mass_lift (k := k) hρa
  have hent : entropy (mass fun z : Fin (1 + k + 1) → ℝ => ρ (base z)) (grad fun z => u (base z)) =
      entropy (mass ρ) (grad u) := by rw [eμ, Torus.entropy_lift (Complement.mass_ac ρ)]
  have hiA := integrable_A hρa hρ0 m1 m2 fun φ a b c => (hdiv φ a b c).1
  have hK : IsCompact (box 1) := isCompact_Icc
  have hboxT : ∀ᵐ z ∂(mass fun z : Fin (1 + k + 1) → ℝ => ρ (base z)), z ∈ box (1 + k) :=
    mass_ae (ae_restrict_mem measurableSet_box)
  have eA : (fun z : Fin (1 + k + 1) → ℝ => (incl (A (grad u (base z))) : ℝ × EuclideanSpace ℝ (Fin (1 + k))))
      =ᵐ[mass fun z : Fin (1 + k + 1) → ℝ => ρ (base z)] fun z => A (grad (fun z => u (base z)) z) :=
    hboxT.mono fun z hz => (A_grad_lift u (box_subset_slab hz)).symm
  refine
    { continuous := h1.comp continuous_base
      periodic := Periodic.lift h2
      isotone := IsIsotone.lift h3
      bottom := fun z hz => h4 _ hz
      top := fun z hz => h5 _ hz
      ne_bot := by rw [hent]; exact m1
      ne_top := by rw [hent]; exact m2
      maximal := fun σ hσ => maximal_lift_box hρa m1 m2 m3 h1.continuousOn h4 h5 hσ
      integrable_current := ?_
      divergence := fun φ hφ hφp hφ0 => ?_
      weak_equation_fails := ?_ }
  · refine Integrable.congr ?_ eA
    rw [eμ]
    have h6 := (measurePreserving_base (k := k) (mass ρ)).integrable_comp_of_integrable hiA
    exact h6.mono (continuous_incl.comp_aestronglyMeasurable h6.1) (ae_of_all _ fun z => by simp)
  · obtain ⟨i1, i2, i3⟩ := flux_slices (k := k) hK box_subset_slab hbox hiA hφ
    rw [← eμ] at i1 i3
    have e1 : (fun z => pair (grad φ z) (incl (A (grad u (base z)))))
        =ᵐ[mass fun z : Fin (1 + k + 1) → ℝ => ρ (base z)]
        fun z => pair (grad φ z) (A (grad (fun z => u (base z)) z)) := eA.mono fun z hz => by simp only [hz]
    have i4 := i1.congr e1
    rw [integral_congr_ae e1, integral_mass hρa' fun z => hρ0 _] at i3
    rw [integrable_mass_iff hρa' fun z => hρ0 _] at i4
    simp only [fderivWithin_current]
    refine ⟨i4, i3.trans ?_⟩
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h6 := (hdiv _ (contDiffOn_slice hφ y) (Periodic.slice hφp y)
      fun x hx => hφ0 _ (by simpa using hx)).2
    simp only [fderivWithin_current] at h6
    simp only []
    rw [integral_mass hρa hρ0]
    exact h6
  · obtain ⟨φ, f1, f2, f3, f4⟩ := hfail
    refine ⟨fun z => φ (base z), f1.comp contDiff_base, fun z m => ?_, fun z hz => f3 _ hz, ?_⟩
    · have h6 : base (shift m : Fin (1 + k + 1) → ℝ) = ![0, ((m (Fin.castAdd k 0) : ℤ) : ℝ)] := by
        ext i; fin_cases i <;> rfl
      simp only [base_add, h6, f2]
    · have hi : IntegrableOn (fun x => fderivWithin ℝ φ (slab 1) x (current (d := 1) ρ u x)) (box 1) := by
        by_contra hcon; exact f4 (integral_undef hcon)
      rw [← integral_lift_box (k := k) hi.1] at f4
      refine fun h0 => f4 (Eq.trans (setIntegral_congr_fun measurableSet_box fun z hz => ?_) h0)
      have hz' := box_subset_slab hz
      simp only [fderivWithin_current]
      rw [A_grad_lift u hz', grad_lift φ hz', pair_incl_right, proj_incl]

/-! ### The densities -/

/-- A property true almost everywhere on the base is true almost everywhere on the product. -/
lemma ae_lift_slab {d : ℕ} {P : (Fin (d + 1) → ℝ) → Prop} (h : ∀ᵐ x ∂(volume.restrict (slab d)), P x) :
    ∀ᵐ z ∂(volume.restrict (slab (d + k))), P (base z : Fin (d + 1) → ℝ) := by
  rw [ae_restrict_iff' isClosed_slab.measurableSet] at h ⊢
  rw [← measurePreserving_join.map_eq, measurableEmbedding_join.ae_map_iff]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with p hp hs
  rw [base_join]; exact hp (join_mem_slab.1 hs)

lemma integral_box_base {ρ : (Fin (1 + 1) → ℝ) → ℝ} (hρ : Measurable ρ) :
    ∫ z in box (1 + k), ρ (base z) = ∫ x in box 1, ρ x := integral_lift_box hρ.aestronglyMeasurable

lemma lipschitz_base {d : ℕ} : LipschitzWith 1 (base : (Fin (d + k + 1) → ℝ) → _) :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist z w _

/-- **The weak Euler-Lagrange equation can fail in every dimension `D ≥ 2`, for a density bounded above**
(Theorem 10.1, second density, and Proposition 10.2(c)). On the flat slab `[0, 1] × ℝ ^ (1 + k) / ℤ ^ (1 + k)`, `D = k + 2`,
there are a density `ρ`, periodic, bounded, positive almost everywhere, and a Lipschitz function `u`, its entropic
time, such that `div (ρ A(du)) = (1/3) (δ_Q - δ_P) ⊗ dy ≠ 0`, with `P = (1/4, 0)` and `Q = (3/4, 1/2)`, which are
joined by two null segments (`IsDefectExample k ρ u`).

Differences with the article, the same as in `weak_equation_can_fail`: the slab has height `1` in place of `3`, and
the density is another one. That its essential infimum is `0` is not stated. -/
theorem weak_equation_can_fail_all (k : ℕ) :
    ∃ (ρ u : (Fin (1 + k + 1) → ℝ) → ℝ) (C : ℝ),
      (Measurable ρ ∧ Periodic (d := 1 + k) ρ ∧ (∀ z, 0 ≤ ρ z ∧ ρ z ≤ C) ∧
        (∀ᵐ z ∂(volume.restrict (slab (1 + k))), 0 < ρ z) ∧ ∫ z in box (1 + k), ρ z = 1) ∧
      LipschitzWith 32 u ∧ IsDefectExample k ρ u := by
  obtain ⟨ρ, u, C, ⟨r1, r2, r3, r4, r5⟩, ⟨h1, h2⟩, h3, h4, h5⟩ := WeakFail.weak_equation_can_fail
  refine ⟨fun z => ρ (base z), fun z => u (base z), C, ⟨r1.comp continuous_base.measurable, Periodic.lift r2,
    fun z => r3 _, ae_lift_slab r4, by rw [integral_box_base r1]; exact r5⟩, ?_,
    IsDefectExample.prod r1 (fun x => (r3 x).1) ⟨h1.continuous, h2⟩ h3 h4 h5 k⟩
  have := h1.comp (lipschitz_base (k := k) (d := 1))
  rwa [mul_one] at this

/-- **The weak Euler-Lagrange equation can fail in every dimension `D ≥ 2`, for a density bounded below**
(Theorem 10.1, first density, and Proposition 10.2(c)). On the flat slab `[0, 1] × ℝ ^ (1 + k) / ℤ ^ (1 + k)`, `D = k + 2`,
there are a density `ρ`, periodic, `ρ ≥ c > 0` almost everywhere, in `L^p` for every `p < 2`, and a continuous
function `u`, its entropic time, whose pointwise differential is its distributional differential (`HasWeakGrad`:
`D^s u = 0`) and is in `L^r` for every finite `r`, such that `div (ρ A(du)) = (1/3) (δ_Q - δ_P) ⊗ dy ≠ 0`
(`IsDefectExample k ρ u`).

Differences with the article, the same as in `weak_equation_can_fail_low`: the slab has height `1` in place of `3`,
and the density is another one outside a sector. -/
theorem weak_equation_can_fail_low_all (k : ℕ) :
    ∃ (ρ u : (Fin (1 + k + 1) → ℝ) → ℝ) (c : ℝ), 0 < c ∧
      (Measurable ρ ∧ Periodic (d := 1 + k) ρ ∧ (∀ z, 0 ≤ ρ z) ∧
        (∀ᵐ z ∂(volume.restrict (slab (1 + k))), c ≤ ρ z) ∧
        (∀ p : ℝ, 1 ≤ p → p < 2 → MemLp ρ (ENNReal.ofReal p) (volume.restrict (box (1 + k)))) ∧
        ∫ z in box (1 + k), ρ z = 1) ∧
      (HasWeakGrad (d := 1 + k) u ∧
        ∀ r : ℝ, 1 ≤ r → MemLp (normGrad (d := 1 + k) u) (ENNReal.ofReal r) (volume.restrict (box (1 + k)))) ∧
      IsDefectExample k ρ u := by
  obtain ⟨ρ, u, c, hc, ⟨r1, r2, r3, r4, r5, r6⟩, ⟨h1, h2, h3, h4, h5, g1, g2⟩, h6, h7, h8⟩ :=
    WeakFail.Low.weak_equation_can_fail_low
  refine ⟨fun z => ρ (base z), fun z => u (base z), c, hc, ⟨r1.comp continuous_base.measurable, Periodic.lift r2,
    fun z => r3 _, ae_lift_slab r4, fun p a b => memLp_lift_box (r5 p a b), by rw [integral_box_base r1]; exact r6⟩,
    ⟨hasWeakGrad_lift h1 g1, fun r hr => ?_⟩, IsDefectExample.prod r1 r3 ⟨h1, h2, h3, h4, h5⟩ h6 h7 h8 k⟩
  refine (memLp_congr_ae ?_).1 (memLp_lift_box (k := k) (g2 r hr))
  exact (ae_restrict_mem measurableSet_box).mono fun z hz => (normGrad_lift u (box_subset_slab hz)).symm

end EntropicTime.Torus
