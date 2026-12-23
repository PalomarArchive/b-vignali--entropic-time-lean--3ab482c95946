module

public import EntropicTime

/-!
# The main theorems, in the vocabulary of `Challenge.lean`

The statements of this file are those of the article for the entropic time `τ^*`, the unique maximizer of the
entropy (`IsEntropicTime`). They are short consequences of the theorems of the other files:

* `two_density_bounds`: a density between two positive constants has a Sobolev entropic time;
* `two_exponential_moments`: the same with exponential moments of `ρ` and `1 / ρ`;
* `ranks_not_uniform_near_jump`: near a jump the ranks do not converge uniformly;
* `discontinuous_entropic_time`: in dimension `D ≥ 5` there are densities between two positive constants with a
  discontinuous entropic time, and the ranks do not converge uniformly;
* `ranks_converge`, `smoothed_leaves_converge`: when the Euler-Lagrange equation has a classical solution, the ranks of a
  uniform birth order converge to it uniformly, and the smoothed leaves converge to its level sets;
* `ranks_converge_poisson`, `smoothed_leaves_converge_poisson`: the same for a Poisson process;
* `jump_smooth_density`, `jump_density_bounded_below`: in every dimension `D ≥ 2` the entropic time can jump across a
  null hypersurface, without singular part in the optimal current;
* `weak_equation_fails_bounded_above`, `weak_equation_fails_bounded_below`: in every dimension `D ≥ 2` the weak
  Euler-Lagrange equation can fail for a density with only one bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime
open Sobolev Moments Threshold

variable {d : ℕ} {ρ u : (Fin (d + 1) → ℝ) → ℝ}

/-! ### The entropic time of a density with two bounds, or two exponential moments -/

lemma finite_of_ne {S : EReal} (h1 : S ≠ ⊥) (h2 : S ≠ ⊤) : ∃ s : ℝ, S = s :=
  ⟨S.toReal, (EReal.coe_toReal h2 h1).symm⟩

lemma entropy_ne_top_of_pos {μ : Measure (Fin (d + 1) → ℝ)}
    {p : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)}
    (h : ∫⁻ x, (F (p x)).toENNReal ∂μ ≠ ⊤) : entropy μ p ≠ ⊤ := by
  rw [entropy, eintegral]
  intro h2
  by_cases h3 : ∫⁻ x, (-F (p x)).toENNReal ∂μ = ⊤
  · rw [h3] at h2; simp at h2
  · rw [← EReal.coe_ennreal_toReal h, ← EReal.coe_ennreal_toReal h3, ← EReal.coe_sub] at h2
    exact EReal.coe_ne_top _ h2

lemma isEntropicTime_of_hasBounds {m M : ℝ} (hb : HasBounds ρ m M) (hu : IsMaximizer ρ u) :
    IsEntropicTime ρ u :=
  ⟨hu, finite_of_ne (hu.entropy_ne_bot hb) (entropy_ne_top_of_pos (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_F_pos_le hb hu.isotone hu.periodic))), fun _ hv => (hu.unique hb hv).1⟩

/-- **Two density bounds** (Theorem 8.2). -/
theorem two_density_bounds {m M : ℝ} (hb : HasBounds ρ m M) :
    ∃ u : (Fin (d + 1) → ℝ) → ℝ, IsEntropicTime ρ u ∧
      (∀ᵐ x ∂volume.restrict (box d), DifferentiableAt ℝ u x ∧ Timelike (grad u x)) ∧
      (∀ e : ℝ, 0 < e → e ≤ 1 / (3 * √(M / m)) →
        IntegrableOn (fun x => (grad u x).1 ^ (1 + e)) (box d) ∧
        ∫ x in box d, (grad u x).1 ^ (1 + e) ≤ 11 * 100 ^ e) ∧
      (∀ p : ℝ, 1 < p → p ^ 2 * (1 + M / m) < (1 + √(M / m)) ^ 2 →
        IntegrableOn (fun x => (grad u x).1 ^ p) (box d)) ∧
      HasWeakGrad u ∧ IsAbsContOnLines u := by
  obtain ⟨u, hu, -, h1, h2, h⟩ := two_bounds_sobolev_maximizer hb
  refine ⟨u, isEntropicTime_of_hasBounds hb hu, h1, h2, fun p hp hc => ?_, h⟩
  obtain ⟨C, hC⟩ := sobolev_maximizer_general hp hc
  exact (hC d ρ u m M hb le_rfl hu).1

/-- **Two exponential moments** (Theorem 8.21). Here `s₁ = 1 / β`, `s₂ = 1 / γ` and `χ = (1 / β + 1 / γ) / 2`. -/
theorem two_exponential_moments {α s₁ s₂ : ℝ} (M₁ M₂ : ℝ) (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs : s₁ + s₂ ≤ 2) :
    ∃ c > 0, ∃ C : ℝ, ∀ (d : ℕ) (ρ : (Fin (d + 1) → ℝ) → ℝ), HasExpMoments ρ α s₁ s₂ M₁ M₂ →
      ∃ u : (Fin (d + 1) → ℝ) → ℝ, IsEntropicTime ρ u ∧
        (∀ᵐ x ∂volume.restrict (box d), DifferentiableAt ℝ u x ∧ Timelike (grad u x)) ∧
        HasWeakGrad u ∧ IsAbsContOnLines u ∧
        ∫⁻ x in box d, ENNReal.ofReal (normGrad u x) ≤ ENNReal.ofReal √2 ∧
        ∫⁻ x in box d, ENNReal.ofReal (normGrad u x * omega ((s₁ + s₂) / 2) c (normGrad u x)) ≤
          ENNReal.ofReal C := by
  obtain ⟨h0, C, h⟩ := two_exponential_moments_exists M₁ M₂ hα hs₁ hs₂ hs
  refine ⟨_, h0, C, fun d ρ hρ => ?_⟩
  obtain ⟨u, hu, h1, h2⟩ := h d ρ hρ
  have hL : IsLogDensity ρ := hρ.isLogDensity hα
  exact ⟨u, ⟨hu, finite_of_ne (entropy_ne_bot_log hL hu)
    (entropy_ne_top_of_pos (lintegral_F_pos_log hL hu.isotone hu.periodic)), h1⟩, h2⟩

/-! ### Sharpness, in every dimension -/

/-- **The critical exponent** (Corollary 8.13). -/
theorem critical_exponent (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    (1 + √Λ) / √(1 + Λ) ≤ Torus.critExp d Λ ∧ Torus.critExp d Λ ≤ 1 + 2 / (√Λ - 1) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := Torus.critExp_bounds hd hΛ
  exact ⟨(le_max_right _ _).trans h1, h2⟩

lemma isEntropicTime_of_example {k : ℕ} {ρ u : (Fin (1 + k + 1) → ℝ) → ℝ} {z : Fin (1 + 1) → ℝ}
    (h : Torus.IsExampleT k ρ u z) : IsEntropicTime ρ u := by
  have hi : IntegrableOn ρ (box (1 + k)) := by
    by_contra hc
    have := h.integral_eq_one
    rw [integral_undef hc] at this
    exact zero_ne_one this
  have : IsFiniteMeasure (mass ρ) := by
    refine ⟨?_⟩
    rw [mass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (h.pos x).le)]
    exact ENNReal.ofReal_lt_top
  obtain ⟨h1, h2⟩ := Torus.finite_of_unique (Complement.mass_ac ρ) h.isMaximizer.isotone h.maximal h.top
  refine ⟨h.isMaximizer, finite_of_ne h1 h2, fun v hv => ?_⟩
  have h3 := (h.maximal v hv.isotone).2.1 (le_antisymm (h.maximal v hv.isotone).1
    (hv.entropy_le u h.isMaximizer.isotone h.isMaximizer.periodic))
  exact (ae_restrict_mem measurableSet_box).mono h3

/-- **Beyond the threshold `1 / β + 1 / γ = 2` no gain of integrability is guaranteed** (Theorem 8.22(b)). -/
theorem no_gain_beyond_threshold (hd : 1 ≤ d) {α s₁ s₂ : ℝ} (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs : 2 < s₁ + s₂) {ω : ℝ → ℝ} (hω : MonotoneOn ω (Ici 0)) (hω0 : ∀ y, 0 ≤ y → 0 ≤ ω y)
    (hωt : ∀ R : ℝ, ∃ y, 0 ≤ y ∧ R ≤ ω y) :
    ∃ (ρ u : (Fin (d + 1) → ℝ) → ℝ) (M₁ M₂ : ℝ) (z : Fin (d + 1) → ℝ), HasExpMoments ρ α s₁ s₂ M₁ M₂ ∧
      IsEntropicTime ρ u ∧ Continuous u ∧ IntegrableOn (normGrad u) (box d) ∧ HasWeakGrad u ∧
      z ∈ interior (box d) ∧
      ∀ U ∈ 𝓝 z, ∫⁻ x in U, ENNReal.ofReal (normGrad u x * ω (normGrad u x)) = ⊤ := by
  obtain ⟨k, rfl⟩ : ∃ k, d = 1 + k := ⟨d - 1, by omega⟩
  obtain ⟨ρ, u, z, h, ⟨M₁, h1⟩, ⟨M₂, h2⟩, hg⟩ := Torus.no_gain_all k hα hs₁ hs₂ hs hω hω0 hωt
  have hn : ∀ x, ‖grad u x‖ ≤ normGrad u x := fun x => by
    rw [Prod.norm_def, normGrad]
    refine max_le ?_ ?_
    · exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖(grad u x).2‖])
    · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (grad u x).1])
  refine ⟨ρ, u, M₁, M₂, Torus.join z fun _ => 1 / 2, ⟨h.measurable.aemeasurable, ae_of_all _ h.pos,
    h.integral_eq_one, h1, h2⟩, isEntropicTime_of_example h, h.continuous, ?_, h.hasWeakGrad, ?_, fun U hU => ?_⟩
  · have hm : AEStronglyMeasurable (grad u) (volume.restrict (box (1 + k))) := by
      refine ((measurable_grad_indicator u).aestronglyMeasurable (μ := volume.restrict (box (1 + k)))).congr ?_
      filter_upwards [ae_box_interior] with x hx
      exact indicator_of_mem (show x ∈ openSlab (1 + k) from hx.2) _
    have hgi : IntegrableOn (grad u) (box (1 + k)) := by
      refine ⟨hm, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      exact h.lintegral_grad.trans_lt ENNReal.one_lt_top
    have hc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (1 + k)) => √(p.1 ^ 2 + ‖p.2‖ ^ 2) := by fun_prop
    refine Integrable.mono' (hgi.norm.const_mul 2) (hc.comp_aestronglyMeasurable hm) (ae_of_all _ fun x => ?_)
    rw [normGrad, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : |(grad u x).1| ≤ ‖grad u x‖ := (Real.norm_eq_abs _).symm.trans_le (norm_fst_le _)
    have h2 : ‖(grad u x).2‖ ≤ ‖grad u x‖ := norm_snd_le _
    have h3 := sq_le_sq' (by linarith [abs_nonneg (grad u x).1, norm_nonneg (grad u x)]) h1
    rw [sq_abs] at h3
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg ‖grad u x‖]
  · have hz : ∀ j, z j ∈ Ioo (0 : ℝ) 1 := fun j => by
      fin_cases j
      · exact h.mem.1
      · exact h.mem.2
    have hw : ∀ i, Torus.join z (fun _ : Fin k => (1 / 2 : ℝ)) i ∈ Ioo (0 : ℝ) 1 := fun i => by
      by_cases hi : (i : ℕ) < 1 + 1
      · simp only [Torus.join, hi, dite_true]; exact hz _
      · simp only [Torus.join, hi, dite_false]; norm_num
    exact mem_interior_iff_mem_nhds.2 (pi_Icc_mem_nhds (fun i => (hw i).1) fun i => (hw i).2)
  · refine top_le_iff.1 ((hg _ (Torus.base_join _ _) U hU).symm.trans_le (lintegral_mono fun x =>
      ENNReal.ofReal_le_ofReal ?_))
    have h0 := norm_nonneg (grad u x)
    exact mul_le_mul (hn x) (hω h0 (h0.trans (hn x)) (hn x)) (hω0 _ h0) (h0.trans (hn x))

/-! ### Near a jump the ranks do not converge uniformly -/

/-- The order used for the ranks is the causal order of the quotient. -/
lemma toric_preorder : (inferInstance : Preorder (Ranks.Toric d)) = Leaves.causalPreorder d := by
  refine Preorder.toLE_injective (LE.ext ?_)
  funext (x : Fin (d + 1) → ℝ) (y : Fin (d + 1) → ℝ)
  refine propext ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have : split (y + shift (-k) - x) = split (y - (x + shift k)) := by
      ext <;> simp [split, shift]; ring
    exact (congrArg Causal this).mpr hk
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have : split (y - (x + shift (-k))) = split (y + shift k - x) := by
      ext <;> simp [split, shift]; ring
    exact (congrArg Causal this).mpr hk

/-- **Near a jump of the entropic time the ranks do not converge uniformly** (Theorem 16.7). -/
theorem ranks_not_uniform_near_jump.{w} {m M : ℝ} (hd : 1 ≤ d) (hb : HasBounds ρ m M) (hu : IsMaximizer ρ u)
    {P : Fin (d + 1) → ℝ} (hP : P 0 ∈ Ioo (0 : ℝ) 1) (hj : liminf u (𝓝 P) < limsup u (𝓝 P))
    {τ : (Fin (d + 1) → ℝ) → ℝ}
    (hτ : ∀ x, x 0 ∈ Ioo (0 : ℝ) 1 → liminf u (𝓝 x) ≤ τ x ∧ τ x ≤ limsup u (𝓝 x)) :
    RanksDeviateAt.{w} ρ τ P (limsup u (𝓝 P) - liminf u (𝓝 P)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  intro Ω _ Q _ X hX hind hlaw K hK hKP η hη
  rw [← toric_preorder]
  exact Ranks.ranks_not_uniform_of_jump hb hu hP hj (τ := τ) hτ hK hKP hη (X := X) hX hind hlaw

/-! ### Dimension `D ≥ 5`: a discontinuous entropic time -/

/-- If `u` takes values `z 0 + κ` and `z 0 - κ` on sets of positive measure near `P`, then it jumps at `P`. -/
lemma jump_le_of_values {P : Fin (d + 1) → ℝ} {κ : ℝ} (hu : IsIsotone u) (hP : slab d ∈ 𝓝 P)
    (h : ∀ N ∈ 𝓝 P, 0 < volume (N ∩ {z | u z = z 0 + κ}) ∧ 0 < volume (N ∩ {z | u z = z 0 - κ})) :
    liminf u (𝓝 P) + 2 * κ ≤ limsup u (𝓝 P) := by
  have hne : ∀ {s : Set (Fin (d + 1) → ℝ)}, (∀ N ∈ 𝓝 P, 0 < volume (N ∩ s)) → ∃ᶠ z in 𝓝 P, z ∈ s := by
    intro s hs hcon
    have h := hs _ hcon
    have h2 : {z | ¬ z ∈ s} ∩ s = ∅ := by ext z; simp
    simp [h2] at h
  have hP' : ∀ᶠ z in 𝓝 P, z ∈ slab d := hP
  have hB1 : IsBoundedUnder (· ≤ ·) (𝓝 P) u := ⟨1, eventually_map.2 (hP'.mono fun z hz => (hu.mem_Icc z hz).2)⟩
  have hB2 : IsBoundedUnder (· ≥ ·) (𝓝 P) u := ⟨0, eventually_map.2 (hP'.mono fun z hz => (hu.mem_Icc z hz).1)⟩
  have hc := (continuous_apply (0 : Fin (d + 1))).continuousAt (x := P)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : P 0 + κ - ε / 2 ≤ limsup u (𝓝 P) := by
    refine le_limsup_of_frequently_le (((hne fun N hN => (h N hN).1).and_eventually
      (hc.eventually (lt_mem_nhds (show P 0 - ε / 2 < P 0 by linarith)))).mono fun z hz => ?_) hB1
    have h1 : u z = z 0 + κ := hz.1
    have h2 : P 0 - ε / 2 < z 0 := hz.2
    linarith
  have h2 : liminf u (𝓝 P) ≤ P 0 - κ + ε / 2 := by
    refine liminf_le_of_frequently_le (((hne fun N hN => (h N hN).2).and_eventually
      (hc.eventually (gt_mem_nhds (show P 0 < P 0 + ε / 2 by linarith)))).mono fun z hz => ?_) hB2
    have h1 : u z = z 0 - κ := hz.1
    have h2 : z 0 < P 0 + ε / 2 := hz.2
    linarith
  linarith

open scoped ContDiff in
/-- **A discontinuous entropic time for a density between two positive constants, in every dimension
`D = d + 1 ≥ 5`** (Theorem 11.1(b)), **and ranks that do not converge uniformly** (Theorem 16.7). -/
theorem discontinuous_entropic_time.{w} {d : ℕ} (hd : 4 ≤ d) :
    ∃ (ρ u : (Fin (d + 1) → ℝ) → ℝ) (c C j M : ℝ),
      -- the density lies between two positive constants
      (0 < c ∧ Measurable ρ ∧ Periodic ρ ∧ (∀ x, c ≤ ρ x ∧ ρ x ≤ C) ∧ ∫ x in box d, ρ x = 1) ∧
      -- `u` is its entropic time, and is equal to `0` and `1` on the faces
      (IsEntropicTime ρ u ∧ (∀ x : Fin (d + 1) → ℝ, x 0 = 0 → u x = 0) ∧
        ∀ x : Fin (d + 1) → ℝ, x 0 = 1 → u x = 1) ∧
      -- it jumps at every point of an interior null segment, where the ranks do not converge uniformly
      (0 < j ∧ (jumpSeg d).Nonempty ∧ ∀ P ∈ jumpSeg d, P ∈ interior (box d) ∧
        liminf u (𝓝 P) + j ≤ limsup u (𝓝 P) ∧ EssDiscontinuousAt u P ∧
        RanksDeviateAt.{w} ρ u P (limsup u (𝓝 P) - liminf u (𝓝 P))) ∧
      -- outside one flat cylinder of dimension `2`, `ρ` and `u` are smooth and `du` is timelike
      (∀ x, x ∉ axes d → ContDiffAt ℝ ∞ ρ x ∧ ContDiffAt ℝ ∞ u x ∧ (x ∈ slab d → Timelike (grad u x))) ∧
      -- `u` is a Sobolev function: the discontinuity is not a jump part of `du`
      (HasWeakGrad u ∧ IsAbsContOnLines u ∧
        ∃ p : ℝ, 1 < p ∧ IntegrableOn (fun x => normGrad u x ^ p) (box d)) ∧
      -- `ρ A(du)` is bounded and the Euler-Lagrange equation holds in the weak sense
      ((∀ᵐ x ∂volume.restrict (box d), ‖current ρ u x‖ ≤ M) ∧
        ∀ φ : (Fin (d + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab d) → Periodic φ →
          (∀ x : Fin (d + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) →
          ∫ x in box d, fderivWithin ℝ φ (slab d) x (current ρ u x) = 0) := by
  obtain ⟨ρ, u, c, C, κ, M, ⟨hc, hρm, hρp, hρb, hρ1⟩, ⟨hiso, hper, hbot, htop, -⟩, ⟨hfin, hmax⟩,
    ⟨hκ, hne, hjump⟩, ⟨hJ, hEL⟩, hreg, hS⟩ := threshold_b_regular hd
  have hu : IsMaximizer ρ u := ⟨hiso, hper, fun σ hσ _ => (hmax σ hσ).1⟩
  have hb : HasBounds ρ c C := ⟨hc, hρm.aemeasurable, Eventually.of_forall hρb, hρ1⟩
  have hsl : ∀ P ∈ jumpSeg d, slab d ∈ 𝓝 P := fun P hP =>
    mem_of_superset (mem_interior_iff_mem_nhds.1 (hjump P hP).1) box_subset_slab
  have hj : ∀ P ∈ jumpSeg d, liminf u (𝓝 P) + 2 * κ ≤ limsup u (𝓝 P) := fun P hP =>
    jump_le_of_values hiso (hsl P hP) (hjump P hP).2.1
  refine ⟨ρ, u, c, C, 2 * κ, M, ⟨hc, hρm, hρp, hρb, hρ1⟩, ⟨isEntropicTime_of_hasBounds hb hu, hbot, htop⟩,
    ⟨by linarith, hne, fun P hP => ⟨(hjump P hP).1, hj P hP, (hjump P hP).2.2 u hiso rfl, ?_⟩⟩, hreg, hS.2,
    hJ, fun φ h1 _ h2 => hEL φ h1 h2⟩
  have hP0 : P 0 ∈ Ioo (0 : ℝ) 1 := by
    have h := abs_lt.1 hP.1
    exact ⟨by linarith, by linarith⟩
  exact ranks_not_uniform_near_jump (by omega) hb hu hP0 (by linarith [hj P hP]) (Ranks.IsMaximizer.between hu)

/-! ### Smoothed leaves of a uniform birth order -/

/-- A continuous positive density lies between two positive constants. -/
lemma exists_hasBounds (hρ : IsDensity ρ) : ∃ m M : ℝ, HasBounds ρ m M := by
  have hc : ContinuousOn ρ (box d) := hρ.continuousOn.mono box_subset_slab
  have h0 : (0 : Fin (d + 1) → ℝ) ∈ box d := ⟨le_rfl, zero_le_one⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_box.exists_isMinOn ⟨0, h0⟩ hc
  obtain ⟨b, hb, hmax⟩ := isCompact_box.exists_isMaxOn ⟨0, h0⟩ hc
  exact ⟨ρ a, ρ b, hρ.pos a (box_subset_slab ha), hc.aemeasurable measurableSet_box,
    (ae_restrict_mem measurableSet_box).mono fun x hx => ⟨hmin hx, hmax hx⟩, hρ.integral_eq_one⟩

/-- A temporal solution is the entropic time of its density. -/
lemma isEntropicTime_of_temporalSolution (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u) :
    IsEntropicTime ρ u := by
  obtain ⟨m, M, hb⟩ := exists_hasBounds hρ
  exact isEntropicTime_of_hasBounds hb (isMaximizer_of_temporalSolution hρ hu)

/-- **Uniform convergence of the ranks, at an exponential rate** (Corollary 15.4). -/
theorem ranks_converge (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin (d + 1) → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = mass ρ) :
    IsEntropicTime ρ u ∧ ∀ δ > 0, ∃ θ > 0,
      (∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
        Leaves.rankDev u δ (fun i : Fin N => X i ω) ≤ Real.exp (-(θ * N))) ∧
      ∀ᶠ N : ℕ in atTop, P {ω | ¬ Leaves.rankDev u δ (fun i : Fin N => X i ω) ≤ Real.exp (-(θ * N))} ≤
        ENNReal.ofReal (Real.exp (-(θ * √N))) := by
  refine ⟨isEntropicTime_of_temporalSolution hρ hu, fun δ hδ => ?_⟩
  obtain ⟨θ₁, h1, h2⟩ := RankLimit.ranks_exponential hρ hu hX hind hlaw δ hδ
  obtain ⟨θ₂, h3, h4⟩ := RankLimit.ranks_converge hρ hu hδ
  obtain ⟨θ₃, h5, h6⟩ := h4.sequence hX hind hlaw
  have hle : ∀ {a b c : ℝ}, a ≤ b → 0 ≤ c → Real.exp (-(b * c)) ≤ Real.exp (-(a * c)) := fun h h' =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h h'))
  refine ⟨min θ₁ (min θ₂ θ₃), lt_min h1 (lt_min h3 h5), ?_, ?_⟩
  · filter_upwards [h2] with ω hω
    filter_upwards [hω] with N hN
    exact hN.trans (hle (min_le_left _ _) N.cast_nonneg)
  · filter_upwards [h6] with N hN
    refine le_trans (measure_mono ?_) (hN.trans (ENNReal.ofReal_le_ofReal
      (hle ((min_le_right _ _).trans (min_le_right _ _)) (Real.sqrt_nonneg _))))
    intro ω hω h
    exact hω (h.trans (hle ((min_le_right _ _).trans (min_le_left _ _)) N.cast_nonneg))

/-- **The smoothed leaves converge to the leaves of the entropic time** (Theorem 17.7, Corollary 17.9). -/
theorem smoothed_leaves_converge (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin (d + 1) → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = mass ρ)
    {K : ℝ → ℝ} {R : ℝ} (hK : Leaves.IsKernel K R)
    {ε : ℕ → ℝ} (hε : ∀ N, 0 < ε N) (hε0 : Tendsto ε atTop (𝓝 0))
    (hεN : Tendsto (fun N : ℕ => N * ε N ^ (d + 1) / Real.log N) atTop atTop)
    {η s : ℝ} (hη : 0 < η) (hs : 0 < s) :
    (∀ κ > 0, Tendsto (fun N : ℕ =>
      P {ω | κ ≤ Leaves.leafDev K (ε N) u η s (fun i : Fin N => X i ω)}) atTop (𝓝 0)) ∧
    ∃ θ > 0, ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      Leaves.leafDev K (ε N) u η s (fun i : Fin N => X i ω) ≤ Real.exp (-(θ * N)) :=
  RankLimit.smoothed_leaves_converge' hρ hu hK hX hind hlaw hε hε0 hεN hη hs

/-- **The ranks converge uniformly, for a Poisson process of intensity `ν ρ dx`.** -/
theorem ranks_converge_poisson (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin (d + 1) → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = mass ρ)
    {M : ℝ≥0 → Ω → ℕ} (hM : ∀ ν, Measurable (M ν)) (hMlaw : ∀ ν, P.map (M ν) = poissonMeasure ν)
    (hMX : ∀ ν, IndepFun (M ν) (fun ω i => X i ω) P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ > 0, ∀ᶠ ν : ℝ≥0 in atTop,
      P {ω | ¬ Leaves.rankDev u δ (fun i : Fin (M ν ω) => X i ω) ≤ Real.exp (-(θ * ν))} ≤ ENNReal.ofReal (1 / ν) :=
  RankLimit.ranks_converge_poisson_count hρ hu hX hind hlaw hM hMlaw hMX hδ

/-- **The smoothed leaves converge, for a Poisson process of intensity `ν ρ dx`** (Theorem 17.7, Corollary 17.9). -/
theorem smoothed_leaves_converge_poisson (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin (d + 1) → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = mass ρ)
    {M : ℝ≥0 → Ω → ℕ} (hM : ∀ ν, Measurable (M ν)) (hMlaw : ∀ ν, P.map (M ν) = poissonMeasure ν)
    (hMX : ∀ ν, IndepFun (M ν) (fun ω i => X i ω) P)
    {K : ℝ → ℝ} {R : ℝ} (hK : Leaves.IsKernel K R)
    {ε : ℝ≥0 → ℝ} (hε : ∀ ν, 0 < ε ν) (hε0 : Tendsto ε atTop (𝓝 0))
    (hεν : Tendsto (fun ν : ℝ≥0 => ν * ε ν ^ (d + 1) / Real.log ν) atTop atTop)
    {η s : ℝ} (hη : 0 < η) (hs : 0 < s) :
    (∀ κ > 0, Tendsto (fun ν : ℝ≥0 =>
      P {ω | κ ≤ Leaves.leafDev K (ε ν) u η s (fun i : Fin (M ν ω) => X i ω)}) atTop (𝓝 0)) ∧
    ∃ θ > 0, ∀ᶠ ν : ℝ≥0 in atTop,
      P {ω | ¬ Leaves.leafDev K (ε ν) u η s (fun i : Fin (M ν ω) => X i ω) ≤ Real.exp (-(θ * ν))} ≤
        ENNReal.ofReal (1 / ν) :=
  (RankLimit.leaves_converge_poisson_count hρ hu hX hind hlaw hM hMlaw hMX hK hε hε0 hεν hη hs).symm

/-! ### Discontinuities and failures of the weak equation in every dimension `D ≥ 2` -/

section Examples
open Torus

open scoped ContDiff in
/-- **A jump across a null hypersurface, for a smooth density** (Theorem 10.6 and the products with a flat torus). -/
theorem jump_smooth_density (k : ℕ) {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ ρ u : (Fin (1 + k + 1) → ℝ) → ℝ,
      (ContDiffOn ℝ ∞ ρ (slab (1 + k)) ∧ PeriodicLT L ρ ∧ (∃ M, ∀ z ∈ slab (1 + k), ρ z ≤ M) ∧
        (∀ n : ℕ, ∀ z ∈ nullT k L, iteratedFDerivWithin ℝ n ρ (slab (1 + k)) z = 0) ∧
        (∀ z ∈ nullT k L, ρ z = 0) ∧ (∀ z ∈ slab (1 + k), z ∉ nullT k L → 0 < ρ z) ∧
        ∫ z in cellT k L, ρ z = 1 ∧ IntegrableOn (fun z => ρ z * Real.log (ρ z)) (cellT k L)) ∧
      IsJumpExample k L c ρ u :=
  jump_without_defect_smooth_all k hL hc

open scoped ContDiff in
/-- **A jump across a null hypersurface, for a density bounded below** (Theorem 10.7, with another profile and
the critical exponent `12 / 11`). -/
theorem jump_density_bounded_below (k : ℕ) {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ ρ u : (Fin (1 + k + 1) → ℝ) → ℝ,
      (ContDiffOn ℝ ∞ ρ (slab (1 + k) \ nullT k L) ∧ PeriodicLT L ρ ∧ (∃ m > 0, ∀ z ∈ slab (1 + k), m ≤ ρ z) ∧
        (∀ δ > 0, ∃ M, ∀ z : Fin (1 + k + 1) → ℝ, z 0 ∈ Icc δ (1 - δ) → ρ z ≤ M) ∧
        ∫ z in cellT k L, ρ z = 1) ∧
      ((∀ p : ℝ≥0∞, MemLp ρ p (volume.restrict (cellT k L)) ↔ p < 12 / 11) ∧
        IntegrableOn (fun z => ρ z * Real.log (ρ z)) (cellT k L)) ∧
      (∀ z ∈ nullT k L, z 0 = 1 / 2 → ContinuousAt ρ z) ∧
      IsJumpExample k L c ρ u :=
  jump_low_all k hL hc

/-- **The weak equation can fail for a density bounded above** (Theorem 10.1, second density). -/
theorem weak_equation_fails_bounded_above (k : ℕ) :
    ∃ (ρ u : (Fin (1 + k + 1) → ℝ) → ℝ) (C : ℝ),
      (Measurable ρ ∧ Periodic (d := 1 + k) ρ ∧ (∀ z, 0 ≤ ρ z ∧ ρ z ≤ C) ∧
        (∀ᵐ z ∂(volume.restrict (slab (1 + k))), 0 < ρ z) ∧ ∫ z in box (1 + k), ρ z = 1) ∧
      LipschitzWith 32 u ∧ IsDefectExample k ρ u :=
  weak_equation_can_fail_all k

/-- **The weak equation can fail for a density bounded below** (Theorem 10.1, first density). -/
theorem weak_equation_fails_bounded_below (k : ℕ) :
    ∃ (ρ u : (Fin (1 + k + 1) → ℝ) → ℝ) (c : ℝ), 0 < c ∧
      (Measurable ρ ∧ Periodic (d := 1 + k) ρ ∧ (∀ z, 0 ≤ ρ z) ∧
        (∀ᵐ z ∂(volume.restrict (slab (1 + k))), c ≤ ρ z) ∧
        (∀ p : ℝ, 1 ≤ p → p < 2 → MemLp ρ (ENNReal.ofReal p) (volume.restrict (box (1 + k)))) ∧
        ∫ z in box (1 + k), ρ z = 1) ∧
      (HasWeakGrad (d := 1 + k) u ∧
        ∀ r : ℝ, 1 ≤ r → MemLp (normGrad (d := 1 + k) u) (ENNReal.ofReal r) (volume.restrict (box (1 + k)))) ∧
      IsDefectExample k ρ u :=
  weak_equation_can_fail_low_all k

end Examples

end EntropicTime
