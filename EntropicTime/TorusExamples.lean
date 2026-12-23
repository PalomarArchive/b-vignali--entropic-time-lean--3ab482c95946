module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.TorusLift
public import EntropicTime.NoGain2

/-!
# Critical exponents in every dimension `D ≥ 2`

The examples of `Sharp.lean` and `NoGain2.lean` live on the slab `[0, 1] × ℝ / ℤ`, of dimension `2`. Here they
are multiplied by the flat torus `ℝ ^ k / ℤ ^ k` of volume one: the statements hold in every dimension
`D = k + 2 ≥ 2`, as in the article. The slab of dimension `D` is `slab (1 + k)`, a point is `z = (x, y)` with
`x = base z ∈ ℝ ^ 2` and `y = fib z ∈ ℝ ^ k`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Torus
open EntropicTime.Sobolev EntropicTime.Complement EntropicTime.Moments EntropicTime.Laminate

variable {d k : ℕ}

/-! ### Uniqueness implies a finite entropy -/

/-- If `u` is the only maximizer (on the fundamental domain) then its entropy is finite. If it were `-∞`, the
constant `0` would be a maximizer; if it were `+∞`, `u / 2` would be one. -/
lemma finite_of_unique {μ : Measure (Fin (d + 1) → ℝ)} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume.restrict (openSlab d)) {u : (Fin (d + 1) → ℝ) → ℝ} (hu : IsIsotone u)
    (hmax : ∀ σ, IsIsotone σ → entropy μ (grad σ) ≤ entropy μ (grad u) ∧
      (entropy μ (grad σ) = entropy μ (grad u) ↔ EqOn σ u (box d)))
    (h1 : ∀ x, x 0 = 1 → u x = 1) : entropy μ (grad u) ≠ ⊥ ∧ entropy μ (grad u) ≠ ⊤ := by
  have hbox : (1 : Fin (d + 1) → ℝ) ∈ box d := ⟨fun _ => zero_le_one, le_rfl⟩
  constructor
  · intro hb
    have h0 : IsIsotone fun _ : Fin (d + 1) → ℝ => (0 : ℝ) := ⟨fun _ _ => by simp, fun _ _ _ _ _ => le_rfl⟩
    obtain ⟨c1, c2⟩ := hmax _ h0
    have := c2.1 (le_antisymm c1 (by rw [hb]; exact bot_le)) hbox
    rw [h1 1 rfl] at this
    exact zero_ne_one this
  · intro ht
    have hv : IsIsotone fun x => 1 / 2 * u x := ⟨fun x hx => by
      have := hu.mem_Icc x hx; constructor <;> linarith [this.1, this.2], fun x hx y hy h => by
      have := hu.isotone x hx y hy h; linarith⟩
    have hg : ∀ᵐ x ∂μ, grad (fun x => 1 / 2 * u x) x = (1 / 2 : ℝ) • grad u x := by
      filter_upwards [hμ.ae_le (ae_restrict_mem measurableSet_openSlab),
        hμ.ae_le (ae_restrict_of_ae (ae_differentiableAt_of_isotone hu))] with x hx hd
      exact grad_comp hx (hd hx) (by simpa using (hasDerivAt_id (u x)).const_mul (1 / 2 : ℝ))
    -- `F (p / 2) = F p - log 2`
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hF : ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
        (F p).toENNReal ≤ (F ((1 / 2 : ℝ) • p)).toENNReal + ENNReal.ofReal (Real.log 2) ∧
        (-F ((1 / 2 : ℝ) • p)).toENNReal ≤ (-F p).toENNReal + ENNReal.ofReal (Real.log 2) := fun p => by
      by_cases hp : Timelike p
      · obtain ⟨hp', e⟩ := log_q_smul (a := 1 / 2) (by norm_num) hp
        rw [one_div, Real.log_inv] at e
        rw [F_of_timelike hp, F_of_timelike hp', one_div 2, e]
        simp only [← EReal.coe_neg, EReal.real_coe_toENNReal]
        constructor
        · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
          rw [← one_div]; linarith
        · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
          rw [← one_div]; linarith
      · have hp' : ¬ Timelike ((1 / 2 : ℝ) • p) := fun h => hp (by
          have := (log_q_smul (a := 2) two_pos h).1
          rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at this)
        rw [F_of_not_timelike hp, F_of_not_timelike hp']
        constructor <;> exact le_self_add
    have hneg : ∫⁻ x, (-F (grad u x)).toENNReal ∂μ ≠ ⊤ := fun h => by
      rw [entropy, eintegral, h] at ht; simp at ht
    have hpos : ∫⁻ x, (F (grad u x)).toENNReal ∂μ = ⊤ := by
      by_contra h
      rw [entropy, eintegral, ← EReal.coe_ennreal_toReal h, ← EReal.coe_ennreal_toReal hneg, ← EReal.coe_sub] at ht
      exact EReal.coe_ne_top _ ht
    have hct : ∫⁻ _, ENNReal.ofReal (Real.log 2) ∂μ ≠ ⊤ := by
      rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have h3 : ∫⁻ x, (F ((1 / 2 : ℝ) • grad u x)).toENNReal ∂μ = ⊤ := by
      have h4 := lintegral_mono (μ := μ) fun x => (hF (grad u x)).1
      rw [hpos, lintegral_add_right _ measurable_const, top_le_iff] at h4
      exact (ENNReal.add_eq_top.1 h4).resolve_right hct
    have h5 : ∫⁻ x, (-F ((1 / 2 : ℝ) • grad u x)).toENNReal ∂μ ≠ ⊤ := by
      have h4 := lintegral_mono (μ := μ) fun x => (hF (grad u x)).2
      rw [lintegral_add_right _ measurable_const] at h4
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hneg, hct⟩) h4
    have h6 : entropy μ (grad fun x => 1 / 2 * u x) = ⊤ := by
      rw [entropy_congr hg, entropy, eintegral, h3, ← EReal.coe_ennreal_toReal h5]
      exact EReal.top_sub_coe _
    have := (hmax _ hv).2.1 (h6.trans ht.symm) hbox
    simp only [h1 1 rfl] at this
    norm_num at this

/-! ### The common structure of the examples -/

/-- The properties of the examples of `NoGain.lean` (`Laminate.IsExample`), on the slab
`[0, 1] × ℝ ^ (1 + k) / ℤ ^ (1 + k)` of dimension `D = k + 2`: `ρ > 0` is a measurable periodic density of
integral one; `u` is its entropic time: it maximizes the entropy among **all** isotone functions with values in
`[0, 1]`, and it is the only maximizer; `u` is continuous, equal to `0` and `1` on the faces, in `W^{1, 1}` (its
pointwise differential is its weak differential, and `∫ |du| ≤ 1`); `ρ` and `u` depend on the first two
coordinates only; and `u` is locally Lipschitz in the interior of the fundamental domain away from the flat torus
`{z} × 𝕋 ^ k`, where `z` is an interior point of the base. -/
structure IsExampleT (k : ℕ) (ρ u : (Fin (1 + k + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ) : Prop where
  mem : z 0 ∈ Ioo (0 : ℝ) 1 ∧ z 1 ∈ Ioo (0 : ℝ) 1
  measurable : Measurable ρ
  periodic : Periodic ρ
  pos : ∀ x, 0 < ρ x
  integral_eq_one : ∫ x in box (1 + k), ρ x = 1
  isMaximizer : IsMaximizer ρ u
  maximal : ∀ σ, IsIsotone σ → entropy (mass ρ) (grad σ) ≤ entropy (mass ρ) (grad u) ∧
    (entropy (mass ρ) (grad σ) = entropy (mass ρ) (grad u) ↔ EqOn σ u (box (1 + k)))
  continuous : Continuous u
  bottom : ∀ x, x 0 = 0 → u x = 0
  top : ∀ x, x 0 = 1 → u x = 1
  lipschitz : ∀ x : Fin (1 + k + 1) → ℝ, base x 0 ∈ Ioo (0 : ℝ) 1 → base x 1 ∈ Ioo (0 : ℝ) 1 → base x ≠ z →
    ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L u U
  hasWeakGrad : HasWeakGrad u
  lintegral_grad : ∫⁻ x in box (1 + k), ENNReal.ofReal ‖grad u x‖ ≤ 1
  invariant : ∀ x x' : Fin (1 + k + 1) → ℝ, base x = base x' → ρ x = ρ x' ∧ u x = u x'

lemma lipschitzWith_base : LipschitzWith 1 (base : (Fin (d + k + 1) → ℝ) → _) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist x y _

/-- Measurability of the norm of the differential on the fundamental domain. -/
lemma aemeasurable_norm_grad (u : (Fin (d + 1) → ℝ) → ℝ) :
    AEMeasurable (fun x => ENNReal.ofReal ‖grad u x‖) (volume.restrict (box d)) := by
  have h : AEStronglyMeasurable (grad u) (volume.restrict (box d)) := by
    refine ((measurable_grad_indicator u).aestronglyMeasurable (μ := volume.restrict (box d))).congr ?_
    filter_upwards [ae_box_interior] with x hx
    exact indicator_of_mem (show x ∈ openSlab d from hx.2) _
  exact h.norm.aemeasurable.ennreal_ofReal

/-- **The product of an example by the flat torus is an example.** -/
theorem IsExample.lift {ρ u : (Fin (1 + 1) → ℝ) → ℝ} {z : Fin (1 + 1) → ℝ} (h : IsExample ρ u z) (k : ℕ) :
    IsExampleT k (fun x => ρ (base x)) (fun x => u (base x)) z := by
  have hρ := h.measurable.aemeasurable (μ := volume.restrict (box 1))
  have hp : IsProbabilityMeasure (mass (d := 1) ρ) := by
    have hi : IntegrableOn ρ (box 1) := by
      by_contra hc
      have := h.integral_eq_one
      rw [integral_undef hc] at this
      exact zero_ne_one this
    refine ⟨?_⟩
    rw [mass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (h.pos x).le), h.integral_eq_one,
      ENNReal.ofReal_one]
  obtain ⟨hb, ht⟩ := finite_of_unique (Complement.mass_ac ρ) h.isMaximizer.isotone h.maximal h.top
  have hm := fun σ (hσ : IsIsotone σ) => maximal_lift_box (k := k) hρ hb ht h.maximal h.continuous.continuousOn
    h.bottom h.top hσ
  refine ⟨h.mem, h.measurable.comp continuous_base.measurable, Periodic.lift h.periodic, fun x => h.pos _, ?_,
    ⟨IsIsotone.lift h.isMaximizer.isotone, Periodic.lift h.isMaximizer.periodic, fun σ hσ _ => (hm σ hσ).1⟩, hm,
    h.continuous.comp continuous_base, fun x hx => h.bottom _ hx, fun x hx => h.top _ hx, fun x h0 h1 hx => ?_,
    hasWeakGrad_lift h.continuous h.hasWeakGrad, ?_, fun x x' hx => by simp only [hx, and_self]⟩
  · rw [integral_lift_box hρ.aestronglyMeasurable, h.integral_eq_one]
  · obtain ⟨L, U, hU, hL⟩ := h.lipschitz _ h0 h1 hx
    exact ⟨L * 1, base ⁻¹' U, continuous_base.continuousAt hU,
      hL.comp lipschitzWith_base.lipschitzOnWith (mapsTo_preimage _ _)⟩
  · refine le_of_eq_of_le ?_ h.lintegral_grad
    rw [← lintegral_lift_box (k := k) (aemeasurable_norm_grad u)]
    exact setLIntegral_congr_fun measurableSet_box fun x hx => by
      rw [norm_grad_lift u (box_subset_slab hx)]

/-- An integral of the differential that is infinite near `z` stays infinite near every point of the torus
`{z} × 𝕋 ^ k`. -/
lemma divergence_lift {u : (Fin (1 + 1) → ℝ) → ℝ} {z : Fin (1 + 1) → ℝ} (hz : z 0 ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ}
    (H : ∀ V ∈ 𝓝 z, ∫⁻ x in V, ENNReal.ofReal (f ‖grad (d := 1) u x‖) = ⊤) {w : Fin (1 + k + 1) → ℝ}
    (hw : base w = z) {U : Set (Fin (1 + k + 1) → ℝ)} (hU : U ∈ 𝓝 w) :
    ∫⁻ x in U, ENNReal.ofReal (f ‖grad (fun x : Fin (1 + k + 1) → ℝ => u (base x)) x‖) = ⊤ := by
  subst hw
  exact lintegral_eq_top_lift (f := fun x => ENNReal.ofReal (f ‖grad (d := 1) u x‖))
    (fun x hx => by rw [norm_grad_lift u (openSlab_subset hx)]) hz H hU

/-! ### Theorem 8.12 -/

/-- **Sharpness of the exponent, in every dimension `D = k + 2 ≥ 2`** (Theorem 8.12). For every `Λ > 1`
there are a density `ρ` on the slab `[0, 1] × ℝ ^ (1 + k) / ℤ ^ (1 + k)` with values in `[1/√Λ, √Λ]`, hence of
contrast at most `Λ`, and a point `z` in the interior of the base, such that the entropic time `u` of `ρ` has
all the properties of `IsExampleT` (unique maximizer among all isotone functions, continuous, in `W^{1, 1}`,
independent of the torus variable), and `∫_U |du| ^ p = ∞` for every `p ≥ (√Λ + 1) / (√Λ - 1)` and every
neighborhood `U` of every point `w` over `z`.

`|·|` is the norm `max |∂_t u| |∂_x u|`, with `|∂_x u|` Euclidean. The article states this on the cylinder of
height and circumference `1/2` times a torus of volume one; here all sides have length one. In dimension `2` the
two are exchanged by a dilation; in dimension `D ≥ 3` the sides of the torus are not dilated in the article, and
the statement here is the one for the product of the dilated cylinder by the torus of side one. -/
theorem sharp_exponent_all (k : ℕ) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ (ρ u : (Fin (1 + k + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ), IsExampleT k ρ u z ∧
      (∀ x, 1 / √Λ ≤ ρ x ∧ ρ x ≤ √Λ) ∧
      ∀ p, (√Λ + 1) / (√Λ - 1) ≤ p → ∀ w : Fin (1 + k + 1) → ℝ, base w = z → ∀ U ∈ 𝓝 w,
        ∫⁻ x in U, ENNReal.ofReal (‖grad u x‖ ^ p) = ⊤ := by
  obtain ⟨ρ, u, z, hz, ⟨hm, hp, hb, hi⟩, hM, hmax, ⟨hc, h0, h1, hL⟩, ⟨hw, hg⟩, hd⟩ := sharp_exponent hΛ
  have hE : IsExample ρ u z := ⟨hz, hm, hp, fun x => (by positivity : 0 < 1 / √Λ).trans_le (hb x).1, hi, hM,
    hmax, hc, h0, h1, hL, hw, hg⟩
  exact ⟨_, _, z, IsExample.lift hE k, fun x => hb _, fun p hp w hw U hU =>
    divergence_lift (f := fun y => y ^ p) hz.1 (hd p hp) hw hU⟩

/-! ### Theorem 8.22 -/

/-- **Theorem 8.22(a) in every dimension `D = k + 2 ≥ 2`**: the form of the gain is sharp. The constant `K`
depends only on `α`, `s₁ = 1/β`, `s₂ = 1/γ`, not on the dimension. See `Laminate.gain_sharp`. -/
theorem gain_sharp_all {α s₁ s₂ : ℝ} (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs0 : 0 < s₁ + s₂)
    (hs : s₁ + s₂ ≤ 2) : ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ,
    ∃ (ρ u : (Fin (1 + k + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ), IsExampleT k ρ u z ∧
      (∃ M, ExpMoment (volume.restrict (box (1 + k))) ρ α s₁ M) ∧
      (∃ M, ExpMoment (volume.restrict (box (1 + k))) (fun x => 1 / ρ x) α s₂ M) ∧
      ∀ w : Fin (1 + k + 1) → ℝ, base w = z → ∀ U ∈ 𝓝 w, ∫⁻ x in U, ENNReal.ofReal
        (‖grad u x‖ * omega ((s₁ + s₂) / 2) K ‖grad u x‖) = ⊤ := by
  obtain ⟨K, hK, ρ, u, z, hE, ⟨M₁, h1⟩, ⟨M₂, h2⟩, hd⟩ := gain_sharp hα hs₁ hs₂ hs0 hs
  exact ⟨K, hK, fun k => ⟨_, _, z, IsExample.lift hE k, ⟨M₁, expMoment_lift h1⟩, ⟨M₂, expMoment_lift h2⟩,
    fun w hw U hU => divergence_lift (f := fun y => y * omega ((s₁ + s₂) / 2) K y) hE.mem.1 hd hw hU⟩⟩

/-- **Theorem 8.22(b) in every dimension `D = k + 2 ≥ 2`**: beyond the threshold `1/β + 1/γ = 2` no gain is
guaranteed. See `Laminate.no_gain`. -/
theorem no_gain_all (k : ℕ) {α s₁ s₂ : ℝ} (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs : 2 < s₁ + s₂)
    {ω : ℝ → ℝ} (hω : MonotoneOn ω (Ici 0)) (hω0 : ∀ y, 0 ≤ y → 0 ≤ ω y)
    (hωt : ∀ R : ℝ, ∃ y, 0 ≤ y ∧ R ≤ ω y) :
    ∃ (ρ u : (Fin (1 + k + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ), IsExampleT k ρ u z ∧
      (∃ M, ExpMoment (volume.restrict (box (1 + k))) ρ α s₁ M) ∧
      (∃ M, ExpMoment (volume.restrict (box (1 + k))) (fun x => 1 / ρ x) α s₂ M) ∧
      ∀ w : Fin (1 + k + 1) → ℝ, base w = z → ∀ U ∈ 𝓝 w,
        ∫⁻ x in U, ENNReal.ofReal (‖grad u x‖ * ω ‖grad u x‖) = ⊤ := by
  obtain ⟨ρ, u, z, hE, ⟨M₁, h1⟩, ⟨M₂, h2⟩, hd⟩ := no_gain hα hs₁ hs₂ hs hω hω0 hωt
  exact ⟨_, _, z, IsExample.lift hE k, ⟨M₁, expMoment_lift h1⟩, ⟨M₂, expMoment_lift h2⟩,
    fun w hw U hU => divergence_lift (f := fun y => y * ω y) hE.mem.1 hd hw hU⟩

/-- **Theorem 8.22(c), lower bound, in every dimension `D = k + 2 ≥ 2`.** See `Laminate.no_gain_lower`. -/
theorem no_gain_lower_all (k : ℕ) {Ψ : ℝ → ℝ} (hΨ : MonotoneOn Ψ (Ici 0)) (hΨ0 : ∀ y, 0 ≤ y → 0 ≤ Ψ y) :
    ∃ (ρ u : (Fin (1 + k + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ), IsExampleT k ρ u z ∧ (∀ x, 1 / 4 ≤ ρ x) ∧
      IntegrableOn (fun x => Ψ (ρ x)) (box (1 + k)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ w : Fin (1 + k + 1) → ℝ, base w = z → ∀ U ∈ 𝓝 w,
        ∫⁻ x in U, ENNReal.ofReal (‖grad u x‖ ^ (1 + ε)) = ⊤ := by
  obtain ⟨ρ, u, z, hE, hb, hi, hd⟩ := no_gain_lower hΨ hΨ0
  exact ⟨_, _, z, IsExample.lift hE k, fun x => hb _, integrableOn_lift_box (f := fun x => Ψ (ρ x)) hi,
    fun ε hε w hw U hU => divergence_lift (f := fun y => y ^ (1 + ε)) hE.mem.1 (hd ε hε) hw hU⟩

/-- **Theorem 8.22(c), upper bound, in every dimension `D = k + 2 ≥ 2`.** See `Laminate.no_gain_upper`. -/
theorem no_gain_upper_all (k : ℕ) {Ψ : ℝ → ℝ} (hΨ : MonotoneOn Ψ (Ici 0)) (hΨ0 : ∀ y, 0 ≤ y → 0 ≤ Ψ y) :
    ∃ (ρ u : (Fin (1 + k + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ), IsExampleT k ρ u z ∧ (∀ x, ρ x ≤ 4) ∧
      IntegrableOn (fun x => Ψ (1 / ρ x)) (box (1 + k)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ w : Fin (1 + k + 1) → ℝ, base w = z → ∀ U ∈ 𝓝 w,
        ∫⁻ x in U, ENNReal.ofReal (‖grad u x‖ ^ (1 + ε)) = ⊤ := by
  obtain ⟨ρ, u, z, hE, hb, hi, hd⟩ := no_gain_upper hΨ hΨ0
  exact ⟨_, _, z, IsExample.lift hE k, fun x => hb _, integrableOn_lift_box (f := fun x => Ψ (1 / ρ x)) hi,
    fun ε hε w hw U hU => divergence_lift (f := fun y => y ^ (1 + ε)) hE.mem.1 (hd ε hε) hw hU⟩

/-! ### Corollary 8.13 -/

/-- `p` is an admissible exponent for the contrast `Λ` on the slab `[0, 1] × ℝ ^ n / ℤ ^ n`, of dimension
`n + 1`: for every density of contrast at most `Λ`, the differential of every maximizer of the entropy is in
`L ^ p` on the whole slab, up to the faces. -/
def Admissible (n : ℕ) (Λ p : ℝ) : Prop :=
  ∀ (ρ u : (Fin (n + 1) → ℝ) → ℝ) (m M : ℝ), HasBounds ρ m M → M ≤ Λ * m → IsMaximizer ρ u →
    IntegrableOn (fun x => ‖grad u x‖ ^ p) (box n)

/-- The critical exponent for the integrability up to the faces. -/
noncomputable def critExpGlobal (n : ℕ) (Λ : ℝ) : ℝ := sSup {p | 1 ≤ p ∧ Admissible n Λ p}

lemma Admissible.loc {n : ℕ} {Λ p : ℝ} (h : Admissible n Λ p) : LocAdmissible n Λ p := by
  intro ρ u m M hb hΛ hu K hK hKs
  have hi := h ρ u m M hb hΛ hu
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set T : Set (Fin n → ℤ) := Icc (fun _ => -(⌈R⌉ + 1)) (fun _ => ⌈R⌉ + 1)
  have hT : T.Finite := finite_Icc _ _
  have hcov : K ⊆ ⋃ j ∈ T, (fun x => x + shift j) ⁻¹' box n := fun x hx => by
    refine mem_iUnion₂.2 ⟨fun i => -⌊x i.succ⌋, ?_, ?_⟩
    · have h2 : ∀ i : Fin n, |x i.succ| ≤ R := fun i => (norm_le_pi_norm x i.succ).trans (hR x hx)
      constructor <;> intro i <;> have h3 := abs_le.1 (h2 i) <;> have h4 := Int.le_ceil R
      · have : ⌊x i.succ⌋ ≤ ⌈R⌉ := Int.floor_le_ceil _ |>.trans (Int.ceil_mono h3.2)
        show -(⌈R⌉ + 1) ≤ -⌊x i.succ⌋; omega
      · have : -⌈R⌉ ≤ ⌊x i.succ⌋ := Int.le_floor.2 (by push_cast; linarith)
        show -⌊x i.succ⌋ ≤ ⌈R⌉ + 1; omega
    · have h2 : x ∈ slab n := openSlab_subset (hKs hx)
      constructor <;> intro i <;> refine Fin.cases ?_ (fun j => ?_) i
      · simpa [shift] using h2.1
      · simp [shift, Int.floor_le]
      · simpa [shift] using h2.2
      · have := Int.lt_floor_add_one (x j.succ)
        simp only [shift, Pi.add_apply, Fin.cons_succ, Int.cast_neg, Pi.one_apply]
        linarith
  refine IntegrableOn.mono_set ((integrableOn_finite_biUnion hT).2 fun j _ => ?_) hcov
  have h2 := ((measurePreserving_add_right (volume : Measure (Fin (n + 1) → ℝ)) (shift j)).integrableOn_comp_preimage
    (measurableEmbedding_addRight _)).2 hi
  refine h2.congr_fun (fun x hx => ?_) (measurableSet_box.preimage (measurable_add_const _))
  have hx' : x ∈ slab n := by
    have := box_subset_slab hx
    simpa [slab, shift] using this
  simp only [Function.comp_apply, grad_periodic hu.periodic hx']

/-- An admissible exponent in dimension `n + k + 1` is admissible in dimension `n + 1`: the critical exponent
does not increase with the dimension. -/
theorem Admissible.of_product {n k : ℕ} {Λ p : ℝ} (h : Admissible (n + k) Λ p) : Admissible n Λ p := by
  intro ρ u m M hb hΛ hu
  have h1 := h _ _ m M (hasBounds_lift (k := k) hb) hΛ (isMaximizer_lift hb hu)
  have h2 : AEStronglyMeasurable (fun x => ‖grad u x‖ ^ p) (volume.restrict (box n)) := by
    have h3 := (aemeasurable_norm_grad u).ennreal_toReal.pow_const p
    refine h3.aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (norm_nonneg _)]
  refine ((measurePreserving_base_box (d := n) (k := k)).integrable_comp h2).1 ?_
  exact h1.congr_fun (fun x hx => by simp only [Function.comp_apply, norm_grad_lift u (box_subset_slab hx)])
    measurableSet_box

/-- A larger range of admissible exponents than in the article, from `Sobolev.sobolev_maximizer_general`, in
every dimension. -/
theorem admissible_of_lt {n : ℕ} {Λ p : ℝ} (hp : 1 < p) (hc : p ^ 2 * (1 + Λ) < (1 + √Λ) ^ 2) :
    Admissible n Λ p := by
  intro ρ u m M hb hΛ' hu
  obtain ⟨C, H⟩ := sobolev_maximizer_general hp hc
  refine (H n ρ u m M hb ((div_le_iff₀ hb.pos).2 hΛ') hu).1.congr ?_
  have hx := (sobolev_maximizer hb hu (e := 1 / (3 * √(M / m)))
    (by have := hb.pos; have := this.trans_le hb.le; positivity) le_rfl).1
  filter_upwards [hx] with x hx
  have h4 : 0 ≤ (grad u x).1 := (norm_nonneg _).trans hx.2.le
  rw [Prod.norm_def, max_eq_left, Real.norm_of_nonneg h4]
  rw [Real.norm_of_nonneg h4]; exact hx.2.le

/-- **The critical exponent is not attained beyond `(√Λ + 1) / (√Λ - 1)`, even locally**, in every dimension
`D ≥ 2`: one density and one compact subset of the open slab give the failure for all these exponents. -/
theorem not_locAdmissible {n : ℕ} (hn : 1 ≤ n) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ (ρ u : (Fin (n + 1) → ℝ) → ℝ) (K : Set (Fin (n + 1) → ℝ)),
      HasBounds ρ (1 / √Λ) √Λ ∧ IsMaximizer ρ u ∧ IsCompact K ∧ K ⊆ openSlab n ∧
      ∀ p, (√Λ + 1) / (√Λ - 1) ≤ p → ¬ IntegrableOn (fun x => ‖grad u x‖ ^ p) K := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨ρ, u, z, hE, hb, hd⟩ := sharp_exponent_all k hΛ
  have hw : base (join z (0 : Fin k → ℝ)) = z := base_join _ _
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds
    (isOpen_openSlab.mem_nhds (show (join z (0 : Fin k → ℝ)) ∈ openSlab (1 + k) from
      join_mem_openSlab.2 hE.mem.1))
  refine ⟨ρ, u, K, ⟨by positivity, hE.measurable.aemeasurable, ae_of_all _ hb, hE.integral_eq_one⟩,
    hE.isMaximizer, hKc, hKs, fun p hp h => ?_⟩
  have h2 := h.2
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _),
    hd p hp _ hw _ hK] at h2
  exact lt_irrefl _ h2

lemma le_of_locAdmissible {n : ℕ} (hn : 1 ≤ n) {Λ p : ℝ} (hΛ : 1 < Λ) (h : LocAdmissible n Λ p) :
    p < (√Λ + 1) / (√Λ - 1) := by
  by_contra hc
  obtain ⟨ρ, u, K, hb, hM, hK, hKs, hd⟩ := not_locAdmissible hn hΛ
  exact hd p (not_lt.1 hc) (h ρ u _ _ hb (by rw [mul_one_div, Real.div_sqrt]) hM K hK hKs)

lemma sq_cond {Λ : ℝ} (hΛ : 1 < Λ) : (1 + 1 / √(6 * Λ)) ^ 2 * (1 + Λ) < (1 + √Λ) ^ 2 := by
  have hs : 1 < √Λ := Real.lt_sqrt_of_sq_lt (by simpa using hΛ)
  have hsq : √Λ ^ 2 = Λ := Real.sq_sqrt (by linarith)
  have h6 : 0 < √6 := by positivity
  have h6' : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [Real.sqrt_mul (by norm_num)]
  set x := √Λ
  have h7 : 2.44 < √6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have e : (1 + 1 / (√6 * x)) ^ 2 * (1 + Λ) =
      1 + Λ + (2 * (1 + x ^ 2)) / (√6 * x) + (1 + x ^ 2) / (6 * x ^ 2) := by
    have e6 : (1 / (√6 * x)) ^ 2 = 1 / (6 * x ^ 2) := by rw [div_pow, mul_pow, h6', one_pow]
    rw [show (1 + 1 / (√6 * x)) ^ 2 = 1 + 2 * (1 / (√6 * x)) + (1 / (√6 * x)) ^ 2 by ring, e6, ← hsq]
    ring
  have a1 : (2 * (1 + x ^ 2)) / (√6 * x) ≤ 2 * (1 + x ^ 2) / (2.44 * x) := by gcongr
  have a2 : 2 * (1 + x ^ 2) / (2.44 * x) ≤ 1.64 * x := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have a3 : (1 + x ^ 2) / (6 * x ^ 2) ≤ 0.34 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [e]; nlinarith

/-- The lower bound `(1 + √Λ) / √(1 + Λ)` is larger than the lower bound `1 + 1 / √(6 Λ)` of the article. -/
lemma lower_bounds {Λ : ℝ} (hΛ : 1 < Λ) : 1 + 1 / √(6 * Λ) < (1 + √Λ) / √(1 + Λ) := by
  have hD : 0 < √(1 + Λ) := Real.sqrt_pos.2 (by linarith)
  rw [lt_div_iff₀ hD]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  exact sq_cond hΛ

/-- **The order of the critical exponent, in every dimension `D = n + 1 ≥ 2`** (Corollary 8.13). For `Λ > 1`,
`max (1 + 1/√(6Λ)) ((1 + √Λ)/√(1 + Λ)) ≤ p^*(Λ) ≤ (√Λ + 1)/(√Λ - 1) = 1 + 2/(√Λ - 1)`,
both for the local critical exponent of the article (`W^{1, p}_loc`) and for the integrability up to the faces.
The second lower bound is the larger one (`lower_bounds`) and is that of the article; the first one is that of version 1.
If the upper bound is an equality the supremum is not attained (`le_of_locAdmissible`).

The slab is `[0, 1] × ℝ ^ n / ℤ ^ n` with the flat metric. The article has the lower bound for a
general globally hyperbolic slab. -/
theorem critExp_bounds {n : ℕ} (hn : 1 ≤ n) {Λ : ℝ} (hΛ : 1 < Λ) :
    (max (1 + 1 / √(6 * Λ)) ((1 + √Λ) / √(1 + Λ)) ≤ critExp n Λ ∧ critExp n Λ ≤ 1 + 2 / (√Λ - 1)) ∧
      (max (1 + 1 / √(6 * Λ)) ((1 + √Λ) / √(1 + Λ)) ≤ critExpGlobal n Λ ∧
        critExpGlobal n Λ ≤ 1 + 2 / (√Λ - 1)) := by
  have hs : 1 < √Λ := Real.lt_sqrt_of_sq_lt (by simpa using hΛ)
  have e : (√Λ + 1) / (√Λ - 1) = 1 + 2 / (√Λ - 1) := by
    have : √Λ - 1 ≠ 0 := by linarith
    field_simp; ring
  have hD : 0 < √(1 + Λ) := Real.sqrt_pos.2 (by linarith)
  have hD' : √(1 + Λ) ^ 2 = 1 + Λ := Real.sq_sqrt (by linarith)
  have u1 : ∀ p ∈ {p | 1 ≤ p ∧ LocAdmissible n Λ p}, p ≤ 1 + 2 / (√Λ - 1) := fun p hp =>
    e ▸ (le_of_locAdmissible hn hΛ hp.2).le
  have u2 : ∀ p ∈ {p | 1 ≤ p ∧ Admissible n Λ p}, p ≤ 1 + 2 / (√Λ - 1) := fun p hp => u1 p ⟨hp.1, hp.2.loc⟩
  have h1 : 1 < (1 + √Λ) / √(1 + Λ) := (by linarith [show 0 < 1 / √(6 * Λ) by positivity] :
    (1 : ℝ) < 1 + 1 / √(6 * Λ)).trans (lower_bounds hΛ)
  have key : ∀ c < (1 + √Λ) / √(1 + Λ), ∃ p, c < p ∧ 1 ≤ p ∧ Admissible n Λ p := fun c hc => by
    obtain ⟨p, hp1, hp2⟩ := exists_between (max_lt hc h1)
    have hp0 : 1 < p := (le_max_right _ _).trans_lt hp1
    refine ⟨p, (le_max_left _ _).trans_lt hp1, hp0.le, admissible_of_lt hp0 ?_⟩
    have := (lt_div_iff₀ hD).1 hp2
    rw [← hD', ← mul_pow]
    exact pow_lt_pow_left₀ this (by positivity) two_ne_zero
  rw [max_eq_right (lower_bounds hΛ).le]
  refine ⟨⟨le_of_forall_lt fun c hc => ?_, ?_⟩, ⟨le_of_forall_lt fun c hc => ?_, ?_⟩⟩
  · obtain ⟨p, h2, h3, h4⟩ := key c hc
    exact h2.trans_le (le_csSup ⟨_, u1⟩ ⟨h3, h4.loc⟩)
  · obtain ⟨p, -, h3, h4⟩ := key 0 (by linarith)
    exact csSup_le ⟨p, h3, h4.loc⟩ u1
  · obtain ⟨p, h2, h3, h4⟩ := key c hc
    exact h2.trans_le (le_csSup ⟨_, u2⟩ ⟨h3, h4⟩)
  · obtain ⟨p, -, h3, h4⟩ := key 0 (by linarith)
    exact csSup_le ⟨p, h3, h4⟩ u2

/-- **The asymptotic order** (Corollary 8.13, second display): `1 ≤ liminf √Λ (p^*(Λ) - 1) ≤ limsup √Λ (p^*(Λ) - 1) ≤ 2` as `Λ → ∞`, in every dimension
`D = n + 1 ≥ 2`. -/
theorem critExp_asymptotics {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ liminf (fun Λ : ℝ => √Λ * (critExp n Λ - 1)) atTop ∧
      liminf (fun Λ : ℝ => √Λ * (critExp n Λ - 1)) atTop ≤ limsup (fun Λ : ℝ => √Λ * (critExp n Λ - 1)) atTop ∧
      limsup (fun Λ : ℝ => √Λ * (critExp n Λ - 1)) atTop ≤ 2 := by
  set f : ℝ → ℝ := fun Λ => √Λ * (critExp n Λ - 1) with hf
  have hinv : Tendsto (fun Λ : ℝ => (√Λ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have gl : Tendsto (fun Λ : ℝ => (1 - (√Λ)⁻¹ / 2) / (1 + (√Λ)⁻¹ ^ 2 / 2)) atTop (𝓝 1) := by
    have h := ((hinv.div_const 2).const_sub 1).div (((hinv.pow 2).div_const 2).const_add 1) (by norm_num)
    have e : ((1 : ℝ) - 0 / 2) / (1 + 0 ^ 2 / 2) = 1 := by norm_num
    rwa [e] at h
  have gu : Tendsto (fun Λ : ℝ => 2 / (1 - (√Λ)⁻¹)) atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div (hinv.const_sub 1) (by norm_num)
    have e : (2 : ℝ) / (1 - 0) = 2 := by norm_num
    rwa [e] at h
  have h1 : ∀ᶠ Λ : ℝ in atTop, (1 - (√Λ)⁻¹ / 2) / (1 + (√Λ)⁻¹ ^ 2 / 2) ≤ f Λ := by
    filter_upwards [eventually_gt_atTop 1] with Λ hΛ
    have hs : 1 < √Λ := Real.lt_sqrt_of_sq_lt (by simpa using hΛ)
    have hsq : √Λ ^ 2 = Λ := Real.sq_sqrt (by linarith)
    have h2 := (le_max_right _ _).trans (critExp_bounds hn hΛ).1.1
    have hD : 0 < √(1 + Λ) := Real.sqrt_pos.2 (by linarith)
    have h3 : √(1 + Λ) ≤ √Λ + (√Λ)⁻¹ / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have : (√Λ + (√Λ)⁻¹ / 2) ^ 2 = √Λ ^ 2 + √Λ * (√Λ)⁻¹ + ((√Λ)⁻¹ / 2) ^ 2 := by ring
      rw [this, mul_inv_cancel₀ (by positivity), hsq]; nlinarith [sq_nonneg ((√Λ)⁻¹ / 2)]
    have h4 : (1 + √Λ) / (√Λ + (√Λ)⁻¹ / 2) ≤ critExp n Λ := le_trans (by gcongr) h2
    have h5 : (1 - (√Λ)⁻¹ / 2) / (1 + (√Λ)⁻¹ ^ 2 / 2) = √Λ * ((1 + √Λ) / (√Λ + (√Λ)⁻¹ / 2) - 1) := by
      have : √Λ ≠ 0 := by positivity
      field_simp; ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : ∀ᶠ Λ : ℝ in atTop, f Λ ≤ 2 / (1 - (√Λ)⁻¹) := by
    filter_upwards [eventually_gt_atTop 1] with Λ hΛ
    have hs : 1 < √Λ := Real.lt_sqrt_of_sq_lt (by simpa using hΛ)
    have h3 := (critExp_bounds hn hΛ).1.2
    have h5 : 2 / (1 - (√Λ)⁻¹) = √Λ * (2 / (√Λ - 1)) := by
      have : √Λ ≠ 0 := by positivity
      have : √Λ - 1 ≠ 0 := by linarith
      field_simp
    rw [h5]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have b1 : IsBoundedUnder (· ≥ ·) atTop f := gl.isBoundedUnder_ge.mono_ge h1
  have b2 : IsBoundedUnder (· ≤ ·) atTop f := gu.isBoundedUnder_le.mono_le h2
  refine ⟨?_, liminf_le_limsup b2 b1, ?_⟩
  · rw [← gl.liminf_eq]; exact liminf_le_liminf h1 gl.isBoundedUnder_ge b2.isCoboundedUnder_ge
  · rw [← gu.limsup_eq]; exact limsup_le_limsup h2 b1.isCoboundedUnder_le gu.isBoundedUnder_le

end EntropicTime.Torus
