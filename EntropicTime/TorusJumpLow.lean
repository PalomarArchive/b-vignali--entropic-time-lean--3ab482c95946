module

public import Mathlib
public import EntropicTime.TorusJumpMain
public import EntropicTime.JumpLowA5

/-!
# A jump with a density bounded below, in every dimension `D ≥ 2` (Theorem 10.7)

The product by a flat torus of `jump_low_complete` (`JumpLowA5.lean`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace EntropicTime.Torus
open EntropicTime.Jump EntropicTime.Sobolev EntropicTime.Complement

/-- **A jump with a density bounded below, in every dimension `D ≥ 2`** (Theorem 10.7, products with a flat torus
included). Let `D = k + 2`, let `L > 4` and `0 < c < 1/2`. On the product of the flat cylinder `[0, 1] × ℝ / L ℤ` and
of the flat torus `ℝ ^ k / ℤ ^ k`, with the metric `dt² - dx² - |dy|²`, there are a density `ρ` and a function `u`
such that:

1. `ρ` is a probability density of class `C^∞` on the closed region outside the null strip `Γ × 𝕋 ^ k`, `ρ ≥ m > 0`
  everywhere, and `ρ` is bounded on `{δ ≤ t ≤ 1 - δ}` for every `δ > 0`, hence on every compact subset of the open
  region;
2. `ρ` is in `L^p` if and only if `p < 12 / 11` (`0 ≤ p ≤ ∞`), and `ρ log ρ` is integrable;
3. `ρ` is continuous at the points of the strip with `t = 1/2`;
4. `u` is the entropic time of `ρ`, with all the properties of Theorem 10.6 (`IsJumpExample k L c ρ u`): it jumps from
  `c` to `1 - c` across the strip, and the only optimal current is `ρ A(du)`, without singular part.

By `ArticleEntropy.same_maximizers`, `u` is also the maximizer of the functional of the article, since `ρ log ρ` is
integrable.

Differences with the article, the same as in `jump_low_complete`: `L > 4` in place of `L ≥ 8`, and another explicit
profile, so that **the critical exponent is `12 / 11` and not `8 / 5`** and the formula `ρ = κ (t + x)^(-1/2)` near `Γ`
does not hold. -/
theorem jump_low_all (k : ℕ) {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ ρ u : (Fin (1 + k + 1) → ℝ) → ℝ,
      (ContDiffOn ℝ ∞ ρ (slab (1 + k) \ nullT k L) ∧ PeriodicLT L ρ ∧ (∃ m > 0, ∀ z ∈ slab (1 + k), m ≤ ρ z) ∧
        (∀ δ > 0, ∃ M, ∀ z : Fin (1 + k + 1) → ℝ, z 0 ∈ Icc δ (1 - δ) → ρ z ≤ M) ∧
        ∫ z in cellT k L, ρ z = 1) ∧
      ((∀ p : ℝ≥0∞, MemLp ρ p (volume.restrict (cellT k L)) ↔ p < 12 / 11) ∧
        IntegrableOn (fun z => ρ z * Real.log (ρ z)) (cellT k L)) ∧
      (∀ z ∈ nullT k L, z 0 = 1 / 2 → ContinuousAt ρ z) ∧
      IsJumpExample k L c ρ u := by
  have hL0 : 0 < L := by linarith
  obtain ⟨ρ, u, ⟨r1, r2, ⟨m, hm, r3⟩, r4, r5⟩, ⟨p1, p2⟩, p3, h2, h3, -, h4, ⟨h5, h5', h6⟩, ⟨-, h7, -⟩, -⟩ :=
    Jump.Low.jump_low_complete hL hc
  have hρm : AEStronglyMeasurable ρ (volume.restrict (cell L)) := aesm_off hL0 r1.continuousOn
  have hb := measurePreserving_base (k := k) (volume.restrict (cell L))
  refine ⟨fun z => ρ (base z), fun z => u (base z), ⟨contDiffOn_lift r1, PeriodicL.lift r2,
    ⟨m, hm, fun z hz => r3 _ (mem_slab.2 hz)⟩, fun δ hδ => ?_, by rw [integral_cellT_base hρm, r5]⟩,
    ⟨fun p => ?_, ?_⟩, fun z hz ht => (p3 _ hz ht).comp continuous_base.continuousAt,
    IsJumpExample.prod hL0 hρm.aemeasurable (fun x hx => hm.le.trans (r3 x hx)) r5 h2 h3 h4 h5 h5' h6 h7 k⟩
  · obtain ⟨M, hM⟩ := r4 δ hδ
    exact ⟨M, fun z hz => hM _ hz⟩
  · rw [← p1 p, volume_cellT]
    conv_rhs => rw [← hb.map_eq]
    exact (memLp_map_measure_iff (by rwa [hb.map_eq]) hb.measurable.aemeasurable).symm
  · rw [IntegrableOn, volume_cellT]
    exact hb.integrable_comp_of_integrable p2

end EntropicTime.Torus
