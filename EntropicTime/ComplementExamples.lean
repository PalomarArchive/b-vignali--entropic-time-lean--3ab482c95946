module

public import Mathlib
public import EntropicTime.ComplementJumpMain
public import EntropicTime.ComplementStability

/-!
# Complements: the hypotheses are satisfied

The theorems on the deficit and on the stability (`ComplementStability.lean`) assume `IsCalibrated`: a
maximizer whose measure is foliated by the trajectories of `A(du)`. This file shows that the entropic time of
Theorem 10.6, which is discontinuous and whose density vanishes on the null segment `Γ`, satisfies this
hypothesis; so these theorems apply to it.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace EntropicTime.Complement
open EntropicTime.Jump EntropicTime.Sobolev

/-- The entropic time with a jump is calibrated by its trajectories, for a smooth density. The measure is
taken on the cylinder cut along `Γ`. -/
theorem isCalibrated_jump {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ (ρ u : (Fin (1 + 1) → ℝ) → ℝ) (α : Measure ℝ) (Γ : ℝ × ℝ → (Fin (1 + 1) → ℝ)),
      ContDiffOn ℝ ∞ ρ (slab 1) ∧ IsProbabilityMeasure α ∧ IsCalibrated (massCut L ρ) u α Γ ∧
      ∀ x ∈ nullSeg L, x 0 ∈ Ioo (0 : ℝ) 1 → ¬ ContinuousAt u x := by
  have hJ := jumpData hL hc
  obtain ⟨a, hw, hsm, -⟩ := exists_smooth_weight hJ
  obtain ⟨⟨E, hE⟩, -⟩ := maximal_cut hJ hw 0
  refine ⟨rhoJ hJ.toStripData a 0, uJ L (prof L c), labels L a, traj hJ.toStripData, hsm,
    isProbabilityMeasure_labels hJ hw, ⟨?_, isIsotone_uJ hJ, foliated hJ hw 0,
      by rw [hE]; exact EReal.coe_ne_bot _, by rw [hE]; exact EReal.coe_ne_top _⟩, fun x hx h0 hcont => ?_⟩
  · exact (withDensity_absolutelyContinuous _ _).trans
      (Measure.restrict_mono (fun x (hx : x ∈ cutSlab L) => show x ∈ openSlab 1 from hx.1) le_rfl).absolutelyContinuous
  · obtain ⟨-, n, hn⟩ := hx
    have h1 := tendsto_uJ_past hJ h0 hn
    have h2 := tendsto_uJ_future hJ h0 hn
    -- the two sides accumulate at `x`
    have acc : ∀ s : ℝ, s ≠ 0 → Tendsto (fun r : ℝ => x + (r * s) • (Pi.single 1 1 : Fin (1 + 1) → ℝ))
        (𝓝[>] 0) (𝓝 x) := fun s _ => by
      have : Continuous fun r : ℝ => x + (r * s) • (Pi.single 1 1 : Fin (1 + 1) → ℝ) := by fun_prop
      have := this.tendsto 0
      simp only [zero_mul, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have n1 : (𝓝[{y : Fin (1 + 1) → ℝ | x 1 - x 0 < y 1 - y 0}] x).NeBot := by
      refine (tendsto_nhdsWithin_iff.2 ⟨acc 1 one_ne_zero, ?_⟩).neBot
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr : (0 : ℝ) < r := hr
      simp; linarith
    have n2 : (𝓝[{y : Fin (1 + 1) → ℝ | y 1 - y 0 < x 1 - x 0}] x).NeBot := by
      refine (tendsto_nhdsWithin_iff.2 ⟨acc (-1) (by norm_num), ?_⟩).neBot
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr : (0 : ℝ) < r := hr
      simp; linarith
    have e1 := tendsto_nhds_unique h1 (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    have e2 := tendsto_nhds_unique h2 (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    linarith [hc.2]

end EntropicTime.Complement
