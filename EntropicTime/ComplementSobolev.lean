module

public import Mathlib
public import EntropicTime.Sobolev10

/-!
# Complements: the whole differential in the Sobolev bounds

Two corollaries of `Sobolev7.lean`: the bound for the Euclidean norm of the whole differential in the
general criterion (Theorem 8.2, "More generally", `sobolev_maximizer_general` bounds only the time derivative), and the
integrability in the bound for the solutions of class `C¹` (`temporalSolution_bound` states only the value
of the integral, which is `0` by convention for a function that is not integrable).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace EntropicTime.Complement
open EntropicTime.Sobolev

variable {d : ℕ}

/-- The bound of `sobolev_maximizer_general` for the Euclidean norm `|du|`: if `p² (1 + Λ) < (1 + √Λ)²`,
there is a constant `C` that depends on `Λ` and `p` only, such that `∫ |du| ^ p ≤ C` for every maximizer
of a density with `0 < m ≤ ρ ≤ M` and `M / m ≤ Λ`, in every dimension. -/
theorem sobolev_maximizer_general_norm {Λ p : ℝ} (hp : 1 < p)
    (hcond : p ^ 2 * (1 + Λ) < (1 + √Λ) ^ 2) :
    ∃ C : ℝ, ∀ (d : ℕ) (ρ u : (Fin (d + 1) → ℝ) → ℝ) (m M : ℝ), HasBounds ρ m M → M / m ≤ Λ →
      IsMaximizer ρ u → IntegrableOn (fun x => normGrad u x ^ p) (box d) ∧
        ∫ x in box d, normGrad u x ^ p ≤ C := by
  obtain ⟨C, hC⟩ := sobolev_maximizer_general hp hcond
  exact ⟨√2 ^ p * C, fun d ρ u m M hb hΛ hu =>
    normGrad_bound (by linarith) (isCritical_of_maximizer hb hu).timelike (hC d ρ u m M hb hΛ hu)⟩

/-- `temporalSolution_bound` with the integrability, and for the whole differential. -/
theorem temporalSolution_bound_integrable {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hu : IsTemporalSolution ρ u) {m M e : ℝ} (hm : 0 < m)
    (hb : ∀ x ∈ slab d, m ≤ ρ x ∧ ρ x ≤ M) (he0 : 0 < e) (he : e ≤ 1 / (3 * √(M / m))) :
    (IntegrableOn (fun x => (grad u x).1 ^ (1 + e)) (box d) ∧
      ∫ x in box d, (grad u x).1 ^ (1 + e) ≤ 11 * 100 ^ e) ∧
    IntegrableOn (fun x => normGrad u x ^ (1 + e)) (box d) ∧
      ∫ x in box d, normGrad u x ^ (1 + e) ≤ √2 ^ (1 + e) * (11 * 100 ^ e) := by
  have hc := isCritical_of_temporalSolution hρ hu
  have h := slope_bound (hasBounds_of_isDensity hρ hm hb) hc he0 he
  exact ⟨h, normGrad_bound (by linarith) hc.timelike h⟩

end EntropicTime.Complement
