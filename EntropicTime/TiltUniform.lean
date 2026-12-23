module

public import EntropicTime.Tilt

/-!
# The tilt bound, uniform over a class of densities

`slab_tilt_bound` (`Tilt.lean`) gives an explicit bound for the angle between `du` and the light cone. Two
complements: the statement with a constant chosen before the density, and the minimum half of the maximum
principle Lemma 3.5.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Real

namespace EntropicTime.Tilt

/-- **The angle of the gradient is bounded uniformly over a class of densities** (a priori estimate used for
Theorem 3.6, dimension `D = 2`). Given `k₁, k₂, ω`, there is `κ < 1` such that, on the flat slab
`[0, 1] × ℝ / ℤ`, for *every* density `ρ` of class `C²` with

* first null derivatives of `log ρ` bounded by `k₁`,
* second null derivatives of `log ρ` at least `-k₂`,
* `ρ x ≤ e^ω ρ y` for all `x, y`,

every temporal solution `u` of `div (ρ A(du)) = 0`, of class `C³` inside, has `|∂_x u| ≤ κ ∂_t u` on the closed
slab. The constant `κ` depends on `k₁, k₂, ω` only. The existence of the solution is not part of the
statement. -/
theorem uniform_over_densities (k₁ k₂ ω : ℝ) : ∃ κ < (1 : ℝ), ∀ ρ u : (Fin 2 → ℝ) → ℝ,
    IsDensity (d := 1) ρ → IsTemporalSolution (d := 1) ρ u →
    ContDiffOn ℝ 2 ρ {x : Fin 2 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} →
    ContDiffOn ℝ 3 u {x : Fin 2 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} →
    (∀ x : Fin 2 → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 → |D nullU (fun y => log (ρ y)) x| ≤ k₁ ∧
      |D nullV (fun y => log (ρ y)) x| ≤ k₁) →
    (∀ x : Fin 2 → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 →
      -k₂ ≤ D nullU (D nullU fun y => log (ρ y)) x ∧ -k₂ ≤ D nullV (D nullV fun y => log (ρ y)) x) →
    (∀ x ∈ slab 1, ∀ y ∈ slab 1, ρ x ≤ exp ω * ρ y) →
    ∀ x ∈ slab 1, ‖(grad (d := 1) u x).2‖ ≤ κ * (grad (d := 1) u x).1 := by
  set Λ := tiltConst 0 k₁ k₂ ω 1 with hΛ
  by_cases h : 1 < Λ
  · refine ⟨(Λ - 1) / (Λ + 1), (div_lt_one (by linarith)).2 (by linarith), ?_⟩
    intro ρ u h1 h2 h3 h4 h5 h6 h7 x hx
    exact ((slab_tilt_bound h1 h2 h3 h4 h5 h6 h7).2 x hx).2
  · exact ⟨0, one_pos, fun ρ u h1 h2 h3 h4 h5 h6 h7 =>
      absurd (slab_tilt_bound h1 h2 h3 h4 h5 h6 h7).1 h⟩

/-- **The minimum half of the weighted maximum principle** (Lemma 3.5), deduced from `weighted_max_core` by the
symmetry `m → -m`, which exchanges the two null directions. -/
theorem weighted_min {R O : Set (Fin 2 → ℝ)} (hR : IsClosed R) (hO : IsOpen O) (hOR : O ⊆ R)
    {P tp : ℝ} (hP : 0 < P) (hRt : ∀ x ∈ R, x 0 ∈ Icc 0 tp)
    (hRP : ∀ x ∈ R, ∀ k : ℤ, x + trans (k * P) ∈ R)
    {e₁ e₂ : Fin 2 → ℝ} (he₁ : e₁ 0 = 1 / 2)
    {r m : (Fin 2 → ℝ) → ℝ} (hrc : ContinuousOn r R) (hr : ContDiffOn ℝ 2 r O)
    (hrP : ∀ x ∈ R, ∀ k : ℤ, r (x + trans (k * P)) = r x)
    (hmc : ContinuousOn m R) (hm : ContDiffOn ℝ 2 m O)
    (hmP : ∀ x ∈ R, ∀ k : ℤ, m (x + trans (k * P)) = m x)
    (heq : ∀ x ∈ O,
      exp (-m x) * (D e₁ (D e₁ m) x - D e₁ m x ^ 2 + D e₁ r x * D e₁ m x - D e₁ (D e₁ r) x) +
      exp (m x) * (D e₂ (D e₂ m) x + D e₂ m x ^ 2 + D e₂ r x * D e₂ m x + D e₂ (D e₂ r) x) = 0)
    {k₁ B K c₁ : ℝ} (hk : 0 ≤ k₁) (hK : K = 2 * k₁ + 2) (hc₁ : c₁ = K / 4 * exp (-(K * tp)))
    (hk₁ : ∀ x ∈ O, |D e₁ r x| ≤ k₁) {φ : (Fin 2 → ℝ) → ℝ}
    (hφ : φ = fun x => r x - log (weight K (x 0)))
    (hB : ∀ x ∈ O, -D e₂ (D e₂ φ) x - D e₂ φ x ^ 2 - D e₂ r x * D e₂ φ x - D e₂ (D e₂ r) x ≤ B)
    {M₀ S : ℝ} (hM₀ : ∀ x ∈ R \ O, -M₀ ≤ m x) (hS : ∀ x ∈ R, φ x ≤ S) :
    ∀ x ∈ R, exp (-m x) ≤ max (exp M₀) (√(B / c₁)) * exp (S - φ x) := by
  have hn : ∀ e x, D e (fun y => -m y) x = -D e m x := fun e x => D_neg
  have hnn : ∀ e x, D e (D e fun y => -m y) x = -D e (D e m) x := fun e x => by
    rw [show D e (fun y => -m y) = fun y => -D e m y from funext (hn e)]; exact D_neg
  refine weighted_max_core (m := fun x => -m x) hR hO hOR hP hRt hRP he₁ hrc hr hrP hmc.neg hm.neg
    (fun x hx k => by rw [hmP x hx k]) (fun x hx => ?_) hk hK hc₁ hk₁ hφ hB
    (fun x hx => by linarith [hM₀ x hx]) hS
  simp only [hn, hnn, neg_neg]
  linear_combination -heq x hx

end EntropicTime.Tilt
