module

public import EntropicTime.ThresholdFinal
public import EntropicTime.RanksPlusMain

/-!
# Densities for which the ranks of a uniform birth order do not converge uniformly

In every space-time dimension `D ≥ 5` there is a density between two positive constants, on the flat slab
`[0, 1] × ℝ ^ (D - 1) / ℤ ^ (D - 1)`, whose entropic time jumps (`threshold_b`). Near the jump the ranks of a
uniform linear extension of the sprinkled causal set do not converge uniformly
(`ranks_not_uniform_of_jump`). This file puts the two theorems together: no jump is assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology EntropicTime.Sobolev
open EntropicTime.Threshold

namespace EntropicTime.Ranks

/-- **The ranks do not always converge uniformly** (Theorem 16.7 for the density of Theorem 11.1(b)).
Let `d ≥ 4`, that is `D = d + 1 ≥ 5`. On the flat slab `[0, 1] × ℝ ^ d / ℤ ^ d` there are

* a probability density `ρ` with two positive bounds `c ≤ ρ ≤ C`,
* its entropic time `u`, the maximizer of the entropy, unique almost everywhere,
* an interior point `P` and a number `j > 0`, the jump of `u` at `P`,

such that for all independent points `X₀, X₁, …` of law `ρ dx`, ordered by the causal order of the quotient,
for every periodic neighbourhood `K` of `P` and every `η ≥ 0`, the conditional probability `devProb`, given the
points, that a uniform linear extension of the first `N` points has a rank with
`|rank (Xᵢ) / N - u (Xᵢ)| > η` at some point `Xᵢ ∈ K` satisfies:

* (a) for every `κ < 1 - 2η/j` it is at least `κ` with a probability bounded below, for all large `N`;
* (b) almost surely its upper limit is at least `1 - 2η/j`.

For `η < j/2` the constant is positive, so the ranks do not converge to `u` uniformly near `P`, in
probability. The same holds for every other representative `τ` of the entropic time between the lower and the
upper limits of `u` (`ranks_not_uniform_of_jump`).

Difference with the article: Theorem 16.7 is stated there for every region and every jump; this is the case of
one explicit family of densities on the flat slab. -/
theorem exists_density_ranks_not_uniform {d : ℕ} (hd : 4 ≤ d) :
    ∃ (ρ u : (Fin (d + 1) → ℝ) → ℝ) (c C : ℝ) (P : Fin (d + 1) → ℝ) (j : ℝ),
      0 < c ∧ Measurable ρ ∧ Periodic ρ ∧ (∀ x, c ≤ ρ x ∧ ρ x ≤ C) ∧ ∫ x in box d, ρ x = 1 ∧
      IsMaximizer ρ u ∧ (∀ v, IsMaximizer ρ v → v =ᵐ[volume.restrict (box d)] u) ∧
      P ∈ interior (box d) ∧ 0 < j ∧ limsup u (𝓝 P) - liminf u (𝓝 P) = j ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {X : ℕ → Ω → Toric d},
        (∀ i, Measurable (X i)) → iIndepFun X Q → (∀ i, Q.map (X i) = mass ρ) →
        ∀ {K : Set (Fin (d + 1) → ℝ)}, PerSet K → K ∈ 𝓝 P → ∀ {η : ℝ}, 0 ≤ η →
        (∀ κ < 1 - 2 * η / j, ∃ p > 0, ∀ᶠ N : ℕ in atTop,
          p ≤ Q.real {ω | κ ≤ RankJump.devProb (E := Toric d) u K η (fun i : Fin N => X i ω)}) ∧
        (∀ᵐ ω ∂Q, 1 - 2 * η / j ≤
          limsup (fun N : ℕ => RankJump.devProb (E := Toric d) u K η (fun i : Fin N => X i ω)) atTop) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  obtain ⟨ρ, u, c, C, κ, M, ⟨hc, hρm, hρp, hρb, hρ1⟩, ⟨hiso, hper, -, -, -⟩, ⟨-, hmax⟩,
    ⟨hκ, ⟨P, hP⟩, hjump⟩, -⟩ := threshold_b (d := k + 1) hd
  obtain ⟨hPi, hpos, -⟩ := hjump P hP
  have hu : IsMaximizer ρ u := ⟨hiso, hper, fun σ hσ _ => (hmax σ hσ).1⟩
  have hb : HasBounds ρ c C := ⟨hc, hρm.aemeasurable, Eventually.of_forall hρb, hρ1⟩
  have hPs : P ∈ openSlab (k + 1) := by
    have h := abs_lt.1 hP.1
    exact ⟨by linarith, by linarith⟩
  have hne : ∀ {s : Set (Fin (k + 1 + 1) → ℝ)}, (∀ N ∈ 𝓝 P, 0 < volume (N ∩ s)) → ∃ᶠ z in 𝓝 P, z ∈ s := by
    intro s hs hcon
    have h := hs _ hcon
    have h2 : {z | ¬ z ∈ s} ∩ s = ∅ := by ext z; simp
    simp [h2] at h
  have hup : ∃ᶠ z in 𝓝 P, P 0 + κ / 2 ≤ u z := by
    have h1 := hne fun N hN => (hpos N hN).1
    have h2 : ∀ᶠ z : Fin (k + 1 + 1) → ℝ in 𝓝 P, P 0 - κ / 2 < z 0 :=
      (continuous_apply 0).continuousAt.eventually (lt_mem_nhds (by linarith))
    refine (h1.and_eventually h2).mono fun z hz => ?_
    have := hz.1; have := hz.2
    simp only [Set.mem_ofPred_eq] at *; linarith
  have hlo : ∃ᶠ z in 𝓝 P, u z ≤ P 0 - κ / 2 := by
    have h1 := hne fun N hN => (hpos N hN).2
    have h2 : ∀ᶠ z : Fin (k + 1 + 1) → ℝ in 𝓝 P, z 0 < P 0 + κ / 2 :=
      (continuous_apply 0).continuousAt.eventually (gt_mem_nhds (by linarith))
    refine (h1.and_eventually h2).mono fun z hz => ?_
    have := hz.1; have := hz.2
    simp only [Set.mem_ofPred_eq] at *; linarith
  have hsl : ∀ᶠ z in 𝓝 P, z ∈ slab (k + 1) :=
    mem_of_superset (mem_interior_iff_mem_nhds.1 hPi) box_subset_slab
  have hB1 : IsBoundedUnder (· ≤ ·) (𝓝 P) u := ⟨1, eventually_map.2 (hsl.mono fun z hz => (hiso.mem_Icc z hz).2)⟩
  have hB2 : IsBoundedUnder (· ≥ ·) (𝓝 P) u := ⟨0, eventually_map.2 (hsl.mono fun z hz => (hiso.mem_Icc z hz).1)⟩
  have h1 : P 0 + κ / 2 ≤ limsup u (𝓝 P) := le_limsup_of_frequently_le hup hB1
  have h2 : liminf u (𝓝 P) ≤ P 0 - κ / 2 := liminf_le_of_frequently_le hlo hB2
  refine ⟨ρ, u, c, C, P, _, hc, hρm, hρp, hρb, hρ1, hu, fun v hv => (hmax v hv.isotone).2 ?_, hPi,
    by linarith, rfl, ?_⟩
  · exact le_antisymm (hmax v hv.isotone).1 (hv.entropy_le u hiso hper)
  · intro Ω _ Q _ X hX hind hlaw K hK hKP η hη
    exact ranks_not_uniform_of_jump' hb hu hPs (by linarith) hK hKP hη hX hind hlaw

end EntropicTime.Ranks
