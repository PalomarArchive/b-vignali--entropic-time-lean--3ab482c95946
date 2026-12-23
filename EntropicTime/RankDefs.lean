module

public import Mathlib
public import EntropicTime.Duality
public import EntropicTime.RanksNo
public import EntropicTime.Leaves
public import EntropicTime.RankSuper

/-!
# Common definitions for the uniform convergence of the ranks on the flat slab

This file contains only definitions, shared by all the parts of the proof.

* A sample is a function `x : Fin N → Z`; an order on it is given by a relation `R : Set (Z × Z)`
  (`rel R x i j` means `(x i, x j) ∈ R`).
* `lvolOn r s a b` is the logarithm of the volume of the labelings, isotone on `s`, with
  `a i ≤ l i ≤ b i` for `i ∈ s` (the labels outside `s` are free in `[0, 1]`: they do not count).
* `meanLog S n` is the mean of the logarithm of the volume of the order polytope of `n` independent
  uniform points of `S`.
* `IsSlabConst d c`: `c` is the constant of the thin slabs of Minkowski space of dimension `d + 1`.
* `HighProb ρ good`: the probability that a sample of size `N` is not good is at most
  `exp (-θ √N)` for `N` large.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.RankLimit

/-- Points of the covering `ℝ × ℝ ^ d`; the coordinate `0` is the time. -/
abbrev Pt (d : ℕ) := Fin (d + 1) → ℝ

/-! ### Relations on a sample -/

/-- The relation on the indices of a sample. -/
def rel {Z : Type*} (R : Set (Z × Z)) {N : ℕ} (x : Fin N → Z) (i j : Fin N) : Prop := (x i, x j) ∈ R

/-- The strict causal order of Minkowski space. -/
def minkR (d : ℕ) : Set (Pt d × Pt d) := {z | CausalLE z.1 z.2 ∧ z.1 ≠ z.2}

/-- The strict causal order of the slab with toric sections. -/
def torusR (d : ℕ) : Set (Pt d × Pt d) := {z | (Leaves.causalPreorder d).lt z.1 z.2}

/-! ### Volumes of labelings -/

open Classical in
/-- Logarithm of the volume of the labelings of `s`, isotone for `r`, between `a` and `b`. -/
noncomputable def lvolOn {n : ℕ} (r : Fin n → Fin n → Prop) (s : Set (Fin n)) (a b : Fin n → ℝ) :
    ℝ :=
  Real.log (volume (labelings (fun i j => i ∈ s ∧ j ∈ s ∧ r i j) (s.piecewise a 0)
    (s.piecewise b 1))).toReal

/-- Logarithm of the volume of the order polytope `{l ∈ [0, 1] ^ n isotone}`. -/
noncomputable def lvol {n : ℕ} (r : Fin n → Fin n → Prop) : ℝ :=
  Real.log (volume (labelings r 0 1)).toReal

/-- The bounds `a, b` are admissible on `s` with margin `δ`: they are isotone, and there is an
isotone `θ` with `a ≤ θ` and `θ + δ ≤ b`. -/
def Admissible {n : ℕ} (r : Fin n → Fin n → Prop) (s : Set (Fin n)) (a b : Fin n → ℝ) (δ : ℝ) :
    Prop :=
  (∀ i ∈ s, ∀ j ∈ s, r i j → a i ≤ a j ∧ b i ≤ b j) ∧
    ∃ θ : Fin n → ℝ, (∀ i ∈ s, ∀ j ∈ s, r i j → θ i ≤ θ j) ∧ ∀ i ∈ s, a i ≤ θ i ∧ θ i + δ ≤ b i

/-! ### Uniform points -/

/-- Mean of the log-volume of the order polytope of `n` independent uniform points of `S`. -/
noncomputable def meanLog {d : ℕ} (S : Set (Pt d)) (n : ℕ) : ℝ :=
  ∫ x : Fin n → Pt d, lvol (rel (minkR d) x) ∂(Measure.pi fun _ => volume[|S])

/-- Mixture with Poisson weights of parameter `μ`. -/
noncomputable def poi (μ : ℝ) (f : ℕ → ℝ) : ℝ := ∑' n : ℕ, Real.exp (-μ) * μ ^ n / n.factorial * f n

/-- The tile with null sides `{0 ≤ t < T, 0 ≤ t + x i < K}`; its volume is `T K ^ d`. -/
def tile (d : ℕ) (T K : ℝ) : Set (Pt d) :=
  {z | z 0 ∈ Ico 0 T ∧ ∀ i : Fin d, z 0 + z i.succ ∈ Ico 0 K}

/-- The straight column `[0, 1) × [0, κ) ^ d`. -/
def column (d : ℕ) (κ : ℝ) : Set (Pt d) := {z | z 0 ∈ Ico (0 : ℝ) 1 ∧ ∀ i : Fin d,
    z i.succ ∈ Ico 0 κ}

/-- The half-open cube with lowest corner `a` and side `s`. -/
def cube {d : ℕ} (a : Pt d) (s : ℝ) : Set (Pt d) := {z | ∀ i, z i ∈ Ico (a i) (a i + s)}

/-- `c` is the constant of the thin slabs: a Poisson sample of intensity one in a slab of thickness
`T` has mean log-volume `c - log T + o(1)` per point when `T → ∞`. The lower bound is stated on the
tiles `tile d T K`, the upper bound on straight columns, with a fixed number of points. -/
structure IsSlabConst (d : ℕ) (c : ℝ) : Prop where
  low : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∀ᶠ K : ℝ in atTop,
    ∀ τ ∈ Icc (a * T) (b * T),
      (τ * K ^ d) * (c - ε - Real.log τ) ≤ poi (τ * K ^ d) (meanLog (tile d τ K))
  high : ∀ ε > 0, ∀ᶠ κ : ℝ in atTop, ∃ C : ℝ, ∀ n : ℕ,
    meanLog (column d κ) n ≤ n * (c + ε - 1 / (d + 1) * Real.log (n / κ ^ d)) + C

/-! ### Samples of law `ρ dx` -/

/-- The bad event has probability at most `exp (-θ √N)` for `N` large. -/
def HighProb {d : ℕ} (ρ : Pt d → ℝ) (good : ∀ N : ℕ, (Fin N → Pt d) → Prop) : Prop :=
  ∃ θ > 0, ∀ᶠ N : ℕ in atTop,
    Measure.pi (fun _ : Fin N => mass ρ) {x | ¬ good N x} ≤ ENNReal.ofReal (Real.exp (-(θ * √N)))

/-- The competitor `σ` follows the labels `l` of the sample `x` up to a time shift `s`. -/
def Follows {d N : ℕ} (s : ℝ) (x : Fin N → Pt d) (l : Fin N → ℝ) (σ : Pt d → ℝ) : Prop :=
  ∀ i, (x i 0 + s ≤ 1 → l i ≤ σ (x i + Pi.single 0 s)) ∧ (s ≤ x i 0 → σ (x i - Pi.single 0 s) ≤ l i)

/-- The labelings of the sample which are followed by a competitor with the property `Q`. -/
def followed {d N : ℕ} (s : ℝ) (x : Fin N → Pt d) (Q : (Pt d → ℝ) → Prop) : Set (Fin N → ℝ) :=
  {l | l ∈ labelings (rel (torusR d) x) 0 1 ∧ ∃ σ, IsCompetitor σ ∧ Follows s x l σ ∧ Q σ}

/-- The flux of the differential of `σ` through the field `K`. -/
noncomputable def flux {d : ℕ} (σ : Pt d → ℝ) (K : Pt d → ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z in box d, pair (grad σ z) (K z)

/-- The entropy term of the lower bound: `∫ ρ (F(du) - log ρ / (d + 1))`. -/
noncomputable def energy {d : ℕ} (ρ u : Pt d → ℝ) : ℝ :=
  ∫ z in box d, ρ z * (1 / 2 * Real.log (q (grad u z)) - 1 / (d + 1) * Real.log (ρ z))

/-- The dual entropy term of the upper bound: `∫ ρ (- log |Y| - log ρ / (d + 1))`. -/
noncomputable def dualEnergy {d : ℕ} (ρ : Pt d → ℝ) (Y : Pt d → ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z in box d, ρ z * (-(1 / 2 * Real.log (q (Y z))) - 1 / (d + 1) * Real.log (ρ z))

end EntropicTime.RankLimit
