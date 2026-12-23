module

public import Mathlib

/-!
# Entropic time in Lorentzian geometry: regularity and discontinuities

Statements from B. Vignali, *Entropic time in Lorentzian geometry: regularity and discontinuities* (2026),
doi:10.5281/zenodo.25544632. The statements follow version 2 of this article; the theorem numbers are the same in
version 1.
This file is self-contained: it imports Mathlib only.

Let `ρ` be a probability density on a space-time. Among all functions `σ` with values in `[0, 1]` that do not
decrease along causal curves, the *entropic time* of `ρ` maximizes `∫ F(dσ) ρ dx`, where
`F(p) = ½ log (p₀² - |p₁|²)` for a future timelike covector `p` and `F(p) = -∞` otherwise. It is the limit of the
normalized birth ranks in a uniform random linear extension of a sprinkled causal set.

## Setting

The space-time is the flat slab `[0, 1] × ℝ ^ d / ℤ ^ d` with the metric `dt² - |dx|²`, of dimension `D = d + 1`
(in section 6 one of the space variables has a longer period). Functions on it are periodic functions on the
covering: a point is `x : Fin (d + 1) → ℝ`, with the time `x 0` first, and `box d = [0, 1] ^ (d + 1)` is the
fundamental domain. Curved metrics are not treated.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ## 1. The entropy and the entropic time -/

namespace EntropicTime

section Pointwise
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The value `p Y = p₀ Y₀ + ⟨p₁, Y₁⟩` of the covector `p` (given by its components) on the
vector `Y`. No metric sign enters here. -/
def pair (p Y : ℝ × V) : ℝ := p.1 * Y.1 + ⟪p.2, Y.2⟫

/-- The Minkowski quadratic form `q x = x₀² - ‖x₁‖²`, on vectors or on covectors. -/
def q (x : ℝ × V) : ℝ := x.1 ^ 2 - ‖x.2‖ ^ 2

/-- The open future cone: `x` is future timelike. -/
def Timelike (x : ℝ × V) : Prop := ‖x.2‖ < x.1

/-- The closed future cone: `x` is future causal or zero. -/
def Causal (x : ℝ × V) : Prop := ‖x.2‖ ≤ x.1

/-- The vector `p^♯` that represents the covector `p` for the Minkowski metric. -/
def sharp (p : ℝ × V) : ℝ × V := (p.1, -p.2)

/-- The vector `A p = p^♯ / q p`; it is the differential of `F` at `p`. -/
noncomputable def A (p : ℝ × V) : ℝ × V := (q p)⁻¹ • sharp p

open Classical in
/-- The functional of the article: `F p = ½ log (q p)` on the open future cone, `-∞` elsewhere. -/
noncomputable def F (p : ℝ × V) : EReal :=
  if Timelike p then ((1 / 2 * log (q p) : ℝ) : EReal) else ⊥

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The integral `∫ f⁺ dμ - ∫ f⁻ dμ` of a function with values in `[-∞, ∞]`. It is `-∞` as soon as
`∫ f⁻ dμ = ∞`. -/
noncomputable def eintegral (μ : Measure Ω) (f : Ω → EReal) : EReal :=
  ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- The entropy functional `𝓕(p) = ∫ F (p x) dμ(x) ∈ [-∞, ∞]` of a field `p` of covectors. -/
noncomputable def entropy (μ : Measure Ω) (p : Ω → ℝ × V) : EReal :=
  eintegral μ fun x => F (p x)

end Pointwise

variable {d : ℕ}

/-- The slab `0 ≤ t ≤ 1`, in the universal covering `ℝ × ℝ ^ d` of the region. -/
def slab (d : ℕ) : Set (Fin (d + 1) → ℝ) := {x | x 0 ∈ Icc (0 : ℝ) 1}

/-- The fundamental domain `[0, 1] ^ (d + 1)`. -/
def box (d : ℕ) : Set (Fin (d + 1) → ℝ) := Icc 0 1

/-- The components of a vector: time, and space with the Euclidean norm. -/
noncomputable def split (v : Fin (d + 1) → ℝ) : ℝ × EuclideanSpace ℝ (Fin d) :=
  (v 0, WithLp.toLp 2 fun i => v i.succ)

/-- The vector with given time and space components. -/
def unsplit (Y : ℝ × EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.cons Y.1 fun i => Y.2 i

/-- The translation of the covering by the integer vector `k`. -/
def shift (k : Fin d → ℤ) : Fin (d + 1) → ℝ := Fin.cons 0 fun i => (k i : ℝ)

/-- `f` is periodic in space: it is a function on the slab with sections `ℝ ^ d / ℤ ^ d`. -/
def Periodic (f : (Fin (d + 1) → ℝ) → ℝ) : Prop :=
  ∀ x ∈ slab d, ∀ k : Fin d → ℤ, f (x + shift k) = f x

/-- The differential of `f`, given by its components (one-sided on the two faces of the slab). -/
noncomputable def grad (f : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) :=
  (fderivWithin ℝ f (slab d) x (Pi.single 0 1),
    WithLp.toLp 2 fun i => fderivWithin ℝ f (slab d) x (Pi.single i.succ 1))

/-- The causal order: `x ≼ y` if `y - x` is future causal or zero. -/
def CausalLE (x y : Fin (d + 1) → ℝ) : Prop := Causal (split (y - x))

/-- The probability `μ = ρ dx` on the fundamental domain. -/
noncomputable def mass (ρ : (Fin (d + 1) → ℝ) → ℝ) : Measure (Fin (d + 1) → ℝ) :=
  (volume.restrict (box d)).withDensity fun x => ENNReal.ofReal (ρ x)

/-- The current `ρ A(du)`. -/
noncomputable def current (ρ u : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  ρ x • unsplit (A (grad u x))

/-- All isotone functions on the slab, with values in `[0, 1]`: no continuity is required.
Periodicity is a separate hypothesis, added where it is needed. -/
structure IsIsotone (σ : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  mem_Icc : ∀ x ∈ slab d, σ x ∈ Icc (0 : ℝ) 1
  isotone : ∀ x ∈ slab d, ∀ y ∈ slab d, CausalLE x y → σ x ≤ σ y

/-- The interior of the slab. -/
def openSlab (d : ℕ) : Set (Fin (d + 1) → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1}

namespace Sobolev

/-- `u` maximizes the entropy `𝓢_ρ(σ) = ∫ F(dσ) ρ dx` among all isotone functions
`σ : [0, 1] × ℝ ^ d / ℤ ^ d → [0, 1]`. No continuity and no boundary value is assumed. An isotone
function is differentiable almost everywhere (`ae_differentiableAt_of_isotone`), and `grad σ` is this
pointwise differential, the density of the absolutely continuous part of `Dσ` (`GradAC.grad_eq_ac_part`, in
the library); the singular part does not contribute to the entropy, as in the article. -/
structure IsMaximizer (ρ u : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  isotone : IsIsotone u
  periodic : Periodic u
  entropy_le : ∀ σ, IsIsotone σ → Periodic σ →
    entropy (mass ρ) (grad σ) ≤ entropy (mass ρ) (grad u)

end Sobolev

open Sobolev

/-- `u` is the entropic time `τ^*` of the density `ρ`: it maximizes the entropy among all isotone functions
with values in `[0, 1]`, the maximum is finite, and every other maximizer is equal to `u` almost everywhere. -/
structure IsEntropicTime (ρ u : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  isMaximizer : IsMaximizer ρ u
  finite : ∃ S : ℝ, entropy (mass ρ) (grad u) = S
  unique : ∀ v, IsMaximizer ρ v → v =ᵐ[volume.restrict (box d)] u

/-! ## 2. Densities bounded above and below -/

namespace Sobolev

/-- The density `ρ` is a measurable function on the fundamental domain with `m ≤ ρ ≤ M` almost
everywhere, `0 < m`, and integral one. No continuity is assumed. -/
structure HasBounds (ρ : (Fin (d + 1) → ℝ) → ℝ) (m M : ℝ) : Prop where
  pos : 0 < m
  aemeasurable : AEMeasurable ρ (volume.restrict (box d))
  bounds : ∀ᵐ x ∂(volume.restrict (box d)), m ≤ ρ x ∧ ρ x ≤ M
  integral_eq_one : ∫ x in box d, ρ x = 1

/-- The distributional differential of `u` in the open slab is the integrable field `grad u`, the
pointwise differential: `∫ u ∂_v φ dx = - ∫ (∂_v u) φ dx` for all directions `v` and all test
functions `φ` of class `C¹` with compact support in the open slab. In particular the distributional
differential has no singular part, neither jumps nor Cantor part. -/
def HasWeakGrad (u : (Fin (d + 1) → ℝ) → ℝ) : Prop :=
  ∀ φ : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ openSlab d →
    ∀ v : Fin (d + 1) → ℝ, Integrable (fun x => pair (grad u x) (split v) * φ x) ∧
      ∫ x, u x * fderiv ℝ φ x v = -∫ x, pair (grad u x) (split v) * φ x

/-- The point of time `t` on the vertical line over `y`. -/
def pt (t : ℝ) (y : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons t y

/-- On almost every vertical line, `t ↦ u (t, y)` is the integral of its derivative, from the value
`0` on the lower face to the value `1` on the upper face: the function is absolutely continuous, and
its traces on the faces are `0` and `1`. -/
def IsAbsContOnLines (u : (Fin (d + 1) → ℝ) → ℝ) : Prop :=
  ∀ᵐ y : Fin d → ℝ, IntegrableOn (fun t => (grad u (pt t y)).1) (Icc 0 1) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, u (pt t y) = ∫ s in (0 : ℝ)..t, (grad u (pt s y)).1) ∧
    ∫ s in (0 : ℝ)..1, (grad u (pt s y)).1 = 1

/-- The Euclidean norm `√((∂_t u)² + |∂_x u|²)` of the differential. -/
noncomputable def normGrad (u : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) : ℝ :=
  √((grad u x).1 ^ 2 + ‖(grad u x).2‖ ^ 2)

end Sobolev

/-- **Two bounds on the density give a Sobolev entropic time** (Theorem 8.2). Let `ρ` be a measurable density
with `0 < m ≤ ρ ≤ M` almost everywhere, in any dimension. Its entropic time `u` exists and is unique; it is
differentiable almost everywhere with timelike differential; it is in `W^{1, 1 + e}` for
`0 < e ≤ 1 / (3 √(M / m))`, with an explicit bound, and in `W^{1, p}` for `p < (1 + √Λ) / √(1 + Λ)`, `Λ = M / m`
(`|du| < √2 ∂_t u`, as `du` is timelike, so the statement is on `∂_t u`); its distributional differential has no singular part, and its traces on the faces are `0` and `1`. -/
theorem two_density_bounds {m M : ℝ} (hb : HasBounds ρ m M) :
    ∃ u : (Fin (d + 1) → ℝ) → ℝ, IsEntropicTime ρ u ∧
      (∀ᵐ x ∂volume.restrict (box d), DifferentiableAt ℝ u x ∧ Timelike (grad u x)) ∧
      (∀ e : ℝ, 0 < e → e ≤ 1 / (3 * √(M / m)) →
        IntegrableOn (fun x => (grad u x).1 ^ (1 + e)) (box d) ∧
        ∫ x in box d, (grad u x).1 ^ (1 + e) ≤ 11 * 100 ^ e) ∧
      (∀ p : ℝ, 1 < p → p ^ 2 * (1 + M / m) < (1 + √(M / m)) ^ 2 →
        IntegrableOn (fun x => (grad u x).1 ^ p) (box d)) ∧
      HasWeakGrad u ∧ IsAbsContOnLines u := by
  sorry

namespace Torus

/-- The exponent `p` is admissible for the contrast `Λ` if, for every density with `M ≤ Λ m`, the differential
of the maximizer is in `L ^ p` on every compact
subset of the open slab, that is `u ∈ W^{1, p}_loc` (`u` is bounded, and its weak differential is `grad u` by
`Sobolev.sobolev_maximizer`). -/
def LocAdmissible (n : ℕ) (Λ p : ℝ) : Prop :=
  ∀ (ρ u : (Fin (n + 1) → ℝ) → ℝ) (m M : ℝ), HasBounds ρ m M → M ≤ Λ * m → IsMaximizer ρ u →
    ∀ K : Set (Fin (n + 1) → ℝ), IsCompact K → K ⊆ openSlab n → IntegrableOn (fun x => ‖grad u x‖ ^ p) K

/-- The critical exponent `p^*(Λ)` of Corollary 8.13 in dimension `n + 1`: the supremum of the exponents
`p ≥ 1` such that `u ∈ W^{1, p}_loc` for every density of contrast at most `Λ`. -/
noncomputable def critExp (n : ℕ) (Λ : ℝ) : ℝ := sSup {p | 1 ≤ p ∧ LocAdmissible n Λ p}

end Torus

/-- **The order of the best exponent** (Corollary 8.13). Let `p^*(Λ)` be the supremum of the exponents `p` such
that the entropic time is in `W^{1, p}_loc` for every density with `M ≤ Λ m`. Then `p^*(Λ) - 1` is of order
`1 / √Λ`, with explicit bounds, in every dimension `D ≥ 2`. (In Lean the supremum of an unbounded set is `0`;
the lower bound shows that this is not the case here.) -/
theorem critical_exponent (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    (1 + √Λ) / √(1 + Λ) ≤ Torus.critExp d Λ ∧ Torus.critExp d Λ ≤ 1 + 2 / (√Λ - 1) := by
  sorry

/-! ## 3. Exponential moments -/

namespace Moments
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The exponential moment of the article, with `s = 1 / β ∈ [0, ∞)`: `∫ exp (α f ^ β) ≤ M` if `s > 0`;
for `s = 0`, that is `β = ∞`, it is the bound `f ≤ M` almost everywhere. -/
def ExpMoment (μ : Measure Ω) (f : Ω → ℝ) (α s M : ℝ) : Prop :=
  (s = 0 ∧ ∀ᵐ z ∂μ, f z ≤ M) ∨
    (0 < s ∧ Integrable (fun z => Real.exp (α * f z ^ (1 / s))) μ ∧
      ∫ z, Real.exp (α * f z ^ (1 / s)) ∂μ ≤ M)

/-- The hypotheses of Theorem 8.21 on the density `ρ`, on the flat slab: positive, integral one, and the
exponential moments with `s₁ = 1 / β`, `s₂ = 1 / γ` (the value `0` stands for a bound, see
`ExpMoment`). -/
structure HasExpMoments (ρ : (Fin (d + 1) → ℝ) → ℝ) (α s₁ s₂ M₁ M₂ : ℝ) : Prop where
  aemeasurable : AEMeasurable ρ (volume.restrict (box d))
  pos : ∀ᵐ x ∂(volume.restrict (box d)), 0 < ρ x
  integral_eq_one : ∫ x in box d, ρ x = 1
  moment : ExpMoment (volume.restrict (box d)) ρ α s₁ M₁
  moment_inv : ExpMoment (volume.restrict (box d)) (fun x => 1 / ρ x) α s₂ M₂

/-- The gain `ω_c` of the article: `exp (c (ln (e + y)) ^ (1 - χ))` if `χ < 1`, `(ln (e + y)) ^ c` if
`χ = 1`. -/
noncomputable def omega (χ c y : ℝ) : ℝ :=
  if χ = 1 then Real.log (Real.exp 1 + y) ^ c
  else Real.exp (c * Real.log (Real.exp 1 + y) ^ (1 - χ))

end Moments

open Moments

/-- **Two exponential moments are enough** (Theorem 8.21). Let `s₁ = 1 / β`, `s₂ = 1 / γ` with
`1 / β + 1 / γ ≤ 2`. If `exp (α ρ ^ β)` and `exp (α ρ ^ (-γ))` are integrable, the entropic time exists, is
unique, and is a Sobolev function; its differential has slightly better integrability than `L¹`, with constants
that depend only on `α`, `β`, `γ` and on the bounds `M₁`, `M₂` of the moments, not on the dimension. -/
theorem two_exponential_moments {α s₁ s₂ : ℝ} (M₁ M₂ : ℝ) (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs : s₁ + s₂ ≤ 2) :
    ∃ c > 0, ∃ C : ℝ, ∀ (d : ℕ) (ρ : (Fin (d + 1) → ℝ) → ℝ), HasExpMoments ρ α s₁ s₂ M₁ M₂ →
      ∃ u : (Fin (d + 1) → ℝ) → ℝ, IsEntropicTime ρ u ∧
        (∀ᵐ x ∂volume.restrict (box d), DifferentiableAt ℝ u x ∧ Timelike (grad u x)) ∧
        HasWeakGrad u ∧ IsAbsContOnLines u ∧
        ∫⁻ x in box d, ENNReal.ofReal (normGrad u x) ≤ ENNReal.ofReal √2 ∧
        ∫⁻ x in box d, ENNReal.ofReal (normGrad u x * omega ((s₁ + s₂) / 2) c (normGrad u x)) ≤
          ENNReal.ofReal C := by
  sorry

/-- **Beyond `1 / β + 1 / γ = 2` no gain is guaranteed** (Theorem 8.22(b)), in every dimension `D ≥ 2`. For
every non-decreasing unbounded `ω ≥ 0` there is a density with the two exponential moments whose entropic time
is continuous and in `W^{1, 1}`, but `|du| ω(|du|)` is not integrable near an interior point. -/
theorem no_gain_beyond_threshold (hd : 1 ≤ d) {α s₁ s₂ : ℝ} (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs : 2 < s₁ + s₂) {ω : ℝ → ℝ} (hω : MonotoneOn ω (Ici 0)) (hω0 : ∀ y, 0 ≤ y → 0 ≤ ω y)
    (hωt : ∀ R : ℝ, ∃ y, 0 ≤ y ∧ R ≤ ω y) :
    ∃ (ρ u : (Fin (d + 1) → ℝ) → ℝ) (M₁ M₂ : ℝ) (z : Fin (d + 1) → ℝ), HasExpMoments ρ α s₁ s₂ M₁ M₂ ∧
      IsEntropicTime ρ u ∧ Continuous u ∧ IntegrableOn (normGrad u) (box d) ∧ HasWeakGrad u ∧
      z ∈ interior (box d) ∧
      ∀ U ∈ 𝓝 z, ∫⁻ x in U, ENNReal.ofReal (normGrad u x * ω (normGrad u x)) = ⊤ := by
  sorry

/-! ## 4. Birth ranks near a discontinuity -/

end EntropicTime

namespace RankJump
open scoped Finset

section LinearExtensions
variable {α : Type*} [Fintype α] [PartialOrder α]

/-- Linear extensions of a finite poset, as strictly monotone bijections onto `Fin N`. -/
abbrev LinExt (α : Type*) [Fintype α] [PartialOrder α] :=
  {L : α ≃ Fin (Fintype.card α) // StrictMono L}

/-- A finite poset has finitely many linear extensions. -/
noncomputable instance : Fintype (LinExt α) := by classical infer_instance

/-- The rank (from `1` to `N`) of `y` in the linear extension `L`. -/
def rank (L : LinExt α) (y : α) : ℕ := (L.1 y : ℕ) + 1

/-- Some point of `K` has normalized rank farther than `η` from its value `τ`. -/
def Bad (τ : α → ℝ) (η : ℝ) (K : Set α) (L : LinExt α) : Prop :=
  ∃ y ∈ K, η < |(rank L y : ℝ) / Fintype.card α - τ y|

end LinearExtensions

variable {E : Type*} [Preorder E]

/-- The order of a finite sample `x`: `i < j` when the point `x i` strictly precedes `x j`. -/
@[reducible] def sampleOrder {N : ℕ} (x : Fin N → E) : PartialOrder (Fin N) where
  le i j := i = j ∨ x i < x j
  lt i j := x i < x j
  le_refl i := Or.inl rfl
  le_trans i j k := by
    rintro (rfl | h) (rfl | h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inr (h.trans h')
  le_antisymm i j := by
    rintro (rfl | h) (h' | h')
    · rfl
    · rfl
    · exact h'.symm
    · exact absurd (h.trans h') (lt_irrefl _)
  lt_iff_le_not_ge i j := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h')
      · exact lt_irrefl _ h
      · exact lt_irrefl _ (h.trans h')
    · rintro ⟨rfl | h, h'⟩
      · exact absurd (Or.inl rfl) h'
      · exact h

open Classical in
/-- Given the sample `x`, the probability, for a uniform random linear extension of its order,
that some sample point of `K` has normalized rank farther than `η` from `τ`. -/
noncomputable def devProb (τ : E → ℝ) (K : Set E) (η : ℝ) {N : ℕ} (x : Fin N → E) : ℝ :=
  letI := sampleOrder x
  (#{L : LinExt (Fin N) | Bad (τ ∘ x) η (x ⁻¹' K) L} : ℝ) / Fintype.card (LinExt (Fin N))

end RankJump

namespace EntropicTime
variable {d : ℕ}
open Sobolev

namespace Leaves

/-- The causal order of `[0, 1] × ℝ ^ d / ℤ ^ d`: `x ≼ y` if `x` precedes some translate of `y` in the
covering. -/
@[reducible] def causalPreorder (d : ℕ) : Preorder (Fin (d + 1) → ℝ) where
  le x y := ∃ k : Fin d → ℤ, CausalLE x (y + shift k)
  lt x y := (∃ k : Fin d → ℤ, CausalLE x (y + shift k)) ∧ ¬ ∃ k : Fin d → ℤ, CausalLE y (x + shift k)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := ⟨0, by
    have h : split (x + shift 0 - x) = 0 := by
      ext <;> simp only [split, shift, Pi.zero_apply, Int.cast_zero, Pi.sub_apply, Pi.add_apply, Fin.cons_zero,
        add_zero, sub_self, Fin.cons_succ, Prod.fst_zero, Prod.snd_zero, PiLp.zero_apply]
    rw [CausalLE, h]
    exact norm_zero.le⟩
  le_trans x y z := by
    rintro ⟨k, hk⟩ ⟨l, hl⟩
    have h : split (z + shift (l + k) - x) = split (y + shift k - x) + split (z + shift l - y) := by
      ext <;> simp only [split, shift, Pi.add_apply, Int.cast_add, Pi.sub_apply, Fin.cons_zero, add_zero,
        Fin.cons_succ, Prod.mk_add_mk, sub_add_sub_cancel', PiLp.add_apply]
      rw [← add_sub_add_right_eq_sub (_ + _) (y _) (k _ : ℝ), sub_add_sub_cancel', add_assoc]
    refine ⟨l + k, ?_⟩
    unfold CausalLE Causal at *
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add hk hl)

end Leaves

namespace Sobolev

/-- `Z` is invariant under the translations: it is a subset of the slab with toric sections. -/
def PerSet (Z : Set (Fin (d + 1) → ℝ)) : Prop := ∀ x, ∀ k : Fin d → ℤ, x + shift k ∈ Z ↔ x ∈ Z

end Sobolev

/-- The ranks of a uniform birth order deviate from `τ` near `P`, by the amount `j`. Let `X 0, X 1, …` be
independent points of law `ρ dx`. For every periodic neighbourhood `K` of `P` and every `η ≥ 0`, let `p N` be the
conditional probability, given the first `N` points, that a uniform linear extension of their causal order has
`|rank (X i) / N - τ (X i)| > η` at some point `X i ∈ K`. Then (a) for every `κ < 1 - 2η/j`, the event `κ ≤ p N`
has a probability bounded below for large `N`; (b) almost surely `limsup p N ≥ 1 - 2η/j`. For `η < j/2` the
constant is positive: the ranks do not converge to `τ` uniformly near `P`, in probability. -/
def RanksDeviateAt.{w} (ρ τ : (Fin (d + 1) → ℝ) → ℝ) (P : Fin (d + 1) → ℝ) (j : ℝ) : Prop :=
  ∀ (Ω : Type w) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (X : ℕ → Ω → Fin (d + 1) → ℝ),
    (∀ i, Measurable (X i)) → iIndepFun X Q → (∀ i, Q.map (X i) = mass ρ) →
    ∀ K : Set (Fin (d + 1) → ℝ), PerSet K → K ∈ 𝓝 P → ∀ η : ℝ, 0 ≤ η →
      (∀ κ < 1 - 2 * η / j, ∃ p > 0, ∀ᶠ N : ℕ in atTop,
        p ≤ Q.real {ω | κ ≤ @RankJump.devProb _ (Leaves.causalPreorder d) τ K η N fun i => X i ω}) ∧
      ∀ᵐ ω ∂Q, 1 - 2 * η / j ≤
        limsup (fun N => @RankJump.devProb _ (Leaves.causalPreorder d) τ K η N fun i => X i ω) atTop

/-- **Near a jump of the entropic time the ranks do not converge uniformly** (Theorem 16.7), in every dimension
`D ≥ 2`. Let `u` be the entropic time of a density `ρ` between two positive constants, and suppose that
`j = limsup u - liminf u > 0` at an interior point `P`. Let `τ` be any function between the lower and the upper
limits of `u`, for example `u` itself. Then the ranks of a uniform birth order of the first `N` points deviate
from `τ` near `P`. By Theorem 11.1(a) of the article (not formalized) there is no such jump when `D ≤ 4`, so the
statement has content for `D ≥ 5` only, where the next theorem gives an example. -/
theorem ranks_not_uniform_near_jump.{w} {m M : ℝ} (hd : 1 ≤ d) (hb : HasBounds ρ m M) (hu : IsMaximizer ρ u)
    {P : Fin (d + 1) → ℝ} (hP : P 0 ∈ Ioo (0 : ℝ) 1) (hj : liminf u (𝓝 P) < limsup u (𝓝 P))
    {τ : (Fin (d + 1) → ℝ) → ℝ}
    (hτ : ∀ x, x 0 ∈ Ioo (0 : ℝ) 1 → liminf u (𝓝 x) ≤ τ x ∧ τ x ≤ limsup u (𝓝 x)) :
    RanksDeviateAt.{w} ρ τ P (limsup u (𝓝 P) - liminf u (𝓝 P)) := by
  sorry

/-! ## 5. Dimension `D ≥ 5`: a discontinuous entropic time -/

namespace Threshold

/-- The null segment of the jump: `x₁ = t`, `|2 t - 1| < 1/16`, the other coordinates equal to `1/2`. It
is contained in the interior of the box. -/
def jumpSeg (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {x | |2 * x 0 - 1| < 1 / 16 ∧ x 1 = x 0 ∧ ∀ i : Fin (d + 1), 2 ≤ (i : ℕ) → x i = 1 / 2}

/-- `v` is essentially discontinuous at `x`: no function which is equal to `v` almost everywhere is
continuous at `x`. -/
def EssDiscontinuousAt {d : ℕ} (v : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) : Prop :=
  ∀ w : (Fin (d + 1) → ℝ) → ℝ, w =ᵐ[volume.restrict (box d)] v → ¬ ContinuousAt w x

end Threshold

namespace Threshold

/-- The axis `{x₂ = … = x_d = 1/2}` and its translates by `ℤ ^ d`: on the slab `[0, 1] × ℝ ^ d / ℤ ^ d` of
dimension `D = d + 1`, this is one flat cylinder of dimension `2`, hence of codimension `D - 2`. -/
def axes (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {x | ∀ i : Fin (d + 1), 2 ≤ (i : ℕ) → ∃ n : ℤ, x i = n + 1 / 2}

end Threshold

open Threshold
open scoped ContDiff in
/-- **In every dimension `D = d + 1 ≥ 5` some density between two positive constants has a discontinuous
entropic time** (Theorem 11.1(b), and Theorem 16.7 for the ranks). The discontinuity is essential, along an
interior null segment; `ρ` and `u` are smooth outside one flat cylinder of dimension `2` (`axes d`); `u` is
nevertheless a Sobolev function and solves the weak Euler-Lagrange equation; and the birth ranks do not converge
uniformly near the segment. -/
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
  sorry

/-! ## 6. Jumps across a null hypersurface, in every dimension `D ≥ 2`

The space-time is the product of the cylinder `[0, 1] × ℝ / L ℤ` and of the torus `ℝ ^ k / ℤ ^ k`, `D = k + 2`. -/

namespace Jump

/-- The translation of the covering by `n L` in the space variable. -/
def shiftL (L : ℝ) (n : ℤ) : Fin (1 + 1) → ℝ := ![0, n * L]

/-- `f` is periodic in space with period `L`: it is a function on the cylinder `[0, 1] × ℝ / L ℤ`. -/
def PeriodicL (L : ℝ) {β : Type*} (f : (Fin (1 + 1) → ℝ) → β) : Prop :=
  ∀ x ∈ slab 1, ∀ n : ℤ, f (x + shiftL L n) = f x

/-- The fundamental domain `[0, 1] × [0, L)` of the cylinder. -/
def cell (L : ℝ) : Set (Fin (1 + 1) → ℝ) := {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Ico 0 L}

/-- The lifts of the null segment `Γ = {(t, t) : 0 ≤ t ≤ 1}`, from face to face. -/
def nullSeg (L : ℝ) : Set (Fin (1 + 1) → ℝ) := {x | x ∈ slab 1 ∧ ∃ n : ℤ, x 1 - x 0 = n * L}

end Jump

namespace Complement

/-- `f` is invariant, on the slab, by the translations of the set `T`. -/
def Inv (T : Set (Fin (d + 1) → ℝ)) (f : (Fin (d + 1) → ℝ) → ℝ) : Prop :=
  ∀ x ∈ slab d, ∀ k ∈ T, f (x + k) = f x

/-- The current `b μ + Y λ` is causal and transports a probability `π₀` of the closed slab to a probability
`π₁` of the closed slab, both arbitrary, as in Definition 7.4 (they are not asked to live on the faces). `K` is a
compact set that carries `λ` (a closed cell of the quotient by the translations of `T`). -/
structure IsCurrent (T K : Set (Fin (d + 1) → ℝ)) (μ : Measure (Fin (d + 1) → ℝ))
    (b : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)) (lam : Measure (Fin (d + 1) → ℝ))
    (Y : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)) : Prop where
  int_b : Integrable b μ
  causal_b : ∀ᵐ x ∂μ, Causal (b x)
  int_Y : Integrable Y lam
  causal_Y : ∀ᵐ x ∂lam, Causal (Y x)
  carried : ∀ᵐ x ∂lam, x ∈ K
  flux : ∃ π₀ π₁ : Measure (Fin (d + 1) → ℝ), IsProbabilityMeasure π₀ ∧ IsProbabilityMeasure π₁ ∧
    (∀ᵐ x ∂π₀, x ∈ slab d) ∧ (∀ᵐ x ∂π₁, x ∈ slab d) ∧
    ∀ φ : (Fin (d + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab d) → Inv T φ →
      ∫ x, pair (grad φ x) (b x) ∂μ + ∫ x, pair (grad φ x) (Y x) ∂lam = ∫ x, φ x ∂π₁ - ∫ x, φ x ∂π₀

/-- A current that goes from face to face: `π₀` lives on `{t = 0}` and `π₁` on `{t = 1}`. When `ρ > 0` almost
everywhere the optimal currents are of this kind (Proposition 7.17, not formalized). -/
structure IsFaceCurrent (T K : Set (Fin (d + 1) → ℝ)) (μ : Measure (Fin (d + 1) → ℝ))
    (b : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)) (lam : Measure (Fin (d + 1) → ℝ))
    (Y : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)) : Prop where
  int_b : Integrable b μ
  causal_b : ∀ᵐ x ∂μ, Causal (b x)
  int_Y : Integrable Y lam
  causal_Y : ∀ᵐ x ∂lam, Causal (Y x)
  carried : ∀ᵐ x ∂lam, x ∈ K
  flux : ∃ π₀ π₁ : Measure (Fin (d + 1) → ℝ), IsProbabilityMeasure π₀ ∧ IsProbabilityMeasure π₁ ∧
    (∀ᵐ x ∂π₀, x 0 = 0) ∧ (∀ᵐ x ∂π₁, x 0 = 1) ∧
    ∀ φ : (Fin (d + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab d) → Inv T φ →
      ∫ x, pair (grad φ x) (b x) ∂μ + ∫ x, pair (grad φ x) (Y x) ∂lam = ∫ x, φ x ∂π₁ - ∫ x, φ x ∂π₀

open Jump in
/-- The translations of the covering of the cylinder. -/
def transL (L : ℝ) : Set (Fin (1 + 1) → ℝ) := range (shiftL L)

/-- The closed cell, a compact set. -/
def ccell (L : ℝ) : Set (Fin (1 + 1) → ℝ) := Icc ![0, 0] ![1, L]

end Complement

namespace Torus
variable {d k : ℕ}

/-- The component of a point of `ℝ ^ (1 + d + k)` in `ℝ ^ (1 + d)`: the first `d + 1` coordinates. -/
def base (z : Fin (d + k + 1) → ℝ) : Fin (d + 1) → ℝ := fun i => z (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right d k)) i)

/-- The component of a point of `ℝ ^ (1 + d + k)` in `ℝ ^ k`: the last `k` coordinates. -/
def fib (z : Fin (d + k + 1) → ℝ) : Fin k → ℝ := fun j =>
  z ⟨d + 1 + j, (Nat.add_right_comm d 1 j).trans_lt (Nat.succ_lt_succ (Nat.add_lt_add_left j.2 d))⟩

/-- The point of `ℝ ^ (1 + d + k)` with components `x` and `y`. -/
def join (x : Fin (d + 1) → ℝ) (y : Fin k → ℝ) : Fin (d + k + 1) → ℝ := fun i =>
  if h : (i : ℕ) < d + 1 then x ⟨i, h⟩ else y ⟨i - (d + 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h)
    (i.2.trans_eq (Nat.add_right_comm d k 1))⟩

/-- The product of a set of the base and of the unit cube of `ℝ ^ k`. -/
def setT (k : ℕ) (K : Set (Fin (d + 1) → ℝ)) : Set (Fin (d + k + 1) → ℝ) :=
  {z | base z ∈ K ∧ fib z ∈ Icc (0 : Fin k → ℝ) 1}

/-- The translations of the product: a translation of `T` in the base, an integer vector on the torus. -/
def transT (k : ℕ) (T : Set (Fin (d + 1) → ℝ)) : Set (Fin (d + k + 1) → ℝ) :=
  {z | base z ∈ T ∧ ∃ m : Fin k → ℤ, fib z = fun j => (m j : ℝ)}

open EntropicTime.Jump EntropicTime.Complement

/-- The fundamental domain `[0, 1] × [0, L) × [0, 1] ^ k` of the product of the cylinder and of the torus. -/
def cellT (k : ℕ) (L : ℝ) : Set (Fin (1 + k + 1) → ℝ) := setT k (cell L)

/-- `f` is periodic: of period `L` in the space variable of the cylinder, of period `1` in the variables of the
torus. So `f` is a function on `[0, 1] × (ℝ / L ℤ) × (ℝ ^ k / ℤ ^ k)`. -/
def PeriodicLT {k : ℕ} (L : ℝ) (f : (Fin (1 + k + 1) → ℝ) → ℝ) : Prop :=
  ∀ z ∈ slab (1 + k), ∀ (n : ℤ) (m : Fin k → ℤ), f (z + join (shiftL L n) fun j => (m j : ℝ)) = f z

/-- The measure `ρ dx` on the fundamental domain. -/
noncomputable def massLT (k : ℕ) (L : ℝ) (ρ : (Fin (1 + k + 1) → ℝ) → ℝ) : Measure (Fin (1 + k + 1) → ℝ) :=
  (volume.restrict (cellT k L)).withDensity fun z => ENNReal.ofReal (ρ z)

/-- The null strip `Γ × 𝕋 ^ k`, of dimension `D - 1`, lifted to the covering. -/
def nullT (k : ℕ) (L : ℝ) : Set (Fin (1 + k + 1) → ℝ) := {z | base z ∈ nullSeg L}

/-- The unit vector of the space variable of the cylinder. -/
def eX (k : ℕ) : Fin (1 + k + 1) → ℝ := join (Pi.single 1 1) 0

open scoped ContDiff in
/-- **A jump without defect on the product of the cylinder `[0, 1] × ℝ / L ℤ` and of the torus `ℝ ^ k / ℤ ^ k`**, of
dimension `D = k + 2 ≥ 2`, with the metric `dt² - dx² - |dy|²`. The structure gathers the conclusions of
Theorem 10.6 and Theorem 10.7 on the entropic time `u` of the density `ρ`. The jump is across the null strip
`Γ × 𝕋 ^ k`, of dimension `D - 1`, where `Γ = {x = t}` is a null segment from face to face (`nullT k L` is its lift
to the covering).

The point `z` has coordinates `base z = (t, x)` on the cylinder and `fib z = y` on the torus. The functions are
defined on the covering and periodic (`PeriodicLT`); the integrals are over the fundamental domain `cellT k L`. -/
structure IsJumpExample (k : ℕ) (L c : ℝ) (ρ u : (Fin (1 + k + 1) → ℝ) → ℝ) : Prop where
  /-- `u` is isotone, with values in `[0, 1]`. -/
  isotone : IsIsotone (d := 1 + k) u
  periodic : PeriodicLT L u
  bottom : ∀ z : Fin (1 + k + 1) → ℝ, z 0 = 0 → u z = 0
  top : ∀ z : Fin (1 + k + 1) → ℝ, z 0 = 1 → u z = 1
  /-- `u` is of class `C^∞` up to the faces outside the null strip. -/
  smooth : ContDiffOn ℝ ∞ u (slab (1 + k) \ nullT k L)
  timelike : ∀ z ∈ slab (1 + k), z ∉ nullT k L → Timelike (grad u z)
  /-- The entropy of `u` is finite. -/
  finite : ∃ E : ℝ, entropy (massLT k L ρ) (grad u) = (E : EReal)
  /-- `u` maximizes the entropy among all the isotone functions, continuous or not, and every maximizer is equal
  to `u` outside the null strip: `u` is the entropic time of `ρ`. -/
  maximal : ∀ σ, IsIsotone (d := 1 + k) σ → PeriodicLT L σ →
    entropy (massLT k L ρ) (grad σ) ≤ entropy (massLT k L ρ) (grad u) ∧
    (entropy (massLT k L ρ) (grad σ) = entropy (massLT k L ρ) (grad u) ↔
      ∀ z ∈ slab (1 + k), z ∉ nullT k L → σ z = u z)
  /-- The limit of `u` from the past side of the strip is `c`. -/
  jump_past : ∀ z ∈ nullT k L, z 0 ∈ Ioo (0 : ℝ) 1 →
    Tendsto u (𝓝[{w | base z 1 - base z 0 < base w 1 - base w 0}] z) (𝓝 c)
  /-- The limit of `u` from the future side of the strip is `1 - c`. -/
  jump_future : ∀ z ∈ nullT k L, z 0 ∈ Ioo (0 : ℝ) 1 →
    Tendsto u (𝓝[{w | base w 1 - base w 0 < base z 1 - base z 0}] z) (𝓝 (1 - c))
  /-- The differential outside the strip is integrable. -/
  integrable_grad : IntegrableOn (grad u) (cellT k L)
  /-- The distributional derivative is `∇u dz + (1 - 2 c) ν H^(D - 1)⌞(Γ × 𝕋 ^ k)` with `ν = (dt - dx) / √2` null
  (`dH^(D - 1) = √2 dt dy` on the strip): there is no other singular part, in particular no Cantor part. -/
  derivative : ∀ φ : (Fin (1 + k + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab (1 + k)) → PeriodicLT L φ →
    (∀ z : Fin (1 + k + 1) → ℝ, z 0 = 0 ∨ z 0 = 1 → φ z = 0) → ∀ Y : Fin (1 + k + 1) → ℝ,
    IntegrableOn (fun z => u z * fderivWithin ℝ φ (slab (1 + k)) z Y) (cellT k L) ∧
    IntegrableOn (fun z => pair (grad u z) (split Y) * φ z) (cellT k L) ∧
    -∫ z in cellT k L, u z * fderivWithin ℝ φ (slab (1 + k)) z Y =
      (∫ z in cellT k L, pair (grad u z) (split Y) * φ z) +
        (1 - 2 * c) * (base Y 0 - base Y 1) *
          ∫ y in Icc (0 : Fin k → ℝ) 1, ∫ t in Ioo (0 : ℝ) 1, φ (join ![t, t] y)
  /-- `u` is not in `W^{1,1}`: no integrable function is its weak derivative in the direction of `x`. -/
  not_sobolev : ¬ ∃ G : (Fin (1 + k + 1) → ℝ) → ℝ, IntegrableOn G (cellT k L) ∧
    ∀ φ : (Fin (1 + k + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ → PeriodicLT L φ →
      (∀ z : Fin (1 + k + 1) → ℝ, z 0 ∉ Icc (1 / 4 : ℝ) (3 / 4) → φ z = 0) →
      -∫ z in cellT k L, u z * fderivWithin ℝ φ (slab (1 + k)) z (eX k) = ∫ z in cellT k L, G z * φ z
  /-- The current `ρ A(du)` is integrable. -/
  integrable_current : IntegrableOn (fun z => ρ z • A (grad u z)) (cellT k L)
  integrable_flux : ∀ φ : (Fin (1 + k + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab (1 + k)) →
    IntegrableOn (fun z => fderivWithin ℝ φ (slab (1 + k)) z (current ρ u z)) (cellT k L)
  /-- The current transports a probability of the bottom face to a probability of the top face. -/
  flux : ∃ π₀ π₁ : Measure (Fin (1 + k + 1) → ℝ), IsProbabilityMeasure π₀ ∧ IsProbabilityMeasure π₁ ∧
    (∀ᵐ z ∂π₀, z 0 = 0) ∧ (∀ᵐ z ∂π₁, z 0 = 1) ∧
    ∀ φ : (Fin (1 + k + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab (1 + k)) → PeriodicLT L φ →
      ∫ z in cellT k L, fderivWithin ℝ φ (slab (1 + k)) z (current ρ u z) = ∫ z, φ z ∂π₁ - ∫ z, φ z ∂π₀
  /-- The weak equation `div (ρ A(du)) = 0`. -/
  weak_equation : ∀ φ : (Fin (1 + k + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab (1 + k)) → PeriodicLT L φ →
    (∀ z : Fin (1 + k + 1) → ℝ, z 0 = 0 ∨ z 0 = 1 → φ z = 0) →
    ∫ z in cellT k L, fderivWithin ℝ φ (slab (1 + k)) z (current ρ u z) = 0
  /-- `ρ A(du)` is a current of the dual problem, without singular part. -/
  isFaceCurrent : IsFaceCurrent (transT k (transL L)) (setT k (ccell L)) (massLT k L ρ) (fun z => A (grad u z)) 0 0
  /-- Its cost is the entropy of `u`: there is no duality gap. -/
  duality : -entropy (massLT k L ρ) (fun z => A (grad u z)) = entropy (massLT k L ρ) (grad u)
  /-- It is the only optimal current: a current `b μ + Y λ` with `λ` any measure carried by the closed cell costs at
  least as much, and in case of equality `b = A(du)` and `Y = 0`, that is `S = 0`. -/
  current_unique : ∀ (b : (Fin (1 + k + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin (1 + k)))
    (lam : Measure (Fin (1 + k + 1) → ℝ)) (Y : (Fin (1 + k + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin (1 + k))),
    IsCurrent (transT k (transL L)) (setT k (ccell L)) (massLT k L ρ) b lam Y →
    entropy (massLT k L ρ) (grad u) ≤ -entropy (massLT k L ρ) b ∧
    (-entropy (massLT k L ρ) b = entropy (massLT k L ρ) (grad u) →
      b =ᵐ[massLT k L ρ] (fun z => A (grad u z)) ∧ Y =ᵐ[lam] 0)

end Torus

open Torus

open scoped ContDiff in
/-- **The entropic time can jump across a null hypersurface, for a smooth density** (Theorem 10.6 and its
products with a flat torus). For `L > 4` and `0 < c < 1/2` there is a density `ρ` of class `C^∞` up to the
faces, zero with all its derivatives on the null strip `{x = t}` and positive elsewhere, whose entropic time `u`
is smooth outside the strip and jumps from `c` to `1 - c` across it. The only optimal current of the dual
problem is `ρ A(du)`, without singular part. -/
theorem jump_smooth_density (k : ℕ) {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ ρ u : (Fin (1 + k + 1) → ℝ) → ℝ,
      (ContDiffOn ℝ ∞ ρ (slab (1 + k)) ∧ PeriodicLT L ρ ∧ (∃ M, ∀ z ∈ slab (1 + k), ρ z ≤ M) ∧
        (∀ n : ℕ, ∀ z ∈ nullT k L, iteratedFDerivWithin ℝ n ρ (slab (1 + k)) z = 0) ∧
        (∀ z ∈ nullT k L, ρ z = 0) ∧ (∀ z ∈ slab (1 + k), z ∉ nullT k L → 0 < ρ z) ∧
        ∫ z in cellT k L, ρ z = 1 ∧ IntegrableOn (fun z => ρ z * Real.log (ρ z)) (cellT k L)) ∧
      IsJumpExample k L c ρ u := by
  sorry

open scoped ContDiff in
/-- **The same with a density bounded below by a positive constant** (Theorem 10.7, with another profile). Here
`ρ` is bounded on `δ ≤ t ≤ 1 - δ` for every `δ > 0`, unbounded only near the two ends of the strip, and in `L^p` if
and only if `p < 12 / 11`. The density of the article reaches
every `p < 8 / 5`; that exponent is not formalized. -/
theorem jump_density_bounded_below (k : ℕ) {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ ρ u : (Fin (1 + k + 1) → ℝ) → ℝ,
      (ContDiffOn ℝ ∞ ρ (slab (1 + k) \ nullT k L) ∧ PeriodicLT L ρ ∧ (∃ m > 0, ∀ z ∈ slab (1 + k), m ≤ ρ z) ∧
        (∀ δ > 0, ∃ M, ∀ z : Fin (1 + k + 1) → ℝ, z 0 ∈ Icc δ (1 - δ) → ρ z ≤ M) ∧
        ∫ z in cellT k L, ρ z = 1) ∧
      ((∀ p : ℝ≥0∞, MemLp ρ p (volume.restrict (cellT k L)) ↔ p < 12 / 11) ∧
        IntegrableOn (fun z => ρ z * Real.log (ρ z)) (cellT k L)) ∧
      (∀ z ∈ nullT k L, z 0 = 1 / 2 → ContinuousAt ρ z) ∧
      IsJumpExample k L c ρ u := by
  sorry

/-! ## 7. Failures of the weak Euler-Lagrange equation, in every dimension `D ≥ 2` -/

namespace Torus

/-- **A failure of the weak equation on the slab `[0, 1] × (ℝ / ℤ) × (ℝ ^ k / ℤ ^ k)`**, of dimension `D = k + 2 ≥ 2`,
with the metric `dt² - dx² - |dy|²`: the conclusions of Theorem 10.1 on the entropic time `u` of the density `ρ`,
common to its two densities. The point `z` has coordinates `base z = (t, x)` and `fib z = y`; the functions are
defined on the covering, and `box (1 + k)` is the unit cube. -/
structure IsDefectExample (k : ℕ) (ρ u : (Fin (1 + k + 1) → ℝ) → ℝ) : Prop where
  continuous : Continuous u
  periodic : Periodic (d := 1 + k) u
  isotone : IsIsotone (d := 1 + k) u
  bottom : ∀ z : Fin (1 + k + 1) → ℝ, z 0 = 0 → u z = 0
  top : ∀ z : Fin (1 + k + 1) → ℝ, z 0 = 1 → u z = 1
  /-- The entropy of `u` is finite. -/
  ne_bot : entropy (mass (d := 1 + k) ρ) (grad (d := 1 + k) u) ≠ ⊥
  ne_top : entropy (mass (d := 1 + k) ρ) (grad (d := 1 + k) u) ≠ ⊤
  /-- `u` is the unique maximizer among all the isotone functions: no continuity, no periodicity and no boundary
  value is assumed for the competitors. -/
  maximal : ∀ σ, IsIsotone (d := 1 + k) σ →
    entropy (mass (d := 1 + k) ρ) (grad σ) ≤ entropy (mass (d := 1 + k) ρ) (grad (d := 1 + k) u) ∧
    (entropy (mass (d := 1 + k) ρ) (grad σ) = entropy (mass (d := 1 + k) ρ) (grad (d := 1 + k) u) ↔
      EqOn σ u (box (1 + k)))
  /-- The current `ρ A(du)` is integrable. -/
  integrable_current : Integrable (fun z => A (grad (d := 1 + k) u z)) (mass (d := 1 + k) ρ)
  /-- `div (ρ A(du)) = (1/3) (δ_Q - δ_P) ⊗ dy`, with `P = (1/4, 0)` and `Q = (3/4, 1/2)`, since
  `⟨div j, φ⟩ = - ∫ dφ(j)`. -/
  divergence : ∀ φ : (Fin (1 + k + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab (1 + k)) → Periodic (d := 1 + k) φ →
    (∀ z : Fin (1 + k + 1) → ℝ, z 0 = 0 ∨ z 0 = 1 → φ z = 0) →
    IntegrableOn (fun z => fderivWithin ℝ φ (slab (1 + k)) z (current (d := 1 + k) ρ u z)) (box (1 + k)) ∧
    ∫ z in box (1 + k), fderivWithin ℝ φ (slab (1 + k)) z (current (d := 1 + k) ρ u z) =
      1 / 3 * ∫ y in Icc (0 : Fin k → ℝ) 1, (φ (join ![1 / 4, 0] y) - φ (join ![3 / 4, 1 / 2] y))
  /-- So the weak equation is false, already for a test function of class `C^∞`, periodic, with support in the open
  slab. -/
  weak_equation_fails : ∃ φ : (Fin (1 + k + 1) → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧
    (∀ z (m : Fin (1 + k) → ℤ), φ (z + shift m) = φ z) ∧
    (∀ z, φ z ≠ 0 → z 0 ∈ Icc (1 / 8 : ℝ) (3 / 8)) ∧
    ∫ z in box (1 + k), fderivWithin ℝ φ (slab (1 + k)) z (current (d := 1 + k) ρ u z) ≠ 0

end Torus

/-- **With only an upper bound on the density, the weak equation `div (ρ A(du)) = 0` can fail** (Theorem 10.1,
second density, and its products with a flat torus), although the entropic time is Lipschitz. -/
theorem weak_equation_fails_bounded_above (k : ℕ) :
    ∃ (ρ u : (Fin (1 + k + 1) → ℝ) → ℝ) (C : ℝ),
      (Measurable ρ ∧ Periodic (d := 1 + k) ρ ∧ (∀ z, 0 ≤ ρ z ∧ ρ z ≤ C) ∧
        (∀ᵐ z ∂(volume.restrict (slab (1 + k))), 0 < ρ z) ∧ ∫ z in box (1 + k), ρ z = 1) ∧
      LipschitzWith 32 u ∧ IsDefectExample k ρ u := by
  sorry

/-- **With only a positive lower bound on the density, the weak equation can fail** (Theorem 10.1, first
density, and its products with a flat torus), although the entropic time is continuous with a differential in
`L^r` for every finite `r`. -/
theorem weak_equation_fails_bounded_below (k : ℕ) :
    ∃ (ρ u : (Fin (1 + k + 1) → ℝ) → ℝ) (c : ℝ), 0 < c ∧
      (Measurable ρ ∧ Periodic (d := 1 + k) ρ ∧ (∀ z, 0 ≤ ρ z) ∧
        (∀ᵐ z ∂(volume.restrict (slab (1 + k))), c ≤ ρ z) ∧
        (∀ p : ℝ, 1 ≤ p → p < 2 → MemLp ρ (ENNReal.ofReal p) (volume.restrict (box (1 + k)))) ∧
        ∫ z in box (1 + k), ρ z = 1) ∧
      (HasWeakGrad (d := 1 + k) u ∧
        ∀ r : ℝ, 1 ≤ r → MemLp (normGrad (d := 1 + k) u) (ENNReal.ofReal r) (volume.restrict (box (1 + k)))) ∧
      IsDefectExample k ρ u := by
  sorry

/-! ## 8. Convergence of the ranks and of the smoothed leaves -/

/-- The density: continuous, positive, periodic, of integral one. -/
structure IsDensity (ρ : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  continuousOn : ContinuousOn ρ (slab d)
  periodic : Periodic ρ
  pos : ∀ x ∈ slab d, 0 < ρ x
  integral_eq_one : ∫ x in box d, ρ x = 1

/-- `u` is a temporal solution of the Euler-Lagrange equation: `u` is of class `C¹` up to the faces,
with future timelike differential, equal to `0` and `1` on the faces, and `div (ρ A(du)) = 0` in the
weak sense: `∫ dφ (ρ A(du)) dx = 0` for all periodic `φ` of class `C¹` that vanish on the faces. The
current is continuous up to the faces, so by approximation this is the equation in the sense of
distributions of the article (this equivalence is not formalized). A sufficient condition is
`weak_of_classical`. -/
structure IsTemporalSolution (ρ u : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 u (slab d)
  periodic : Periodic u
  timelike : ∀ x ∈ slab d, Timelike (grad u x)
  bottom : ∀ x : Fin (d + 1) → ℝ, x 0 = 0 → u x = 0
  top : ∀ x : Fin (d + 1) → ℝ, x 0 = 1 → u x = 1
  weak_eq : ∀ φ : (Fin (d + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab d) → Periodic φ →
    (∀ x : Fin (d + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) →
    ∫ x in box d, fderivWithin ℝ φ (slab d) x (current ρ u x) = 0

namespace Leaves

/-- The point `x` of the slab, seen in the Euclidean space `ℝ ^ (d + 1)`. -/
noncomputable def eu (x : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 x

/-- The distance on `[0, 1] × ℝ ^ d / ℤ ^ d` of the flat Riemannian metric `dt² + |dx|²`: the Euclidean
distance from `x` to the closest translate of `y`. This is the auxiliary distance of the article. -/
noncomputable def torusDist (x y : Fin (d + 1) → ℝ) : ℝ :=
  infDist (eu x) (range fun k : Fin d → ℤ => eu (y + shift k))

/-- The kernels of the article: non-negative, positive on `[0, 1/2)`, zero on `[R, ∞)`. (The article
also asks for smoothness, which is not needed.) -/
structure IsKernel (K : ℝ → ℝ) (R : ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ r → 0 ≤ K r
  pos : ∀ r, 0 ≤ r → r < 1 / 2 → 0 < K r
  zero : ∀ r, R ≤ r → K r = 0

/-- The scaled kernel `K_ε(x, y) = ε ^ (-D) K (dist (x, y) / ε)`, `D = d + 1`. -/
noncomputable def kernel (K : ℝ → ℝ) (ε : ℝ) (x y : Fin (d + 1) → ℝ) : ℝ :=
  (ε ^ (d + 1))⁻¹ * K (torusDist x y / ε)

/-- The smoothed field `χ_{h, ε}` at `z`, for the sample `x 0, …, x (N - 1)`, where `r i` is the rank
(from `1` to `N`) of the point `x i` in the birth order: the proportion, weighted by the kernel, of
the first `⌊h N⌋` points. It is `0` where the denominator vanishes. -/
noncomputable def smoothedField (K : ℝ → ℝ) (ε : ℝ) {N : ℕ} (x : Fin N → (Fin (d + 1) → ℝ))
    (r : Fin N → ℕ) (h : ℝ) (z : Fin (d + 1) → ℝ) : ℝ :=
  (∑ i with r i ≤ ⌊h * N⌋₊, kernel K ε z (x i)) / ∑ i, kernel K ε z (x i)

/-- The slab as a subset of the Euclidean space. -/
def euSlab (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) := {z | WithLp.ofLp z ∈ slab d}

/-- The leaf `{u = h}`. (All leaves are periodic subsets of the covering `[0, 1] × ℝ ^ d`; the
Hausdorff distance of two periodic sets is that of their images in `[0, 1] × ℝ ^ d / ℤ ^ d`.) -/
def leaf (u : (Fin (d + 1) → ℝ) → ℝ) (h : ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {z | z ∈ euSlab d ∧ u (WithLp.ofLp z) = h}

/-- The region `{χ_{h, ε} > 1/2}` in the slab. -/
def region (K : ℝ → ℝ) (ε : ℝ) {N : ℕ} (x : Fin N → (Fin (d + 1) → ℝ)) (r : Fin N → ℕ) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {z | z ∈ euSlab d ∧ 1 / 2 < smoothedField K ε x r h (WithLp.ofLp z)}

/-- The smoothed leaf: the boundary of `{χ_{h, ε} > 1/2}` relative to the slab. -/
def smoothedLeaf (K : ℝ → ℝ) (ε : ℝ) {N : ℕ} (x : Fin N → (Fin (d + 1) → ℝ)) (r : Fin N → ℕ)
    (h : ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  closure (region K ε x r h) ∩ closure (euSlab d \ region K ε x r h)

/-- **Deviation of the ranks.** Given the sample `x`, a birth order is a uniform random linear extension
of the causal order of the sample. This is the conditional probability that some normalized rank
`rank / N` differs from the value of `τ` by more than `δ`. -/
noncomputable def rankDev (τ : (Fin (d + 1) → ℝ) → ℝ) (δ : ℝ) {N : ℕ}
    (x : Fin N → (Fin (d + 1) → ℝ)) : ℝ :=
  @RankJump.devProb _ (causalPreorder d) τ univ δ N x

open Classical in
/-- **Deviation of the smoothed leaves.** Given the sample `x`, the conditional probability, for a
uniform random linear extension of the causal order of the sample, that
`sup_{h ∈ [η, 1 - η]} d_H (smoothed leaf at level h, {u = h}) > s`. -/
noncomputable def leafDev (K : ℝ → ℝ) (ε : ℝ) (u : (Fin (d + 1) → ℝ) → ℝ) (η s : ℝ) {N : ℕ}
    (x : Fin N → (Fin (d + 1) → ℝ)) : ℝ :=
  letI := @RankJump.sampleOrder _ (causalPreorder d) N x
  (Finset.card {L : RankJump.LinExt (Fin N) | ENNReal.ofReal s <
      ⨆ h ∈ Icc η (1 - η), hausdorffEDist (smoothedLeaf K ε x (RankJump.rank L) h) (leaf u h)} : ℝ) /
    Fintype.card (RankJump.LinExt (Fin N))

end Leaves

/-- **The ranks converge uniformly to the entropic time, at an exponential rate** (Corollary 15.4, for a density
which has a classical solution). Let `ρ` be continuous and positive, and let `u` be a temporal solution of the
Euler-Lagrange equation. Then `u` is the entropic time of `ρ`. Sample `N` independent points of law `ρ dx` and choose a
uniform linear extension of their causal order. For every `δ > 0` there is `θ > 0` such that the conditional
probability, given the points, that some normalized rank differs from `u` by more than `δ` is at most `exp (-θ N)`:
almost surely for all large `N`, and for large `N` outside an event of probability at most `exp (-θ √N)`. The
existence of `u` is a hypothesis. -/
theorem ranks_converge (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin (d + 1) → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = mass ρ) :
    IsEntropicTime ρ u ∧ ∀ δ > 0, ∃ θ > 0,
      (∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
        Leaves.rankDev u δ (fun i : Fin N => X i ω) ≤ Real.exp (-(θ * N))) ∧
      ∀ᶠ N : ℕ in atTop, P {ω | ¬ Leaves.rankDev u δ (fun i : Fin N => X i ω) ≤ Real.exp (-(θ * N))} ≤
        ENNReal.ofReal (Real.exp (-(θ * √N))) := by
  sorry

/-- **The smoothed leaves converge to the leaves of the entropic time** (Theorem 17.7 and Corollary 17.9, for a density
which has a classical solution). Smooth the first `⌊h N⌋` points of the birth order at a scale `ε N → 0` with
`N (ε N) ^ D / log N → ∞`. For all `η, s > 0` the conditional probability, given the points, that some smoothed leaf of
level `h ∈ [η, 1 - η]` is at Hausdorff distance more than `s` from `{u = h}` tends to `0` in probability, and almost
surely it is at most `exp (-θ N)` for all large `N`. -/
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
      Leaves.leafDev K (ε N) u η s (fun i : Fin N => X i ω) ≤ Real.exp (-(θ * N)) := by
  sorry

/-- **The ranks converge uniformly, for a Poisson process of intensity `ν ρ dx`, `ν → ∞`.** The process is given by
the first `M ν` points of an independent sequence of law `ρ dx`, where `M ν` is an independent Poisson variable of
parameter `ν`, the mean number of points. (The library computes the Laplace functional of this process,
`RankLimit.poissonLaw_laplace`; that it characterizes the Poisson process is classical and not formalized.) For large
`ν`, outside an event of probability at most `1 / ν`, the conditional probability that some normalized rank differs
from `u` by more than `δ` is at most `exp (-θ ν)`. -/
theorem ranks_converge_poisson (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin (d + 1) → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = mass ρ)
    {M : ℝ≥0 → Ω → ℕ} (hM : ∀ ν, Measurable (M ν)) (hMlaw : ∀ ν, P.map (M ν) = poissonMeasure ν)
    (hMX : ∀ ν, IndepFun (M ν) (fun ω i => X i ω) P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ > 0, ∀ᶠ ν : ℝ≥0 in atTop,
      P {ω | ¬ Leaves.rankDev u δ (fun i : Fin (M ν ω) => X i ω) ≤ Real.exp (-(θ * ν))} ≤ ENNReal.ofReal (1 / ν) := by
  sorry

/-- **The smoothed leaves converge, for a Poisson process of intensity `ν ρ dx`, `ν → ∞`** (Theorem 17.7 and Corollary
17.9, for a density which has a classical solution), at a scale `ε ν → 0` with `ν (ε ν) ^ D / log ν → ∞`. This is the
conclusion of part (a) of Conjecture 7.1 of N. N. Al-Jiddah for the slab `[0, 1] × ℝ ^ d / ℤ ^ d` with a conformally
flat metric of volume proportional to `ρ dx`; the existence of the solution `u`, without multiplier, is a hypothesis.
-/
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
        ENNReal.ofReal (1 / ν) := by
  sorry

end EntropicTime
