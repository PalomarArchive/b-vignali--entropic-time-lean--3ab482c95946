module

public import EntropicTime.MinkRanks

/-! The ranks near a jump, in Minkowski space of any dimension at least two. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace RankJump

lemma devProb_nonneg {E : Type*} [Preorder E] (τ : E → ℝ) (K : Set E) (η : ℝ) {N : ℕ}
    (x : Fin N → E) : 0 ≤ devProb τ K η x := by
  unfold devProb
  positivity

lemma devProb_le_one {E : Type*} [Preorder E] (τ : E → ℝ) (K : Set E) (η : ℝ) {N : ℕ}
    (x : Fin N → E) : devProb τ K η x ≤ 1 := by
  classical
  unfold devProb
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast Finset.card_le_univ _

namespace Mink
variable {k : ℕ}

@[fun_prop] lemma continuous_u : Continuous (u : Mink k → ℝ) :=
  show Continuous (fun x : Coord k => x.1) from continuous_fst
@[fun_prop] lemma continuous_v : Continuous (v : Mink k → ℝ) :=
  show Continuous (fun x : Coord k => x.2.1) from continuous_fst.comp continuous_snd
@[fun_prop] lemma continuous_w : Continuous (w : Mink k → EuclideanSpace ℝ (Fin k)) :=
  show Continuous (fun x : Coord k => x.2.2) from continuous_snd.comp continuous_snd

lemma chron_nhds_left {p x : Mink k} (h : Chron p x) : ∀ᶠ y in 𝓝 p, y ≤ x := by
  have h1 : IsOpen {y : Mink k | Chron y x} := by
    have a : Continuous fun y : Mink k => u x - u y := by fun_prop
    have b : Continuous fun y : Mink k => v x - v y := by fun_prop
    have c : Continuous fun y : Mink k => ‖w x - w y‖ ^ 2 := by fun_prop
    exact (isOpen_lt (continuous_const (y := (0 : ℝ))) a).inter
      ((isOpen_lt (continuous_const (y := (0 : ℝ))) b).inter (isOpen_lt c (a.fun_mul b)))
  filter_upwards [h1.mem_nhds h] with y hy
  exact ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩

lemma chron_nhds_right {p y' : Mink k} (h : Chron y' p) : ∀ᶠ x in 𝓝 p, y' ≤ x := by
  have h1 : IsOpen {x : Mink k | Chron y' x} := by
    have a : Continuous fun y : Mink k => u y - u y' := by fun_prop
    have b : Continuous fun y : Mink k => v y - v y' := by fun_prop
    have c : Continuous fun y : Mink k => ‖w y - w y'‖ ^ 2 := by fun_prop
    exact (isOpen_lt (continuous_const (y := (0 : ℝ))) a).inter
      ((isOpen_lt (continuous_const (y := (0 : ℝ))) b).inter (isOpen_lt c (a.fun_mul b)))
  filter_upwards [h1.mem_nhds h] with x hx
  exact ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

/-- An isotone profile whose upper limits are at least `b` and whose lower limits are at most `a`
at the points of a null segment jumps along this segment. -/
lemma jumpsAlong_of_monotone {τ : Mink k → ℝ} (hτ : Monotone τ) (h01 : ∀ x, τ x ∈ Set.Icc 0 1)
    {a b s₁ s₂ : ℝ} (hb : ∀ s, s₁ < s → s < s₂ → b ≤ limsup τ (𝓝 (null s)))
    (ha : ∀ s, s₁ < s → s < s₂ → liminf τ (𝓝 (null s)) ≤ a) : JumpsAlong τ a b s₁ s₂ := by
  have hlo : ∀ s : ℝ, IsBoundedUnder (· ≥ ·) (𝓝 (null s : Mink k)) τ := fun s =>
    isBoundedUnder_of ⟨0, fun x => (h01 x).1⟩
  have hup : ∀ s : ℝ, IsBoundedUnder (· ≤ ·) (𝓝 (null s : Mink k)) τ := fun s =>
    isBoundedUnder_of ⟨1, fun x => (h01 x).2⟩
  intro s h1 h2
  constructor
  · intro y hy
    refine le_trans ?_ (ha s h1 h2)
    exact le_liminf_of_le (hup s).isCoboundedUnder_ge
      ((chron_nhds_right hy).mono fun x hx => hτ hx)
  · intro x hx
    refine (hb s h1 h2).trans ?_
    exact limsup_le_of_le (hlo s).isCoboundedUnder_le
      ((chron_nhds_left hx).mono fun y hy => hτ hy)

/-- **Near a jump the ranks do not converge uniformly (Minkowski space, any dimension).**

Let `X₀, X₁, …` be independent points of Minkowski space of dimension `k + 2` with a bounded density
`ρ` of bounded support. Let `τ` be an isotone profile with values in `[0, 1]` whose upper and lower
limits differ by at least `b - a > 0` at each point of a null segment, and suppose that `ρ` is
bounded below near an inner point `x₀` of this segment. Given the first `N` points, let `L` be a
uniform random linear extension of their causal order, and let `devProb` be the conditional
probability that some point in the neighbourhood `K` of `x₀` has a normalized rank farther
than `η` from `τ`. Then

(a) this conditional probability stays above any `κ < 1 - 2η/(b-a)` with a probability bounded
below as `N → ∞`;

(b) almost surely its upper limit is at least `1 - 2η/(b-a)`.

The jump is assumed at every point of an open null segment, here on the `u` axis, and `τ` is any isotone
profile. That a jump of the entropic time at one point spreads along such a segment, and the theorem with
the jump at the single point, are in the files `RanksPlus*.lean`. The set `K` is not assumed measurable: the
lower bounds hold for the outer measure, and the sets are events when `K` and `τ` are measurable
(`measurable_devProb_flat`). -/
theorem ranks_not_uniform_near_jump
    {ρ : Mink k → ℝ} (hρ : Measurable ρ) {M R : ℝ} (hM : ∀ x, ρ x ≤ M)
    (hR : ∀ x, R < ‖x‖ → ρ x = 0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Mink k} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = volume.withDensity fun x => ENNReal.ofReal (ρ x))
    {τ : Mink k → ℝ} (hτ : Monotone τ) (h01 : ∀ x, τ x ∈ Set.Icc 0 1)
    {a b s₁ s₀ s₂ : ℝ} (hab : a < b) (h1 : s₁ < s₀) (h2 : s₀ < s₂)
    (hb : ∀ s, s₁ < s → s < s₂ → b ≤ limsup τ (𝓝 (null s)))
    (ha : ∀ s, s₁ < s → s < s₂ → liminf τ (𝓝 (null s)) ≤ a)
    {m : ℝ} (hm : 0 < m) (hmρ : ∀ᶠ x in 𝓝 (null s₀), m ≤ ρ x)
    {K : Set (Mink k)} (hK : K ∈ 𝓝 (null s₀)) {η : ℝ} (hη : 0 ≤ η) :
    (∀ κ < 1 - 2 * η / (b - a), ∃ p > 0, ∀ᶠ N : ℕ in atTop,
      p ≤ P.real {ω | κ ≤ devProb τ K η (fun i : Fin N => X i ω)}) ∧
    (∀ᵐ ω ∂P, 1 - 2 * η / (b - a) ≤
      limsup (fun N : ℕ => devProb τ K η (fun i : Fin N => X i ω)) atTop) := by
  set μ : Measure (Mink k) := volume.withDensity fun x => ENNReal.ofReal (ρ x) with hμ
  have : IsProbabilityMeasure μ := by
    rw [← hlaw 0]
    exact ⟨by rw [Measure.map_apply (hX 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hρ' : Measurable fun x => ENNReal.ofReal (ρ x) := hρ.ennreal_ofReal
  have hM0 : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hmρ.exists
    exact hm.le.trans (hx.trans (hM x))
  obtain ⟨c, hc, C, B, B', T, hbox⟩ := exists_boxes (μ := μ) (O := {x | m ≤ ρ x}) (R := R)
    h1 h2 (jumpsAlong_of_monotone hτ h01 hb ha) hK hmρ hm
    (by
      intro A hA hAm
      rw [hμ, withDensity_apply _ hAm, ← setLIntegral_const]
      exact setLIntegral_mono hρ' fun x hx => ENNReal.ofReal_le_ofReal (hA hx))
    hM0
    (by
      intro A hAm
      rw [hμ, withDensity_apply _ hAm, ← setLIntegral_const]
      exact setLIntegral_mono measurable_const fun x _ => ENNReal.ofReal_le_ofReal (hM x))
    (by
      have hF : MeasurableSet {x : Mink k | R < ‖x‖} :=
        measurableSet_lt measurable_const measurable_norm
      rw [hμ, withDensity_apply _ hF, setLIntegral_congr_fun hF (g := fun _ => 0)]
      · simp
      · intro x hx
        simp [hR x hx])
  constructor
  · intro κ hκ
    exact ranks_not_uniform_prob hX hind hlaw hc hη hab hκ hbox
  · filter_upwards [ranks_not_uniform_ae hX hind hlaw hc hη hab hbox] with ω hω
    refine (le_limsup_iff' ?_ ?_).2 hω
    · exact (isBoundedUnder_of ⟨0, fun N => devProb_nonneg _ _ _ _⟩ :
        IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le
    · exact isBoundedUnder_of ⟨1, fun N => devProb_le_one _ _ _ _⟩

end Mink
end RankJump
