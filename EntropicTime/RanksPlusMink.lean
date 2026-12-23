module

public import Mathlib
public import EntropicTime.RanksPlusNull
public import EntropicTime.RanksPlusLimit

/-!
# The ranks near a jump in Minkowski space: any point, any null direction, chronological order

This file improves `RankJump.Mink.ranks_not_uniform_near_jump` in four ways:

* the constant is the one of the article, `1 - 2η/j(P)`, where `j(P)` is the difference of the upper
  and the lower limits of `τ` at the point `P`;
* `P` is any point of Minkowski space and the null segment has any direction `(1, e)`, `|e| = 1`;
* `τ` is only supposed isotone for the chronological order;
* the events are shown to be measurable (`measurable_devProb_flat`), if `τ` and `K` are measurable.

The conclusion of Proposition 11.5 is still a hypothesis here, `hseg`, because `τ` is any profile and not the
maximizer of the entropy. For the maximizer, on a flat slab, `hseg` is proved in `RanksPlusSeg`, and
the theorem at the point `P` alone is `ranks_not_uniform_of_jump` in `RanksPlusMain`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace EntropicTime.Ranks

open EntropicTime RankJump RankJump.Mink

variable {d : ℕ}

/-- Minkowski space `ℝ × ℝ ^ d` with its causal order: `x ≤ y` when `|y⃗ - x⃗| ≤ y⁰ - x⁰`. -/
def Flat (d : ℕ) : Type := Fin (d + 1) → ℝ

instance : MeasurableSpace (Flat d) := inferInstanceAs (MeasurableSpace (Fin (d + 1) → ℝ))

lemma flat_refl (x : Fin (d + 1) → ℝ) : CausalLE x x := by rw [causalLE_def]; simp

instance : Preorder (Flat d) where
  le x y := CausalLE x y
  le_refl x := flat_refl x
  le_trans x y z := causalLE_trans

/-- The strict causal order is a measurable relation. -/
lemma measurableSet_flat_lt : MeasurableSet {p : Flat d × Flat d | p.1 < p.2} := by
  have h2 : MeasurableSet {p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) | CausalLE p.1 p.2} := by
    simp only [causalLE_def]
    exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have h3 : MeasurableSet {p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) | CausalLE p.2 p.1} :=
    measurable_swap h2
  exact h2.inter h3.compl

/-- `devProb` is a random variable: the events in the theorem below are events. -/
theorem measurable_devProb_flat {τ : Flat d → ℝ} (hτ : Measurable τ) {K : Set (Flat d)}
    (hK : MeasurableSet K) (η : ℝ) {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → Flat d}
    (hX : ∀ i, Measurable (X i)) (N : ℕ) :
    Measurable fun ω => devProb τ K η (fun i : Fin N => X i ω) :=
  (measurable_devProb hτ hK measurableSet_flat_lt η N).comp (measurable_pi_iff.2 fun i : Fin N => hX i)

/-- The limits of a profile which is isotone for the chronological order. -/
lemma le_of_chron_limsup {τ : (Fin (d + 1) → ℝ) → ℝ} (hτ : ∀ x y, ChronLT x y → τ x ≤ τ y)
    (h01 : ∀ x, τ x ∈ Icc (0 : ℝ) 1) {p x : Fin (d + 1) → ℝ} (h : ChronLT p x) :
    limsup τ (𝓝 p) ≤ τ x :=
  limsup_le_of_le (isBoundedUnder_of ⟨0, fun x => (h01 x).1⟩ :
    IsBoundedUnder (· ≥ ·) (𝓝 p) τ).isCoboundedUnder_le
    (Filter.Eventually.mono ((isOpen_chron_past x).mem_nhds h) fun y hy => hτ y x hy)

lemma le_of_chron_liminf {τ : (Fin (d + 1) → ℝ) → ℝ} (hτ : ∀ x y, ChronLT x y → τ x ≤ τ y)
    (h01 : ∀ x, τ x ∈ Icc (0 : ℝ) 1) {p y : Fin (d + 1) → ℝ} (h : ChronLT y p) :
    τ y ≤ liminf τ (𝓝 p) :=
  le_liminf_of_le (isBoundedUnder_of ⟨1, fun x => (h01 x).2⟩ :
    IsBoundedUnder (· ≤ ·) (𝓝 p) τ).isCoboundedUnder_ge
    (Filter.Eventually.mono ((isOpen_chron_future y).mem_nhds h) fun x hx => hτ y x hx)

/-- **Near a jump the ranks do not converge uniformly**, in Minkowski space of dimension `k + 2 ≥ 2`.

`X₀, X₁, …` are independent points with the density `ρ`, bounded, of bounded support, and bounded below
near `P`. The profile `τ`, with values in `[0, 1]`, is isotone for the chronological order, it has a jump
at `P`, and this jump spreads along a null segment through `P` (`hseg`, the conclusion of Proposition 11.5).
Then the two conclusions of Theorem 16.7 hold, with the constant `1 - 2η/j(P)`.

Differences from the article: the space-time is flat and it is the whole Minkowski space, with a
density of bounded support; `hseg` is a hypothesis; the measurability of `K` and `τ` is not needed for
the statement, because `Measure.real` is defined for all sets, but it makes the sets in (a) events
(`measurable_devProb_flat`). -/
theorem ranks_not_uniform_flat {k : ℕ} {ρ : (Fin (k + 1 + 1) → ℝ) → ℝ} (hρ : Measurable ρ) {M R : ℝ}
    (hM : ∀ x, ρ x ≤ M) (hR : ∀ x, R < ‖x‖ → ρ x = 0)
    {P : Fin (k + 1 + 1) → ℝ} {m : ℝ} (hm : 0 < m) (hmρ : ∀ᶠ x in 𝓝 P, m ≤ ρ x)
    {τ : (Fin (k + 1 + 1) → ℝ) → ℝ} (hτ : ∀ x y, ChronLT x y → τ x ≤ τ y)
    (h01 : ∀ x, τ x ∈ Icc (0 : ℝ) 1) (hj : liminf τ (𝓝 P) < limsup τ (𝓝 P))
    {e : EuclideanSpace ℝ (Fin (k + 1))} (he : ‖e‖ = 1)
    (hseg : ∀ a b, liminf τ (𝓝 P) < a → a < b → b < limsup τ (𝓝 P) → ∃ ℓ : ℝ, 0 < ℓ ∧
      ∀ s ∈ Ioo (-ℓ) ℓ, liminf τ (𝓝 (P + s • nullVec e)) ≤ a ∧
        b ≤ limsup τ (𝓝 (P + s • nullVec e)))
    {K : Set (Fin (k + 1 + 1) → ℝ)} (hK : K ∈ 𝓝 P) {η : ℝ} (hη : 0 ≤ η)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → Flat (k + 1)} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X Q)
    (hlaw : ∀ i, Q.map (X i) = (volume : Measure (Fin (k + 1 + 1) → ℝ)).withDensity
      fun x => ENNReal.ofReal (ρ x)) :
    RanksDeviate Q X τ K η (limsup τ (𝓝 P) - liminf τ (𝓝 P)) := by
  refine ranksDeviate_of_forall hj fun a b h1 hab h2 => ?_
  obtain ⟨ℓ, hℓ, hs⟩ := hseg a b h1 hab h2
  obtain ⟨Φ, -, hle, hchron, hnull⟩ := exists_chart he
  obtain ⟨cΦ, hc0, hct, hvol⟩ := chart_volume Φ
  let F : Mink k ≃ₜ (Fin (k + 1 + 1) → ℝ) := Φ.toHomeomorph.trans (Homeomorph.addLeft P)
  have hF : ∀ x, F x = P + Φ x := fun x => rfl
  have hFle : ∀ x y, x ≤ y ↔ CausalLE (F x) (F y) := fun x y => by
    rw [hle]; unfold CausalLE; rw [hF, hF, add_sub_add_left_eq_sub]
  have hFchron : ∀ x y, Chron x y ↔ ChronLT (F x) (F y) := fun x y => by
    rw [hchron]; unfold ChronLT; rw [hF, hF, add_sub_add_left_eq_sub]
  have hFnull : ∀ s : ℝ, F (null s) = P + (s / 2) • nullVec e := fun s => by rw [hF, hnull]
  have hF0 : F (null 0) = P := by rw [hFnull]; simp
  have hFvol : ∀ S : Set (Fin (k + 1 + 1) → ℝ), volume (F ⁻¹' S) = cΦ * volume S := fun S => by
    have : F ⁻¹' S = Φ ⁻¹' ((fun y => P + y) ⁻¹' S) := rfl
    rw [this, hvol, measure_preimage_add]
  have hU : ∀ S ∈ 𝓝 P, F ⁻¹' S ∈ 𝓝 (null 0 : Mink k) := fun S hS =>
    F.continuous.continuousAt.preimage_mem_nhds (by rwa [hF0])
  have hpre : ∀ A : Set (Mink k), F ⁻¹' (F.symm ⁻¹' A) = A := fun A => by ext x; simp
  have hms : ∀ A : Set (Mink k), MeasurableSet A → MeasurableSet (F.symm ⁻¹' A) := fun A hA =>
    F.symm.continuous.measurable hA
  have hvolA : ∀ A : Set (Mink k), volume (F.symm ⁻¹' A) = cΦ⁻¹ * volume A := fun A => by
    have h := hFvol (F.symm ⁻¹' A)
    rw [hpre] at h
    rw [h, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
  have hci : ENNReal.ofReal (cΦ⁻¹).toReal = cΦ⁻¹ := ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hc0)
  -- the law of the points in the chart
  set μ : Measure (Fin (k + 1 + 1) → ℝ) := volume.withDensity fun x => ENNReal.ofReal (ρ x) with hμ
  let Y : ℕ → Ω → Mink k := fun i ω => F.symm (X i ω)
  have hFm : Measurable (F.symm : (Fin (k + 1 + 1) → ℝ) → Mink k) := F.symm.continuous.measurable
  have hY : ∀ i, Measurable (Y i) := fun i => hFm.comp (hX i)
  have hlawY : ∀ i, Q.map (Y i) = μ.map F.symm := fun i => by
    rw [← hlaw i]
    exact (Measure.map_map (μ := Q) hFm (hX i)).symm
  have hμp : IsProbabilityMeasure (μ.map F.symm) := by
    rw [← hlawY 0]; exact ⟨by rw [Measure.map_apply (hY 0) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hρ' : Measurable fun x => ENNReal.ofReal (ρ x) := hρ.ennreal_ofReal
  have hM0 : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hmρ.exists
    exact hm.le.trans (hx.trans (hM x))
  obtain ⟨R', hR'⟩ : ∃ R', ∀ x : Mink k, R' < ‖x‖ → R < ‖F x‖ := by
    have h1 : IsCompact (F ⁻¹' Metric.closedBall 0 R) :=
      F.isCompact_preimage.2 (isCompact_closedBall _ _)
    obtain ⟨R', hR'⟩ := h1.isBounded.exists_norm_le
    refine ⟨R', fun x hx => ?_⟩
    by_contra hc
    exact absurd (hR' x (by simpa using not_lt.1 hc)) (not_le.2 hx)
  have hjump : JumpsAlong (τ ∘ F) a b (-(2 * ℓ)) (2 * ℓ) := by
    intro s h3 h4
    have hs' := hs (s / 2) ⟨by linarith, by linarith⟩
    rw [← hFnull] at hs'
    exact ⟨fun y hy => (le_of_chron_liminf hτ h01 ((hFchron _ _).1 hy)).trans hs'.1,
      fun x hx => hs'.2.trans (le_of_chron_limsup hτ h01 ((hFchron _ _).1 hx))⟩
  have hbox := exists_boxes (μ := μ.map F.symm) (τ := τ ∘ F) (K := F ⁻¹' K)
    (O := F ⁻¹' {x | m ≤ ρ x}) (m := m * (cΦ⁻¹).toReal) (M := M * (cΦ⁻¹).toReal) (R := R')
    (s₀ := 0) (by linarith : -(2 * ℓ) < 0) (by linarith) hjump (hU _ hK) (hU _ hmρ)
    (mul_pos hm (ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hct) (ENNReal.inv_ne_top.2 hc0)))
    (fun A hA hAm => by
      rw [Measure.map_apply hFm hAm, ENNReal.ofReal_mul hm.le, hci, mul_assoc, ← hvolA, hμ,
        withDensity_apply _ (hms A hAm), ← setLIntegral_const]
      exact setLIntegral_mono hρ' fun x hx => ENNReal.ofReal_le_ofReal (by simpa using hA hx))
    (mul_nonneg hM0 ENNReal.toReal_nonneg)
    (fun A hAm => by
      rw [Measure.map_apply hFm hAm, ENNReal.ofReal_mul hM0, hci, mul_assoc, ← hvolA, hμ,
        withDensity_apply _ (hms A hAm), ← setLIntegral_const]
      exact setLIntegral_mono measurable_const fun x _ => ENNReal.ofReal_le_ofReal (hM x))
    (by
      have hG : MeasurableSet {x : Mink k | R' < ‖x‖} :=
        measurableSet_lt measurable_const measurable_norm
      rw [Measure.map_apply hFm hG, hμ, withDensity_apply _ (hms _ hG),
        setLIntegral_congr_fun (hms _ hG) (g := fun _ => 0)]
      · simp
      · intro x hx
        have h3 := hR' _ hx
        rw [Homeomorph.apply_symm_apply] at h3
        simp [hR x h3])
  have hmain := ranksDeviate_of_boxes hY (hind.comp (fun _ => F.symm) fun _ => hFm) hlawY hη hab hbox
  refine RanksDeviate.of_iso (E := Flat (k + 1)) (fun x => F x) (fun x y => ?_) (fun i ω => ?_) hmain
  · rw [lt_iff_le_not_ge (a := x), hFle, hFle]; exact Iff.rfl
  · exact F.apply_symm_apply _

end EntropicTime.Ranks
