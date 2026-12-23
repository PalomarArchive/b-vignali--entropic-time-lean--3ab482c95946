module

public import Mathlib
public import EntropicTime.MinkMain

/-!
# Three complements to `RanksNo`: the constant of the article, measurability, change of coordinates
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace RankJump

variable {E : Type*} [Preorder E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The two conclusions of Theorem 16.7, with the constant `1 - 2η/j`: (a) for every
`κ < 1 - 2η/j` the conditional probability `devProb` is at least `κ` with a probability bounded below
as `N → ∞`; (b) almost surely the upper limit of `devProb` is at least `1 - 2η/j`. -/
def RanksDeviate (P : Measure Ω) (X : ℕ → Ω → E) (τ : E → ℝ) (K : Set E) (η j : ℝ) : Prop :=
  (∀ κ < 1 - 2 * η / j, ∃ p > 0, ∀ᶠ N : ℕ in atTop,
    p ≤ P.real {ω | κ ≤ devProb τ K η (fun i : Fin N => X i ω)}) ∧
  (∀ᵐ ω ∂P, 1 - 2 * η / j ≤
    limsup (fun N : ℕ => devProb τ K η (fun i : Fin N => X i ω)) atTop)

/-- The boxes give the two conclusions with the constant `1 - 2η/(b - a)`. -/
theorem ranksDeviate_of_boxes [MeasurableSpace E] [IsProbabilityMeasure P] {μ : Measure E}
    [IsProbabilityMeasure μ]
    {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) {τ : E → ℝ} {K : Set E} {a b η : ℝ} (hη : 0 ≤ η) (hab : a < b)
    (h : ∃ c > 0, ∃ C : ℝ, ∃ B B' T : ℕ → Set E,
      ∀ᶠ N in atTop, Boxes μ τ K a b c C N (B N) (B' N) (T N)) :
    RanksDeviate P X τ K η (b - a) := by
  obtain ⟨c, hc, C, B, B', T, hbox⟩ := h
  constructor
  · intro κ hκ
    exact ranks_not_uniform_prob hX hind hlaw hc hη hab hκ hbox
  · filter_upwards [ranks_not_uniform_ae hX hind hlaw hc hη hab hbox] with ω hω
    refine (le_limsup_iff' ?_ ?_).2 hω
    · exact (isBoundedUnder_of ⟨0, fun N => devProb_nonneg _ _ _ _⟩ :
        IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le
    · exact isBoundedUnder_of ⟨1, fun N => devProb_le_one _ _ _ _⟩

/-- From all pairs `a < b` inside a gap to the whole gap. -/
theorem ranksDeviate_of_forall {X : ℕ → Ω → E} {τ : E → ℝ} {K : Set E} {η lo hi : ℝ} (hj : lo < hi)
    (h : ∀ a b, lo < a → a < b → b < hi → RanksDeviate P X τ K η (b - a)) :
    RanksDeviate P X τ K η (hi - lo) := by
  have hJ : 0 < hi - lo := sub_pos.2 hj
  set t : ℕ → ℝ := fun n => (hi - lo) / 4 * (1 / ((n : ℝ) + 1)) with ht
  have htn : ∀ n : ℕ, 0 < t n ∧ t n < (hi - lo) / 2 := by
    intro n
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    exact ⟨by positivity, by simp only [ht]; nlinarith⟩
  have main : ∀ n, RanksDeviate P X τ K η (hi - lo - 2 * t n) := fun n => by
    obtain ⟨h1, h2⟩ := htn n
    have := h (lo + t n) (hi - t n) (by linarith) (by linarith) (by linarith)
    rwa [show hi - t n - (lo + t n) = hi - lo - 2 * t n by ring] at this
  have hlim : Tendsto (fun n : ℕ => 1 - 2 * η / (hi - lo - 2 * t n)) atTop
      (𝓝 (1 - 2 * η / (hi - lo - 2 * ((hi - lo) / 4 * 0)))) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((hi - lo) / 4)
    exact tendsto_const_nhds.sub (tendsto_const_nhds.div
      (tendsto_const_nhds.sub (h0.const_mul 2)) (by simpa using hJ.ne'))
  rw [mul_zero, mul_zero, sub_zero] at hlim
  constructor
  · intro κ hκ
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hκ)).exists
    exact (main n).1 κ hn
  · filter_upwards [ae_all_iff.2 fun n : ℕ => (main n).2] with ω hω
    exact le_of_tendsto' hlim hω

/-! ### `devProb` depends only on the comparisons and on the values -/

/-- `devProb` as a quotient of two sums over all numberings of the sample. -/
lemma devProb_eq (τ : E → ℝ) (K : Set E) (η : ℝ) {N : ℕ} (x : Fin N → E) : devProb τ K η x =
    (Nat.card {L : {L : Fin N ≃ Fin (Fintype.card (Fin N)) // ∀ i j, x i < x j → L i < L j} //
      ∃ i, x i ∈ K ∧ η < |((L.1 i : ℕ) + 1 : ℝ) / N - τ (x i)|} : ℝ) /
    Nat.card {L : Fin N ≃ Fin (Fintype.card (Fin N)) // ∀ i j, x i < x j → L i < L j} := by
  classical
  let _ := sampleOrder x
  let e : LinExt (Fin N) ≃
      {L : Fin N ≃ Fin (Fintype.card (Fin N)) // ∀ i j, x i < x j → L i < L j} :=
    Equiv.subtypeEquivRight fun L => ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
  unfold devProb
  congr 1
  · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    congr 1
    refine Nat.card_congr (e.subtypeEquiv fun L => ?_)
    unfold Bad rank
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    exact Iff.rfl
  · rw [← Nat.card_eq_fintype_card]
    exact congrArg _ (Nat.card_congr e)

open Classical in
/-- `devProb` as a quotient of two finite sums over all numberings `L` of the sample. -/
lemma devProb_sum (τ : E → ℝ) (K : Set E) (η : ℝ) {N : ℕ} (x : Fin N → E) : devProb τ K η x =
    (∑ L : Fin N ≃ Fin (Fintype.card (Fin N)), if (∀ i j, x i < x j → L i < L j) ∧
      (∃ i, x i ∈ K ∧ η < |((L i : ℕ) + 1 : ℝ) / N - τ (x i)|) then (1 : ℝ) else 0) /
    ∑ L : Fin N ≃ Fin (Fintype.card (Fin N)),
      if ∀ i j, x i < x j → L i < L j then (1 : ℝ) else 0 := by
  rw [devProb_eq]
  congr 1
  · rw [Finset.sum_boole, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun L : Fin N ≃ Fin (Fintype.card (Fin N)) => ∀ i j, x i < x j → L i < L j)
      (fun L => ∃ i, x i ∈ K ∧ η < |((L i : ℕ) + 1 : ℝ) / N - τ (x i)|)),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Two samples with the same comparisons, the same points in `K` and the same values. -/
lemma devProb_congr {F : Type*} [Preorder F] {τ : E → ℝ} {σ : F → ℝ} {K : Set E} {K' : Set F} {η : ℝ}
    {N : ℕ} {x : Fin N → E} {y : Fin N → F} (h1 : ∀ i j, x i < x j ↔ y i < y j)
    (h2 : ∀ i, x i ∈ K ↔ y i ∈ K') (h3 : ∀ i, τ (x i) = σ (y i)) :
    devProb τ K η x = devProb σ K' η y := by
  classical
  rw [devProb_sum, devProb_sum]
  have e1 : ∀ L : Fin N ≃ Fin (Fintype.card (Fin N)),
      (∀ i j, x i < x j → L i < L j) = (∀ i j, y i < y j → L i < L j) := fun L => by
    simp only [h1]
  have e2 : ∀ L : Fin N ≃ Fin (Fintype.card (Fin N)),
      (∃ i, x i ∈ K ∧ η < |((L i : ℕ) + 1 : ℝ) / N - τ (x i)|) =
        (∃ i, y i ∈ K' ∧ η < |((L i : ℕ) + 1 : ℝ) / N - σ (y i)|) := fun L => by
    simp only [h2, h3]
  refine congrArg₂ (fun a b : ℝ => a / b) (Finset.sum_congr rfl fun L _ => ?_) (Finset.sum_congr rfl fun L _ => ?_)
  · exact if_congr (by rw [e1, e2]) rfl rfl
  · exact if_congr (by rw [e1]) rfl rfl

/-- **`devProb` is a measurable function of the sample**, when `τ` and `K` are measurable and the
strict order is a measurable relation. So the events of `RanksDeviate` are events. -/
theorem measurable_devProb [MeasurableSpace E] {τ : E → ℝ} (hτ : Measurable τ) {K : Set E}
    (hK : MeasurableSet K) (hlt : MeasurableSet {p : E × E | p.1 < p.2}) (η : ℝ) (N : ℕ) :
    Measurable fun x : Fin N → E => devProb τ K η x := by
  classical
  have hP : ∀ L : Fin N ≃ Fin (Fintype.card (Fin N)),
      MeasurableSet {x : Fin N → E | ∀ i j, x i < x j → L i < L j} := fun L => by
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases h : L i < L j
    · simp [h]
    · simp only [h, imp_false]
      have hm : Measurable fun x : Fin N → E => (x i, x j) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact (hm hlt).compl
  have hQ : ∀ L : Fin N ≃ Fin (Fintype.card (Fin N)), MeasurableSet
      {x : Fin N → E | ∃ i, x i ∈ K ∧ η < |((L i : ℕ) + 1 : ℝ) / N - τ (x i)|} := fun L => by
    simp only [setOf_exists]
    refine MeasurableSet.iUnion fun i => ?_
    have h1 : MeasurableSet {x : Fin N → E | x i ∈ K} := (measurable_pi_apply i) hK
    have h2 : MeasurableSet {x : Fin N → E | η < |((L i : ℕ) + 1 : ℝ) / N - τ (x i)|} :=
      measurableSet_lt measurable_const
        (measurable_const.sub (hτ.comp (measurable_pi_apply i))).norm
    exact h1.inter h2
  simp only [devProb_sum]
  refine Measurable.div (Finset.measurable_sum _ fun L _ => ?_) (Finset.measurable_sum _ fun L _ => ?_)
  · exact Measurable.ite ((hP L).inter (hQ L)) measurable_const measurable_const
  · exact Measurable.ite (hP L) measurable_const measurable_const

/-- The conclusions do not depend on the coordinates: they are preserved by an isomorphism of ordered
sets. -/
theorem RanksDeviate.of_iso {F : Type*} [Preorder F] {X : ℕ → Ω → E} {τ : E → ℝ} {K : Set E} {η j : ℝ}
    (f : F → E) (hf : ∀ x y, f x < f y ↔ x < y) {Y : ℕ → Ω → F} (hY : ∀ i ω, f (Y i ω) = X i ω)
    (h : RanksDeviate P Y (τ ∘ f) (f ⁻¹' K) η j) : RanksDeviate P X τ K η j := by
  have e : ∀ (N : ℕ) ω, devProb τ K η (fun i : Fin N => X i ω) =
      devProb (τ ∘ f) (f ⁻¹' K) η (fun i : Fin N => Y i ω) := fun N ω =>
    devProb_congr (fun i j => by rw [← hY, ← hY, hf]) (fun i => by rw [← hY]; rfl)
      (fun i => by rw [← hY]; rfl)
  unfold RanksDeviate
  simp only [e]
  exact h

end RankJump
