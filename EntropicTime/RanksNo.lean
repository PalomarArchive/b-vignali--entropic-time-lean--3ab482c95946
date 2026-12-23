module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.RankJump

/-! Independent samples of an ordered space: two boxes and a tube of mass of order `1/N`
force a deviation of some rank, with probability bounded below and almost surely infinitely often. -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace RankJump

lemma linExt_nonempty (α : Type*) [Fintype α] [PartialOrder α] : Nonempty (LinExt α) := by
  classical
  let _ : Fintype (LinearExtension α) := inferInstanceAs (Fintype α)
  let e : LinearExtension α ≃o Fin (Fintype.card α) :=
    (Fintype.orderIsoFinOfCardEq (LinearExtension α) rfl).symm
  refine ⟨⟨(Equiv.refl α : α ≃ LinearExtension α).trans e.toEquiv, ?_⟩⟩
  intro x y h
  have h1 : (toLinearExtension x) ≤ toLinearExtension y := toLinearExtension.monotone h.le
  have h2 : (toLinearExtension x : LinearExtension α) ≠ toLinearExtension y := fun h' => h.ne h'
  exact e.strictMono (lt_of_le_of_ne h1 h2)

variable {E : Type*} [Preorder E]

/-- The deterministic part: one good pair forces a deviation with large probability. -/
lemma devProb_ge {τ : E → ℝ} {K : Set E} {a b η : ℝ} (hη : 0 ≤ η) (hab : a < b)
    {N : ℕ} (x : Fin N → E) (i j : Fin N) (hiK : x i ∈ K) (hjK : x j ∈ K)
    (hpred : ∀ l, x l < x i → x l < x j) (hi : b ≤ τ (x i)) (hj : τ (x j) ≤ a) :
    1 - 2 * η / (b - a) - 1 / ((b - a) * N) ≤ devProb τ K η x := by
  classical
  let _ := sampleOrder x
  have h := moving_one_point (α := Fin N) (τ ∘ x) (x ⁻¹' K) (x := i) (z := j) (a := a) (b := b)
    hiK hjK hpred hi hj hη
  have hN : (0 : ℝ) < N := by have := i.pos; exact_mod_cast this
  have hba : 0 < b - a := sub_pos.2 hab
  have hc : (0 : ℝ) < Fintype.card (LinExt (Fin N)) := by
    have := Fintype.card_pos_iff.2 (linExt_nonempty (Fin N))
    exact_mod_cast this
  rw [Fintype.card_fin] at h
  unfold devProb
  rw [le_div_iff₀ hc]
  have h2 : 1 - 2 * η / (b - a) - 1 / ((b - a) * N) =
      ((b - a - 2 * η) * N - 1) / ((b - a) * N) := by
    field_simp
  rw [h2, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hba hN)]
  convert h using 1
  rw [mul_comm]

/-! ### The configurations that contain exactly one good pair -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace E]

/-- The requirement on the point of index `l` when `p.1` is the only index in `B` and `p.2` the
only one in `B'`. -/
def cell (B B' T : Set E) (p : ℕ × ℕ) (l : ℕ) : Set E :=
  if l = p.1 then B else if l = p.2 then B' else (B ∪ B' ∪ T)ᶜ

/-- Among the points with index in `I`, exactly one lies in `B`, exactly one in `B'`, and no other
in `B ∪ B' ∪ T`. -/
def pairEvent (X : ℕ → Ω → E) (B B' T : Set E) (I : Finset ℕ) : Set Ω :=
  ⋃ p ∈ I.offDiag, ⋂ l ∈ I, X l ⁻¹' cell B B' T p l

lemma cell_measurable {B B' T : Set E} (hB : MeasurableSet B) (hB' : MeasurableSet B')
    (hT : MeasurableSet T) (p : ℕ × ℕ) (l : ℕ) : MeasurableSet (cell B B' T p l) := by
  unfold cell
  split_ifs
  · exact hB
  · exact hB'
  · exact ((hB.union hB').union hT).compl

lemma pairEvent_measurable_iSup {X : ℕ → Ω → E} {B B' T : Set E} (hB : MeasurableSet B)
    (hB' : MeasurableSet B') (hT : MeasurableSet T) (I : Finset ℕ) (J : Set ℕ) (hIJ : ↑I ⊆ J) :
    MeasurableSet[⨆ i ∈ J, MeasurableSpace.comap (X i) inferInstance]
      (pairEvent X B B' T I) := by
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ => ?_
  refine MeasurableSet.biInter (Finset.countable_toSet _) fun l hl => ?_
  have h1 : MeasurableSpace.comap (X l) inferInstance ≤
      ⨆ i ∈ J, MeasurableSpace.comap (X i) inferInstance :=
    le_iSup₂_of_le l (hIJ hl) le_rfl
  exact h1 _ ⟨_, cell_measurable hB hB' hT p l, rfl⟩

lemma pairEvent_measurable {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i)) {B B' T : Set E}
    (hB : MeasurableSet B) (hB' : MeasurableSet B') (hT : MeasurableSet T) (I : Finset ℕ) :
    MeasurableSet (pairEvent X B B' T I) := by
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ => ?_
  refine MeasurableSet.biInter (Finset.countable_toSet _) fun l _ => ?_
  exact hX l (cell_measurable hB hB' hT p l)

lemma prob_pairEvent [IsProbabilityMeasure P] {μ : Measure E} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) {B B' T : Set E} (hB : MeasurableSet B)
    (hB' : MeasurableSet B') (hT : MeasurableSet T) (hd : Disjoint B B') (I : Finset ℕ) :
    P.real (pairEvent X B B' T I) =
      (#I * (#I - 1) : ℝ) * (μ.real B * μ.real B' * (1 - μ.real (B ∪ B' ∪ T)) ^ (#I - 2)) := by
  have hreal : ∀ i (A : Set E), MeasurableSet A → P.real (X i ⁻¹' A) = μ.real A := by
    intro i A hA
    rw [← hlaw i, measureReal_def, measureReal_def, Measure.map_apply (hX i) hA]
  have hS : MeasurableSet (B ∪ B' ∪ T) := (hB.union hB').union hT
  have hone : ∀ p ∈ I.offDiag, P.real (⋂ l ∈ I, X l ⁻¹' cell B B' T p l) =
      μ.real B * μ.real B' * (1 - μ.real (B ∪ B' ∪ T)) ^ (#I - 2) := by
    rintro ⟨i, j⟩ hp
    obtain ⟨hi, hj, hij⟩ := Finset.mem_offDiag.1 hp
    simp only at hi hj hij
    have h1 : P.real (⋂ l ∈ I, X l ⁻¹' cell B B' T (i, j) l) =
        ∏ l ∈ I, μ.real (cell B B' T (i, j) l) := by
      rw [measureReal_def, hind.measure_inter_preimage_eq_mul I
        (fun l _ => cell_measurable hB hB' hT (i, j) l), ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun l _ => hreal l _ (cell_measurable hB hB' hT (i, j) l)
    have hj' : j ∈ I.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
    rw [h1, ← Finset.mul_prod_erase I _ hi, ← Finset.mul_prod_erase (I.erase i) _ hj']
    have h2 : ∏ l ∈ (I.erase i).erase j, μ.real (cell B B' T (i, j) l) =
        (1 - μ.real (B ∪ B' ∪ T)) ^ (#I - 2) := by
      rw [Finset.prod_congr rfl (g := fun _ => 1 - μ.real (B ∪ B' ∪ T)), Finset.prod_const,
        Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
      · rfl
      · intro l hl
        have h3 : l ≠ j := (Finset.mem_erase.1 hl).1
        have h4 : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
        simp only [cell, h3, h4, ite_false]
        exact probReal_compl_eq_one_sub hS
    rw [h2]
    simp only [cell, ite_true, Ne.symm hij, ite_false]
    ring
  have hdisj : Set.PairwiseDisjoint (↑I.offDiag : Set (ℕ × ℕ))
      (fun p => ⋂ l ∈ I, X l ⁻¹' cell B B' T p l) := by
    rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' hne
    obtain ⟨hi, hj, hij⟩ := Finset.mem_offDiag.1 (Finset.mem_coe.1 hp)
    obtain ⟨hi', hj', hij'⟩ := Finset.mem_offDiag.1 (Finset.mem_coe.1 hp')
    simp only at hi hj hij hi' hj' hij'
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_iInter, Set.mem_preimage] at h1 h2
    have a1 := h1 i hi
    have a2 := h2 i hi
    have b1 := h1 j hj
    have b2 := h2 j hj
    simp only [cell, ite_true, Ne.symm hij, ite_false] at a1 b1
    have hii : i = i' := by
      by_contra hc
      simp only [cell, hc, ite_false] at a2
      split_ifs at a2 with h
      · exact Set.disjoint_left.1 hd a1 a2
      · exact a2 (Or.inl (Or.inl a1))
    have hjj : j = j' := by
      by_contra hc
      simp only [cell, hc, ite_false] at b2
      split_ifs at b2 with h
      · exact Set.disjoint_left.1 hd b2 b1
      · exact b2 (Or.inl (Or.inr b1))
    exact hne (Prod.ext hii hjj)
  unfold pairEvent
  rw [measureReal_biUnion_finset hdisj, Finset.sum_congr rfl hone, Finset.sum_const,
    Finset.offDiag_card, nsmul_eq_mul]
  · congr 1
    have h : #I ≤ #I * #I := Nat.le_mul_self _
    push_cast [Nat.cast_sub h]
    ring
  · intro p _
    exact MeasurableSet.biInter (Finset.countable_toSet _)
      fun l _ => hX l (cell_measurable hB hB' hT p l)

lemma exp_neg_two_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  have h2 := Real.add_one_le_exp (2 * x)
  refine le_trans ?_ h2
  rw [inv_le_comm₀ (by linarith) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

/-- When the three sets have masses of order `1/N` and `I` has at least `N/2` elements, the event
`pairEvent` has probability bounded below. -/
lemma prob_pairEvent_ge [IsProbabilityMeasure P] {μ : Measure E} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) {B B' T : Set E} (hB : MeasurableSet B)
    (hB' : MeasurableSet B') (hT : MeasurableSet T) (hd : Disjoint B B') (I : Finset ℕ)
    {c C : ℝ} {N : ℕ} (hc : 0 < c) (h1 : c / N ≤ μ.real B) (h2 : c / N ≤ μ.real B')
    (h3 : μ.real (B ∪ B' ∪ T) ≤ C / N) (hN : 2 * C ≤ N) (hN4 : 4 ≤ N) (hI : #I ≤ N)
    (hI' : N ≤ 2 * #I) :
    c ^ 2 * Real.exp (-(2 * C)) / 8 ≤ P.real (pairEvent X B B' T I) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs0 : 0 ≤ μ.real (B ∪ B' ∪ T) := measureReal_nonneg
  have hC0 : 0 ≤ C := by
    by_contra h
    have := div_neg_of_neg_of_pos (not_le.1 h) hN0
    linarith
  have hCN : C / N ≤ 1 / 2 := by rw [div_le_iff₀ hN0]; linarith
  rw [prob_pairEvent hX hind hlaw hB hB' hT hd]
  have e1 : Real.exp (-(2 * C)) ≤ (1 - μ.real (B ∪ B' ∪ T)) ^ (#I - 2) := by
    calc Real.exp (-(2 * C)) = Real.exp (-(2 * (C / N))) ^ N := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ (1 - μ.real (B ∪ B' ∪ T)) ^ N := by
          refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ N
          exact (exp_neg_two_le (div_nonneg hC0 hN0.le) hCN).trans (by linarith)
      _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have e2 : (N : ℝ) ^ 2 / 8 ≤ (#I * (#I - 1) : ℝ) := by
    have a1 : (N : ℝ) ≤ 2 * #I := by exact_mod_cast hI'
    have a2 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    nlinarith
  have e3 : (c / N) * (c / N) ≤ μ.real B * μ.real B' :=
    mul_le_mul h1 h2 (div_pos hc hN0).le measureReal_nonneg
  have hcN := div_pos hc hN0
  calc c ^ 2 * Real.exp (-(2 * C)) / 8
      = ((N : ℝ) ^ 2 / 8) * ((c / N) * (c / N) * Real.exp (-(2 * C))) := by field_simp
    _ ≤ _ := by
        refine mul_le_mul e2 (mul_le_mul e3 e1 (Real.exp_pos _).le ?_) (by positivity) ?_
        · exact mul_nonneg measureReal_nonneg measureReal_nonneg
        · exact le_trans (by positivity) e2

/-! ### The theorem -/

/-- The geometric input at sample size `N`: two boxes `B`, `B'` in `K` and a tube `T`, all of mass
of order `1/N`. The profile `τ` is at least `b` on `B` and at most `a` on `B'`; no point of `B'`
precedes a point of `B`; and every point outside `T` that precedes a point of `B` precedes every
point of `B'`. -/
structure Boxes (μ : Measure E) (τ : E → ℝ) (K : Set E) (a b c C : ℝ) (N : ℕ)
    (B B' T : Set E) : Prop where
  measB : MeasurableSet B
  measB' : MeasurableSet B'
  measT : MeasurableSet T
  disj : Disjoint B B'
  subB : B ⊆ K
  subB' : B' ⊆ K
  high : ∀ x ∈ B, b ≤ τ x
  low : ∀ z ∈ B', τ z ≤ a
  not_lt : ∀ x ∈ B, ∀ z ∈ B', ¬ z < x
  past : ∀ x ∈ B, ∀ z ∈ B', ∀ y, y < x → y ∉ T → y < z
  massB : c / N ≤ μ.real B
  massB' : c / N ≤ μ.real B'
  massS : μ.real (B ∪ B' ∪ T) ≤ C / N

/-- One good pair in the block `I`, and no other sample point in the three sets. -/
lemma devProb_ge_of_mem {μ : Measure E} {τ : E → ℝ} {K : Set E} {a b c C η : ℝ} {N : ℕ}
    {B B' T : Set E} (h : Boxes μ τ K a b c C N B B' T) (hη : 0 ≤ η) (hab : a < b)
    {X : ℕ → Ω → E} {ω : Ω} {I : Finset ℕ} (hI : I ⊆ Finset.range N)
    (hω : ω ∈ pairEvent X B B' T I)
    (hout : ∀ l < N, l ∉ I → X l ω ∉ B ∪ B' ∪ T) :
    1 - 2 * η / (b - a) - 1 / ((b - a) * N) ≤ devProb τ K η (fun i : Fin N => X i ω) := by
  simp only [pairEvent, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage] at hω
  obtain ⟨⟨i, j⟩, hp, hω⟩ := hω
  obtain ⟨hi, hj, hij⟩ := Finset.mem_offDiag.1 hp
  simp only at hi hj hij
  have hiB : X i ω ∈ B := by simpa [cell] using hω i hi
  have hjB : X j ω ∈ B' := by simpa [cell, Ne.symm hij] using hω j hj
  refine devProb_ge hη hab (fun l : Fin N => X l ω) ⟨i, Finset.mem_range.1 (hI hi)⟩
    ⟨j, Finset.mem_range.1 (hI hj)⟩ (h.subB hiB) (h.subB' hjB) ?_ (h.high _ hiB) (h.low _ hjB)
  rintro ⟨l, hl⟩ hlt
  simp only at hlt ⊢
  refine h.past _ hiB _ hjB _ hlt ?_
  have hli : l ≠ i := by rintro rfl; exact lt_irrefl _ hlt
  have hlj : l ≠ j := by rintro rfl; exact h.not_lt _ hiB _ hjB hlt
  intro hT
  by_cases hlI : l ∈ I
  · have := hω l hlI
    simp only [cell, hli, hlj, ite_false] at this
    exact this (Or.inr hT)
  · exact hout l hl hlI (Or.inr hT)

lemma eventually_kappa {a b η κ : ℝ} (hab : a < b) (hκ : κ < 1 - 2 * η / (b - a)) :
    ∀ᶠ N : ℕ in atTop, κ ≤ 1 - 2 * η / (b - a) - 1 / ((b - a) * N) := by
  have h : Tendsto (fun N : ℕ => 1 - 2 * η / (b - a) - 1 / ((b - a) * (N : ℝ))) atTop
      (𝓝 (1 - 2 * η / (b - a) - 0)) := by
    refine tendsto_const_nhds.sub ?_
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 hab)
  rw [sub_zero] at h
  exact (h.eventually (lt_mem_nhds hκ)).mono fun _ h => h.le

/-- **Near a jump the ranks do not converge uniformly, (a).** -/
theorem ranks_not_uniform_prob [IsProbabilityMeasure P] {μ : Measure E} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) {τ : E → ℝ} {K : Set E} {a b c C η κ : ℝ}
    (hc : 0 < c) (hη : 0 ≤ η) (hab : a < b) (hκ : κ < 1 - 2 * η / (b - a))
    {B B' T : ℕ → Set E} (h : ∀ᶠ N in atTop, Boxes μ τ K a b c C N (B N) (B' N) (T N)) :
    ∃ p > 0, ∀ᶠ N : ℕ in atTop,
      p ≤ P.real {ω | κ ≤ devProb τ K η (fun i : Fin N => X i ω)} := by
  refine ⟨c ^ 2 * Real.exp (-(2 * C)) / 8, by positivity, ?_⟩
  filter_upwards [h, eventually_kappa hab hκ, eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * C)] with N hN hk h4 h2C
  refine (prob_pairEvent_ge hX hind hlaw hN.measB hN.measB' hN.measT hN.disj (Finset.range N)
    hc hN.massB hN.massB' hN.massS h2C h4 (by simp) (by simp; omega)).trans ?_
  refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
  refine hk.trans (devProb_ge_of_mem hN hη hab (Finset.Subset.refl _) hω ?_)
  intro l hl hl'
  exact absurd (Finset.mem_range.2 hl) hl'

/-- Events that depend on disjoint blocks of indices are independent. -/
lemma blocks_indep [IsProbabilityMeasure P] {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) {M : ℕ → ℕ} (hM : Monotone M) {B B' T : ℕ → Set E}
    (hB : ∀ n, MeasurableSet (B n)) (hB' : ∀ n, MeasurableSet (B' n))
    (hT : ∀ n, MeasurableSet (T n)) :
    iIndepSet (fun j => pairEvent X (B j) (B' j) (T j) (Finset.Ico (M j) (M (j + 1)))) P := by
  classical
  rw [iIndepSet_iff_meas_biInter fun j => pairEvent_measurable hX (hB j) (hB' j) (hT j) _]
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s hs ih =>
    have hj : j ∉ s := fun h => lt_irrefl _ (hs j h)
    rw [Finset.prod_insert hj, Finset.set_biInter_insert, ← ih]
    have hi : Indep (⨆ i ∈ {i | M j ≤ i}, MeasurableSpace.comap (X i) inferInstance)
        (⨆ i ∈ {i | i < M j}, MeasurableSpace.comap (X i) inferInstance) P := by
      refine indep_iSup_of_disjoint (fun i => (hX i).comap_le) hind ?_
      rw [Set.disjoint_left]
      intro i h1 h2
      exact absurd (show i < M j from h2) (not_lt.2 h1)
    refine Indep_iff _ _ _ |>.1 hi _ _ ?_ ?_
    · refine pairEvent_measurable_iSup (hB j) (hB' j) (hT j) _ _ ?_
      intro i h
      exact (Finset.mem_Ico.1 h).1
    · refine MeasurableSet.biInter (Finset.countable_toSet _) fun k hk => ?_
      refine pairEvent_measurable_iSup (hB k) (hB' k) (hT k) _ _ ?_
      intro i h
      exact lt_of_lt_of_le (Finset.mem_Ico.1 h).2 (hM (hs k hk))

/-- **Near a jump the ranks do not converge uniformly, (b).** -/
theorem ranks_not_uniform_ae [IsProbabilityMeasure P] {μ : Measure E} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) {τ : E → ℝ} {K : Set E} {a b c C η : ℝ}
    (hc : 0 < c) (hη : 0 ≤ η) (hab : a < b)
    {B B' T : ℕ → Set E} (h : ∀ᶠ N in atTop, Boxes μ τ K a b c C N (B N) (B' N) (T N)) :
    ∀ᵐ ω ∂P, ∀ κ < 1 - 2 * η / (b - a),
      ∃ᶠ N : ℕ in atTop, κ ≤ devProb τ K η (fun i : Fin N => X i ω) := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  -- the sample sizes `2 ^ j²`
  set M : ℕ → ℕ := fun j => 2 ^ (j ^ 2) with hMdef
  have hMmono : StrictMono M := by
    intro i j hij
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_left hij (by norm_num))
  have hMid : ∀ j, j ≤ M j := fun _ => hMmono.le_apply
  have hMratio : ∀ j, 2 ^ (2 * j + 1) * M j = M (j + 1) := by
    intro j
    simp only [hMdef]
    rw [← pow_add]; congr 1; ring
  have hMhalf : ∀ j, 2 * M j ≤ M (j + 1) := by
    intro j
    rw [← hMratio j]
    refine Nat.mul_le_mul_right _ ?_
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (2 * j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- replace the sets by empty ones at the first sizes
  let q : ℕ → Set E → Set E := fun j A => if N₀ ≤ M (j + 1) then A else ∅
  have hq : ∀ j, N₀ ≤ M (j + 1) → ∀ A, q j A = A := fun j hj A => ite_eq_left hj
  have hqm : ∀ j (A : ℕ → Set E), (∀ N ≥ N₀, MeasurableSet (A N)) →
      MeasurableSet (q j (A (M (j + 1)))) := by
    intro j A hA
    simp only [q]
    split_ifs with hj
    · exact hA _ hj
    · exact MeasurableSet.empty
  let G : ℕ → Set Ω := fun j => pairEvent X (q j (B (M (j + 1)))) (q j (B' (M (j + 1))))
    (q j (T (M (j + 1)))) (Finset.Ico (M j) (M (j + 1)))
  have hBm := fun j => hqm j B fun N hN => (hN₀ N hN).measB
  have hBm' := fun j => hqm j B' fun N hN => (hN₀ N hN).measB'
  have hTm := fun j => hqm j T fun N hN => (hN₀ N hN).measT
  have hGm : ∀ j, MeasurableSet (G j) := fun j =>
    pairEvent_measurable hX (hBm j) (hBm' j) (hTm j) _
  have hGi : iIndepSet G P := blocks_indep hX hind hMmono.monotone hBm hBm' hTm
  -- infinitely many good configurations
  have hGsum : ∑' j, P (G j) = ∞ := by
    by_contra hne
    have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hne
    have hp : 0 < c ^ 2 * Real.exp (-(2 * C)) / 8 := by positivity
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    rw [ENNReal.toReal_zero] at h1
    have h2 := h1.eventually (gt_mem_nhds hp)
    obtain ⟨k, hk⟩ := exists_nat_ge (2 * C)
    obtain ⟨j, hj1, hj2⟩ := (h2.and (eventually_ge_atTop (N₀ + k + 4))).exists
    have hjM : N₀ + k + 4 ≤ M (j + 1) := by have := hMid (j + 1); omega
    have hb := hN₀ (M (j + 1)) (by omega)
    have h3 := prob_pairEvent_ge hX hind hlaw hb.measB hb.measB' hb.measT hb.disj
      (Finset.Ico (M j) (M (j + 1))) hc hb.massB hb.massB' hb.massS
      (hk.trans (by exact_mod_cast (by omega : k ≤ M (j + 1)))) (by omega) (by simp)
      (by rw [Nat.card_Ico]; have := hMhalf j; omega)
    have h4 : G j = pairEvent X (B (M (j + 1))) (B' (M (j + 1))) (T (M (j + 1)))
        (Finset.Ico (M j) (M (j + 1))) := by
      simp only [G, hq j (by omega)]
    rw [← h4] at h3
    exact absurd hj1 (not_lt.2 h3)
  have hGio : ∀ᵐ ω ∂P, ∃ᶠ j in atTop, ω ∈ G j := by
    have h1 := measure_limsup_eq_one hGm hGi hGsum
    have h2 : ∀ᵐ ω ∂P, ω ∈ limsup G atTop :=
      (prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hGm)).2 h1
    filter_upwards [h2] with ω hω
    exact Filter.mem_limsup_iff_frequently_mem.1 hω
  -- the first points eventually avoid the three sets
  let H : ℕ → Set Ω := fun j => ⋃ l ∈ Finset.range (M j),
    X l ⁻¹' (q j (B (M (j + 1))) ∪ q j (B' (M (j + 1))) ∪ q j (T (M (j + 1))))
  have hHsum : ∑' j, P (H j) ≠ ∞ := by
    have hle : ∀ j, P (H j) ≤ ENNReal.ofReal (|C| * (1 / 2) ^ j) := by
      intro j
      by_cases hj : N₀ ≤ M (j + 1)
      · have hb := hN₀ _ hj
        have hS := (hb.measB.union hb.measB').union hb.measT
        have hMpos : (0 : ℝ) < M j := by
          have : 0 < M j := Nat.pow_pos (by norm_num)
          exact_mod_cast this
        have h1 : P.real (H j) ≤ ∑ _l ∈ Finset.range (M j), C / M (j + 1) := by
          simp only [H, hq j hj]
          refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          have : P.real (X l ⁻¹' (B (M (j + 1)) ∪ B' (M (j + 1)) ∪ T (M (j + 1)))) =
              μ.real (B (M (j + 1)) ∪ B' (M (j + 1)) ∪ T (M (j + 1))) := by
            rw [← hlaw l, measureReal_def, measureReal_def, Measure.map_apply (hX l) hS]
          rw [this]
          exact hb.massS
        have h2 : ∑ _l ∈ Finset.range (M j), C / M (j + 1) ≤ |C| * (1 / 2) ^ j := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hMratio j]
          push_cast
          have e1 : (M j : ℝ) * (C / (2 ^ (2 * j + 1) * M j)) = C * (1 / 2) ^ (2 * j + 1) := by
            rw [one_div, inv_pow]; field_simp
          rw [e1]
          have e2 : ((1 : ℝ) / 2) ^ (2 * j + 1) ≤ (1 / 2) ^ j :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          exact mul_le_mul (le_abs_self C) e2 (by positivity) (abs_nonneg C)
        rw [← ENNReal.ofReal_toReal (measure_ne_top P (H j))]
        exact ENNReal.ofReal_le_ofReal (h1.trans h2)
      · have : H j = ∅ := by simp [H, q, hj]
        rw [this]; simp
    refine ne_top_of_le_ne_top ?_ (_root_.tsum_le_tsum hle)
    have hs : Summable fun j : ℕ => |C| * (1 / 2 : ℝ) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hGio, ae_eventually_notMem hHsum] with ω h1 h2 κ hκ
  have h3 : ∀ᶠ j : ℕ in atTop, N₀ ≤ M (j + 1) := by
    filter_upwards [eventually_ge_atTop N₀] with j hj
    have := hMid (j + 1); omega
  have hMt : Tendsto (fun j => M (j + 1)) atTop atTop :=
    hMmono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  refine hMt.frequently ?_
  refine (h1.and_eventually (h2.and (h3.and (hMt.eventually (eventually_kappa hab hκ))))).mono ?_
  rintro j ⟨hG, hH, hj, hk⟩
  have hb := hN₀ _ hj
  refine hk.trans (devProb_ge_of_mem hb hη hab (I := Finset.Ico (M j) (M (j + 1))) ?_ ?_ ?_)
  · intro l hl
    exact Finset.mem_range.2 (Finset.mem_Ico.1 hl).2
  · simpa only [G, hq j hj] using hG
  · intro l hl hl' hmem
    have hlM : l < M j := by
      by_contra hc
      exact hl' (Finset.mem_Ico.2 ⟨not_lt.1 hc, hl⟩)
    refine hH ?_
    simp only [H, hq j hj, Set.mem_iUnion]
    exact ⟨l, Finset.mem_range.2 hlM, hmem⟩

end RankJump
