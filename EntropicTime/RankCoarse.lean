module

public import Mathlib
public import EntropicTime.RankDefs
public import EntropicTime.RankVolume
public import EntropicTime.RankProb

/-!
# Convergence of the ranks: the coarse bound

For `N` independent points, those which are selected by `S` and fall in a cube of side `s` with
density at most `Λ` have a log-volume of mean at most `N m (-log s - log (N Λ) / (d + 1) + C + log
(Λ s ^ (d + 1) / m))`, where `m` is the mass of `S`.

Proof. The cube is divided in cells of mean occupation at most one. In a column of cells, two
cells whose time indices differ by a multiple of `d + 2` are totally ordered: the points are
distributed in chains of cells. `coarse_volume` bounds the volume of such a union of chains by
symmetrization: the product of the factorials of the numbers of points of the chains, times the
volume, is at most the product of the factorials of the numbers of points of the cells. The mean
of the right side is computed with the pairs of points of a same cell.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.RankLimit

namespace Coarse

section Combinatorics
variable {n : ℕ} {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

omit [Fintype κ] in
/-- A permutation that preserves the classes and maps an increasing labeling to an increasing
labeling
preserves the levels. -/
lemma coarse_level {F : Fin n → κ} {lv : Fin n → ℕ} {g : Fin n → ℝ} (hgi : Function.Injective g)
    {τ : Equiv.Perm (Fin n)} (hτ : ∀ i, F (τ i) = F i)
    (hg : ∀ i j, F i = F j → lv i < lv j → g i ≤ g j)
    (hg' : ∀ i j, F i = F j → lv i < lv j → g (τ i) ≤ g (τ j)) (i : Fin n) : lv (τ i) = lv i := by
  have key : ∀ (c : κ) (t : ℕ) (i : Fin n), F i = c → (lv i ≤ t ↔ lv (τ i) ≤ t) := by
    intro c t
    let U : Finset (Fin n) := {i | F i = c ∧ lv i ≤ t}
    have hU : U.map τ.toEmbedding = U := by
      by_contra hne
      have hc : (U.map τ.toEmbedding).card = U.card := Finset.card_map _
      obtain ⟨a, ha, ha'⟩ : ∃ a ∈ U, a ∉ U.map τ.toEmbedding := by
        by_contra! h
        exact hne (Finset.eq_of_subset_of_card_le h hc.le).symm
      obtain ⟨b, hb, hb'⟩ : ∃ b ∈ U.map τ.toEmbedding, b ∉ U := by
        by_contra! h
        exact hne (Finset.eq_of_subset_of_card_le h hc.ge)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hb
      have e1 : F a = c ∧ lv a ≤ t := by simpa [U] using ha
      have e2 : F j = c ∧ lv j ≤ t := by simpa [U] using hj
      have e3 : t < lv (τ j) := by
        by_contra! h
        exact hb' (by simpa [U, hτ, e2.1] using h)
      have e4 : F (τ.symm a) = c := by rw [← hτ, Equiv.apply_symm_apply, e1.1]
      have e5 : t < lv (τ.symm a) := by
        by_contra! h
        exact ha' (Finset.mem_map.2 ⟨τ.symm a, by simpa [U, e4] using h, by simp⟩)
      have h1 := hg a (τ j) (by rw [hτ, e1.1, e2.1]) (by omega)
      have h2 := hg' j (τ.symm a) (by rw [e4, e2.1]) (by omega)
      rw [Equiv.apply_symm_apply] at h2
      have h3 : a = τ j := hgi (le_antisymm h1 h2)
      exact ha' (h3 ▸ hb)
    intro i hi
    have h1 : i ∈ U ↔ τ i ∈ U.map τ.toEmbedding := by simp
    rw [hU] at h1
    simpa [U, hi, hτ] using h1
  exact le_antisymm ((key _ _ i rfl).1 le_rfl) ((key _ _ i rfl).2 le_rfl)

lemma coarse_ae_injective (n : ℕ) : ∀ᵐ l : Fin n → ℝ, Function.Injective l := by
  have h : ∀ i j : Fin n, i ≠ j → ∀ᵐ l : Fin n → ℝ, l i ≠ l j := by
    intro i j hij
    let E : Submodule ℝ (Fin n → ℝ) :=
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i - LinearMap.proj j)
    have hE : E ≠ ⊤ := by
      intro h
      have : (Pi.single i 1 : Fin n → ℝ) ∈ E := h ▸ Submodule.mem_top
      simp [E, hij.symm] at this
    have := Measure.addHaar_submodule (volume : Measure (Fin n → ℝ)) E hE
    rw [ae_iff]
    convert this using 2
    ext l
    simp [E, sub_eq_zero]
  have h2 : ∀ᵐ l : Fin n → ℝ, ∀ i j : Fin n, i ≠ j → l i ≠ l j := by
    simp only [ae_all_iff]; exact h
  filter_upwards [h2] with l hl i j hij
  by_contra hne
  exact hl i j hne hij

/-- Labelings which increase with the level in each class. -/
def coarsePoly (F : Fin n → κ) (lv : Fin n → ℕ) : Set (Fin n → ℝ) :=
  {l | (∀ i, l i ∈ Icc (0 : ℝ) 1) ∧ ∀ i j, F i = F j → lv i < lv j → l i ≤ l j}

omit [Fintype κ] [DecidableEq κ] in
lemma measurableSet_coarsePoly (F : Fin n → κ) (lv : Fin n → ℕ) :
    MeasurableSet (coarsePoly F lv) := by
  have : coarsePoly F lv = (⋂ i, {l | l i ∈ Icc (0 : ℝ) 1}) ∩
      ⋂ i, ⋂ j, ⋂ _ : F i = F j, ⋂ _ : lv i < lv j, {l | l i ≤ l j} := by
    ext l; simp [coarsePoly]
  rw [this]
  refine (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_)
  · exact measurableSet_Icc.preimage (measurable_pi_apply i)
  · exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

/-- **Volume of a disjoint union of chains of antichains** (upper bound), by symmetrization. -/
lemma coarse_volume (F : Fin n → κ) (lv : Fin n → ℕ) (Q : Fin n → ι)
    (hQ : ∀ i j, F i = F j → lv i = lv j → Q i = Q j) :
    ((∏ c, (Fintype.card {i // F i = c}).factorial : ℕ) : ℝ≥0∞) * volume (coarsePoly F lv) ≤
      ((∏ q, (Fintype.card {i // Q i = q}).factorial : ℕ) : ℝ≥0∞) := by
  classical
  rw [← DomMulAct.stabilizer_card F, ← DomMulAct.stabilizer_card Q]
  let H : Finset (Equiv.Perm (Fin n)) := {σ | F ∘ σ = F}
  let K : Finset (Equiv.Perm (Fin n)) := {σ | Q ∘ σ = Q}
  have hP := measurableSet_coarsePoly F lv
  have hmp : ∀ σ : Equiv.Perm (Fin n), MeasurePreserving (fun l : Fin n → ℝ => l ∘ σ) := by
    intro σ
    have := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm
    convert this using 1
    funext l i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) σ.symm l (σ i)
    simp only [Equiv.symm_apply_apply] at this
    simp [this]
  rw [Fintype.card_subtype, Fintype.card_subtype]
  change (H.card : ℝ≥0∞) * _ ≤ (K.card : ℝ≥0∞)
  have hcube : volume (Icc (0 : Fin n → ℝ) 1) = 1 := by simp [Real.volume_Icc_pi]
  calc (H.card : ℝ≥0∞) * volume (coarsePoly F lv)
      = ∑ σ ∈ H, ∫⁻ l : Fin n → ℝ, (coarsePoly F lv).indicator 1 (l ∘ σ) := by
        rw [Finset.sum_congr rfl fun σ _ => (hmp σ).lintegral_comp (measurable_one.indicator hP)]
        simp [lintegral_indicator_one hP]
    _ = ∫⁻ l : Fin n → ℝ, ∑ σ ∈ H, (coarsePoly F lv).indicator 1 (l ∘ σ) :=
        (lintegral_finsetSum _ fun σ _ =>
          (measurable_one.indicator hP).comp (hmp σ).measurable).symm
    _ ≤ ∫⁻ l : Fin n → ℝ, (Icc (0 : Fin n → ℝ) 1).indicator (fun _ => (K.card : ℝ≥0∞)) l := by
        refine lintegral_mono_ae ?_
        filter_upwards [coarse_ae_injective n] with l hl
        by_cases h01 : l ∈ Icc (0 : Fin n → ℝ) 1
        · rw [indicator_of_mem h01]
          have h1 : ∑ σ ∈ H, (coarsePoly F lv).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) (l ∘ σ) =
              ((H.filter fun σ : Equiv.Perm (Fin n) => l ∘ σ ∈ coarsePoly F lv).card : ℝ≥0∞) := by
            simp [indicator_apply]
          rw [h1]
          rcases (H.filter fun σ : Equiv.Perm (Fin n) => l ∘ σ ∈ coarsePoly F
              lv).eq_empty_or_nonempty with h0 | ⟨σ₀, h0⟩
          · simp [h0]
          · refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun σ => σ₀⁻¹ * σ) ?_
              fun σ _ σ' _ h => mul_left_cancel h)
            intro σ hσ
            simp only [H, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
              mem_ofPred_eq] at hσ h0
            have h2 : ∀ i, F ((σ₀⁻¹ * σ) i) = F i := by
              intro i
              have h3 := congrFun h0.1 (σ₀⁻¹ (σ i))
              have h4 := congrFun hσ.1 i
              have h6 : σ₀ (σ₀⁻¹ (σ i)) = σ i := σ₀.apply_symm_apply _
              simp only [Function.comp, h6] at h3 h4
              rw [Equiv.Perm.mul_apply, ← h3, h4]
            have h5 : ∀ i, lv ((σ₀⁻¹ * σ) i) = lv i := by
              refine coarse_level (F := F) (g := l ∘ σ₀) (hl.comp σ₀.injective) h2 h0.2.2 ?_
              intro i j h h'
              simpa using hσ.2.2 i j h h'
            simp only [K, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
            funext i
            exact hQ _ _ (h2 i) (h5 i)
        · rw [indicator_of_notMem h01]
          refine (Finset.sum_eq_zero fun σ _ => indicator_of_notMem ?_ _).le
          intro h
          refine h01 ⟨fun i => ?_, fun i => ?_⟩
          · simpa using (h.1 (σ.symm i)).1
          · simpa using (h.1 (σ.symm i)).2
    _ = (K.card : ℝ≥0∞) := by
        rw [lintegral_indicator_const measurableSet_Icc, hcube, mul_one]

lemma coarse_log_factorial_le (n : ℕ) : Real.log n.factorial ≤ n * (n - 1 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1 : ℕ) by positivity)
    push_cast at *
    nlinarith

lemma coarse_le_log_factorial (n : ℕ) {a : ℝ} (ha : 0 < a) :
    n * Real.log a - a ≤ Real.log n.factorial := by
  have h := Real.pow_div_factorial_le_exp a ha.le n
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) (by positivity), Real.log_pow] at h2
  linarith

open Classical in
/-- **Deterministic coarse bound.** The points of `s` are distributed in chains `c`; in a chain two
points
of different levels are comparable; `q` is the cell of the point. -/
lemma coarse_pointwise {r : Fin n → Fin n → Prop} [IsStrictOrder (Fin n) r] (s : Set (Fin n))
    (c : Fin n → κ) (q : Fin n → ι) (lv : Fin n → ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, c i = c j → lv i < lv j → r i j)
    (hq : ∀ i ∈ s, ∀ j ∈ s, c i = c j → lv i = lv j → q i = q j) {a : ℝ} (ha : 0 < a) :
    lvolOn r s 0 1 ≤ ∑ k, (Finset.card {i | i ∈ s ∧ q i = k} : ℝ) *
      ((Finset.card {i | i ∈ s ∧ q i = k} : ℝ) - 1) -
        (Finset.card {i | i ∈ s} : ℝ) * Real.log a + Fintype.card κ * a := by
  let F : Fin n → Option κ := fun i => if i ∈ s then some (c i) else none
  let Q : Fin n → Option ι := fun i => if i ∈ s then some (q i) else none
  let lv' : Fin n → ℕ := fun i => if i ∈ s then lv i else 0
  have hF : ∀ i j, F i = F j → (i ∈ s ∧ j ∈ s ∧ c i = c j) ∨ (i ∉ s ∧ j ∉ s) := by
    intro i j hij
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp_all [F]
  have h1 := coarse_volume F lv' Q (by
    intro i j hij hl
    rcases hF i j hij with ⟨hi, hj, hc⟩ | ⟨hi, hj⟩
    · simp only [Q, hi, hj, ite_true]
      rw [hq i hi j hj hc (by simpa [lv', hi, hj] using hl)]
    · simp [Q, hi, hj])
  have hpos := (lvolOn_mem (r := r) (s := s) one_pos le_rfl le_rfl (admissible_unit s)
    (fun i _ => by simp)).1
  set P := labelings (fun i j => i ∈ s ∧ j ∈ s ∧ r i j) (s.piecewise (0 : Fin n → ℝ) 0)
    (s.piecewise (1 : Fin n → ℝ) 1) with hPdef
  have hsub : P ⊆ coarsePoly F lv' := by
    intro l hl
    simp only [hPdef, piecewise_same] at hl
    refine ⟨fun i => ⟨hl.2.1 i, hl.2.2 i⟩, fun i j hij hlv => ?_⟩
    rcases hF i j hij with ⟨hi, hj, hc⟩ | ⟨hi, hj⟩
    · exact hl.1 i j ⟨hi, hj, h i hi j hj hc (by simpa [lv', hi, hj] using hlv)⟩
    · simp [lv', hi, hj] at hlv
  have hfin : volume P ≠ ∞ := by
    have hs : P ⊆ Icc 0 1 := fun l hl => by
      simp only [hPdef, piecewise_same] at hl; exact ⟨hl.2.1, hl.2.2⟩
    exact ((measure_mono hs).trans_lt isCompact_Icc.measure_lt_top).ne
  have h2 := ENNReal.toReal_mono (ENNReal.natCast_ne_top _)
    ((mul_le_mul_right (measure_mono hsub) _).trans h1)
  have hV : 0 < (volume P).toReal := ENNReal.toReal_pos hpos.ne' hfin
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.prod_option,
    Fintype.prod_option] at h2
  have hn : Fintype.card {i // F i = none} = Fintype.card {i // Q i = none} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => by by_cases hi : i ∈ s <;> simp [F, Q, hi])
  have hc : ∀ k, Fintype.card {i // F i = some k} = Finset.card {i | i ∈ s ∧ c i = k} := by
    intro k
    rw [Fintype.card_subtype]; congr 1; ext i; by_cases hi : i ∈ s <;> simp [F, hi]
  have hc' : ∀ k, Fintype.card {i // Q i = some k} = Finset.card {i | i ∈ s ∧ q i = k} := by
    intro k
    rw [Fintype.card_subtype]; congr 1; ext i; by_cases hi : i ∈ s <;> simp [Q, hi]
  simp only [hn, hc, hc'] at h2
  push_cast at h2
  rw [mul_assoc] at h2
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity) hV.ne', Real.log_prod (fun _ _ => by positivity),
    Real.log_prod (fun _ _ => by positivity)] at h4
  have h5 := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset κ)) =>
    coarse_le_log_factorial (Finset.card {i | i ∈ s ∧ c i = k}) ha
  have h6 := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset ι)) =>
    coarse_log_factorial_le (Finset.card {i | i ∈ s ∧ q i = k})
  have h7 : (Finset.card {i | i ∈ s} : ℝ) = ∑ k, (Finset.card {i | i ∈ s ∧ c i = k} : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (by simp)]
    push_cast
    simp only [Finset.filter_filter]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← h7, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h5
  change Real.log (volume P).toReal ≤ _
  linarith

end Combinatorics

section Cells
variable {d : ℕ}

/-- The cell, in the grid of step `w` with origin `a`, of a point. -/
noncomputable def coarseCell (a : Pt d) (w : ℝ) (k : ℕ) [NeZero k] (z : Pt d) (i : Fin (d + 1)) :
    Fin k :=
  Fin.ofNat k ⌊(z i - a i) / w⌋.toNat

lemma measurable_coarseCell (a : Pt d) (w : ℝ) (k : ℕ) [NeZero k] :
    Measurable (coarseCell a w k) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h : Measurable fun m : ℤ => Fin.ofNat k m.toNat := Measurable.of_discrete
  have h2 : Measurable fun z : Pt d => ⌊(z i - a i) / w⌋ := by fun_prop
  exact h.comp h2

lemma coarseCell_mem {a z : Pt d} {s w : ℝ} {k : ℕ} [NeZero k] (hw : 0 < w) (hs : s = k * w)
    (hz : z ∈ cube a s) (i : Fin (d + 1)) :
    (coarseCell a w k z i : ℕ) * w ≤ z i - a i ∧
      z i - a i < ((coarseCell a w k z i : ℕ) + 1) * w := by
  obtain ⟨h1, h2⟩ := hz i
  have h3 : 0 ≤ (z i - a i) / w := div_nonneg (by linarith) hw.le
  have h4 : (z i - a i) / w < k := by rw [div_lt_iff₀ hw, ← hs]; linarith
  have h5 : 0 ≤ ⌊(z i - a i) / w⌋ := Int.floor_nonneg.2 h3
  have h6 : ⌊(z i - a i) / w⌋ < k := Int.floor_lt.2 (by exact_mod_cast h4)
  have h7 : ((coarseCell a w k z i : ℕ) : ℤ) = ⌊(z i - a i) / w⌋ := by
    simp only [coarseCell, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h8 : ((coarseCell a w k z i : ℕ) : ℝ) = (⌊(z i - a i) / w⌋ : ℝ) := by exact_mod_cast h7
  rw [h8]
  exact ⟨(le_div_iff₀ hw).1 (Int.floor_le _), (div_lt_iff₀ hw).1 (Int.lt_floor_add_one _)⟩

lemma causalLE_of_abs_le {z z' : Pt d} {w : ℝ} (h : ∀ i : Fin d, |z' i.succ - z i.succ| ≤ w)
    (h0 : d * w ≤ z' 0 - z 0) : CausalLE z z' := by
  change ‖(WithLp.toLp 2 fun i : Fin d => (z' - z) i.succ : EuclideanSpace ℝ (Fin d))‖ ≤ (z' - z) 0
  refine le_trans ?_ h0
  have h1 : (WithLp.toLp 2 fun i : Fin d => (z' - z) i.succ : EuclideanSpace ℝ (Fin d)) =
      ∑ i, EuclideanSpace.single i ((z' - z) i.succ) := by
    ext j; simp [Finset.sum_apply]
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _i : Fin d, w := Finset.sum_le_sum fun i _ => by simpa using h i
    _ = _ := by simp

/-- Two points of the same spatial cell whose time cells differ by at least `d + 2` are comparable.
-/
lemma minkR_of_coarseCell {a z z' : Pt d} {s w : ℝ} {k : ℕ} [NeZero k] (hw : 0 < w) (hs : s = k * w)
    (hz : z ∈ cube a s) (hz' : z' ∈ cube a s)
    (h : ∀ i : Fin d, coarseCell a w k z i.succ = coarseCell a w k z' i.succ)
    (h0 : (coarseCell a w k z 0 : ℕ) + (d + 2) ≤ coarseCell a w k z' 0) : (z, z') ∈ minkR d := by
  have h1 := coarseCell_mem hw hs hz
  have h2 := coarseCell_mem hw hs hz'
  have h3 : ((coarseCell a w k z 0 : ℕ) : ℝ) + (d + 2) ≤ (coarseCell a w k z' 0 : ℕ) := by
    exact_mod_cast h0
  have h4 := mul_le_mul_of_nonneg_right h3 hw.le
  have h5 := (h1 0).2
  have h6 := (h2 0).1
  have h7 : (d + 1) * w < z' 0 - z 0 := by nlinarith
  refine ⟨causalLE_of_abs_le (w := w) (fun i => ?_) (by nlinarith), fun hzz => ?_⟩
  · have h8 := h1 i.succ
    have h9 := h2 i.succ
    rw [← h i] at h9
    rw [abs_le]; constructor <;> nlinarith
  · simp only at hzz
    rw [hzz, sub_self] at h7
    have : 0 < (d + 1) * w := by positivity
    linarith

lemma volume_cube (a : Pt d) {s : ℝ} (hs : 0 ≤ s) : volume (cube a s) = ENNReal.ofReal (s ^ (d +
    1)) := by
  have : cube a s = Set.univ.pi fun i => Ico (a i) (a i + s) := by ext z; simp [cube]
  rw [this, Real.volume_pi_Ico]
  simp [ENNReal.ofReal_pow hs]

lemma measurableSet_cube (a : Pt d) (s : ℝ) : MeasurableSet (cube a s) := by
  have : cube a s = Set.univ.pi fun i => Ico (a i) (a i + s) := by ext z; simp [cube]
  rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma volume_coarseCell_le {a : Pt d} {s w : ℝ} {k : ℕ} [NeZero k] (hw : 0 < w) (hs : s = k * w)
    (q : Fin (d + 1) → Fin k) :
    volume (coarseCell a w k ⁻¹' {q} ∩ cube a s) ≤ ENNReal.ofReal (w ^ (d + 1)) := by
  rw [← volume_cube (fun i => a i + (q i : ℕ) * w) hw.le]
  refine measure_mono ?_
  rintro z ⟨hq, hz⟩ i
  have h := coarseCell_mem hw hs hz i
  rw [show coarseCell a w k z = q from hq] at h
  constructor <;> simp only <;> nlinarith [h.1, h.2]

end Cells

section Integrals
variable {Z : Type*} [MeasurableSpace Z] {N : ℕ}

lemma integral_pi_ind (ν : Measure Z) [IsProbabilityMeasure ν] {B : Set Z} (hB : MeasurableSet B)
    (i : Fin N) :
    ∫ x : Fin N → Z, B.indicator (1 : Z → ℝ) (x i) ∂(Measure.pi fun _ => ν) = ν.real B := by
  have h := integral_map (μ := Measure.pi fun _ : Fin N => ν) (measurable_pi_apply i).aemeasurable
    (f := B.indicator (1 : Z → ℝ)) (measurable_one.indicator hB).aestronglyMeasurable
  rw [(measurePreserving_eval (fun _ : Fin N => ν) i).map_eq] at h
  rw [← h]
  exact integral_indicator_one hB

lemma integral_pi_ind_mul (ν : Measure Z) [IsProbabilityMeasure ν] {B : Set Z} (hB : MeasurableSet
    B)
    {i j : Fin N} (hij : i ≠ j) :
    ∫ x : Fin N → Z, B.indicator (1 : Z → ℝ) (x i) * B.indicator (1 : Z → ℝ) (x j)
      ∂(Measure.pi fun _ => ν) = ν.real B ^ 2 := by
  classical
  let A : Set (Fin N → Z) := Set.univ.pi fun k => if k ∈ ({i, j} : Finset (Fin N)) then B else univ
  have hA : MeasurableSet A := MeasurableSet.univ_pi fun k => by split_ifs <;> simp [hB]
  have h1 : (fun x : Fin N → Z => B.indicator (1 : Z → ℝ) (x i) * B.indicator (1 : Z → ℝ) (x j)) =
      A.indicator 1 := by
    funext x
    have : x ∈ A ↔ x i ∈ B ∧ x j ∈ B := by
      constructor
      · intro h
        exact ⟨by simpa using h i trivial, by simpa using h j trivial⟩
      · rintro ⟨h1, h2⟩ k -
        by_cases hk : k ∈ ({i, j} : Finset (Fin N))
        · simp only [hk, ite_true]
          rcases Finset.mem_insert.1 hk with rfl | hk
          · exact h1
          · rw [Finset.mem_singleton.1 hk]; exact h2
        · simp [hk]
    by_cases h1 : x i ∈ B <;> by_cases h2 : x j ∈ B <;> simp [this, h1, h2]
  rw [h1, integral_indicator_one hA, Measure.real, Measure.pi_pi]
  have h2 : ∀ k, ν (if k ∈ ({i, j} : Finset (Fin N)) then B else univ) =
      if k ∈ ({i, j} : Finset (Fin N)) then ν B else 1 := fun k => by split_ifs <;> simp
  simp only [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_pair hij,
    ENNReal.toReal_pow]
  rfl

lemma integrable_of_bdd {ν : Measure Z} [IsProbabilityMeasure ν] {f : Z → ℝ} (hf : Measurable f)
    {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall h)

end Integrals

section Main
variable {Z : Type*} [MeasurableSpace Z] {N : ℕ}

omit [MeasurableSpace Z] in
open Classical in
lemma card_eq_sum_ind (B : Set Z) (x : Fin N → Z) :
    (Finset.card {i | x i ∈ B} : ℝ) = ∑ i, B.indicator (1 : Z → ℝ) (x i) := by
  simp [indicator_apply]

omit [MeasurableSpace Z] in
open Classical in
lemma card_mul_eq_sum_ind (B : Set Z) (x : Fin N → Z) :
    (Finset.card {i | x i ∈ B} : ℝ) * ((Finset.card {i | x i ∈ B} : ℝ) - 1) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, B.indicator (1 : Z → ℝ) (x i) * B.indicator 1 (x j) := by
  have h : ∀ i, ∑ j ∈ Finset.univ.erase i, B.indicator (1 : Z → ℝ) (x i) * B.indicator 1 (x j) =
      B.indicator (1 : Z → ℝ) (x i) * ∑ j, B.indicator (1 : Z → ℝ) (x j) -
        B.indicator (1 : Z → ℝ) (x i) := by
    intro i
    rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add]
    by_cases hi : x i ∈ B <;> simp [hi]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, ← Finset.sum_mul,
      card_eq_sum_ind]
  ring

omit [MeasurableSpace Z] in
lemma ind_mem (B : Set Z) (z : Z) : 0 ≤ B.indicator (1 : Z → ℝ) z ∧ B.indicator (1 : Z → ℝ) z ≤ 1
    := by
  by_cases h : z ∈ B <;> simp [h]

lemma measurable_ind {B : Set Z} (hB : MeasurableSet B) (i : Fin N) :
    Measurable fun x : Fin N → Z => B.indicator (1 : Z → ℝ) (x i) :=
  (measurable_one.indicator hB).comp (measurable_pi_apply i)

/-- Mean number of points in `B`. -/
lemma integral_card (ν : Measure Z) [IsProbabilityMeasure ν] {B : Set Z} (hB : MeasurableSet B) :
    Integrable (fun x : Fin N → Z => ∑ i, B.indicator (1 : Z → ℝ) (x i)) (Measure.pi fun _ => ν) ∧
    ∫ x : Fin N → Z, ∑ i, B.indicator (1 : Z → ℝ) (x i) ∂(Measure.pi fun _ => ν) = N * ν.real B :=
        by
  have h : ∀ i : Fin N, Integrable (fun x : Fin N → Z => B.indicator (1 : Z → ℝ) (x i))
      (Measure.pi fun _ => ν) := fun i => integrable_of_bdd (measurable_ind hB i) (C := 1) fun x =>
          by
    rw [abs_of_nonneg (ind_mem B _).1]; exact (ind_mem B _).2
  refine ⟨integrable_finsetSum _ fun i _ => h i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h i]
  simp [integral_pi_ind ν hB]

/-- Mean number of ordered pairs of points in `B`. -/
lemma integral_card_pairs (ν : Measure Z) [IsProbabilityMeasure ν] {B : Set Z} (hB : MeasurableSet
    B) :
    Integrable (fun x : Fin N → Z => ∑ i, ∑ j ∈ Finset.univ.erase i,
      B.indicator (1 : Z → ℝ) (x i) * B.indicator 1 (x j)) (Measure.pi fun _ => ν) ∧
    ∫ x : Fin N → Z, ∑ i, ∑ j ∈ Finset.univ.erase i,
      B.indicator (1 : Z → ℝ) (x i) * B.indicator 1 (x j) ∂(Measure.pi fun _ => ν) ≤
        (N * ν.real B) ^ 2 := by
  have h : ∀ i j : Fin N, Integrable (fun x : Fin N → Z =>
      B.indicator (1 : Z → ℝ) (x i) * B.indicator (1 : Z → ℝ) (x j)) (Measure.pi fun _ => ν) := by
    intro i j
    refine integrable_of_bdd ((measurable_ind hB i).mul (measurable_ind hB j)) (C := 1) fun x => ?_
    have h1 := ind_mem B (x i)
    have h2 := ind_mem B (x j)
    rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
    exact (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
  simp only [integral_finsetSum _ fun j _ => h _ j]
  calc _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ν.real B ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
          integral_pi_ind_mul ν hB (Finset.ne_of_mem_erase hj).symm
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, ν.real B ^ 2 := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
    _ = _ := by simp; ring

lemma abs_lvolOn_unit_le {n : ℕ} {r : Fin n → Fin n → Prop} [IsStrictOrder (Fin n) r]
    (s : Set (Fin n)) : |lvolOn r s 0 1| ≤ n * (n - 1 : ℝ) := by
  have h := neg_log_factorial_le (r := r) s
  have h1 : s.ncard ≤ n := by simpa using Set.ncard_le_card s
  have h2 := Real.log_le_log (by positivity)
    (Nat.cast_le (α := ℝ).2 (Nat.factorial_le h1))
  rw [abs_of_nonpos h.2]
  linarith [coarse_log_factorial_le n]

/-- **Coarse bound**, with an explicit constant. -/
theorem coarse_bound' (d : ℕ) (ν : Measure Z) [IsProbabilityMeasure ν] {π : Z → Pt d}
    (hπ : Measurable π) {S : Set Z} (hS : MeasurableSet S) {a : Pt d} {s Λ : ℝ} (hs : 0 < s)
    (hΛ : 0 < Λ) (hν : (ν.restrict S).map π ≤ ENNReal.ofReal Λ • volume.restrict (cube a s))
    (hN : 1 ≤ N * Λ * s ^ (d + 1)) :
    ∫ x : Fin N → Z, lvolOn (rel {z : Z × Z | (π z.1, π z.2) ∈ minkR d} x) {i | x i ∈ S} 0 1
        ∂(Measure.pi fun _ => ν) ≤
      N * ν.real S * (-Real.log s - 1 / (d + 1) * Real.log (N * Λ) +
        (2 + d * Real.log 2 + Real.log (d + 2)) + Real.log (Λ * s ^ (d + 1) / ν.real S)) := by
  classical
  have hR : MeasurableSet {z : Z × Z | (π z.1, π z.2) ∈ minkR d} :=
    (measurableSet_minkR d).preimage (by fun_prop)
  rcases (measureReal_nonneg (μ := ν) (s := S)).eq_or_lt with hm | hm
  · rw [← hm]
    simp only [mul_zero, zero_mul]
    exact integral_nonpos fun x => (neg_log_factorial_le _).2
  have hN0 : (0 : ℝ) < N := by
    rcases (Nat.cast_nonneg (α := ℝ) N).eq_or_lt with h | h
    · rw [← h] at hN; norm_num at hN
    · exact h
  set b := s * (N * Λ) ^ (1 / (d + 1 : ℝ)) with hb
  have hNΛ : 0 < N * Λ := by positivity
  have hb0 : 0 < b := by positivity
  have hbp : b ^ (d + 1) = N * Λ * s ^ (d + 1) := by
    rw [hb, mul_pow, ← Real.rpow_natCast ((N * Λ) ^ _), ← Real.rpow_mul hNΛ.le]
    push_cast
    rw [one_div_mul_cancel (by positivity), Real.rpow_one]; ring
  have hb1 : 1 ≤ b := by
    by_contra! h
    have := pow_lt_one₀ hb0.le h (Nat.succ_ne_zero d)
    rw [Nat.succ_eq_add_one, hbp] at this; linarith
  set k := ⌈b⌉₊ with hk
  have hk0 : 0 < k := Nat.ceil_pos.2 hb0
  have : NeZero k := ⟨hk0.ne'⟩
  have hkb : b ≤ k := Nat.le_ceil b
  have hk2 : (k : ℝ) ≤ 2 * b := by linarith [Nat.ceil_lt_add_one hb0.le]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  set w := s / k with hw
  have hw0 : 0 < w := by positivity
  have hsw : s = k * w := by rw [hw]; field_simp
  let cell : Z → Fin (d + 1) → Fin k := fun z => coarseCell a w k (π z)
  have hcell : Measurable cell := (measurable_coarseCell a w k).comp hπ
  let B : (Fin (d + 1) → Fin k) → Set Z := fun q => S ∩ cell ⁻¹' {q}
  have hB : ∀ q, MeasurableSet (B q) := fun q => hS.inter (hcell (measurableSet_singleton q))
  -- mass of a cell
  have hBm : ∀ q, N * ν.real (B q) ≤ 1 := by
    intro q
    have h1 : ν (B q) ≤ ENNReal.ofReal (Λ * w ^ (d + 1)) := by
      have hq : MeasurableSet (coarseCell a w k ⁻¹' {q}) :=
        measurable_coarseCell a w k (measurableSet_singleton q)
      calc ν (B q) = (ν.restrict S).map π (coarseCell a w k ⁻¹' {q}) := by
            rw [Measure.map_apply hπ hq, Measure.restrict_apply (hπ hq), inter_comm]; rfl
        _ ≤ _ := hν _
        _ = ENNReal.ofReal Λ * volume (coarseCell a w k ⁻¹' {q} ∩ cube a s) := by
            rw [smul_apply, Measure.restrict_apply hq, smul_eq_mul]
        _ ≤ ENNReal.ofReal Λ * ENNReal.ofReal (w ^ (d + 1)) := by
            gcongr; exact volume_coarseCell_le hw0 hsw q
        _ = _ := (ENNReal.ofReal_mul hΛ.le).symm
    have h2 : ν.real (B q) ≤ Λ * w ^ (d + 1) := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    calc N * ν.real (B q) ≤ N * (Λ * w ^ (d + 1)) := by gcongr
      _ = (b / k) ^ (d + 1) := by rw [hw, div_pow, div_pow, hbp]; ring
      _ ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hkR).2 hkb)
  have hBsum : ∑ q, ν.real (B q) = ν.real S := by
    rw [← measureReal_biUnion_finset (fun q _ q' _ hqq => ?_) (fun q _ => hB q)]
    · congr 1; ext z; simp [B]
    · refine Set.disjoint_left.2 fun z hz hz' => hqq ?_
      exact (show cell z = q from hz.2).symm.trans hz'.2
  -- the pointwise bound
  set κ : ℝ := (k : ℝ) ^ d * (d + 2) with hκ
  have hκ0 : 0 < κ := by positivity
  set α := N * ν.real S / κ with hα
  have hα0 : 0 < α := by positivity
  have hcube : ∀ᵐ z ∂ν, z ∈ S → π z ∈ cube a s := by
    rw [← ae_restrict_iff' hS]
    refine ae_of_ae_map (p := fun y => y ∈ cube a s) hπ.aemeasurable ?_
    exact (Measure.absolutelyContinuous_of_le_smul hν).ae_le
      (ae_restrict_mem (measurableSet_cube a s))
  have hcubeN : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => ν), ∀ i, x i ∈ S → π (x i) ∈ cube a s := by
    rw [ae_all_iff]
    exact fun i => (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin N => ν) i).ae hcube
  let G : (Fin N → Z) → ℝ := fun x => ∑ q, ∑ i, ∑ j ∈ Finset.univ.erase i,
      (B q).indicator (1 : Z → ℝ) (x i) * (B q).indicator 1 (x j)
  let H : (Fin N → Z) → ℝ := fun x => ∑ i, S.indicator (1 : Z → ℝ) (x i)
  have hpt : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => ν),
      lvolOn (rel {z : Z × Z | (π z.1, π z.2) ∈ minkR d} x) {i | x i ∈ S} 0 1 ≤
        G x - H x * Real.log α + κ * α := by
    filter_upwards [hcubeN] with x hx
    let c : Fin N → (Fin d → Fin k) × Fin (d + 2) := fun i =>
      (fun j => cell (x i) j.succ, ⟨(cell (x i) 0 : ℕ) % (d + 2), Nat.mod_lt _ (by omega)⟩)
    have h := coarse_pointwise (r := rel {z : Z × Z | (π z.1, π z.2) ∈ minkR d} x) {i | x i ∈ S} c
      (fun i => cell (x i)) (fun i => (cell (x i) 0 : ℕ)) ?_ ?_ hα0
    · have hc : (Fintype.card ((Fin d → Fin k) × Fin (d + 2)) : ℝ) = κ := by simp [hκ]
      rw [hc] at h
      refine h.trans (le_of_eq ?_)
      congr 2
      · refine Finset.sum_congr rfl fun q _ => ?_
        have e : ({i | i ∈ {i | x i ∈ S} ∧ cell (x i) = q} : Finset (Fin N)) =
            ({i | x i ∈ B q} : Finset (Fin N)) := by ext i; simp [B]
        rw [← card_mul_eq_sum_ind (B q) x, e]
        congr!
      · congr 1; exact card_eq_sum_ind S x
    · intro i hi j hj hc hl
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hc
      have h3 : (cell (x i) 0 : ℕ) % (d + 2) = (cell (x j) 0 : ℕ) % (d + 2) := congrArg Fin.val h2
      refine minkR_of_coarseCell hw0 hsw (hx i hi) (hx j hj) (fun l => congrFun h1 l) ?_
      change (cell (x i) 0 : ℕ) + (d + 2) ≤ (cell (x j) 0 : ℕ)
      have h4 := (Nat.modEq_iff_dvd' hl.le).1 h3
      have h5 := Nat.le_of_dvd (by omega) h4
      omega
    · intro i _ j _ hc hl
      obtain ⟨h1, -⟩ := Prod.ext_iff.1 hc
      funext l
      refine Fin.cases ?_ (fun l => ?_) l
      · exact Fin.ext hl
      · exact congrFun h1 l
  -- integration
  have hGi : Integrable G (Measure.pi fun _ : Fin N => ν) :=
    integrable_finsetSum _ fun q _ => (integral_card_pairs ν (hB q)).1
  have hG : ∫ x, G x ∂(Measure.pi fun _ : Fin N => ν) ≤ N * ν.real S := by
    rw [integral_finsetSum _ fun q _ => (integral_card_pairs ν (hB q)).1, ← hBsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => (integral_card_pairs ν (hB q)).2.trans ?_
    have h1 : 0 ≤ N * ν.real (B q) := by positivity
    nlinarith [hBm q]
  obtain ⟨hHi, hH⟩ := integral_card (N := N) ν hS
  have hLi : Integrable (fun x : Fin N → Z => lvolOn (rel {z : Z × Z | (π z.1, π z.2) ∈ minkR d} x)
      {i | x i ∈ S} 0 1) (Measure.pi fun _ => ν) :=
    integrable_of_bdd (measurable_lvolOn hR hS (φ₀ := 0) (φ₁ := 1) measurable_zero measurable_one N)
      fun x => abs_lvolOn_unit_le _
  have hmain : _ ≤ ∫ x, (G x - H x * Real.log α + κ * α) ∂(Measure.pi fun _ : Fin N => ν) :=
    integral_mono_ae hLi ((hGi.sub (hHi.mul_const _)).add (integrable_const (κ * α))) hpt
  refine hmain.trans ?_
  have e : ∫ x, (G x - H x * Real.log α + κ * α) ∂(Measure.pi fun _ : Fin N => ν) =
      ∫ x, G x ∂(Measure.pi fun _ : Fin N => ν) - N * ν.real S * Real.log α + κ * α := by
    have h1 : Integrable (fun x => H x * Real.log α) (Measure.pi fun _ : Fin N => ν) :=
      hHi.mul_const _
    have h2 : Integrable (fun x => G x - H x * Real.log α) (Measure.pi fun _ : Fin N => ν) :=
      hGi.sub h1
    have h3 : ∫ x, H x ∂(Measure.pi fun _ : Fin N => ν) = N * ν.real S := hH
    rw [integral_add h2 (integrable_const _), integral_sub hGi h1, integral_mul_const, h3]
    simp
  refine e.le.trans ?_
  have hκα : κ * α = N * ν.real S := by rw [hα]; field_simp
  rw [hκα]
  -- the constant
  have h1 : Real.log κ ≤ d * (Real.log 2 + Real.log b) + Real.log (d + 2) := by
    rw [hκ, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      ← Real.log_mul two_ne_zero hb0.ne']
    gcongr
  have h2 : Real.log b = Real.log s + 1 / (d + 1) * Real.log (N * Λ) := by
    rw [hb, Real.log_mul hs.ne' (by positivity), Real.log_rpow hNΛ]
  have h3 : Real.log α = Real.log N + Real.log (ν.real S) - Real.log κ := by
    rw [hα, Real.log_div (by positivity) hκ0.ne', Real.log_mul hN0.ne' hm.ne']
  have h4 : Real.log (Λ * s ^ (d + 1) / ν.real S) =
      Real.log Λ + (d + 1) * Real.log s - Real.log (ν.real S) := by
    rw [Real.log_div (by positivity) hm.ne', Real.log_mul hΛ.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have h5 : Real.log (N * Λ) = Real.log N + Real.log Λ := Real.log_mul hN0.ne' hΛ.ne'
  have h6 : (d : ℝ) * (1 / (d + 1) * Real.log (N * Λ)) + 1 / (d + 1) * Real.log (N * Λ) =
      Real.log N + Real.log Λ := by rw [← h5]; field_simp
  have h7 : 2 - Real.log α ≤ -Real.log s - 1 / (d + 1) * Real.log (N * Λ) +
        (2 + d * Real.log 2 + Real.log (d + 2)) + Real.log (Λ * s ^ (d + 1) / ν.real S) := by
    rw [h3, h4]; rw [h2] at h1; linarith
  have := mul_le_mul_of_nonneg_left h7 (show 0 ≤ N * ν.real S by positivity)
  linarith

/-- **Coarse bound.** Points selected by `S` in a small cube, with density at most `Λ`. The sample
space
`Z` with the projection `π` allows for independent marks. -/
theorem _root_.EntropicTime.RankLimit.coarse_bound (d : ℕ) : ∃ C : ℝ, ∀ {Z : Type}
    [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] {π : Z → Pt d} (_ : Measurable π) {S : Set Z} (_ : MeasurableSet S)
    {a : Pt d} {s Λ : ℝ} (_ : 0 < s) (_ : 0 < Λ)
    (_ : (ν.restrict S).map π ≤ ENNReal.ofReal Λ • volume.restrict (cube a s)) {N : ℕ}
    (_ : 1 ≤ N * Λ * s ^ (d + 1)),
    ∫ x : Fin N → Z, lvolOn (rel {z : Z × Z | (π z.1, π z.2) ∈ minkR d} x) {i | x i ∈ S} 0 1
        ∂(Measure.pi fun _ => ν) ≤
      N * ν.real S * (-Real.log s - 1 / (d + 1) * Real.log (N * Λ) + C +
        Real.log (Λ * s ^ (d + 1) / ν.real S)) :=
  ⟨2 + d * Real.log 2 + Real.log (d + 2), fun ν _ _ hπ _ hS _ _ _ hs hΛ hν _ hN =>
    coarse_bound' d ν hπ hS hs hΛ hν hN⟩

end Main

end Coarse

end EntropicTime.RankLimit
