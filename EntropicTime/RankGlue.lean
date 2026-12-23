module

public import Mathlib

/-!
# Convergence of the ranks: gluing and dropping constraints for order polytopes
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace EntropicTime.RankLimit

variable {ι : Type*} [Fintype ι]

/-- The order polytope: isotone labelings, in `[0, 1]`, of the points of `s` for the relation `r`.
The labels of the other points are free in `[0, 1]`, so the volume is that of the polytope of `s`.
-/
def poly (r : ι → ι → Prop) (s : Set ι) : Set (ι → ℝ) :=
  {l | (∀ i, l i ∈ Icc (0 : ℝ) 1) ∧ ∀ i ∈ s, ∀ j ∈ s, r i j → l i ≤ l j}

open Classical in
/-- **Gluing by compression.** Let `A` be a down-set (`hA`). If `T` contains every point of a pair
`x ∈ A`, `y ∉ A` with `x ≺ y`, the independent labelings of `A` and of its complement can be glued
at the cost of a factor `2` for each point of `T`. -/
theorem glue (r : ι → ι → Prop) (htr : ∀ i j k, r i j → r j k → r i k) (A : Set ι)
    (hA : ∀ i j, r i j → j ∈ A → i ∈ A) (T : Finset ι)
    (hT : ∀ i j, r i j → i ∈ A → j ∉ A → i ∈ T ∧ j ∈ T) :
    volume (poly r A ∩ poly r Aᶜ) ≤ 2 ^ T.card * volume (poly r univ) := by
  -- the points that are compressed
  let lo : Set ι := {i | i ∈ A ∧ ∃ j, j ∉ A ∧ r i j}
  let up : Set ι := {j | j ∉ A ∧ ∃ i, i ∈ A ∧ r i j}
  let c : ι → ℝ := fun i => if i ∈ lo ∪ up then 2⁻¹ else 1
  let b : ι → ℝ := fun i => if i ∈ up then 2⁻¹ else 0
  have hdis : ∀ i, i ∈ lo → i ∉ up := fun i h1 h2 => h2.1 h1.1
  have hc : ∀ i, 0 < c i := fun i => by simp only [c]; split_ifs <;> norm_num
  -- the compression maps independent labelings to labelings
  have hsub : (fun l : ι → ℝ => fun i => c i * l i + b i) '' (poly r A ∩ poly r Aᶜ) ⊆
      poly r univ := by
    rintro _ ⟨l, ⟨⟨h01, h1⟩, ⟨-, h2⟩⟩, rfl⟩
    have vlo : ∀ i ∈ lo, c i * l i + b i = l i / 2 := fun i hi => by
      simp [c, b, hi, hdis i hi]; ring
    have vup : ∀ i ∈ up, c i * l i + b i = (l i + 1) / 2 := fun i hi => by
      simp [c, b, hi]; ring
    have vno : ∀ i, i ∉ lo → i ∉ up → c i * l i + b i = l i := fun i hi hi' => by
      simp [c, b, hi, hi']
    refine ⟨fun i => ?_, fun i _ j _ hij => ?_⟩
    · have := h01 i
      change c i * l i + b i ∈ _
      by_cases hi : i ∈ lo
      · rw [vlo i hi]; constructor <;> linarith [this.1, this.2]
      by_cases hi' : i ∈ up
      · rw [vup i hi']; constructor <;> linarith [this.1, this.2]
      · rwa [vno i hi hi']
    · change c i * l i + b i ≤ c j * l j + b j
      have li := h01 i
      have lj := h01 j
      by_cases hj : j ∈ A
      · have hi := hA i j hij hj
        have hle := h1 i hi j hj hij
        have hju : j ∉ up := fun h => h.1 hj
        have hiu : i ∉ up := fun h => h.1 hi
        by_cases hjl : j ∈ lo
        · obtain ⟨k, hk, hjk⟩ := hjl.2
          rw [vlo j hjl, vlo i ⟨hi, k, hk, htr _ _ _ hij hjk⟩]; linarith
        · rw [vno j hjl hju]
          by_cases hil : i ∈ lo
          · rw [vlo i hil]; linarith [li.1]
          · rwa [vno i hil hiu]
      · have hjl : j ∉ lo := fun h => hj h.1
        by_cases hi : i ∈ A
        · rw [vlo i ⟨hi, j, hj, hij⟩, vup j ⟨hj, i, hi, hij⟩]; linarith [li.2, lj.1]
        · have hle := h2 i hi j hj hij
          have hil : i ∉ lo := fun h => hi h.1
          by_cases hiu : i ∈ up
          · obtain ⟨k, hk, hki⟩ := hiu.2
            rw [vup i hiu, vup j ⟨hj, k, hk, htr _ _ _ hki hij⟩]; linarith
          · rw [vno i hil hiu]
            by_cases hju : j ∈ up
            · rw [vup j hju]; linarith [lj.2]
            · rwa [vno j hjl hju]
  -- the Jacobian
  have hdet : ENNReal.ofReal (∏ i, c i) * volume (poly r A ∩ poly r Aᶜ) ≤ volume (poly r univ) := by
    refine le_trans (le_of_eq ?_) (measure_mono hsub)
    have h1 : (fun l : ι → ℝ => fun i => c i * l i + b i) =
        (fun l => l + b) ∘ (Matrix.toLin' (Matrix.diagonal c)) := by
      funext l i
      simp [Matrix.mulVec_diagonal]
    rw [h1, image_comp, image_add_right, measure_preimage_add_right,
      Measure.addHaar_image_linearMap, LinearMap.det_toLin', Matrix.det_diagonal,
      abs_of_pos (Finset.prod_pos fun i _ => hc i)]
  have hprod : (2⁻¹ : ℝ) ^ T.card ≤ ∏ i, c i := by
    have h1 : ∀ i, (if i ∈ T then (2⁻¹ : ℝ) else 1) ≤ c i := by
      intro i
      by_cases hi : i ∈ T
      · simp only [hi, c, ite_true]; split_ifs <;> norm_num
      · have : i ∉ lo ∪ up := by
          rintro (⟨h1, j, h2, h3⟩ | ⟨h1, j, h2, h3⟩)
          · exact hi (hT i j h3 h1 h2).1
          · exact hi (hT j i h3 h2 h1).2
        simp only [hi, c, this, ite_false, le_refl]
    calc (2⁻¹ : ℝ) ^ T.card = ∏ i, (if i ∈ T then (2⁻¹ : ℝ) else 1) := by simp [Finset.prod_ite_mem]
      _ ≤ ∏ i, c i := by
          gcongr with i _
          exact h1 i
  have h3 : (2 : ℝ≥0∞) ^ T.card * ENNReal.ofReal ((2⁻¹ : ℝ) ^ T.card) = 1 := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    norm_num
  calc volume (poly r A ∩ poly r Aᶜ)
      = 2 ^ T.card * (ENNReal.ofReal ((2⁻¹ : ℝ) ^ T.card) * volume (poly r A ∩ poly r Aᶜ)) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ 2 ^ T.card * (ENNReal.ofReal (∏ i, c i) * volume (poly r A ∩ poly r Aᶜ)) := by gcongr
    _ ≤ _ := by gcongr

omit [Fintype ι] in
/-- Dropping the constraints between two parts increases the volume. -/
lemma poly_subset (r : ι → ι → Prop) (A : Set ι) : poly r univ ⊆ poly r A ∩ poly r Aᶜ := fun _ h =>
  ⟨⟨h.1, fun i _ j _ => h.2 i trivial j trivial⟩, h.1, fun i _ j _ => h.2 i trivial j trivial⟩

end EntropicTime.RankLimit
