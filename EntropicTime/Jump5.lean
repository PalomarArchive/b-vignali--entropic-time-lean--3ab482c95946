module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.Jump3

/-!
# A jump without defect, part 5: functions on the cylinder

The flat cylinder `[0, 1] × ℝ / L ℤ` is treated through its covering, the slab `[0, 1] × ℝ`. The lifts of
the null segment `Γ = {x = t}` are the lines `x - t = n L`. A function on the strip `(t, r)`,
`0 < r < L`, extends to a periodic function on the covering.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump

@[simp] lemma shiftL_zero (L : ℝ) (n : ℤ) : shiftL L n 0 = 0 := rfl
@[simp] lemma shiftL_one (L : ℝ) (n : ℤ) : shiftL L n 1 = n * L := rfl

lemma add_shiftL_mem {L : ℝ} {n : ℤ} {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) :
    x + shiftL L n ∈ slab 1 := by simpa [slab] using hx

/-! ### Fundamental domains -/

section
variable {L : ℝ} (hL : 0 < L)
include hL

lemma fundamental {φ : (Fin (1 + 1) → ℝ) → ℝ} (hφ : Measurable φ)
    (hs : ∀ x (n : ℤ), φ (x + shiftL L n) = φ x + n * L) :
    IsAddFundamentalDomain (AddSubgroup.zmultiples (shiftL L 1)) {x | φ x ∈ Ico 0 L} volume := by
  have hinj : Function.Injective fun n : ℤ => n • shiftL L 1 := fun a b hab => by
    have := congrFun hab 1
    simp only [Pi.smul_apply, shiftL_one, zsmul_eq_mul, Int.cast_one, one_mul] at this
    exact_mod_cast mul_right_cancel₀ hL.ne' this
  refine IsAddFundamentalDomain.mk' (hφ measurableSet_Ico).nullMeasurableSet fun x => ?_
  have : Function.Bijective (codRestrict (fun n : ℤ => n • shiftL L 1)
      (AddSubgroup.zmultiples (shiftL L 1)) fun n => ⟨n, rfl⟩) :=
    (Equiv.ofInjective _ hinj).bijective
  refine this.existsUnique_iff.2 ?_
  have h1 := existsUnique_add_zsmul_mem_Ico hL (φ x) 0
  have h2 : ∀ n : ℤ, n • shiftL L 1 = shiftL L n := fun n => by
    ext i; fin_cases i <;> simp
  refine (existsUnique_congr fun n => ?_).1 h1
  change _ ↔ φ (n • shiftL L 1 + x) ∈ Ico 0 L
  rw [h2, add_comm (shiftL L n) x, hs]
  simp

lemma volume_time (a : ℝ) : volume {x : Fin (1 + 1) → ℝ | x 0 = a} = 0 := by
  rw [volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin (1 + 1) => (volume : Measure ℝ)) 0 a

lemma volume_null (a : ℝ) : volume {x : Fin (1 + 1) → ℝ | x 1 - x 0 = a} = 0 := by
  have h1 := measurePreserving_vec.measure_preimage_emb vecEquiv.measurableEmbedding
    {x : Fin (1 + 1) → ℝ | x 1 - x 0 = a}
  rw [← h1]
  have : vec ⁻¹' {x : Fin (1 + 1) → ℝ | x 1 - x 0 = a} = univ ×ˢ {a} := by
    ext z; simp [vec]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp

/-- The null segment has measure zero. -/
lemma volume_nullSeg : volume (nullSeg L) = 0 := by
  refine measure_mono_null (t := ⋃ n : ℤ, {x : Fin (1 + 1) → ℝ | x 1 - x 0 = n * L})
    (fun x hx => mem_iUnion.2 hx.2) ?_
  exact measure_iUnion_null fun n => volume_null hL _

lemma cell_ae : (cell L) =ᵐ[volume] ({x | x 1 ∈ Ico 0 L} ∩ openSlab 1 : Set _) := by
  have h0 : ∀ᵐ x : Fin (1 + 1) → ℝ, x 0 ≠ 0 := by rw [ae_iff]; simpa using volume_time hL 0
  have h1 : ∀ᵐ x : Fin (1 + 1) → ℝ, x 0 ≠ 1 := by rw [ae_iff]; simpa using volume_time hL 1
  filter_upwards [h0, h1] with x h0 h1
  exact ⟨fun h => ⟨h.2, lt_of_le_of_ne h.1.1 (Ne.symm h0), lt_of_le_of_ne h.1.2 h1⟩,
    fun h => ⟨Ioo_subset_Icc_self h.2, h.1⟩⟩

lemma cutSlab_ae : (cutSlab L) =ᵐ[volume] ({x | x 1 - x 0 ∈ Ico 0 L} ∩ openSlab 1 : Set _) := by
  have h0 : ∀ᵐ x : Fin (1 + 1) → ℝ, x 1 - x 0 ≠ 0 := by rw [ae_iff]; simpa using volume_null hL 0
  filter_upwards [h0] with x h0
  exact ⟨fun h => ⟨Ioo_subset_Ico_self h.2, h.1⟩,
    fun h => ⟨h.2, lt_of_le_of_ne h.1.1 (Ne.symm h0), h.1.2⟩⟩

lemma indicator_periodic {β : Type*} [Zero β] {h : (Fin (1 + 1) → ℝ) → β}
    (hper : ∀ x ∈ openSlab 1, ∀ n : ℤ, h (x + shiftL L n) = h x)
    (γ : AddSubgroup.zmultiples (shiftL L 1)) (x : Fin (1 + 1) → ℝ) :
    (openSlab 1).indicator h (γ +ᵥ x) = (openSlab 1).indicator h x := by
  obtain ⟨_, n, rfl⟩ := γ
  have h2 : n • shiftL L 1 = shiftL L n := by ext i; fin_cases i <;> simp
  change (openSlab 1).indicator h (n • shiftL L 1 + x) = _
  rw [h2, add_comm (shiftL L n) x]
  by_cases hx : x ∈ openSlab 1
  · rw [indicator_of_mem hx, indicator_of_mem (by simpa [openSlab] using hx), hper x hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem (by simpa [openSlab] using hx)]

/-- The integral of a periodic function is the same on `[0, 1] × [0, L)` and on the cylinder cut along
the null segment. -/
lemma lintegral_cell {h : (Fin (1 + 1) → ℝ) → ℝ≥0∞}
    (hper : ∀ x ∈ openSlab 1, ∀ n : ℤ, h (x + shiftL L n) = h x) :
    ∫⁻ x in cell L, h x = ∫⁻ x in cutSlab L, h x := by
  rw [setLIntegral_congr (cell_ae hL), setLIntegral_congr (cutSlab_ae hL),
    inter_comm, inter_comm {x : Fin (1 + 1) → ℝ | x 1 - x 0 ∈ Ico 0 L},
    ← setLIntegral_indicator measurableSet_openSlab, ← setLIntegral_indicator measurableSet_openSlab]
  exact (fundamental hL (φ := fun x => x 1) (by fun_prop) (by simp)).setLIntegral_eq
    (fundamental hL (φ := fun x => x 1 - x 0) (by fun_prop) (fun x n => by simp; ring)) _
    (indicator_periodic hL hper)

lemma integral_cell {h : (Fin (1 + 1) → ℝ) → ℝ}
    (hper : ∀ x ∈ openSlab 1, ∀ n : ℤ, h (x + shiftL L n) = h x) :
    ∫ x in cell L, h x = ∫ x in cutSlab L, h x := by
  rw [setIntegral_congr_set (cell_ae hL), setIntegral_congr_set (cutSlab_ae hL),
    ← setIntegral_indicator measurableSet_openSlab, ← setIntegral_indicator measurableSet_openSlab]
  exact (fundamental hL (φ := fun x => x 1) (by fun_prop) (by simp)).setIntegral_eq
    (fundamental hL (φ := fun x => x 1 - x 0) (by fun_prop) (fun x n => by simp; ring))
    (indicator_periodic hL hper)

end

/-! ### Periodic extension -/

/-- The representative of `w` modulo `L` in `[0, L)`. -/
noncomputable def red (L w : ℝ) : ℝ := L * Int.fract (w / L)

section
variable {L : ℝ} (hL : 0 < L)
include hL

lemma red_eq {w : ℝ} {n : ℤ} (h1 : n * L ≤ w) (h2 : w < (n + 1) * L) : red L w = w - n * L := by
  have : ⌊w / L⌋ = n := Int.floor_eq_iff.2 ⟨by rwa [le_div_iff₀ hL], by rwa [div_lt_iff₀ hL]⟩
  rw [red, Int.fract, this]; field_simp

lemma red_mem (w : ℝ) : red L w ∈ Ico 0 L :=
  ⟨mul_nonneg hL.le (Int.fract_nonneg _), by
    have := mul_lt_mul_of_pos_left (Int.fract_lt_one (w / L)) hL
    simpa [red] using this⟩

lemma red_add (w : ℝ) (n : ℤ) : red L (w + n * L) = red L w := by
  rw [red, red, add_div, mul_div_assoc, div_self hL.ne', mul_one, Int.fract_add_intCast]

lemma exists_strip (w : ℝ) : ∃ n : ℤ, n * L ≤ w ∧ w < (n + 1) * L :=
  ⟨⌊w / L⌋, by rw [← le_div_iff₀ hL]; exact Int.floor_le _,
    by rw [← div_lt_iff₀ hL]; exact Int.lt_floor_add_one _⟩

/-- Off the lifts of the null segment, a point lies in one of the open strips. -/
lemma exists_open_strip {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) (hn : x ∉ nullSeg L) :
    ∃ n : ℤ, n * L < x 1 - x 0 ∧ x 1 - x 0 < (n + 1) * L := by
  obtain ⟨n, h1, h2⟩ := exists_strip hL (x 1 - x 0)
  exact ⟨n, lt_of_le_of_ne h1 fun h => hn ⟨hx, n, h.symm⟩, h2⟩

end

end EntropicTime.Jump
