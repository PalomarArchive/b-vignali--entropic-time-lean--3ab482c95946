module

public import Mathlib
public import EntropicTime.RanksPlusCross
public import EntropicTime.RanksPlusThin
public import EntropicTime.RanksPlusTile
public import EntropicTime.RanksPlusChart

/-!
# A jump of the entropic time spreads along a null segment (Proposition 11.5), on a flat slab
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace EntropicTime.Ranks

open EntropicTime EntropicTime.Sobolev

variable {d : ℕ}

/-! ### The causal and the chronological order -/

lemma sp_sub (x y : Fin (d + 1) → ℝ) : sp (x - y) = sp x - sp y := congrArg Prod.snd (split_sub x y)
lemma sp_add (x y : Fin (d + 1) → ℝ) : sp (x + y) = sp x + sp y := congrArg Prod.snd (split_add x y)
@[simp] lemma sp_shift_add (x : Fin (d + 1) → ℝ) (k : Fin d → ℤ) : sp (x + shift k) = sp x + sp (shift k) :=
  sp_add _ _

lemma causalLE_def {x y : Fin (d + 1) → ℝ} : CausalLE x y ↔ ‖sp y - sp x‖ ≤ y 0 - x 0 := by
  unfold CausalLE Causal; rw [split_sub]; rfl

lemma chronLT_def {x y : Fin (d + 1) → ℝ} : ChronLT x y ↔ ‖sp y - sp x‖ < y 0 - x 0 := by
  unfold ChronLT Timelike; rw [split_sub]; rfl

lemma causalLE_trans {x y z : Fin (d + 1) → ℝ} (h1 : CausalLE x y) (h2 : CausalLE y z) :
    CausalLE x z := by
  rw [causalLE_def] at *
  have := norm_sub_le_norm_sub_add_norm_sub (sp z) (sp y) (sp x)
  linarith

lemma causalLE_shift {x y : Fin (d + 1) → ℝ} (k : Fin d → ℤ) :
    CausalLE (x + shift k) (y + shift k) ↔ CausalLE x y := by
  unfold CausalLE; rw [add_sub_add_right_eq_sub]

@[fun_prop] lemma continuous_split : Continuous (split : (Fin (d + 1) → ℝ) → _) := by
  unfold split
  exact (continuous_apply 0).prodMk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => continuous_apply _))

@[fun_prop] lemma continuous_sp : Continuous (sp : (Fin (d + 1) → ℝ) → _) :=
  continuous_snd.comp continuous_split

lemma isClosed_past (q : Fin (d + 1) → ℝ) : IsClosed {x | CausalLE x q} := by
  simp only [causalLE_def]
  exact isClosed_le (by fun_prop) (by fun_prop)

lemma isClosed_future (q : Fin (d + 1) → ℝ) : IsClosed {x | CausalLE q x} := by
  simp only [causalLE_def]
  exact isClosed_le (by fun_prop) (by fun_prop)

lemma isOpen_chron_past (q : Fin (d + 1) → ℝ) : IsOpen {x | ChronLT x q} := by
  simp only [chronLT_def]
  exact isOpen_lt (by fun_prop) (by fun_prop)

lemma isOpen_chron_future (q : Fin (d + 1) → ℝ) : IsOpen {x | ChronLT q x} := by
  simp only [chronLT_def]
  exact isOpen_lt (by fun_prop) (by fun_prop)

lemma frequently_chron_past (q : Fin (d + 1) → ℝ) : ∃ᶠ x in 𝓝 q, ChronLT x q := by
  have h : Tendsto (fun s : ℝ => q - s • e₀ d) (𝓝[>] 0) (𝓝 q) := by
    have : Continuous fun s : ℝ => q - s • e₀ d := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine h.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 0 < s := hs
  have : sp (e₀ d) = 0 := by ext i; exact e₀_succ i
  rw [chronLT_def, sp_sub, show sp (s • e₀ d) = s • sp (e₀ d) from congrArg Prod.snd (split_smul s _),
    this]
  simpa using hs

lemma frequently_chron_future (q : Fin (d + 1) → ℝ) : ∃ᶠ x in 𝓝 q, ChronLT q x := by
  have h : Tendsto (fun s : ℝ => q + s • e₀ d) (𝓝[>] 0) (𝓝 q) := by
    have : Continuous fun s : ℝ => q + s • e₀ d := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine h.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 0 < s := hs
  have : sp (e₀ d) = 0 := by ext i; exact e₀_succ i
  rw [chronLT_def, sp_add, show sp (s • e₀ d) = s • sp (e₀ d) from congrArg Prod.snd (split_smul s _),
    this]
  simpa using hs

/-! ### Upper and lower limits of an isotone function -/

section env
variable {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w)
include hw

lemma bddU (P : Fin (d + 1) → ℝ) : IsBoundedUnder (· ≤ ·) (𝓝 P) w :=
  isBoundedUnder_of ⟨1, fun x => (hw.mem_Icc x).2⟩
lemma bddL (P : Fin (d + 1) → ℝ) : IsBoundedUnder (· ≥ ·) (𝓝 P) w :=
  isBoundedUnder_of ⟨0, fun x => (hw.mem_Icc x).1⟩

lemma limsup_le_of_chron {P z : Fin (d + 1) → ℝ} (h : ChronLT P z) : limsup w (𝓝 P) ≤ w z :=
  limsup_le_of_le (bddL hw P).isCoboundedUnder_le
    (Filter.Eventually.mono ((isOpen_chron_past z).mem_nhds h) fun x hx => hw.isotone _ _ (le_of_lt hx))

lemma le_liminf_of_chron {P z : Fin (d + 1) → ℝ} (h : ChronLT z P) : w z ≤ liminf w (𝓝 P) :=
  le_liminf_of_le (bddU hw P).isCoboundedUnder_ge
    (Filter.Eventually.mono ((isOpen_chron_future z).mem_nhds h) fun x hx => hw.isotone _ _ (le_of_lt hx))

lemma le_limsup_of_chron {P : Fin (d + 1) → ℝ} {b : ℝ} (h : ∀ z, ChronLT P z → b ≤ w z) :
    b ≤ limsup w (𝓝 P) :=
  le_limsup_of_frequently_le ((frequently_chron_future P).mono h) (bddU hw P)

lemma liminf_le_of_chron {P : Fin (d + 1) → ℝ} {a : ℝ} (h : ∀ z, ChronLT z P → w z ≤ a) :
    liminf w (𝓝 P) ≤ a :=
  liminf_le_of_frequently_le ((frequently_chron_past P).mono h) (bddL hw P)

/-! ### The level graph through a jump point -/

/-- The height, above `P`, of the graph which separates `{w ≤ a}` from `{w > a}`. -/
noncomputable def height (w : (Fin (d + 1) → ℝ) → ℝ) (P : Fin (d + 1) → ℝ) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := sInf {t | a < w (P + unsplit (t, x))}

omit hw in
lemma chronLT_unsplit {P : Fin (d + 1) → ℝ} {t s : ℝ} {x y : EuclideanSpace ℝ (Fin d)} :
    ChronLT (P + unsplit (t, x)) (P + unsplit (s, y)) ↔ ‖y - x‖ < s - t := by
  unfold ChronLT Timelike; rw [add_sub_add_left_eq_sub, split_sub, split_unsplit, split_unsplit]; rfl

omit hw in
lemma causalLE_unsplit {P : Fin (d + 1) → ℝ} {t s : ℝ} {x y : EuclideanSpace ℝ (Fin d)} :
    CausalLE (P + unsplit (t, x)) (P + unsplit (s, y)) ↔ ‖y - x‖ ≤ s - t := by
  unfold CausalLE Causal; rw [add_sub_add_left_eq_sub, split_sub, split_unsplit, split_unsplit]; rfl

omit hw in
lemma unsplit_zero : unsplit ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) = 0 := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [unsplit]

variable {P : Fin (d + 1) → ℝ} {a : ℝ} (h1 : liminf w (𝓝 P) ≤ a) (h2 : a < limsup w (𝓝 P))
include h1 h2

lemma height_mem_of_gt {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (h : ‖x‖ < t) :
    a < w (P + unsplit (t, x)) := by
  refine h2.trans_le (limsup_le_of_chron hw ?_)
  have := (chronLT_unsplit (P := P) (t := 0) (x := 0) (s := t) (y := x)).2 (by simpa using h)
  rwa [unsplit_zero, add_zero] at this

lemma height_not_mem_of_lt {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (h : ‖x‖ < -t) :
    w (P + unsplit (t, x)) ≤ a := by
  refine (le_liminf_of_chron hw ?_).trans h1
  have := (chronLT_unsplit (P := P) (t := t) (x := x) (s := 0) (y := 0)).2 (by simpa using h)
  rwa [unsplit_zero, add_zero] at this

lemma height_bdd (x : EuclideanSpace ℝ (Fin d)) : BddBelow {t | a < w (P + unsplit (t, x))} := by
  refine ⟨-‖x‖, fun t ht => ?_⟩
  by_contra hc
  exact absurd ht (not_lt.2 (height_not_mem_of_lt hw h1 h2 (by linarith [not_le.1 hc])))

lemma height_nonempty (x : EuclideanSpace ℝ (Fin d)) : {t | a < w (P + unsplit (t, x))}.Nonempty :=
  ⟨‖x‖ + 1, height_mem_of_gt hw h1 h2 (by linarith)⟩

/-- Below the graph `w ≤ a`. -/
lemma le_of_lt_height {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (h : t < height w P a x) :
    w (P + unsplit (t, x)) ≤ a := by
  by_contra hc
  exact absurd (csInf_le (height_bdd hw h1 h2 x) (not_le.1 hc)) (not_le.2 h)

/-- Above the graph `w > a`. -/
lemma lt_of_height_lt {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (h : height w P a x < t) :
    a < w (P + unsplit (t, x)) := by
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (height_nonempty hw h1 h2 x) h
  exact lt_of_lt_of_le hs (hw.isotone _ _ (causalLE_unsplit.2 (by simpa using hst.le)))

lemma height_lip (x y : EuclideanSpace ℝ (Fin d)) : height w P a x - height w P a y ≤ ‖x - y‖ := by
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf (height_nonempty hw h1 h2 y) fun t ht => ?_
  rw [sub_le_iff_le_add]
  refine csInf_le (height_bdd hw h1 h2 x) ?_
  exact lt_of_lt_of_le ht (hw.isotone _ _ (causalLE_unsplit.2 (by linarith)))

lemma height_zero : height w P a 0 = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) ?_
  · rw [zero_add]
    exact csInf_le (height_bdd hw h1 h2 0) (height_mem_of_gt hw h1 h2 (by simpa using hε))
  · refine le_csInf (height_nonempty hw h1 h2 0) fun t ht => ?_
    by_contra hc
    exact absurd ht (not_lt.2 (height_not_mem_of_lt hw h1 h2 (by simpa using not_le.1 hc)))

end env

end EntropicTime.Ranks
