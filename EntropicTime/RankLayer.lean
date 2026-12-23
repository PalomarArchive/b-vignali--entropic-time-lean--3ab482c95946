module

public import Mathlib
public import EntropicTime.RankConst
public import EntropicTime.RankProfile
public import EntropicTime.RankFlat

/-!
# The upper bound in one layer

A column is a union of `(2 e + 1) ^ d` vertical cells of side `1` and height `k`, in the coordinates
of a boosted frame. The labels of the points of the cell `x` lie between `φ (inl x)` and `φ (inr
x)`. We bound the mean of the log-volume of the labelings of a column, averaged over a window of
columns (`layer_bound`), by an affine function of the mean of the increments `φ (inr x) - φ (inl
x)`.

The bounds given by the cells are not isotone. They are replaced by their isotone envelopes `lo φ`
and `up φ`, which are functions on the space (and not on the sample).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.RankLimit

variable {d : ℕ}

/-- The cells of a column. -/
def cells (d e : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(e : ℤ)) e

lemma mem_cells {e : ℕ} {x : Fin d → ℤ} : x ∈ cells d e ↔ ∀ i, -(e : ℤ) ≤ x i ∧ x i ≤ e := by
  simp [cells]

lemma zero_mem_cells (d e : ℕ) : (0 : Fin d → ℤ) ∈ cells d e := mem_cells.2 fun i => by simp

lemma cells_nonempty (d e : ℕ) : (cells d e).Nonempty := ⟨0, zero_mem_cells d e⟩

lemma neg_mem_cells {e : ℕ} {x : Fin d → ℤ} (h : x ∈ cells d e) : -x ∈ cells d e :=
  mem_cells.2 fun i => by have := mem_cells.1 h i; simp only [Pi.neg_apply]; omega

lemma card_cells (d e : ℕ) : (cells d e).card = (2 * e + 1) ^ d := by
  simp only [cells, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1; omega

/-- The open vertical cell over `x`, of height `k`. -/
def cyl (k : ℕ) (x : Fin d → ℤ) : Set (Pt d) :=
  {v | v 0 ∈ Ioo (0 : ℝ) k ∧ ∀ i : Fin d, v i.succ ∈ Ioo ((x i : ℝ) - 1 / 2) (x i + 1 / 2)}

/-- The column: the union of the cells. -/
def col (d k e : ℕ) : Set (Pt d) := {v | ∃ x ∈ cells d e, v ∈ cyl k x}

lemma isOpen_cyl (k : ℕ) (x : Fin d → ℤ) : IsOpen (cyl k x) := by
  have : cyl k x = (fun v : Pt d => v 0) ⁻¹' Ioo (0 : ℝ) k ∩
      ⋂ i : Fin d, (fun v : Pt d => v i.succ) ⁻¹' Ioo ((x i : ℝ) - 1 / 2) (x i + 1 / 2) := by
    ext v; simp [cyl]
  rw [this]
  exact (isOpen_Ioo.preimage (continuous_apply 0)).inter
    (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply _))

lemma isOpen_col (d k e : ℕ) : IsOpen (col d k e) := by
  have : col d k e = ⋃ x ∈ cells d e, cyl k x := by ext v; simp [col]
  rw [this]
  exact isOpen_biUnion fun x _ => isOpen_cyl k x

lemma cyl_nonempty {k : ℕ} (hk : 0 < k) (x : Fin d → ℤ) : (cyl k x).Nonempty := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨Fin.cons (k / 2) fun i => (x i : ℝ), ⟨by simp only [Fin.cons_zero]; positivity, by
    simp only [Fin.cons_zero]; linarith⟩, fun i => ?_⟩
  simp only [Fin.cons_succ]
  constructor <;> linarith

/-! ### Isotone envelopes -/

/-- The points that precede a point of the cell `x`. -/
def below (k : ℕ) (x : Fin d → ℤ) : Set (Pt d) := {z | ∃ y ∈ cyl k x, CausalLE z y}

/-- The points that follow a point of the cell `x`. -/
def above (k : ℕ) (x : Fin d → ℤ) : Set (Pt d) := {z | ∃ y ∈ cyl k x, CausalLE y z}

lemma isOpen_below (k : ℕ) (x : Fin d → ℤ) : IsOpen (below k x) := by
  have : below k x = ⋃ c ∈ {c : Pt d | Causal (split c)}, (fun z => z + c) ⁻¹' cyl k x := by
    ext z
    simp only [below, mem_ofPred_eq, mem_iUnion, mem_preimage, exists_prop, CausalLE]
    constructor
    · rintro ⟨y, hy, h⟩; exact ⟨y - z, h, by simpa using hy⟩
    · rintro ⟨c, hc, h⟩; exact ⟨z + c, h, by simpa using hc⟩
  rw [this]
  exact isOpen_biUnion fun c _ => (isOpen_cyl k x).preimage (by fun_prop)

lemma isOpen_above (k : ℕ) (x : Fin d → ℤ) : IsOpen (above k x) := by
  have : above k x = ⋃ c ∈ {c : Pt d | Causal (split c)}, (fun z => z - c) ⁻¹' cyl k x := by
    ext z
    simp only [above, mem_ofPred_eq, mem_iUnion, mem_preimage, exists_prop, CausalLE]
    constructor
    · rintro ⟨y, hy, h⟩; exact ⟨z - y, h, by simpa using hy⟩
    · rintro ⟨c, hc, h⟩; exact ⟨z - c, h, by simpa using hc⟩
  rw [this]
  exact isOpen_biUnion fun c _ => (isOpen_cyl k x).preimage (by fun_prop)

open Classical in
/-- The largest isotone function below the upper bounds of the cells (and below `2`). -/
noncomputable def up (k e : ℕ) (φ : (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ) (z : Pt d) : ℝ :=
  (cells d e).inf' (cells_nonempty d e) fun x => if z ∈ below k x then φ (.inr x) else 2

open Classical in
/-- The smallest isotone function above the lower bounds of the cells (and above `0`). -/
noncomputable def lo (k e : ℕ) (φ : (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ) (z : Pt d) : ℝ :=
  (cells d e).sup' (cells_nonempty d e) fun x => if z ∈ above k x then φ (.inl x) else 0

lemma measurable_up (k e : ℕ) (φ : (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ) : Measurable (up k e φ) := by
  classical
  have : up k e φ = (cells d e).inf' (cells_nonempty d e)
      fun x z => if z ∈ below k x then φ (.inr x) else 2 := by
    ext z; rw [Finset.inf'_apply]; simp only [up]
  rw [this]
  exact Finset.inf'_induction _ _ (fun _f hf _g hg => hf.inf hg) fun x _ =>
    Measurable.ite (isOpen_below k x).measurableSet measurable_const measurable_const

lemma measurable_lo (k e : ℕ) (φ : (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ) : Measurable (lo k e φ) := by
  classical
  have : lo k e φ = (cells d e).sup' (cells_nonempty d e)
      fun x z => if z ∈ above k x then φ (.inl x) else 0 := by
    ext z; rw [Finset.sup'_apply]; simp only [lo]
  rw [this]
  exact Finset.measurable_sup' _ fun x _ =>
    Measurable.ite (isOpen_above k x).measurableSet measurable_const measurable_const

/-- The admissible bounds: they are in `[0, 2]`, and there is an isotone function between them, with
a margin `δ` from above. -/
def admSet (d k e : ℕ) (δ : ℝ) : Set ((Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ) :=
  {φ | (∀ x ∈ cells d e, 0 ≤ φ (.inl x) ∧ φ (.inr x) ≤ 2) ∧
    ∃ θ : Pt d → ℝ, (∀ v ∈ col d k e, ∀ w ∈ col d k e, CausalLE v w → θ v ≤ θ w) ∧
      ∀ x ∈ cells d e, ∀ v ∈ cyl k x, φ (.inl x) ≤ θ v ∧ θ v + δ ≤ φ (.inr x)}

variable {k e : ℕ} {δ : ℝ} {φ ψ : (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ}

lemma admSet_sup (hφ : φ ∈ admSet d k e δ) (hψ : ψ ∈ admSet d k e δ) : φ ⊔ ψ ∈ admSet d k e δ := by
  obtain ⟨h1, θ, h2, h3⟩ := hφ
  obtain ⟨h1', θ', h2', h3'⟩ := hψ
  refine ⟨fun x hx => ⟨le_sup_of_le_left (h1 x hx).1, sup_le (h1 x hx).2 (h1' x hx).2⟩, θ ⊔ θ',
    fun v hv w hw h => sup_le_sup (h2 v hv w hw h) (h2' v hv w hw h), fun x hx v hv =>
    ⟨sup_le_sup (h3 x hx v hv).1 (h3' x hx v hv).1, ?_⟩⟩
  simp only [Pi.sup_apply]
  rw [← max_add_add_right]
  exact sup_le_sup (h3 x hx v hv).2 (h3' x hx v hv).2

lemma admSet_inf (hφ : φ ∈ admSet d k e δ) (hψ : ψ ∈ admSet d k e δ) : φ ⊓ ψ ∈ admSet d k e δ := by
  obtain ⟨h1, θ, h2, h3⟩ := hφ
  obtain ⟨h1', θ', h2', h3'⟩ := hψ
  refine ⟨fun x hx => ⟨le_inf (h1 x hx).1 (h1' x hx).1, inf_le_of_left_le (h1 x hx).2⟩, θ ⊓ θ',
    fun v hv w hw h => inf_le_inf (h2 v hv w hw h) (h2' v hv w hw h), fun x hx v hv =>
    ⟨inf_le_inf (h3 x hx v hv).1 (h3' x hx v hv).1, ?_⟩⟩
  simp only [Pi.inf_apply]
  rw [← min_add_add_right]
  exact inf_le_inf (h3 x hx v hv).2 (h3' x hx v hv).2

lemma causalLE_refl (z : Pt d) : CausalLE z z := by
  have h : split (z - z) = 0 := by ext <;> simp [split]
  rw [CausalLE, h]; simp [Causal]

lemma up_mono (h : ∀ x ∈ cells d e, φ (.inr x) ≤ 2) {z w : Pt d} (hzw : CausalLE z w) :
    up k e φ z ≤ up k e φ w := by
  classical
  refine Finset.le_inf' _ _ fun x hx => (Finset.inf'_le _ hx).trans ?_
  by_cases hw : w ∈ below k x
  · obtain ⟨y, hy, h1⟩ := hw
    rw [ite_eq_left ⟨y, hy, Leaves.causalLE_trans hzw h1⟩, ite_eq_left ⟨y, hy, h1⟩]
  · rw [ite_eq_right hw]
    split_ifs
    · exact h x hx
    · exact le_rfl

lemma lo_mono (h : ∀ x ∈ cells d e, 0 ≤ φ (.inl x)) {z w : Pt d} (hzw : CausalLE z w) :
    lo k e φ z ≤ lo k e φ w := by
  classical
  refine Finset.sup'_le _ _ fun x hx => le_trans ?_ (Finset.le_sup' _ hx)
  by_cases hz : z ∈ above k x
  · obtain ⟨y, hy, h1⟩ := hz
    rw [ite_eq_left ⟨y, hy, h1⟩, ite_eq_left ⟨y, hy, Leaves.causalLE_trans h1 hzw⟩]
  · rw [ite_eq_right hz]
    split_ifs
    · exact h x hx
    · exact le_rfl

/-- The envelopes are admissible bounds for any sample in the column. -/
lemma admissible_env (hφ : φ ∈ admSet d k e δ) {n : ℕ} {y : Fin n → Pt d} {s : Set (Fin n)}
    (hy : ∀ i ∈ s, y i ∈ col d k e) :
    Admissible (rel (minkR d) y) s (lo k e φ ∘ y) (up k e φ ∘ y) δ := by
  classical
  obtain ⟨h1, θ, h2, h3⟩ := hφ
  refine ⟨fun i _ j _ h => ⟨lo_mono (fun x hx => (h1 x hx).1) h.1,
      up_mono (fun x hx => (h1 x hx).2) h.1⟩,
    θ ∘ y, fun i hi j hj h => h2 _ (hy i hi) _ (hy j hj) h.1, fun i hi => ?_⟩
  obtain ⟨x', hx', hc⟩ := hy i hi
  constructor
  · refine Finset.sup'_le (cells_nonempty d e) _ fun x hx => ?_
    split_ifs with h
    · obtain ⟨v, hv, hvy⟩ := h
      exact (h3 x hx v hv).1.trans (h2 v ⟨x, hx, hv⟩ _ (hy i hi) hvy)
    · exact (h1 x' hx').1.trans (h3 x' hx' _ hc).1
  · refine Finset.le_inf' (cells_nonempty d e) _ fun x hx => ?_
    split_ifs with h
    · obtain ⟨v, hv, hvy⟩ := h
      exact (add_le_add (h2 _ (hy i hi) v ⟨x, hx, hv⟩ hvy) le_rfl).trans (h3 x hx v hv).2
    · exact (h3 x' hx' _ hc).2.trans (h1 x' hx').2

lemma up_le {x : Fin d → ℤ} (hx : x ∈ cells d e) {z : Pt d} (hz : z ∈ cyl k x) :
    up k e φ z ≤ φ (.inr x) := by
  classical
  have h : z ∈ below k x := ⟨z, hz, causalLE_refl z⟩
  have h1 := Finset.inf'_le (fun x => if z ∈ below k x then φ (.inr x) else 2) hx
  simp only [h, ite_true] at h1
  exact h1

lemma le_lo {x : Fin d → ℤ} (hx : x ∈ cells d e) {z : Pt d} (hz : z ∈ cyl k x) :
    φ (.inl x) ≤ lo k e φ z := by
  classical
  have h : z ∈ above k x := ⟨z, hz, causalLE_refl z⟩
  have h1 := Finset.le_sup' (fun x => if z ∈ above k x then φ (.inl x) else 0) hx
  simp only [h, ite_true] at h1
  exact h1

lemma env_sub_le (hφ : φ ∈ admSet d k e δ) {z : Pt d} (hz : z ∈ col d k e) :
    up k e φ z - lo k e φ z ≤ 2 := by
  obtain ⟨x, hx, h⟩ := hz
  have h1 := up_le (φ := φ) hx h
  have h2 := le_lo (φ := φ) hx h
  linarith [(hφ.1 x hx).1, (hφ.1 x hx).2]

lemma up_inf : up k e (φ ⊓ ψ) = up k e φ ⊓ up k e ψ := by
  classical
  refine le_antisymm (le_inf ?_ ?_) ?_
  · intro z
    refine Finset.le_inf' _ _ fun x hx => (Finset.inf'_le _ hx).trans ?_
    split_ifs <;> simp
  · intro z
    refine Finset.le_inf' _ _ fun x hx => (Finset.inf'_le _ hx).trans ?_
    split_ifs <;> simp
  · intro z
    refine Finset.le_inf' _ _ fun x hx =>
      (inf_le_inf (Finset.inf'_le _ hx) (Finset.inf'_le _ hx)).trans ?_
    split_ifs <;> simp

lemma lo_sup : lo k e (φ ⊔ ψ) = lo k e φ ⊔ lo k e ψ := by
  classical
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro z
    refine Finset.sup'_le _ _ fun x hx => le_trans ?_
      (sup_le_sup (Finset.le_sup' _ hx) (Finset.le_sup' _ hx))
    split_ifs <;> simp
  · intro z
    refine Finset.sup'_le _ _ fun x hx => le_trans ?_ (Finset.le_sup' _ hx)
    split_ifs <;> simp
  · intro z
    refine Finset.sup'_le _ _ fun x hx => le_trans ?_ (Finset.le_sup' _ hx)
    split_ifs <;> simp

lemma le_up_sup : up k e φ ⊔ up k e ψ ≤ up k e (φ ⊔ ψ) := by
  classical
  refine sup_le ?_ ?_ <;>
  · intro z
    refine Finset.le_inf' _ _ fun x hx => (Finset.inf'_le _ hx).trans ?_
    split_ifs <;> simp

lemma lo_inf_le : lo k e (φ ⊓ ψ) ≤ lo k e φ ⊓ lo k e ψ := by
  classical
  refine le_inf ?_ ?_ <;>
  · intro z
    refine Finset.sup'_le _ _ fun x hx => le_trans ?_ (Finset.le_sup' _ hx)
    split_ifs <;> simp

/-! ### The mean of the log-volume of a column -/

lemma lvolOn_univ_eq {n : ℕ} (r : Fin n → Fin n → Prop) (a b : Fin n → ℝ) :
    lvolOn r univ a b = Real.log (volume (labelings r a b)).toReal := by
  simp [lvolOn]

lemma labelings_ne_top {n : ℕ} (r : Fin n → Fin n → Prop) (a b : Fin n → ℝ) :
    volume (labelings r a b) ≠ ∞ := by
  have h : labelings r a b ⊆ Icc a b := fun l hl => ⟨hl.2.1, hl.2.2⟩
  exact ((measure_mono h).trans_lt isCompact_Icc.measure_lt_top).ne

lemma Admissible.pos {n : ℕ} {r : Fin n → Fin n → Prop} [IsStrictOrder (Fin n) r] {a b : Fin n → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : Admissible r univ a b δ) (hb : ∀ i, b i - a i ≤ 2) :
    0 < (volume (labelings r a b)).toReal := by
  have h1 := (lvolOn_mem hδ hδ1 one_le_two h fun i _ => hb i).1
  simp only [mem_univ, true_and, piecewise_univ] at h1
  exact ENNReal.toReal_pos h1.ne' (labelings_ne_top r a b)

lemma lvolOn_supermodular {n : ℕ} {r : Fin n → Fin n → Prop} [IsStrictOrder (Fin n) r]
    {a b a' b' : Fin n → ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : Admissible r univ a b δ)
    (hb : ∀ i, b i - a i ≤ 2) (h' : Admissible r univ a' b' δ) (hb' : ∀ i, b' i - a' i ≤ 2) :
    lvolOn r univ a b + lvolOn r univ a' b' ≤
      lvolOn r univ (a ⊔ a') (b ⊔ b') + lvolOn r univ (a ⊓ a') (b ⊓ b') := by
  have p1 := h.pos hδ hδ1 hb
  have p2 := h'.pos hδ hδ1 hb'
  have key := ENNReal.toReal_mono (ENNReal.mul_ne_top (labelings_ne_top _ _ _)
    (labelings_ne_top _ _ _)) (labelVol_supermodular r a b a' b')
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at key
  have p3 := (mul_pos p1 p2).trans_le key
  have p4 : (volume (labelings r (a ⊔ a') (b ⊔ b'))).toReal ≠ 0 := left_ne_zero_of_mul p3.ne'
  have p5 : (volume (labelings r (a ⊓ a') (b ⊓ b'))).toReal ≠ 0 := right_ne_zero_of_mul p3.ne'
  simp only [lvolOn_univ_eq]
  rw [← Real.log_mul p1.ne' p2.ne', ← Real.log_mul p4 p5]
  exact Real.log_le_log (mul_pos p1 p2) key

/-- The log-volume of the labelings of a sample of the column, between the envelopes. -/
noncomputable def colVol (k e : ℕ) (φ : (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ) {n : ℕ} (y : Fin n → Pt d) :
    ℝ := lvolOn (rel (minkR d) y) univ (lo k e φ ∘ y) (up k e φ ∘ y)

lemma measurable_colVol (k e : ℕ) (φ : (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ) (n : ℕ) :
    Measurable (colVol k e φ (n := n)) := by
  have h := measurable_lvolOn (measurableSet_minkR d) MeasurableSet.univ
    (measurable_lo k e φ) (measurable_up k e φ) n
  simp only [mem_univ, ofPred_true] at h
  exact h

lemma colVol_supermodular (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hφ : φ ∈ admSet d k e δ)
    (hψ : ψ ∈ admSet d k e δ) {n : ℕ} {y : Fin n → Pt d} (hy : ∀ i, y i ∈ col d k e) :
    colVol k e φ y + colVol k e ψ y ≤ colVol k e (φ ⊔ ψ) y + colVol k e (φ ⊓ ψ) y := by
  have a1 := admissible_env hφ (s := univ) fun i _ => hy i
  have a2 := admissible_env hψ (s := univ) fun i _ => hy i
  have b1 : ∀ i, (up k e φ ∘ y) i - (lo k e φ ∘ y) i ≤ 2 := fun i => env_sub_le hφ (hy i)
  have b2 : ∀ i, (up k e ψ ∘ y) i - (lo k e ψ ∘ y) i ≤ 2 := fun i => env_sub_le hψ (hy i)
  refine (lvolOn_supermodular hδ hδ1 a1 b1 a2 b2).trans (add_le_add ?_ ?_)
  · have a3 : Admissible (rel (minkR d) y) univ (lo k e φ ∘ y ⊔ lo k e ψ ∘ y)
        (up k e φ ∘ y ⊔ up k e ψ ∘ y) δ := by
      obtain ⟨m1, θ, t1, t2⟩ := a1
      obtain ⟨m2, θ', t1', t2'⟩ := a2
      refine ⟨fun i hi j hj h => ⟨sup_le_sup (m1 i hi j hj h).1 (m2 i hi j hj h).1,
        sup_le_sup (m1 i hi j hj h).2 (m2 i hi j hj h).2⟩, θ ⊔ θ', fun i hi j hj h =>
        sup_le_sup (t1 i hi j hj h) (t1' i hi j hj h), fun i hi =>
        ⟨sup_le_sup (t2 i hi).1 (t2' i hi).1, ?_⟩⟩
      simp only [Pi.sup_apply]
      rw [← max_add_add_right]
      exact sup_le_sup (t2 i hi).2 (t2' i hi).2
    refine lvolOn_mono hδ a3 (fun _ _ _ _ h => h) (fun i _ => ?_) fun i _ => ?_
    · simp [lo_sup]
    · exact le_up_sup (y i)
  · have a3 : Admissible (rel (minkR d) y) univ (lo k e φ ∘ y ⊓ lo k e ψ ∘ y)
        (up k e φ ∘ y ⊓ up k e ψ ∘ y) δ := by
      obtain ⟨m1, θ, t1, t2⟩ := a1
      obtain ⟨m2, θ', t1', t2'⟩ := a2
      refine ⟨fun i hi j hj h => ⟨inf_le_inf (m1 i hi j hj h).1 (m2 i hi j hj h).1,
        inf_le_inf (m1 i hi j hj h).2 (m2 i hi j hj h).2⟩, θ ⊓ θ', fun i hi j hj h =>
        inf_le_inf (t1 i hi j hj h) (t1' i hi j hj h), fun i hi =>
        ⟨inf_le_inf (t2 i hi).1 (t2' i hi).1, ?_⟩⟩
      simp only [Pi.inf_apply]
      rw [← min_add_add_right]
      exact inf_le_inf (t2 i hi).2 (t2' i hi).2
    refine lvolOn_mono hδ a3 (fun _ _ _ _ h => h) (fun i _ => ?_) fun i _ => ?_
    · exact lo_inf_le (y i)
    · simp [up_inf]

/-- Uniform points of the column. -/
noncomputable abbrev unif (d k e : ℕ) : Measure (Pt d) := volume[|col d k e]

lemma col_subset (d k e : ℕ) : col d k e ⊆ Icc (fun _ => -((e : ℝ) + 1)) fun _ => (k : ℝ) + e +
    1 := by
  rintro v ⟨x, hx, h0, h1⟩
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  constructor <;> intro i <;> refine Fin.cases ?_ (fun j => ?_) i
  · linarith [h0.1]
  · have h2 : (-(e : ℝ)) ≤ x j := by exact_mod_cast (mem_cells.1 hx j).1
    linarith [(h1 j).1]
  · linarith [h0.2]
  · have h2 : (x j : ℝ) ≤ e := by exact_mod_cast (mem_cells.1 hx j).2
    linarith [(h1 j).2]

lemma volume_col_ne_top (d k e : ℕ) : volume (col d k e) ≠ ∞ :=
  ((measure_mono (col_subset d k e)).trans_lt isCompact_Icc.measure_lt_top).ne

lemma volume_col_ne_zero (hk : 0 < k) : volume (col d k e) ≠ 0 := by
  obtain ⟨v, hv⟩ := cyl_nonempty hk (0 : Fin d → ℤ)
  exact (isOpen_col d k e).measure_ne_zero volume ⟨v, 0, zero_mem_cells d e, hv⟩

lemma isProbabilityMeasure_unif (hk : 0 < k) : IsProbabilityMeasure (unif d k e) :=
  cond_isProbabilityMeasure_of_finite (volume_col_ne_zero hk) (volume_col_ne_top d k e)

lemma ae_mem_col (hk : 0 < k) (n : ℕ) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin n => unif d k e), ∀ i, y i ∈ col d k e := by
  have := isProbabilityMeasure_unif (d := d) (e := e) hk
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n => unif d k e) i).ae
    (ae_cond_mem (isOpen_col d k e).measurableSet)

lemma abs_colVol_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hφ : φ ∈ admSet d k e δ) {n : ℕ} {y : Fin n → Pt d}
    (hy : ∀ i, y i ∈ col d k e) :
    |colVol k e φ y| ≤ n * Real.log ((n + 2) / δ) + n * Real.log 2 := by
  have h := (lvolOn_mem hδ hδ1 one_le_two (admissible_env hφ (s := univ) fun i _ => hy i)
    fun i _ => env_sub_le hφ (hy i)).2
  have h1 : 0 ≤ n * Real.log ((n + 2) / δ) := mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg ((one_le_div hδ).2 (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith)))
  have h2 : 0 ≤ n * Real.log 2 := by positivity
  rw [abs_le]
  constructor
  · unfold colVol; linarith [h.1]
  · unfold colVol; linarith [h.2]

lemma integrable_colVol (hk : 0 < k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hφ : φ ∈ admSet d k e δ) (n : ℕ) :
    Integrable (colVol k e φ (n := n)) (Measure.pi fun _ => unif d k e) := by
  have := isProbabilityMeasure_unif (d := d) (e := e) hk
  refine Integrable.of_bound (measurable_colVol k e φ n).aestronglyMeasurable
    (n * Real.log ((n + 2) / δ) + n * Real.log 2) ?_
  filter_upwards [ae_mem_col hk n] with y hy
  exact abs_colVol_le hδ hδ1 hφ hy

/-- Mean of the log-volume for `n` uniform points of the column. -/
noncomputable def colMean (k e n : ℕ) (φ : (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ) : ℝ :=
  ∫ y : Fin n → Pt d, colVol k e φ y ∂Measure.pi fun _ => unif d k e

/-- Mean of the log-volume of the points of a sample of size `N` that fall in a column of mass `p`.
-/
noncomputable def colG (k e N : ℕ) (p : ℝ) (φ : (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (N.choose n * p ^ n * (1 - p) ^ (N - n)) * colMean k e n φ

lemma colMean_supermodular (hk : 0 < k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hφ : φ ∈ admSet d k e δ)
    (hψ : ψ ∈ admSet d k e δ) (n : ℕ) :
    colMean k e n φ + colMean k e n ψ ≤ colMean k e n (φ ⊔ ψ) + colMean k e n (φ ⊓ ψ) := by
  unfold colMean
  rw [← integral_add (integrable_colVol hk hδ hδ1 hφ n) (integrable_colVol hk hδ hδ1 hψ n),
    ← integral_add (integrable_colVol hk hδ hδ1 (admSet_sup hφ hψ) n)
      (integrable_colVol hk hδ hδ1 (admSet_inf hφ hψ) n)]
  refine integral_mono_ae ((integrable_colVol hk hδ hδ1 hφ n).add (integrable_colVol hk hδ hδ1 hψ
      n))
    ((integrable_colVol hk hδ hδ1 (admSet_sup hφ hψ) n).add
      (integrable_colVol hk hδ hδ1 (admSet_inf hφ hψ) n)) ?_
  filter_upwards [ae_mem_col hk n] with y hy
  exact colVol_supermodular hδ hδ1 hφ hψ hy

lemma colG_supermodular (hk : 0 < k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {N : ℕ} {p : ℝ} (hp : p ∈ Icc (0 :
    ℝ) 1)
    (hφ : φ ∈ admSet d k e δ) (hψ : ψ ∈ admSet d k e δ) :
    colG k e N p φ + colG k e N p ψ ≤ colG k e N p (φ ⊔ ψ) + colG k e N p (φ ⊓ ψ) := by
  simp only [colG, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    (colMean_supermodular hk hδ hδ1 hφ hψ n) ?_
  have := hp.1
  have : 0 ≤ 1 - p := by linarith [hp.2]
  positivity

/-! ### Reflection -/

/-- The reflection of space. -/
def flip (v : Pt d) : Pt d := fun i => if i = 0 then v i else -v i

lemma flip_zero (v : Pt d) : flip v 0 = v 0 := by simp [flip]
lemma flip_succ (v : Pt d) (i : Fin d) : flip v i.succ = -v i.succ := by simp [flip]

lemma flip_flip (v : Pt d) : flip (flip v) = v := by
  ext i; unfold flip; split_ifs <;> simp

lemma causalLE_flip (v w : Pt d) : CausalLE (flip v) (flip w) ↔ CausalLE v w := by
  have h : (split (flip w - flip v)).2 = -(split (w - v)).2 := by
    ext i; simp [split, flip_succ]; ring
  have h0 : (split (flip w - flip v)).1 = (split (w - v)).1 := by simp [split, flip_zero]
  unfold CausalLE Causal
  rw [h, h0, norm_neg]

lemma flip_mem_cyl {k : ℕ} {x : Fin d → ℤ} {v : Pt d} : flip v ∈ cyl k x ↔ v ∈ cyl k (-x) := by
  unfold cyl
  simp only [mem_ofPred_eq, flip_zero, flip_succ, Pi.neg_apply, Int.cast_neg, mem_Ioo]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma flip_mem_col {v : Pt d} : flip v ∈ col d k e ↔ v ∈ col d k e := by
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨-x, neg_mem_cells hx, flip_mem_cyl.1 h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨-x, neg_mem_cells hx, flip_mem_cyl.2 (by simpa using h)⟩

lemma flip_mem_above {x : Fin d → ℤ} {v : Pt d} : flip v ∈ above k x ↔ v ∈ above k (-x) := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨flip y, flip_mem_cyl.2 (by simpa using hy), by
      rwa [← causalLE_flip, flip_flip]⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨flip y, flip_mem_cyl.2 hy, (causalLE_flip _ _).2 h⟩

lemma flip_mem_below {x : Fin d → ℤ} {v : Pt d} : flip v ∈ below k x ↔ v ∈ below k (-x) := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨flip y, flip_mem_cyl.2 (by simpa using hy), by
      rwa [← causalLE_flip, flip_flip]⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨flip y, flip_mem_cyl.2 hy, (causalLE_flip _ _).2 h⟩

/-- The reflected bounds. -/
def refl (φ : (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ) : (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ :=
  Sum.elim (fun x => φ (.inl (-x))) fun x => φ (.inr (-x))

lemma refl_refl (φ : (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ) : refl (refl φ) = φ := by
  ext x; rcases x with x | x <;> simp [refl]

lemma lo_flip_le (z : Pt d) : lo k e φ (flip z) ≤ lo k e (refl φ) z := by
  classical
  refine Finset.sup'_le _ _ fun x hx =>
    le_trans (le_of_eq ?_) (Finset.le_sup' _ (neg_mem_cells hx))
  simp only [flip_mem_above, refl, Sum.elim_inl, neg_neg]

lemma lo_refl (z : Pt d) : lo k e (refl φ) z = lo k e φ (flip z) := by
  refine le_antisymm ?_ (lo_flip_le z)
  have h := lo_flip_le (k := k) (e := e) (φ := refl φ) (flip z)
  rwa [flip_flip, refl_refl] at h

lemma le_up_flip (z : Pt d) : up k e (refl φ) z ≤ up k e φ (flip z) := by
  classical
  refine Finset.le_inf' _ _ fun x hx =>
    (Finset.inf'_le _ (neg_mem_cells hx)).trans (le_of_eq ?_)
  simp only [flip_mem_below, refl, Sum.elim_inr, neg_neg]

lemma up_refl (z : Pt d) : up k e (refl φ) z = up k e φ (flip z) := by
  refine le_antisymm (le_up_flip z) ?_
  have h := le_up_flip (k := k) (e := e) (φ := refl φ) (flip z)
  rwa [flip_flip, refl_refl] at h

lemma flip_injective : Function.Injective (flip (d := d)) :=
  Function.LeftInverse.injective flip_flip

lemma colVol_refl {n : ℕ} (y : Fin n → Pt d) :
    colVol k e (refl φ) y = colVol k e φ fun i => flip (y i) := by
  have h1 : rel (minkR d) y = rel (minkR d) fun i => flip (y i) := by
    ext i j
    simp only [rel, minkR, mem_ofPred_eq, causalLE_flip, flip_injective.ne_iff]
  have h2 : lo k e (refl φ) ∘ y = lo k e φ ∘ fun i => flip (y i) := by ext i; exact lo_refl _
  have h3 : up k e (refl φ) ∘ y = up k e φ ∘ fun i => flip (y i) := by ext i; exact up_refl _
  unfold colVol
  rw [h1, h2, h3]

lemma measurePreserving_flip : MeasurePreserving (flip (d := d)) volume volume := by
  have h : ∀ i : Fin (d + 1), MeasurePreserving (fun t : ℝ => if i =
      0 then t else -t) volume volume := by
    intro i
    split_ifs
    · exact MeasurePreserving.id _
    · exact Measure.measurePreserving_neg volume
  exact volume_preserving_pi h

lemma measurePreserving_flip_unif : MeasurePreserving (flip (d := d)) (unif d k e) (unif d k e) :=
    by
  have h := measurePreserving_flip.restrict_preimage (isOpen_col d k e).measurableSet
  have h1 : flip ⁻¹' col d k e = col d k e := by ext v; exact flip_mem_col
  rw [h1] at h
  exact h.smul_measure _

lemma colMean_refl (hk : 0 < k) (n : ℕ) : colMean k e n (refl φ) = colMean k e n φ := by
  have := isProbabilityMeasure_unif (d := d) (e := e) hk
  have h := measurePreserving_pi (fun _ : Fin n => unif d k e) (fun _ : Fin n => unif d k e)
    fun _ => measurePreserving_flip_unif
  unfold colMean
  simp only [colVol_refl]
  rw [← h.map_eq, integral_map h.measurable.aemeasurable
    (measurable_colVol k e φ n).aestronglyMeasurable, h.map_eq]

lemma colG_refl (hk : 0 < k) (N : ℕ) (p : ℝ) : colG k e N p (refl φ) = colG k e N p φ := by
  simp only [colG, colMean_refl hk]

lemma admSet_refl (hφ : φ ∈ admSet d k e δ) : refl φ ∈ admSet d k e δ := by
  obtain ⟨h1, θ, h2, h3⟩ := hφ
  refine ⟨fun x hx => h1 _ (neg_mem_cells hx), θ ∘ flip, fun v hv w hw h =>
    h2 _ (flip_mem_col.2 hv) _ (flip_mem_col.2 hw) ((causalLE_flip _ _).2 h), fun x hx v hv =>
    h3 _ (neg_mem_cells hx) _ (flip_mem_cyl.2 (by simpa using hv))⟩

/-! ### Flat bounds -/

/-- The mean of a binomial variable. -/
lemma sum_binomial_mul (N : ℕ) (p : ℝ) :
    ∑ n ∈ Finset.range (N + 1), (N.choose n * p ^ n * (1 - p) ^ (N - n)) * n = N * p := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ N)
  simp only [Polynomial.eval_finsetSum, bernsteinPolynomial, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one] at h
  rw [← h]
  exact Finset.sum_congr rfl fun n _ => by ring

lemma sum_binomial (N : ℕ) (p : ℝ) :
    ∑ n ∈ Finset.range (N + 1), (N.choose n * p ^ n * (1 - p) ^ (N - n) : ℝ) = 1 := by
  have h := add_pow p (1 - p) N
  rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun n _ => by ring).trans h.symm

/-- Jensen for the binomial law and `- x log x`. -/
lemma sum_binomial_log {N : ℕ} {p κ c' D C : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hN : 0 < N * p) (hκ :
    0 < κ)
    (hD : 0 ≤ D) {g : ℕ → ℝ} (hg : ∀ n, g n ≤ n * (c' - D * Real.log (n / κ)) + C) :
    ∑ n ∈ Finset.range (N + 1), (N.choose n * p ^ n * (1 - p) ^ (N - n)) * g n ≤
      N * p * (c' - D * Real.log (N * p / κ)) + C := by
  have h1p : 0 ≤ 1 - p := by linarith [hp.2]
  have hp0 := hp.1
  set μ := (N : ℝ) * p with hμ
  have h1 : ∀ n : ℕ, g n ≤ n * (c' - D * Real.log (μ / κ) - D) + (D * μ + C) := by
    intro n
    refine (hg n).trans ?_
    have h2 : (n : ℝ) * Real.log (μ / κ) - μ + n ≤ n * Real.log (n / κ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp; exact hN.le
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have h3 := Real.log_le_sub_one_of_pos (div_pos hN hn')
        rw [Real.log_div hN.ne' hn'.ne'] at h3
        rw [Real.log_div hN.ne' hκ.ne', Real.log_div hn'.ne' hκ.ne']
        have h4 := mul_le_mul_of_nonneg_left h3 hn'.le
        have h5 : (n : ℝ) * (μ / n - 1) = μ - n := by field_simp
        rw [h5] at h4
        linarith
    have := mul_le_mul_of_nonneg_left h2 hD
    linarith
  calc _ ≤ ∑ n ∈ Finset.range (N + 1), (N.choose n * p ^ n * (1 - p) ^ (N - n)) *
        (n * (c' - D * Real.log (μ / κ) - D) + (D * μ + C)) :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (h1 n) (by positivity)
    _ = (∑ n ∈ Finset.range (N + 1), (N.choose n * p ^ n * (1 - p) ^ (N - n)) * n) *
          (c' - D * Real.log (μ / κ) - D) +
        (∑ n ∈ Finset.range (N + 1), (N.choose n * p ^ n * (1 - p) ^ (N - n) : ℝ)) * (D * μ + C) :=
            by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
    _ = _ := by rw [sum_binomial_mul, sum_binomial, ← hμ]; ring

/-- The full column. -/
def fullCol (d k e : ℕ) : Set (Pt d) :=
  {v | v 0 ∈ Ico (0 : ℝ) k ∧ ∀ i : Fin d, v i.succ ∈ Ico (-(e : ℝ) - 1 / 2) (e + 1 / 2)}

lemma col_ae_eq (d k e : ℕ) : col d k e =ᵐ[volume] fullCol d k e := by
  have h1 : col d k e ⊆ fullCol d k e := by
    rintro v ⟨x, hx, h0, h1⟩
    refine ⟨⟨h0.1.le, h0.2⟩, fun i => ?_⟩
    have h2 : (-(e : ℝ)) ≤ x i := by exact_mod_cast (mem_cells.1 hx i).1
    have h3 : (x i : ℝ) ≤ e := by exact_mod_cast (mem_cells.1 hx i).2
    exact ⟨by linarith [(h1 i).1], by linarith [(h1 i).2]⟩
  have null : ∀ (i : Fin (d + 1)) (t : ℝ), volume {v : Pt d | v i = t} = 0 := fun i t => by
    rw [volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin (d + 1) => (volume : Measure ℝ)) i t
  have h2 : ∀ᵐ v : Pt d, v 0 ≠ 0 ∧ ∀ (i : Fin d) (m : ℤ), v i.succ ≠ m - 1 / 2 := by
    refine Eventually.and ?_ (ae_all_iff.2 fun i => ae_all_iff.2 fun m => ?_)
    · simpa [ae_iff] using null 0 0
    · simpa [ae_iff] using null i.succ (m - 1 / 2)
  refine eventuallyEqSet_iff.2 ?_
  filter_upwards [h2] with v hv
  refine ⟨fun h => h1 h, fun h => ?_⟩
  · refine ⟨fun i => ⌊v i.succ + 1 / 2⌋, mem_cells.2 fun i => ⟨?_, ?_⟩,
      ⟨lt_of_le_of_ne h.1.1 hv.1.symm, h.1.2⟩, fun i => ?_⟩
    · refine Int.le_floor.2 ?_
      push_cast; linarith [(h.2 i).1]
    · refine Int.lt_add_one_iff.1 (Int.floor_lt.2 ?_)
      push_cast; linarith [(h.2 i).2]
    · have h3 := Int.floor_le (v i.succ + 1 / 2)
      have h4 := Int.lt_floor_add_one (v i.succ + 1 / 2)
      have h5 := hv.2 i ⌊v i.succ + 1 / 2⌋
      exact ⟨lt_of_le_of_ne (by linarith) h5.symm, by linarith⟩

lemma fullCol_eq (hk : 0 < k) : fullCol d k e =
    (fun v => (Fin.cons 0 fun _ => -(e : ℝ) - 1 / 2 : Pt d) +
      (LinearEquiv.smulOfNeZero ℝ (Pt d) (k : ℝ)
        (by exact_mod_cast hk.ne')).toContinuousLinearEquiv v) ''
      column d ((2 * e + 1) / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  ext v
  simp only [mem_image, column, fullCol, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨(k : ℝ)⁻¹ • (v - Fin.cons 0 fun _ => -(e : ℝ) - 1 / 2), ⟨?_, fun i => ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, Pi.sub_apply, Fin.cons_zero, sub_zero, smul_eq_mul]
      exact ⟨mul_nonneg (by positivity) h0.1, by rw [inv_mul_lt_iff₀ hk']; linarith [h0.2]⟩
    · simp only [Pi.smul_apply, Pi.sub_apply, Fin.cons_succ, smul_eq_mul]
      refine ⟨mul_nonneg (by positivity) (by linarith [(h1 i).1]), ?_⟩
      rw [inv_mul_lt_iff₀ hk', mul_div_cancel₀ _ hk'.ne']; linarith [(h1 i).2]
    · ext i
      simp [hk'.ne']
  · rintro ⟨w, ⟨h0, h1⟩, rfl⟩
    refine ⟨?_, fun i => ?_⟩
    · simp only [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.smulOfNeZero_apply,
        Pi.add_apply, Pi.smul_apply, Fin.cons_zero, smul_eq_mul, zero_add]
      exact ⟨mul_nonneg hk'.le h0.1, by nlinarith [h0.2]⟩
    · simp only [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.smulOfNeZero_apply,
        Pi.add_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
      have h2 := (h1 i).2
      rw [lt_div_iff₀ hk'] at h2
      exact ⟨by nlinarith [(h1 i).1], by linarith⟩

lemma measurableSet_column (d : ℕ) (κ : ℝ) : MeasurableSet (column d κ) := by
  have : column d κ = (fun v : Pt d => v 0) ⁻¹' Ico (0 : ℝ) 1 ∩
      ⋂ i : Fin d, (fun v : Pt d => v i.succ) ⁻¹' Ico 0 κ := by
    ext v; simp [column]
  rw [this]
  exact (measurable_pi_apply 0 measurableSet_Ico).inter
    (MeasurableSet.iInter fun i => measurable_pi_apply _ measurableSet_Ico)

lemma causal_smul {c : ℝ} (hc : 0 < c) (Y : ℝ × EuclideanSpace ℝ (Fin d)) :
    Causal (c • Y) ↔ Causal Y := by
  unfold Causal
  rw [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hc.le, smul_eq_mul]
  exact mul_le_mul_iff_right₀ hc

lemma meanLog_col (hk : 0 < k) (n : ℕ) :
    meanLog (col d k e) n = meanLog (column d ((2 * e + 1) / k)) n := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : volume[|col d k e] = volume[|fullCol d k e] := by
    unfold ProbabilityTheory.cond
    rw [measure_congr (col_ae_eq d k e), Measure.restrict_congr_set (col_ae_eq d k e)]
  have h2 : meanLog (col d k e) n = meanLog (fullCol d k e) n := by simp only [meanLog, h1]
  rw [h2, fullCol_eq hk]
  refine meanLog_image _ (fun v => ?_) _ (measurableSet_column d _) n
  simp only [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.smulOfNeZero_apply]
  rw [split_smul, causal_smul hk']

lemma integrable_lvol (hk : 0 < k) (n : ℕ) :
    Integrable (fun y : Fin n → Pt d => lvol (rel (minkR d) y)) (Measure.pi fun _ => unif d k e) :=
        by
  have := isProbabilityMeasure_unif (d := d) (e := e) hk
  have h := measurable_lvolOn (measurableSet_minkR d) MeasurableSet.univ
    (measurable_const (a := (0 : ℝ))) (measurable_const (a := (1 : ℝ))) n
  have h1 : (fun y : Fin n → Pt d => lvol (rel (minkR d) y)) = fun x =>
      lvolOn (rel (minkR d) x) {i | x i ∈ univ} ((fun _ => (0 : ℝ)) ∘ x) ((fun _ => (1 :
          ℝ)) ∘ x) := by
    ext y
    simp only [mem_univ, ofPred_true]
    exact lvolOn_univ.symm
  rw [h1]
  refine Integrable.of_bound h.aestronglyMeasurable (n * Real.log ((n + 2) / 1)) ?_
  refine Eventually.of_forall fun y => ?_
  have h2 := (lvolOn_mem (r := rel (minkR d) y) one_pos le_rfl le_rfl (admissible_unit univ)
    fun i _ => by simp).2
  simp only [mem_univ, ofPred_true]
  change ‖lvolOn (rel (minkR d) y) univ 0 1‖ ≤ _
  rw [Real.log_one, mul_zero] at h2
  rw [Real.norm_of_nonpos h2.2]
  linarith [h2.1]

lemma colMean_flat (hk : 0 < k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hφ : φ ∈ admSet d k e δ) {α β : ℝ}
    (hα : ∀ x ∈ cells d e, α ≤ φ (.inl x)) (hβ : ∀ x ∈ cells d e, φ (.inr x) ≤ β) (n : ℕ) :
    colMean k e n φ ≤ n * Real.log (β - α) + meanLog (col d k e) n := by
  have := isProbabilityMeasure_unif (d := d) (e := e) hk
  have hαβ : α < β := by
    obtain ⟨-, θ, -, h3⟩ := hφ
    obtain ⟨v, hv⟩ := cyl_nonempty hk (0 : Fin d → ℤ)
    have h := h3 0 (zero_mem_cells d e) v hv
    linarith [hα 0 (zero_mem_cells d e), hβ 0 (zero_mem_cells d e)]
  have h1 : ∫ y : Fin n → Pt d, (n * Real.log (β - α) + lvol (rel (minkR d) y))
      ∂Measure.pi (fun _ => unif d k e) = n * Real.log (β - α) + meanLog (col d k e) n := by
    rw [integral_add (integrable_const _) (integrable_lvol hk n)]
    simp [meanLog]
  rw [← h1]
  refine integral_mono_ae (integrable_colVol hk hδ hδ1 hφ n)
    ((integrable_const _).add (integrable_lvol hk n)) ?_
  filter_upwards [ae_mem_col hk n] with y hy
  have h2 := lvolOn_mono hδ (admissible_env hφ (s := univ) fun i _ => hy i)
    (r' := rel (minkR d) y) (a' := fun _ => α) (b' := fun _ => β) (fun _ _ _ _ h => h)
    (fun i _ => ?_) fun i _ => ?_
  · rw [lvolOn_const univ hαβ (fun _ _ => rfl) fun _ _ => rfl, lvolOn_univ, ncard_univ,
      Nat.card_fin] at h2
    exact h2
  · obtain ⟨x, hx, h⟩ := hy i
    exact (hα x hx).trans (le_lo hx h)
  · obtain ⟨x, hx, h⟩ := hy i
    exact (up_le hx h).trans (hβ x hx)

lemma colG_flat (hk : 0 < k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hφ : φ ∈ admSet d k e δ) {α β : ℝ}
    (hα : ∀ x ∈ cells d e, α ≤ φ (.inl x)) (hβ : ∀ x ∈ cells d e, φ (.inr x) ≤ β) {N : ℕ} {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hN : 0 < N * p) {c' C h : ℝ} (hh : 0 < h)
    (hc : ∀ n : ℕ, meanLog (column d ((2 * e + 1) / k)) n ≤
      n * (c' - 1 / (d + 1) * Real.log (n / ((2 * e + 1) / k : ℝ) ^ d)) + C) :
    colG k e N p φ ≤ N * p / h * (β - α) + (N * p * (Real.log h - 1 + c' -
      1 / (d + 1) * Real.log (N * p / ((2 * e + 1) / k : ℝ) ^ d)) + C) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hαβ : α < β := by
    obtain ⟨-, θ, -, h3⟩ := hφ
    obtain ⟨v, hv⟩ := cyl_nonempty hk (0 : Fin d → ℤ)
    have h := h3 0 (zero_mem_cells d e) v hv
    linarith [hα 0 (zero_mem_cells d e), hβ 0 (zero_mem_cells d e)]
  have h1 := sum_binomial_log (c' := Real.log (β - α) + c') (C := C) (D := 1 / ((d : ℝ) + 1))
    (κ := ((2 * e + 1) / k : ℝ) ^ d) hp hN (by positivity) (by positivity)
    (g := fun n => colMean k e n φ) fun n => by
      have h2 := colMean_flat hk hδ hδ1 hφ hα hβ n
      rw [meanLog_col hk] at h2
      linarith [hc n]
  refine h1.trans ?_
  have h3 : Real.log (β - α) ≤ (β - α) / h + Real.log h - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos (sub_pos.2 hαβ) hh)
    rw [Real.log_div (sub_pos.2 hαβ).ne' hh.ne'] at this
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hN.le
  have h5 : N * p / h * (β - α) = N * p * ((β - α) / h) := by ring
  rw [h5]
  linarith

/-! ### Average over a window -/

lemma card_slab_le (m : ℕ) (i : Fin d) (B : Finset ℤ) :
    ((cells d m).filter fun w => w i ∈ B).card ≤ B.card * (2 * m + 1) ^ (d - 1) := by
  classical
  have h : (cells d m).filter (fun w => w i ∈ B) ⊆
      Fintype.piFinset (Function.update (fun _ => Finset.Icc (-(m : ℤ)) m) i B) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Fintype.mem_piFinset]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simpa using hw.2
    · simpa [hj] using mem_cells.1 hw.1 j
  refine (Finset.card_le_card h).trans ?_
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  refine Nat.mul_le_mul_left _ (le_of_eq ?_)
  rw [Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  congr 1; omega

lemma card_sdiff_tr_le (m : ℕ) {x : Fin d → ℤ} (hx : x ∈ cells d e) :
    (cells d m \ tr (cells d m) x).card ≤ d * (2 * e * (2 * m + 1) ^ (d - 1)) := by
  classical
  let B : Finset ℤ := (Finset.Icc (-(m : ℤ)) m).filter fun t => t < -m + e ∨ (m : ℤ) - e < t
  have hBc : B.card ≤ 2 * e := by
    have : B ⊆ Finset.Ico (-(m : ℤ)) (-m + e) ∪ Finset.Ioc ((m : ℤ) - e) m := by
      intro t ht
      simp only [B, Finset.mem_filter, Finset.mem_Icc] at ht
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
      omega
    refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
    simp only [Int.card_Ico, Int.card_Ioc]
    omega
  have h : cells d m \ tr (cells d m) x ⊆
      Finset.univ.biUnion fun i : Fin d => (cells d m).filter fun w => w i ∈ B := by
    intro w hw
    rw [Finset.mem_sdiff] at hw
    by_contra hc
    refine hw.2 (Finset.mem_image.2 ⟨w - x, mem_cells.2 fun i => ?_, sub_add_cancel w x⟩)
    have h1 := mem_cells.1 hw.1 i
    have h2 := mem_cells.1 hx i
    have h3 : w i ∉ B := fun h => hc (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_filter.2 ⟨hw.1, h⟩⟩)
    simp only [B, Finset.mem_filter, Finset.mem_Icc] at h3
    simp only [Pi.sub_apply]
    omega
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _i : Fin d, 2 * e * (2 * m + 1) ^ (d - 1) := Finset.sum_le_sum fun i _ =>
        (card_slab_le m i B).trans (Nat.mul_le_mul_right _ hBc)
    _ = _ := by simp

lemma card_symmDiff_tr_le (m : ℕ) {x : Fin d → ℤ} (hx : x ∈ cells d e) :
    (symmDiff (tr (cells d m) x) (cells d m)).card ≤ d * (4 * e * (2 * m + 1) ^ (d - 1)) := by
  classical
  have h1 := card_sdiff_tr_le m hx
  have h2 : (tr (cells d m) x \ cells d m).card ≤ d * (2 * e * (2 * m + 1) ^ (d - 1)) := by
    refine le_trans ?_ (card_sdiff_tr_le m (neg_mem_cells hx))
    refine Finset.card_le_card_of_injOn (· - x) (fun w hw => ?_) fun a _ b _ h =>
        sub_left_injective h
    rw [Finset.mem_coe, Finset.mem_sdiff] at hw ⊢
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw.1
    refine ⟨by simpa using hv, fun h => ?_⟩
    obtain ⟨v', hv', h⟩ := Finset.mem_image.1 h
    have : v' = v + x := by
      have h' : v' + -x = v + x - x := h
      rw [add_sub_cancel_right] at h'
      rw [← h', neg_add_cancel_right]
    exact hw.2 (this ▸ hv')
  have h3 : symmDiff (tr (cells d m) x) (cells d m) =
      (tr (cells d m) x \ cells d m) ∪ (cells d m \ tr (cells d m) x) := rfl
  rw [h3]
  refine (Finset.card_union_le _ _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
  ring

lemma view_neg (f₀ f₁ : (Fin d → ℤ) → ℝ) (a : Fin d → ℤ) :
    view f₀ f₁ a (-1) = refl (view f₀ f₁ a 1) := by
  ext x; rcases x with x | x <;> simp [view, refl]

/-- **The upper bound in one layer.** `f₀` and `f₁` are the bounds of the labels, cell by cell; the
columns are centered at `a + p + q`, where `p, q` belong to the window `cells d m`. -/
theorem layer_bound (hk : 0 < k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) (f₀ f₁ : (Fin d → ℤ) → ℝ)
    (a : Fin d → ℤ) (hS : ∀ p ∈ cells d m, ∀ q ∈ cells d m, view f₀ f₁ (a + (p +
        q)) 1 ∈ admSet d k e δ)
    {N : ℕ} {P : ℝ} (hp : P ∈ Icc (0 : ℝ) 1) (hN : 0 < N * P) {c' C h : ℝ} (hh : 0 < h)
    (hc : ∀ n : ℕ, meanLog (column d ((2 * e + 1) / k)) n ≤
      n * (c' - 1 / (d + 1) * Real.log (n / ((2 * e + 1) / k : ℝ) ^ d)) + C) :
    ∑ p ∈ cells d m, ∑ q ∈ cells d m, colG k e N P (view f₀ f₁ (a + (p + q)) 1) ≤
      N * P / h * (∑ p ∈ cells d m, ∑ q ∈ cells d m, (f₁ (a + (p + q)) - f₀ (a + (p + q))) +
        (2 * e + 1) ^ d * (((d * (4 * e * (2 * m + 1) ^ (d - 1))) ^ 2 : ℕ) * 2)) +
      ((2 * m + 1) ^ d) ^ 2 * (N * P * (Real.log h - 1 + c' -
        1 / (d + 1) * Real.log (N * P / ((2 * e + 1) / k : ℝ) ^ d)) + C) := by
  have hview : ∀ b s, view (fun z => f₀ (a + z)) (fun z => f₁ (a + z)) b s = view f₀ f₁ (a +
      b) s := by
    intro b s; ext x; rcases x with x | x <;> simp [view, add_assoc]
  have hrange : ∀ φ ∈ admSet d k e δ, ∀ x ∈ cells d e, φ (.inl x) ≤ φ (.inr x) := by
    rintro φ ⟨-, θ, -, h3⟩ x hx
    obtain ⟨v, hv⟩ := cyl_nonempty hk x
    linarith [(h3 x hx v hv).1, (h3 x hx v hv).2]
  have hS' : ∀ p ∈ cells d m, ∀ q ∈ cells d m, ∀ s ∈ ({1, -1} : Finset ℤ),
      view (fun z => f₀ (a + z)) (fun z => f₁ (a + z)) (p + q) s ∈ admSet d k e δ := by
    intro p hp q hq s hs
    rw [hview]
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hS p hp q hq
    · rw [Finset.mem_singleton.1 hs, view_neg]
      exact admSet_refl (hS p hp q hq)
  have key := flatten (cells d m) (cells d e) (fun z => f₀ (a + z)) (fun z => f₁ (a + z))
    (m := 0) (V := 2) (κ := N * P / h)
    (K := N * P * (Real.log h - 1 + c' -
        1 / (d + 1) * Real.log (N * P / ((2 * e + 1) / k : ℝ) ^ d)) + C)
    (U := (d * (4 * e * (2 * m + 1) ^ (d - 1))) ^ 2) zero_le_two (by positivity) (zero_mem_cells d
        e)
    (fun p hp q hq s hs x hx => ?_) (fun p hp q hq s hs x hx => ?_) (fun x hx => ?_)
    (S := admSet d k e δ) (fun f hf g hg => admSet_sup hf hg) (fun f hf g hg => admSet_inf hf hg)
        hS'
    (G := colG k e N P) (fun f hf g hg => colG_supermodular hk hδ hδ1 hp hf hg)
    (fun p hp q hq => ?_) (fun φ hφ α β hα hβ _ => colG_flat hk hδ hδ1 hφ hα hβ hp hN hh hc)
    fun p hp q hq => ?_
  · simp only [hview, card_cells] at key
    push_cast at key ⊢
    exact key
  · have h := hS' p hp q hq s hs
    have h1 := h.1 x hx
    have h2 := hrange _ h x hx
    simp only [view, Sum.elim_inl, Sum.elim_inr] at h1 h2
    exact ⟨h1.1, by linarith [h1.2]⟩
  · have h := hS' p hp q hq s hs
    have h1 := h.1 x hx
    have h2 := hrange _ h x hx
    simp only [view, Sum.elim_inl, Sum.elim_inr] at h1 h2
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · rw [sq]
    refine Nat.mul_le_mul (card_symmDiff_tr_le m hx) ?_
    rw [symmDiff_comm]
    exact card_symmDiff_tr_le m (neg_mem_cells hx)
  · rw [view_neg, colG_refl hk]
  · have h2 := hrange _ (hS' p hp q hq 1 (by simp)) 0 (zero_mem_cells d e)
    simpa [view] using h2

end EntropicTime.RankLimit
