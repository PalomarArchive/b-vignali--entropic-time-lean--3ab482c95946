module

public import Mathlib
public import EntropicTime.RankFrame

/-!
# A competitor seen in a boosted lattice

The labels that follow a competitor `σ` are bounded, cell by cell, by the values of `σ` (rounded to
the multiples of `δ`) at two points of the axis of the cell. The sum of the differences of these
values is bounded by the flux of `dσ` (`sum_increment_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace EntropicTime.RankLimit
variable {d : ℕ}

/-- The points of the lattice. -/
def lat (c : ℤ × (Fin d → ℤ)) : Pt d := Fin.cons (c.1 : ℝ) fun i => (c.2 i : ℝ)

lemma lat_add (i : ℤ) (a b : Fin d → ℤ) : lat (i, a + b) = lat (i, a) + lat (0, b) := by
  ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [lat]

lemma norm_lat_cells {m : ℕ} {p : Fin d → ℤ} (hp : p ∈ cells d m) : ‖lat ((0 : ℤ), p)‖ ≤ m := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [lat]
  · have h := mem_cells.1 hp j
    simp only [lat, Fin.cons_succ, Real.norm_eq_abs, abs_le]
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

lemma norm_single (t : ℝ) : ‖(Pi.single 0 t : Pt d)‖ = |t| := by
  rw [Pi.norm_single, Real.norm_eq_abs]

variable {C : ℝ}

/-- The margin for the evaluation of the competitor. -/
noncomputable def mar (d : ℕ) (C : ℝ) : ℝ := (d + 2) * (1 + C)

/-- The radius that contains all the points used around a cell. -/
noncomputable def rad (d : ℕ) (C : ℝ) (k e m : ℕ) : ℝ := 2 * m + e + k + mar d C + C + d + 4

lemma mar_nonneg (hC : 0 ≤ C) : 0 ≤ mar d C := by unfold mar; positivity

/-- The cells such that all the points at distance at most `L` are in `B`. -/
def good (𝒞 : Chart d C) (w L : ℝ) (B : Set (Pt d)) : Set (ℤ × (Fin d → ℤ)) :=
  {c | ∀ v, ‖v - lat c‖ ≤ L → 𝒞.pt w v ∈ B}

variable (𝒞 : Chart d C) {w δ T : ℝ} {k e m : ℕ}

lemma cyl_split {x : Fin d → ℤ} {v : Pt d} (hv : v ∈ cyl k x) :
    ∃ t : Pt d, v = Pi.single 0 (v 0) + lat (0, x) + t ∧ ‖t‖ ≤ 1 / 2 := by
  refine ⟨v - (Pi.single 0 (v 0) + lat (0, x)), by abel, ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [lat]
  · have h := hv.2 j
    simp only [lat, Pi.sub_apply, Pi.add_apply, Fin.cons_succ, Real.norm_eq_abs, abs_le,
      Pi.single_eq_of_ne (Fin.succ_ne_zero j), zero_add]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma norm_cyl_le {x : Fin d → ℤ} (hx : x ∈ cells d e) {v : Pt d} (hv : v ∈ cyl k x) :
    ‖v‖ ≤ k + e + 1 / 2 := by
  obtain ⟨t, h1, h2⟩ := cyl_split hv
  have h3 : ‖(Pi.single 0 (v 0) : Pt d)‖ ≤ k := by
    rw [norm_single, abs_of_pos hv.1.1]; exact hv.1.2.le
  rw [h1]
  exact (norm_add₃_le).trans (add_le_add (add_le_add h3 (norm_lat_cells hx)) h2)

lemma near_low {x : Fin d → ℤ} {v : Pt d} (hv : v ∈ cyl k x) (i : ℤ) (b : Fin d → ℤ)
    {η : Pt d} (hη : ‖η‖ ≤ C) :
    CausalLE (lat (i, b + x) - Pi.single 0 (mar d C)) (v + lat (i, b) - η) := by
  obtain ⟨t, h1, h2⟩ := cyl_split hv
  have h3 : v + lat (i, b) - η - (lat (i, b + x) - Pi.single 0 (mar d C)) =
      Pi.single 0 (mar d C + v 0) + (t - η) := by
    rw [lat_add, Pi.single_add]
    nth_rewrite 1 [h1]
    abel
  unfold CausalLE
  rw [h3]
  refine profile_causal_near (r := 1 / 2 + C) ((norm_sub_le _ _).trans (add_le_add h2 hη)) ?_
  have := hv.1.1
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold mar; nlinarith

lemma near_up {x : Fin d → ℤ} {v : Pt d} (hv : v ∈ cyl k x) (i : ℤ) (b : Fin d → ℤ)
    {η : Pt d} (hη : ‖η‖ ≤ C) :
    CausalLE (v + lat (i, b) + η) (lat (i, b + x) + Pi.single 0 (k + mar d C)) := by
  obtain ⟨t, h1, h2⟩ := cyl_split hv
  have h3 : lat (i, b + x) + Pi.single 0 (k + mar d C) - (v + lat (i, b) + η) =
      Pi.single 0 (k + mar d C - v 0) + (-t - η) := by
    rw [lat_add, Pi.single_sub]
    nth_rewrite 1 [h1]
    abel
  unfold CausalLE
  rw [h3]
  refine profile_causal_near (r := 1 / 2 + C)
    ((norm_sub_le _ _).trans (add_le_add (by rwa [norm_neg]) hη)) ?_
  have := hv.1.2
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold mar; nlinarith

open Classical in
/-- The rounded values of the competitor at the two points of the axis of a cell. -/
noncomputable def motif (w δ : ℝ) (k : ℕ) (σ : Pt d → ℝ) (c : ℤ × (Fin d → ℤ)) : ℤ × ℤ :=
  if 𝒞.pt w (lat c - Pi.single 0 (mar d C)) ∈ box d ∧ 𝒞.pt w (lat c + Pi.single 0 (k +
      mar d C)) ∈ box d
  then (⌊σ (𝒞.pt w (lat c - Pi.single 0 (mar d C))) / δ⌋,
    ⌊σ (𝒞.pt w (lat c + Pi.single 0 (k + mar d C))) / δ⌋) else 0

/-- The lower bounds of the labels. -/
def low (δ : ℝ) (M : ℤ × (Fin d → ℤ) → ℤ × ℤ) (i : ℤ) (b : Fin d → ℤ) : ℝ := δ * (M (i, b)).1

/-- The upper bounds of the labels. -/
def high (δ : ℝ) (M : ℤ × (Fin d → ℤ) → ℤ × ℤ) (i : ℤ) (b : Fin d → ℤ) : ℝ := δ * ((M (i, b)).2 + 2)

lemma motif_of_near (hC : 0 ≤ C) {i : ℤ} {a b : Fin d → ℤ} {B : Set (Pt d)} (hB : B ⊆ box d)
    (hc : (i, a) ∈ good 𝒞 w (rad d C k e m) B) (hb : ‖lat (0, b)‖ ≤ 2 * m + e) (σ : Pt d → ℝ) :
    𝒞.pt w (lat (i, a + b) - Pi.single 0 (mar d C)) ∈ B ∧
    𝒞.pt w (lat (i, a + b) + Pi.single 0 (k + mar d C)) ∈ B ∧
    motif 𝒞 w δ k σ (i, a + b) = (⌊σ (𝒞.pt w (lat (i, a + b) - Pi.single 0 (mar d C))) / δ⌋,
      ⌊σ (𝒞.pt w (lat (i, a + b) + Pi.single 0 (k + mar d C))) / δ⌋) := by
  have hm := mar_nonneg (d := d) hC
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : 𝒞.pt w (lat (i, a + b) - Pi.single 0 (mar d C)) ∈ B := by
    refine hc _ ?_
    rw [lat_add, show lat (i, a) + lat (0, b) - Pi.single 0 (mar d C) - lat (i, a) =
      lat (0, b) - Pi.single 0 (mar d C) by abel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_single, abs_of_nonneg hm]
    unfold rad; linarith
  have h2 : 𝒞.pt w (lat (i, a + b) + Pi.single 0 (k + mar d C)) ∈ B := by
    refine hc _ ?_
    rw [lat_add, show lat (i, a) + lat (0, b) + Pi.single 0 (k + mar d C) - lat (i, a) =
      lat (0, b) + Pi.single 0 (k + mar d C) by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_single, abs_of_nonneg (by positivity)]
    unfold rad; linarith
  exact ⟨h1, h2, by unfold motif; rw [ite_eq_left ⟨hB h1, hB h2⟩]⟩

lemma floor_bounds (hδ : 0 < δ) (y : ℝ) : δ * ⌊y / δ⌋ ≤ y ∧ y ≤ δ * (⌊y / δ⌋ + 1) := by
  constructor
  · calc δ * ⌊y / δ⌋ ≤ δ * (y / δ) := mul_le_mul_of_nonneg_left (Int.floor_le _) hδ.le
      _ = y := mul_div_cancel₀ _ hδ.ne'
  · calc y = δ * (y / δ) := (mul_div_cancel₀ _ hδ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one _).le hδ.le

/-- The values of a competitor at a point near a cell. -/
lemma low_le (hC : 0 ≤ C) (hw : 0 < w) (hδ : 0 < δ) {σ : Pt d → ℝ} (hσ : IsCompetitor σ) {i : ℤ}
    {a b x : Fin d → ℤ} {B : Set (Pt d)} (hB : B ⊆ box d) (hc : (i, a) ∈ good 𝒞 w (rad d C k e m) B)
    (hb : ‖lat (0, b)‖ ≤ 2 * m) (hx : x ∈ cells d e) {v z η : Pt d} (hv : v ∈ cyl k x)
    (hη : ‖η‖ ≤ C) (hvz : CausalLE v z) (hz : 𝒞.pt w (z + lat (i, a + b) - η) ∈ slab d) :
    0 ≤ low δ (motif 𝒞 w δ k σ) i (a + b + x) ∧
      low δ (motif 𝒞 w δ k σ) i (a + b + x) ≤ σ (𝒞.pt w (z + lat (i, a + b) - η)) := by
  have hbx : ‖lat (0, b + x)‖ ≤ 2 * m + e := by
    rw [lat_add]; exact (norm_add_le _ _).trans (add_le_add hb (norm_lat_cells hx))
  obtain ⟨h1, -, h3⟩ := motif_of_near 𝒞 (δ := δ) hC hB hc hbx σ
  rw [low, add_assoc, h3]
  have h4 := (hσ.mem_Icc _ (box_subset_slab (hB h1))).1
  refine ⟨mul_nonneg hδ.le (by exact_mod_cast Int.floor_nonneg.2 (by positivity)),
    (floor_bounds hδ _).1.trans (hσ.isotone _ (box_subset_slab (hB h1)) _ hz ?_)⟩
  rw [𝒞.causalLE_pt hw, ← add_assoc]
  refine Leaves.causalLE_trans (near_low hv i (a + b) hη) ?_
  unfold CausalLE at hvz ⊢
  rwa [show z + lat (i, a + b) - η - (v + lat (i, a + b) - η) = z - v by abel]

lemma le_high (hC : 0 ≤ C) (hw : 0 < w) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) {σ : Pt d → ℝ}
    (hσ : IsCompetitor σ) {i : ℤ}
    {a b x : Fin d → ℤ} {B : Set (Pt d)} (hB : B ⊆ box d) (hc : (i, a) ∈ good 𝒞 w (rad d C k e m) B)
    (hb : ‖lat (0, b)‖ ≤ 2 * m) (hx : x ∈ cells d e) {v z η : Pt d} (hv : v ∈ cyl k x)
    (hη : ‖η‖ ≤ C) (hvz : CausalLE z v) (hz : 𝒞.pt w (z + lat (i, a + b) + η) ∈ slab d) :
    high δ (motif 𝒞 w δ k σ) i (a + b + x) ≤ 2 ∧
      σ (𝒞.pt w (z + lat (i, a + b) + η)) + δ ≤ high δ (motif 𝒞 w δ k σ) i (a + b + x) := by
  have hbx : ‖lat (0, b + x)‖ ≤ 2 * m + e := by
    rw [lat_add]; exact (norm_add_le _ _).trans (add_le_add hb (norm_lat_cells hx))
  obtain ⟨-, h1, h3⟩ := motif_of_near 𝒞 (δ := δ) hC hB hc hbx σ
  rw [high, add_assoc, h3]
  have h4 := (hσ.mem_Icc _ (box_subset_slab (hB h1))).2
  have h5 := floor_bounds hδ (σ (𝒞.pt w (lat (i, a + (b + x)) + Pi.single 0 (k + mar d C))))
  refine ⟨by simp only; nlinarith [h5.1], ?_⟩
  have h6 : σ (𝒞.pt w (z + lat (i, a + b) + η)) ≤
      σ (𝒞.pt w (lat (i, a + (b + x)) + Pi.single 0 (k + mar d C))) := by
    refine hσ.isotone _ hz _ (box_subset_slab (hB h1)) ?_
    rw [𝒞.causalLE_pt hw, ← add_assoc]
    refine Leaves.causalLE_trans ?_ (near_up hv i (a + b) hη)
    unfold CausalLE at hvz ⊢
    rwa [show v + lat (i, a + b) + η - (z + lat (i, a + b) + η) = v - z by abel]
  simp only
  nlinarith [h5.2]

lemma near_mem (hC : 0 ≤ C) {i : ℤ} {a b : Fin d → ℤ} {B : Set (Pt d)}
    (hc : (i, a) ∈ good 𝒞 w (rad d C k e m) B) (hb : ‖lat (0, b)‖ ≤ 2 * m) {v η : Pt d}
    (hv : v ∈ col d k e) (hη : ‖η‖ ≤ C) : 𝒞.pt w (v + lat (i, a + b) + η) ∈ B := by
  obtain ⟨x, hx, hv⟩ := hv
  refine hc _ ?_
  rw [lat_add, show v + (lat (i, a) + lat (0, b)) + η - lat (i, a) = v + lat (0, b) + η by abel]
  refine norm_add₃_le.trans ((add_le_add (add_le_add (norm_cyl_le hx hv) hb) hη).trans ?_)
  have := mar_nonneg (d := d) hC
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold rad; linarith

lemma norm_lat_add_le {p q : Fin d → ℤ} (hp : p ∈ cells d m) (hq : q ∈ cells d m) :
    ‖lat ((0 : ℤ), p + q)‖ ≤ 2 * m := by
  rw [lat_add, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_lat_cells hp) (norm_lat_cells hq))

/-- The rounded bounds are admissible, with the competitor between them. -/
theorem view_mem_admSet (hC : 0 ≤ C) (hw : 0 < w) (hk : 0 < k) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {σ : Pt d → ℝ} (hσ : IsCompetitor σ) {i : ℤ} {a : Fin d → ℤ} {B : Set (Pt d)} (hB : B ⊆ box d)
    (hc : (i, a) ∈ good 𝒞 w (rad d C k e m) B) {p q : Fin d → ℤ} (hp : p ∈ cells d m)
    (hq : q ∈ cells d m) :
    view (low δ (motif 𝒞 w δ k σ) i) (high δ (motif 𝒞 w δ k σ) i) (a + (p +
        q)) 1 ∈ admSet d k e δ := by
  have hb := norm_lat_add_le hp hq
  have h0 : ‖(0 : Pt d)‖ ≤ C := by simpa using hC
  have hmem : ∀ v ∈ col d k e, 𝒞.pt w (v + lat (i, a + (p + q))) ∈ slab d := fun v hv => by
    have := near_mem 𝒞 hC hc hb hv h0
    rw [add_zero] at this
    exact box_subset_slab (hB this)
  have h1 : ∀ x ∈ cells d e, ∀ v ∈ cyl k x, _ := fun x hx v hv =>
    low_le 𝒞 hC hw hδ hσ hB hc hb hx hv h0 (causalLE_refl v)
      (by rw [sub_zero]; exact hmem v ⟨x, hx, hv⟩)
  have h2 : ∀ x ∈ cells d e, ∀ v ∈ cyl k x, _ := fun x hx v hv =>
    le_high 𝒞 hC hw hδ hδ1 hσ hB hc hb hx hv h0 (causalLE_refl v)
      (by rw [add_zero]; exact hmem v ⟨x, hx, hv⟩)
  simp only [sub_zero, add_zero] at h1 h2
  refine ⟨fun x hx => ?_, fun v => σ (𝒞.pt w (v + lat (i, a + (p + q)))), fun v hv v' hv' h => ?_,
    fun x hx v hv => ?_⟩
  · obtain ⟨v, hv⟩ := cyl_nonempty hk x
    simp only [view, Sum.elim_inl, Sum.elim_inr, one_smul]
    exact ⟨(h1 x hx v hv).1, (h2 x hx v hv).1⟩
  · refine hσ.isotone _ (hmem v hv) _ (hmem v' hv') ((𝒞.causalLE_pt hw _ _).2 ?_)
    unfold CausalLE at h ⊢
    rwa [add_sub_add_right_eq_sub]
  · simp only [view, Sum.elim_inl, Sum.elim_inr, one_smul]
    exact ⟨(h1 x hx v hv).2, (h2 x hx v hv).2⟩

/-- The labels that follow the competitor respect the bounds of the columns. -/
theorem env_of_follows (hC : 0 ≤ C) (hw : 0 < w) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {σ : Pt d → ℝ} (hσ : IsCompetitor σ) {i : ℤ} {a : Fin d → ℤ} {B : Set (Pt d)} (hB : B ⊆ box d)
    (hc : (i, a) ∈ good 𝒞 w (rad d C k e m) B) {p q : Fin d → ℤ} (hp : p ∈ cells d m)
    (hq : q ∈ cells d m) {s : ℝ} (hs : 0 < s) (hsw : s ≤ w) {N : ℕ} {x : Fin N → Pt d}
    {l : Fin N → ℝ} (hl : ∀ j, l j ∈ Icc (0 : ℝ) 1) (hf : Follows s x l σ) {j : Fin N}
    (hj : x j ∈ colSet 𝒞 w k e (lat (i, a + (p + q)))) :
    lo k e (view (low δ (motif 𝒞 w δ k σ) i) (high δ (motif 𝒞 w δ k σ) i) (a + (p + q)) 1)
        (𝒞.co w (x j) - lat (i, a + (p + q))) ≤ l j ∧
      l j ≤ up k e (view (low δ (motif 𝒞 w δ k σ) i) (high δ (motif 𝒞 w δ k σ) i) (a + (p + q)) 1)
        (𝒞.co w (x j) - lat (i, a + (p + q))) := by
  classical
  have hb := norm_lat_add_le hp hq
  set u := lat (i, a + (p + q)) with hu
  set z := 𝒞.co w (x j) - u with hz
  have hzc : z ∈ col d k e := hj
  set η : Pt d := 𝒞.co w (Pi.single 0 s) with hηd
  have hη : ‖η‖ ≤ C := by
    rw [hηd, Chart.co, norm_smul, norm_inv, Real.norm_of_nonneg hw.le, inv_mul_le_iff₀ hw]
    refine (𝒞.symm_le _).trans ?_
    rw [norm_single, abs_of_pos hs, mul_comm]
    exact mul_le_mul_of_nonneg_right hsw hC
  have e1 : 𝒞.pt w (z + u - η) = x j - Pi.single 0 s := by
    rw [𝒞.pt_sub, hz, sub_add_cancel, 𝒞.pt_co hw, 𝒞.pt_co hw]
  have e2 : 𝒞.pt w (z + u + η) = x j + Pi.single 0 s := by
    rw [𝒞.pt_add, hz, sub_add_cancel, 𝒞.pt_co hw, 𝒞.pt_co hw]
  have m1 : 𝒞.pt w (z + u - η) ∈ slab d := by
    have := near_mem 𝒞 hC hc hb hzc (η := -η) (by rwa [norm_neg])
    rw [← sub_eq_add_neg] at this
    exact box_subset_slab (hB this)
  have m2 : 𝒞.pt w (z + u + η) ∈ slab d := box_subset_slab (hB (near_mem 𝒞 hC hc hb hzc hη))
  have l1 : σ (𝒞.pt w (z + u - η)) ≤ l j := by
    rw [e1]; refine (hf j).2 ?_
    rw [e1] at m1
    have := m1.1
    simpa using this
  have l2 : l j ≤ σ (𝒞.pt w (z + u + η)) := by
    rw [e2]; refine (hf j).1 ?_
    rw [e2] at m2
    have := m2.2
    simpa using this
  constructor
  · refine Finset.sup'_le (cells_nonempty d e) _ fun y hy => ?_
    split_ifs with h
    · obtain ⟨v, hv, hvz⟩ := h
      simp only [view, Sum.elim_inl, one_smul]
      exact (low_le 𝒞 hC hw hδ hσ hB hc hb hy hv hη hvz m1).2.trans l1
    · exact (hl j).1
  · refine Finset.le_inf' (cells_nonempty d e) _ fun y hy => ?_
    split_ifs with h
    · obtain ⟨v, hv, hvz⟩ := h
      simp only [view, Sum.elim_inr, one_smul]
      have := (le_high 𝒞 hC hw hδ hδ1 hσ hB hc hb hy hv hη hvz m2).2
      linarith
    · linarith [(hl j).2]

/-! ### Unit cells -/

/-- The half-open unit cell with lowest corner `lat c`. -/
def ucell (c : ℤ × (Fin d → ℤ)) : Set (Pt d) := univ.pi fun j => Ico (lat c j) (lat c j + 1)

lemma measurableSet_ucell (c : ℤ × (Fin d → ℤ)) : MeasurableSet (ucell c) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma volume_ucell (c : ℤ × (Fin d → ℤ)) : volume (ucell c) = 1 := by
  rw [ucell, Real.volume_pi_Ico]; simp

lemma mem_ucell {c : ℤ × (Fin d → ℤ)} {v : Pt d} :
    v ∈ ucell c ↔ ⌊v 0⌋ = c.1 ∧ ∀ i : Fin d, ⌊v i.succ⌋ = c.2 i := by
  simp only [ucell, mem_univ_pi, Fin.forall_fin_succ, lat, Fin.cons_zero, Fin.cons_succ,
    Int.floor_eq_iff, mem_Ico]

lemma exists_ucell (v : Pt d) : ∃ c, v ∈ ucell c :=
  ⟨(⌊v 0⌋, fun i => ⌊v i.succ⌋), mem_ucell.2 ⟨rfl, fun _ => rfl⟩⟩

lemma disjoint_ucell {c c' : ℤ × (Fin d → ℤ)} (h : c ≠ c') : Disjoint (ucell c) (ucell c') := by
  refine disjoint_left.2 fun v h1 h2 => h ?_
  rw [mem_ucell] at h1 h2
  exact Prod.ext (h1.1.symm.trans h2.1) (funext fun i => (h1.2 i).symm.trans (h2.2 i))

lemma norm_ucell {c : ℤ × (Fin d → ℤ)} {v : Pt d} (h : v ∈ ucell c) : ‖v - lat c‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  have := h j (mem_univ _)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The number of good cells is finite. -/
lemma finite_box (hw : 0 < w) (u : Pt d) : {c | 𝒞.pt w (lat c + u) ∈ box d}.Finite := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, w⁻¹ * |C| + ‖u‖ ≤ R := exists_nat_ge _
  refine ((Set.finite_Icc (-(R : ℤ)) R).prod (cells d R).finite_toSet).subset fun c hc => ?_
  have h1 : ‖𝒞.pt w (lat c + u)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hc.1 j)]; exact hc.2 j
  have h2 : ‖lat c‖ ≤ R := by
    have h3 : lat c = 𝒞.co w (𝒞.pt w (lat c + u)) - u := by rw [𝒞.co_pt hw]; abel
    rw [h3]
    refine (norm_sub_le _ _).trans (le_trans (add_le_add ?_ le_rfl) hR)
    rw [Chart.co, norm_smul, norm_inv, Real.norm_of_nonneg hw.le]
    refine mul_le_mul_of_nonneg_left ((𝒞.symm_le _).trans ?_) (by positivity)
    calc C * _ ≤ |C| * 1 := mul_le_mul (le_abs_self _) h1 (norm_nonneg _) (abs_nonneg _)
      _ = |C| := mul_one _
  have h4 : ∀ j, |lat c j| ≤ R := fun j => (norm_le_pi_norm (lat c) j).trans h2
  refine ⟨?_, mem_cells.2 fun i => ?_⟩
  · have := abs_le.1 (h4 0)
    simp only [lat, Fin.cons_zero] at this
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  · have := abs_le.1 (h4 i.succ)
    simp only [lat, Fin.cons_succ] at this
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

lemma finite_good (hw : 0 < w) {L : ℝ} (hL : 0 ≤ L) {B : Set (Pt d)} (hB : B ⊆ box d) :
    (good 𝒞 w L B).Finite :=
  (finite_box 𝒞 hw 0).subset fun c hc => hB (hc _ (by simpa using hL))

/-- The cells of the good points are disjoint and contained in `B`. -/
lemma card_good_le (hw : 0 < w) {L : ℝ} (hL : 1 ≤ L) {B : Set (Pt d)} (hB : volume B ≠ ∞)
    (𝒜 : Finset (ℤ × (Fin d → ℤ))) (h𝒜 : ∀ c ∈ 𝒜, c ∈ good 𝒞 w L B) :
    𝒜.card * w ^ (d + 1) ≤ volume.real B := by
  have h1 : volume (⋃ c ∈ 𝒜, 𝒞.co w ⁻¹' ucell c) = 𝒜.card * ENNReal.ofReal (w ^ (d + 1)) := by
    rw [measure_biUnion_finset (fun c _ c' _ h => (disjoint_ucell h).preimage _)
      fun c _ => (𝒞.continuous_co).measurable (measurableSet_ucell c)]
    simp [𝒞.volume_co hw, volume_ucell]
  have h2 : (⋃ c ∈ 𝒜, 𝒞.co w ⁻¹' ucell c) ⊆ B := by
    refine iUnion₂_subset fun c hc x hx => ?_
    have := h𝒜 c hc _ ((norm_ucell hx).trans hL)
    rwa [𝒞.pt_co hw] at this
  have h3 := ENNReal.toReal_mono hB (measure_mono h2)
  rwa [h1, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h3

/-- The cells of the good points cover the points far from the complement of `B`. -/
lemma le_card_good (hw : 0 < w) {L r : ℝ} (hr : C * (w * (L + 1)) ≤ r) (hC : 0 ≤ C) {B : Set (Pt d)}
    (𝒜 : Finset (ℤ × (Fin d → ℤ))) (h𝒜 : ∀ c ∈ good 𝒞 w L B, c ∈ 𝒜) {I : Set (Pt d)}
    (hI : ∀ z ∈ I, ∀ y, ‖y - z‖ ≤ r → y ∈ B) : volume.real I ≤ 𝒜.card * w ^ (d + 1) := by
  have h1 : volume (⋃ c ∈ 𝒜, 𝒞.co w ⁻¹' ucell c) ≤ 𝒜.card * ENNReal.ofReal (w ^ (d + 1)) := by
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    simp [𝒞.volume_co hw, volume_ucell]
  have h2 : I ⊆ ⋃ c ∈ 𝒜, 𝒞.co w ⁻¹' ucell c := by
    intro z hz
    obtain ⟨c, hc⟩ := exists_ucell (𝒞.co w z)
    refine mem_iUnion₂.2 ⟨c, h𝒜 c fun v hv => hI z hz _ ?_, hc⟩
    have h3 : 𝒞.pt w v - z = 𝒞.pt w (v - 𝒞.co w z) := by rw [𝒞.pt_sub, 𝒞.pt_co hw]
    rw [h3, Chart.pt]
    refine (𝒞.le _).trans (le_trans (mul_le_mul_of_nonneg_left ?_ hC) hr)
    rw [norm_smul, Real.norm_of_nonneg hw.le]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    calc ‖v - 𝒞.co w z‖ = ‖(v - lat c) - (𝒞.co w z - lat c)‖ := by congr 1; abel
      _ ≤ L + 1 := (norm_sub_le _ _).trans (add_le_add hv (norm_ucell hc))
  have h3 := ENNReal.toReal_mono (by finiteness) ((measure_mono h2).trans h1)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h3

/-! ### The sum of the increments -/

lemma profile_continuousOn_pair' {X : Type*} [TopologicalSpace X]
    {P : X → ℝ × EuclideanSpace ℝ (Fin d)} {s : Set X} (hP : ContinuousOn P s)
    (Y : ℝ × EuclideanSpace ℝ (Fin d)) : ContinuousOn (fun z => pair (P z) Y) s :=
  (hP.fst.mul continuousOn_const).add (hP.snd.inner continuousOn_const)

/-- The increment of a competitor along a segment. -/
lemma increment_le {σ : Pt d → ℝ} (hσ : IsCompetitor σ) {B : Set (Pt d)} (hB : B ⊆ box d) {v : Pt d}
    {α β : ℝ} (hαβ : α ≤ β) (hv : ∀ τ ∈ Icc α β, 𝒞.pt w (v + Pi.single 0 τ) ∈ B) :
    ENNReal.ofReal (σ (𝒞.pt w (v + Pi.single 0 β)) - σ (𝒞.pt w (v + Pi.single 0 α))) ≤
      ∫⁻ τ in Icc α β, B.indicator (fun z => ENNReal.ofReal
        (w * pair (grad σ z) (split (𝒞.φ (Pi.single 0 1))))) (𝒞.pt w (v + Pi.single 0 τ)) := by
  set n := 𝒞.φ (Pi.single 0 1) with hn
  let γ : ℝ → Pt d := fun τ => 𝒞.pt w (v + Pi.single 0 τ)
  have hγ : ∀ τ, γ τ = 𝒞.pt w v + τ • (w • n) := by
    intro τ
    simp only [γ, 𝒞.pt_add]
    congr 1
    have : (Pi.single 0 τ : Pt d) = τ • Pi.single 0 1 := by rw [← Pi.single_smul]; simp
    rw [Chart.pt, hn, this, map_smul, map_smul, smul_comm]
  have hs : ∀ τ ∈ Icc α β, γ τ ∈ slab d := fun τ hτ => box_subset_slab (hB (hv τ hτ))
  have hγd : ∀ τ, HasDerivAt γ (w • n) τ := by
    intro τ
    have h := ((hasDerivAt_id τ).smul_const (w • n)).const_add (𝒞.pt w v)
    simp only [id, one_smul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall hγ)
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun τ => (hγd τ).continuousAt
  let g' : ℝ → ℝ := fun τ => w * pair (grad σ (γ τ)) (split n)
  have hg' : ContinuousOn g' (Icc α β) := by
    have h1 : ContinuousOn (fun τ => grad σ (γ τ)) (Icc α β) :=
      (continuousOn_grad hσ.smooth).comp hγc.continuousOn hs
    exact continuousOn_const.mul (profile_continuousOn_pair' h1 (split n))
  have hd : ∀ τ ∈ Ioo α β, HasDerivAt (fun τ => σ (γ τ)) (g' τ) τ := by
    intro τ hτ
    have h1 := (hσ.smooth.differentiableOn one_ne_zero _ (hs τ ⟨hτ.1.le,
        hτ.2.le⟩)).hasFDerivWithinAt
    have h2 := h1.comp_hasDerivWithinAt τ (hγd τ).hasDerivWithinAt
      (fun τ' hτ' => hs τ' hτ' : MapsTo γ (Icc α β) (slab d))
    have h3 := h2.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    rw [fderivWithin_eq_pair, split_smul, pair_smul_right] at h3
    exact h3
  have hc : ContinuousOn (fun τ => σ (γ τ)) (Icc α β) :=
    hσ.smooth.continuousOn.comp hγc.continuousOn hs
  have hi : IntegrableOn g' (Icc α β) := hg'.integrableOn_compact isCompact_Icc
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hαβ hc hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hαβ).2 hi)
  change ENNReal.ofReal (σ (γ β) - σ (γ α)) ≤ _
  rw [← key, intervalIntegral.integral_of_le hαβ, ← integral_Icc_eq_integral_Ioc]
  refine (ENNReal.ofReal_le_ofReal (integral_mono hi hi.pos_part fun τ => le_max_left _ _)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi.pos_part (Eventually.of_forall fun τ => le_max_right _
      _)]
  refine setLIntegral_mono' measurableSet_Icc fun τ hτ => ?_
  rw [indicator_of_mem (hv τ hτ), ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

lemma lintegral_pt (hw : 0 < w) {G : Pt d → ℝ≥0∞} (hG : Measurable G) :
    ENNReal.ofReal (w ^ (d + 1)) * ∫⁻ v, G (𝒞.pt w v) = ∫⁻ z, G z := by
  have h1 : (volume : Measure (Pt d)).map (𝒞.co w) = ENNReal.ofReal (w ^ (d + 1)) • volume := by
    ext S hS
    rw [Measure.map_apply 𝒞.continuous_co.measurable hS, 𝒞.volume_co hw]; rfl
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← h1,
    lintegral_map (f := fun v => G (𝒞.pt w v)) (hG.comp 𝒞.continuous_pt.measurable)
        𝒞.continuous_co.measurable]
  simp only [𝒞.pt_co hw]

lemma causal_single : Causal (split (Pi.single 0 1 : Pt d)) := by
  have h := profile_causal_near (d := d) (t := 0) (s := 1) (r := 0) (by simp) (by simp)
  rwa [add_zero] at h

/-- **The sum of the increments of a competitor is bounded by its flux.** -/
theorem sum_increment_le (hC : 0 ≤ C) (hw : 0 < w) (hδ : 0 < δ)
    {σ : Pt d → ℝ} (hσ : IsCompetitor σ) {B : Set (Pt d)} (hB : B ⊆ box d) (hBm : MeasurableSet B)
    (𝒜 : Finset (ℤ × (Fin d → ℤ))) (h𝒜 : ∀ c ∈ 𝒜, c ∈ good 𝒞 w (rad d C k e m) B) {b : Fin d → ℤ}
    (hb : ‖lat (0, b)‖ ≤ 2 * m) :
    w ^ (d + 1) * ∑ c ∈ 𝒜, (high δ (motif 𝒞 w δ k σ) c.1 (c.2 + b) -
        low δ (motif 𝒞 w δ k σ) c.1 (c.2 + b)) ≤
      𝒜.card * w ^ (d + 1) * (3 * δ) + (k + 2 * (mar d C + d + 2)) * w *
        ∫ z in B, pair (grad σ z) (split (𝒞.φ (Pi.single 0 1))) := by
  classical
  have hm := mar_nonneg (d := d) hC
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD : 0 < w ^ (d + 1) := by positivity
  set T := mar d C with hT
  set T₂ := T + d + 2 with hT₂
  set n := 𝒞.φ (Pi.single 0 1) with hn
  let ψ : Pt d → ℝ := fun z => pair (grad σ z) (split n)
  have hψc : ContinuousOn ψ (box d) :=
    profile_continuousOn_pair' ((continuousOn_grad hσ.smooth).mono box_subset_slab) _
  have hψi : IntegrableOn ψ B := (profile_integrableOn hψc).mono_set hB
  have hψ0 : 0 ≤ᵐ[volume.restrict B] ψ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB (ae_box_interior (d := d))] with z hz
    exact pair_nonneg (causal_grad hσ hz.2) ((𝒞.causal _).2 causal_single)
  let D : ℤ × (Fin d → ℤ) → ℝ := fun c => σ (𝒞.pt w (lat (c.1, c.2 + b) + Pi.single 0 (k + T))) -
    σ (𝒞.pt w (lat (c.1, c.2 + b) - Pi.single 0 T))
  have hbe : ‖lat ((0 : ℤ), b)‖ ≤ 2 * m + e := hb.trans (by linarith [(Nat.cast_nonneg e : (0 :
      ℝ) ≤ e)])
  -- the rounding
  have h1 : ∀ c ∈ 𝒜, high δ (motif 𝒞 w δ k σ) c.1 (c.2 + b) - low δ (motif 𝒞 w δ k σ) c.1 (c.2 +
      b) ≤
      3 * δ + D c := by
    intro c hc
    obtain ⟨-, -, h3⟩ := motif_of_near 𝒞 (δ := δ) hC hB (h𝒜 c hc) hbe σ
    rw [high, low, h3]
    have h4 := floor_bounds hδ (σ (𝒞.pt w (lat (c.1, c.2 + b) + Pi.single 0 (k + T))))
    have h5 := floor_bounds hδ (σ (𝒞.pt w (lat (c.1, c.2 + b) - Pi.single 0 T)))
    simp only [D]
    linarith [h4.1, h5.2]
  let Ψ : Pt d → ℝ≥0∞ := B.indicator fun z => ENNReal.ofReal (w * ψ z)
  have hΨ : Measurable Ψ := by
    have h : ContinuousOn (fun z => ENNReal.ofReal (w * ψ z)) B :=
      ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (hψc.mono hB))
    have h' := h.measurable_piecewise (g := fun _ => 0) continuousOn_const hBm
    rwa [show B.piecewise _ (fun _ => 0) = Ψ from piecewise_eq_indicator] at h'
  let c' : ℤ × (Fin d → ℤ) → ℤ × (Fin d → ℤ) := fun c => (c.1, c.2 + b)
  have hinj : Function.Injective c' := fun c₁ c₂ h => by
    simp only [c', Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  let G : Pt d → ℝ≥0∞ := fun v => ∫⁻ τ in Icc (-T₂) (k + T₂), Ψ (𝒞.pt w (v + Pi.single 0 τ))
  -- one cell
  have h2 : ∀ c ∈ 𝒜, ∀ v ∈ ucell (c' c), ENNReal.ofReal (D c) ≤ G v := by
    intro c hc v hv
    have hmem : ∀ τ ∈ Icc (-T₂) (k + T₂), 𝒞.pt w (v + Pi.single 0 τ) ∈ B := by
      intro τ hτ
      refine h𝒜 c hc _ ?_
      have h3 : lat (c' c) = lat c + lat (0, b) := lat_add c.1 c.2 b
      rw [show v + Pi.single 0 τ - lat c = (v - lat (c' c)) + Pi.single 0 τ + lat (0, b) by
        rw [h3]; abel]
      have hτ' : ‖(Pi.single 0 τ : Pt d)‖ ≤ k + T₂ := by
        rw [norm_single, abs_le]; exact ⟨by linarith [hτ.1], hτ.2⟩
      refine norm_add₃_le.trans ((add_le_add (add_le_add (norm_ucell hv) hτ') hb).trans ?_)
      have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
      rw [rad, ← hT]; linarith
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (increment_le 𝒞 (w := w) hσ hB (v := v) (α := -T₂) (β := k + T₂) (by linarith) hmem)
    obtain ⟨m1, m2, -⟩ := motif_of_near 𝒞 (δ := δ) hC hB (h𝒜 c hc) hbe σ
    refine sub_le_sub (hσ.isotone _ (box_subset_slab (hB m2)) _
      (box_subset_slab (hB (hmem _ ⟨by linarith, le_rfl⟩))) ((𝒞.causalLE_pt hw _ _).2 ?_))
      (hσ.isotone _ (box_subset_slab (hB (hmem _ ⟨le_rfl, by linarith⟩))) _
        (box_subset_slab (hB m1)) ((𝒞.causalLE_pt hw _ _).2 ?_))
    · unfold CausalLE
      rw [show v + Pi.single 0 (k + T₂) - (lat (c.1, c.2 + b) + Pi.single 0 (k + mar d C)) =
        Pi.single 0 (d + 2 : ℝ) + (v - lat (c' c)) by
          rw [show (k : ℝ) + T₂ = (k + mar d C) + (d + 2) by rw [hT₂, hT]; ring, Pi.single_add]
          simp only [c']; abel]
      exact profile_causal_near (r := 1) (norm_ucell hv) (by linarith)
    · unfold CausalLE
      rw [show lat (c.1, c.2 + b) - Pi.single 0 (mar d C) - (v + Pi.single 0 (-T₂)) =
        Pi.single 0 (d + 2 : ℝ) + -(v - lat (c' c)) by
          rw [show -T₂ = -(mar d C) - (d + 2) by rw [hT₂, hT]; ring, Pi.single_sub, Pi.single_neg]
          simp only [c']; abel]
      exact profile_causal_near (r := 1) (by rw [norm_neg]; exact norm_ucell hv) (by linarith)
  have hGm : Measurable (Function.uncurry fun (v : Pt d) (τ : ℝ) => Ψ (𝒞.pt w (v +
      Pi.single 0 τ))) := by
    refine hΨ.comp (𝒞.continuous_pt.measurable.comp ?_)
    exact measurable_fst.add ((continuous_single (0 : Fin (d + 1))).measurable.comp measurable_snd)
  have h3 : ∑ c ∈ 𝒜, ENNReal.ofReal (D c) ≤ ∫⁻ v, G v := by
    calc ∑ c ∈ 𝒜, ENNReal.ofReal (D c) ≤ ∑ c ∈ 𝒜, ∫⁻ v in ucell (c' c), G v := by
          refine Finset.sum_le_sum fun c hc => ?_
          calc ENNReal.ofReal (D c) = ∫⁻ _ in ucell (c' c), ENNReal.ofReal (D c) := by
                rw [setLIntegral_const, volume_ucell, mul_one]
            _ ≤ _ := setLIntegral_mono' (measurableSet_ucell _) (h2 c hc)
      _ = ∫⁻ v in ⋃ c ∈ 𝒜, ucell (c' c), G v :=
          (lintegral_biUnion_finset (fun c _ c₂ _ h => disjoint_ucell (hinj.ne h))
            (fun c _ => measurableSet_ucell _) _).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have h4 : ENNReal.ofReal (w ^ (d + 1)) * ∫⁻ v, G v =
      ENNReal.ofReal (k + T₂ - -T₂) * ∫⁻ z, Ψ z := by
    have h5 : ∫⁻ v, G v = ∫⁻ _ in Icc (-T₂) (k + T₂), ∫⁻ v, Ψ (𝒞.pt w v) := by
      simp only [G]
      rw [lintegral_lintegral_swap hGm.aemeasurable]
      refine lintegral_congr fun τ => ?_
      exact lintegral_add_right_eq_self (fun v => Ψ (𝒞.pt w v)) _
    rw [h5, setLIntegral_const, Real.volume_Icc, ← lintegral_pt 𝒞 hw hΨ]
    ring
  have h5 : ∫⁻ z, Ψ z = ENNReal.ofReal (w * ∫ z in B, ψ z) := by
    simp only [Ψ]
    rw [lintegral_indicator hBm, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hψi.const_mul w)]
    filter_upwards [hψ0] with z hz using mul_nonneg hw.le hz
  have h6 : w ^ (d + 1) * ∑ c ∈ 𝒜, D c ≤ (k + 2 * T₂) * (w * ∫ z in B, ψ z) := by
    have hI : 0 ≤ ∫ z in B, ψ z := integral_nonneg_of_ae hψ0
    have h7 : ENNReal.ofReal (w ^ (d + 1) * ∑ c ∈ 𝒜, D c) ≤
        ENNReal.ofReal ((k + T₂ - -T₂) * (w * ∫ z in B, ψ z)) := by
      rw [ENNReal.ofReal_mul hD.le, ENNReal.ofReal_mul (by linarith), ← h5, ← h4]
      exact mul_le_mul_right ((Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le
        (fun _ _ => ENNReal.ofReal_add_le) _ _).trans h3) _
    have h8 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (mul_nonneg hw.le hI))).1 h7
    linarith
  calc _ ≤ w ^ (d + 1) * ∑ c ∈ 𝒜, (3 * δ + D c) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) hD.le
    _ = 𝒜.card * w ^ (d + 1) * (3 * δ) + w ^ (d + 1) * ∑ c ∈ 𝒜, D c := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
        have : (k + 2 * T₂) * (w * ∫ z in B, ψ z) = (k + 2 * (T + d + 2)) * w * ∫ z in B, ψ z := by
          rw [hT₂]; ring
        rw [← this]; linarith

end EntropicTime.RankLimit
