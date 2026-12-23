module

public import Mathlib
public import EntropicTime.RanksPlusSeg
public import EntropicTime.RanksPlusTile
public import EntropicTime.RanksPlusLimit

/-!
# The ranks near one jump point of the entropic time (Theorem 16.7), on a flat slab

The region is the slab `[0, 1] × ℝ ^ d / ℤ ^ d`, `d ≥ 1`, with the flat metric, as in `Duality` and
`Sobolev`. A set or a function of the region is represented by a periodic set or function on
`ℝ × ℝ ^ d`. The entropic time `u` is the maximizer of the entropy among all isotone functions
(`Sobolev.IsMaximizer`; it exists and is unique by `Sobolev.exists_isMaximizer` and
`Sobolev.IsMaximizer.unique`). The jump is supposed at one point `P` only: the null segment comes from
`jump_along_null_segment` (Proposition 11.5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace EntropicTime.Ranks

open EntropicTime EntropicTime.Sobolev RankJump RankJump.Mink

variable {d : ℕ}

/-! ### The causal order of the slab with toric sections -/

/-- The universal covering `ℝ × ℝ ^ d`, with the causal order of the quotient `ℝ × ℝ ^ d / ℤ ^ d`:
two points are compared through the causal curves of the quotient. -/
def Toric (d : ℕ) : Type := Fin (d + 1) → ℝ

instance : MeasurableSpace (Toric d) := inferInstanceAs (MeasurableSpace (Fin (d + 1) → ℝ))

/-- `x` precedes `y` when some translate of `x` precedes `y` in Minkowski space. -/
def ToricLE (x y : Fin (d + 1) → ℝ) : Prop := ∃ k : Fin d → ℤ, CausalLE (x + shift k) y

lemma causalLE_refl (x : Fin (d + 1) → ℝ) : CausalLE x x := by rw [causalLE_def]; simp

lemma toricLE_trans {x y z : Fin (d + 1) → ℝ} (h1 : ToricLE x y) (h2 : ToricLE y z) : ToricLE x z := by
  obtain ⟨k, h⟩ := h1
  obtain ⟨k', h'⟩ := h2
  refine ⟨k + k', ?_⟩
  rw [shift_add, ← add_assoc]
  exact causalLE_trans ((causalLE_shift k').2 h) h'

lemma toricLE_of_causalLE {x y : Fin (d + 1) → ℝ} (h : CausalLE x y) : ToricLE x y :=
  ⟨0, by rwa [shift_zero', add_zero]⟩

/-- The order of the quotient does not see the translations. -/
lemma toricLE_shift_left (x : Fin (d + 1) → ℝ) (k : Fin d → ℤ) : ToricLE x (x + shift k) :=
  ⟨k, causalLE_refl _⟩

lemma toricLE_shift_right (x : Fin (d + 1) → ℝ) (k : Fin d → ℤ) : ToricLE (x + shift k) x :=
  ⟨-k, by rw [shift_neg, add_neg_cancel_right]; exact causalLE_refl _⟩

instance : Preorder (Toric d) where
  le x y := ToricLE x y
  le_refl x := toricLE_of_causalLE (causalLE_refl _)
  le_trans x y z := toricLE_trans

lemma toric_lt {x y : Toric d} : x < y ↔ ToricLE x y ∧ ¬ ToricLE y x := Iff.rfl

/-- Two points which precede one another up to a translation coincide. -/
lemma eq_of_causalLE {x y : Fin (d + 1) → ℝ} {k : Fin d → ℤ} (h : CausalLE x y)
    (h' : CausalLE (y + shift k) x) : x = y := by
  rw [causalLE_def] at h h'
  have h0 : (y + shift k) 0 = y 0 := by simp
  rw [h0] at h'
  have h1 := norm_nonneg (sp y - sp x)
  have h2 := norm_nonneg (sp x - sp (y + shift k))
  have h3 : ‖sp y - sp x‖ = 0 := by linarith
  have h4 : sp y = sp x := sub_eq_zero.1 (norm_eq_zero.1 h3)
  exact split_injective (Prod.ext (by change x 0 = y 0; linarith) h4.symm)

/-! ### The neighbourhood and the window of a point -/

/-- A small neighbourhood of `P` in the slab. -/
def nbh (P : Fin (d + 1) → ℝ) : Set (Fin (d + 1) → ℝ) :=
  {x | x ∈ openSlab d ∧ ‖sp x - sp P‖ < 1 / 4 ∧ |x 0 - P 0| < 1 / 8}

/-- A window which contains the past of `nbh P` in the slab. -/
def window (P : Fin (d + 1) → ℝ) : Set (Fin (d + 1) → ℝ) :=
  {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ ‖sp x - sp P‖ ≤ 2}

lemma nbh_mem {P : Fin (d + 1) → ℝ} (hP : P ∈ openSlab d) : nbh P ∈ 𝓝 P := by
  have h1 : IsOpen {x : Fin (d + 1) → ℝ | ‖sp x - sp P‖ < 1 / 4} := isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {x : Fin (d + 1) → ℝ | |x 0 - P 0| < 1 / 8} := isOpen_lt (by fun_prop) (by fun_prop)
  exact inter_mem (openSlab_mem_nhds hP) (inter_mem (h1.mem_nhds (by simp)) (h2.mem_nhds (by simp)))

lemma nbh_subset_window (P : Fin (d + 1) → ℝ) : nbh P ⊆ window P := fun _ h =>
  ⟨openSlab_subset h.1, by linarith [h.2.1]⟩

lemma isCompact_window (P : Fin (d + 1) → ℝ) : IsCompact (window P) := by
  have h : window P = (fun p : ℝ × EuclideanSpace ℝ (Fin d) => unsplit p) ''
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (sp P) 2) := by
    ext x
    simp only [window, mem_setOf_eq, mem_image, mem_prod, mem_closedBall_iff_norm, Prod.exists]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x 0, sp x, ⟨h1, h2⟩, unsplit_self x⟩
    · rintro ⟨t, y, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, h2⟩
  rw [h]
  refine (isCompact_Icc.prod (isCompact_closedBall _ _)).image ?_
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · change Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => p.2 j
    fun_prop

lemma past_mem_window {P x y : Fin (d + 1) → ℝ} (hx : x ∈ nbh P) (hy : y ∈ slab d) (h : CausalLE y x) :
    y ∈ window P := by
  rw [causalLE_def] at h
  refine ⟨hy, ?_⟩
  have h1 := norm_sub_le_norm_sub_add_norm_sub (sp y) (sp x) (sp P)
  rw [norm_sub_rev (sp y) (sp x)] at h1
  have h2 := hx.2.1
  have h3 : x 0 < 1 := hx.1.2
  have h4 : 0 ≤ y 0 := hy.1
  linarith

lemma shift_eq_zero_of_nbh {P x z : Fin (d + 1) → ℝ} (hx : x ∈ nbh P) (hz : z ∈ nbh P) {k : Fin d → ℤ}
    (h : CausalLE (z + shift k) x) : k = 0 := by
  by_contra hk
  rw [causalLE_def, sp_shift_add] at h
  have h0 : (z + shift k) 0 = z 0 := by simp
  rw [h0] at h
  have h1 := one_le_norm_shift hk
  have h2 : ‖sp (shift k)‖ ≤ ‖sp x - (sp z + sp (shift k))‖ + ‖sp x - sp P‖ + ‖sp z - sp P‖ := by
    have e : sp (shift k) = -(sp x - (sp z + sp (shift k))) + (sp x - sp P) - (sp z - sp P) := by abel
    conv_lhs => rw [e]
    refine (norm_sub_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
  have h3 := abs_lt.1 hx.2.2
  have h4 := abs_lt.1 hz.2.2
  linarith [hx.2.1, hz.2.1]

/-! ### The profile near the null segment -/

/-- The three states of a point: above the jump, below the jump, undecided. -/
noncomputable def state (w : (Fin (d + 1) → ℝ) → ℝ) (a b : ℝ) (x : Fin (d + 1) → ℝ) : ℝ := by
  classical
  exact if b ≤ liminf w (𝓝 x) then b else if limsup w (𝓝 x) ≤ a then a else (a + b) / 2

lemma le_state {w : (Fin (d + 1) → ℝ) → ℝ} {a b : ℝ} (hab : a < b) {x : Fin (d + 1) → ℝ} :
    b ≤ state w a b x ↔ b ≤ liminf w (𝓝 x) := by
  unfold state
  split_ifs with h h' <;> simp only [h, iff_true, iff_false, le_refl, not_le] <;> linarith

lemma state_le {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) {a b : ℝ} (hab : a < b)
    {x : Fin (d + 1) → ℝ} : state w a b x ≤ a ↔ limsup w (𝓝 x) ≤ a := by
  have h1 : liminf w (𝓝 x) ≤ limsup w (𝓝 x) := liminf_le_limsup (bddU hw x) (bddL hw x)
  unfold state
  split_ifs with h h'
  · constructor <;> intro <;> linarith
  · simp [h']
  · simp only [h', iff_false, not_le]; linarith

lemma chron_between {x y : Fin (d + 1) → ℝ} (h : ChronLT x y) : ∃ z, ChronLT x z ∧ ChronLT z y :=
  (((frequently_chron_future x).and_eventually ((isOpen_chron_past y).mem_nhds h))).exists

lemma limsup_le_liminf {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) {x y : Fin (d + 1) → ℝ}
    (h : ChronLT x y) : limsup w (𝓝 x) ≤ liminf w (𝓝 y) := by
  obtain ⟨z, h1, h2⟩ := chron_between h
  exact (limsup_le_of_chron hw h1).trans (le_liminf_of_chron hw h2)

/-- The limits of a periodic function are periodic. -/
lemma limits_shift {w : (Fin (d + 1) → ℝ) → ℝ} (hw : PeriodicSpace w) (x : Fin (d + 1) → ℝ)
    (k : Fin d → ℤ) : liminf w (𝓝 (x + shift k)) = liminf w (𝓝 x) ∧
      limsup w (𝓝 (x + shift k)) = limsup w (𝓝 x) := by
  have h1 : 𝓝 (x + shift k) = map (fun y => y + shift k) (𝓝 x) :=
    ((Homeomorph.addRight (shift k)).map_nhds_eq x).symm
  have h2 : w ∘ (fun y => y + shift k) = w := funext fun y => hw y k
  rw [h1]
  constructor
  · change liminf (w ∘ (fun y => y + shift k)) (𝓝 x) = _
    rw [h2]
  · change limsup (w ∘ (fun y => y + shift k)) (𝓝 x) = _
    rw [h2]

/-! ### The boxes -/

section boxes
variable {k : ℕ} {ρ w : (Fin (k + 1 + 1) → ℝ) → ℝ} {m M : ℝ}

set_option maxHeartbeats 1000000 in
/-- The boxes of `RanksNo` around a null segment of jump points, in the quotient. -/
theorem exists_boxes_toric (hb : HasBounds ρ m M) (hw : IsGlobal w) (hwp : PeriodicSpace w)
    {P : Fin (k + 1 + 1) → ℝ} (hP : P ∈ openSlab (k + 1)) {e : EuclideanSpace ℝ (Fin (k + 1))}
    (he : ‖e‖ = 1) {a b ℓ : ℝ} (hab : a < b) (hℓ : 0 < ℓ)
    (hseg : ∀ s ∈ Ioo (-ℓ) ℓ, liminf w (𝓝 (P + s • nullVec e)) ≤ a ∧
      b ≤ limsup w (𝓝 (P + s • nullVec e)))
    {τ : (Fin (k + 1 + 1) → ℝ) → ℝ}
    (hτ : ∀ x ∈ openSlab (k + 1), liminf w (𝓝 x) ≤ τ x ∧ τ x ≤ limsup w (𝓝 x))
    {K : Set (Fin (k + 1 + 1) → ℝ)} (hK : PerSet K) (hKP : K ∈ 𝓝 P) :
    ∃ c > 0, ∃ C : ℝ, ∃ B B' T : ℕ → Set (Toric (k + 1)), ∀ᶠ N in atTop,
      Boxes (E := Toric (k + 1)) (mass ρ) τ K a b c C N (B N) (B' N) (T N) := by
  obtain ⟨Φ, -, hle, hchron, hnull⟩ := exists_chart he
  obtain ⟨cΦ, hc0, hct, hvol⟩ := chart_volume Φ
  -- the chart centred at `P`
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
  -- the uniform probability on the window
  set W := window P with hW
  have hWc : IsCompact W := isCompact_window P
  have hWm : MeasurableSet W := hWc.measurableSet
  have hWm' : MeasurableSet (F ⁻¹' W) := F.continuous.measurable hWm
  set V := volume (F ⁻¹' W) with hV
  have hV0 : V ≠ 0 := by
    rw [hV, hFvol]
    exact mul_ne_zero hc0 (Measure.measure_pos_of_mem_nhds volume
      (mem_of_superset (nbh_mem hP) (nbh_subset_window P))).ne'
  have hVt : V ≠ ⊤ := by rw [hV, hFvol]; exact ENNReal.mul_ne_top hct hWc.measure_lt_top.ne
  set ν : Measure (Mink k) := V⁻¹ • volume.restrict (F ⁻¹' W) with hν
  have hνA : ∀ A, MeasurableSet A → ν A = V⁻¹ * volume (A ∩ F ⁻¹' W) := fun A hA => by
    rw [hν, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  have hνp : IsProbabilityMeasure ν := ⟨by
    rw [hνA _ MeasurableSet.univ, univ_inter]; exact ENNReal.inv_mul_cancel hV0 hVt⟩
  have hVi0 : V⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hVt
  have hVit : V⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hV0
  have hVi : ENNReal.ofReal (V⁻¹).toReal = V⁻¹ := ENNReal.ofReal_toReal hVit
  -- the profile jumps along the null segment
  have hjump : JumpsAlong (state w a b ∘ F) a b (-(2 * ℓ)) (2 * ℓ) := by
    intro s h1 h2
    have hs := hseg (s / 2) ⟨by linarith, by linarith⟩
    rw [← hFnull] at hs
    exact ⟨fun y hy => (state_le hw hab).2 ((limsup_le_liminf hw ((hFchron _ _).1 hy)).trans hs.1),
      fun x hx => (le_state hab).2 (hs.2.trans (limsup_le_liminf hw ((hFchron _ _).1 hx)))⟩
  have hR : ∃ R, F ⁻¹' W ⊆ {x | ‖x‖ ≤ R} := by
    have h1 : IsCompact (F ⁻¹' W) := F.isCompact_preimage.2 hWc
    obtain ⟨R, hR⟩ := h1.isBounded.exists_norm_le
    exact ⟨R, hR⟩
  obtain ⟨R, hR⟩ := hR
  have hU : ∀ S ∈ 𝓝 P, F ⁻¹' S ∈ 𝓝 (null 0 : Mink k) := fun S hS =>
    F.continuous.continuousAt.preimage_mem_nhds (by rwa [hF0])
  obtain ⟨c, hc, C, B, B', T, hbox⟩ := exists_boxes (μ := ν) (τ := state w a b ∘ F)
    (K := F ⁻¹' (K ∩ nbh P)) (O := F ⁻¹' W) (m := (V⁻¹).toReal) (M := (V⁻¹).toReal) (R := R)
    (s₀ := 0) (by linarith : -(2 * ℓ) < 0) (by linarith) hjump (hU _ (inter_mem hKP (nbh_mem hP)))
    (hU _ (mem_of_superset (nbh_mem hP) (nbh_subset_window P)))
    (ENNReal.toReal_pos hVi0 hVit)
    (fun A hA hAm => by rw [hVi, hνA A hAm, inter_eq_left.2 hA])
    ENNReal.toReal_nonneg
    (fun A hAm => by rw [hVi, hνA A hAm]; exact mul_le_mul' le_rfl (measure_mono inter_subset_left))
    (by
      rw [hνA _ (measurableSet_lt measurable_const measurable_norm)]
      have : {x : Mink k | R < ‖x‖} ∩ F ⁻¹' W = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h1 h2 => absurd (hR h2) (not_le.2 h1)
      rw [this, measure_empty, mul_zero])
  -- the masses
  have hM0 : 0 ≤ M := (hb.pos.trans_le hb.le).le
  have hprob := hb.isProbabilityMeasure
  have hms : ∀ A : Set (Mink k), MeasurableSet A → MeasurableSet (F.symm ⁻¹' A) := fun A hA =>
    F.symm.continuous.measurable hA
  have hpre : ∀ A : Set (Mink k), F ⁻¹' (F.symm ⁻¹' A) = A := fun A => by ext x; simp
  have hvolA : ∀ A : Set (Mink k), volume (F.symm ⁻¹' A) = cΦ⁻¹ * volume A := fun A => by
    have h := hFvol (F.symm ⁻¹' A)
    rw [hpre] at h
    rw [h, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
  have hνV : ∀ A, MeasurableSet A → volume (A ∩ F ⁻¹' W) = V * ν A := fun A hA => by
    rw [hνA A hA, ← mul_assoc, ENNReal.mul_inv_cancel hV0 hVt, one_mul]
  have hcV0 : cΦ⁻¹ * V ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.2 hct) hV0
  have hcVt : cΦ⁻¹ * V ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc0) hVt
  set D := (cΦ⁻¹ * V).toReal with hD
  have hD0 : 0 < D := ENNReal.toReal_pos hcV0 hcVt
  let S : Set (Mink k) → Set (Toric (k + 1)) := fun A => per (F.symm ⁻¹' A)
  have hlow : ∀ A, MeasurableSet A → A ⊆ F ⁻¹' nbh P → m * D * ν.real A ≤ (mass ρ).real (S A) := by
    intro A hA hAn
    have hsub : F.symm ⁻¹' A ⊆ nbh P := fun x hx => by simpa using hAn hx
    have h1 := le_mass_per hb (hms A hA) (hsub.trans fun x hx => openSlab_subset hx.1)
      (inj_of_near fun z hz => (hsub hz).2.1.trans (by norm_num))
    rw [hvolA, ← inter_eq_left.2 (hAn.trans (preimage_mono (nbh_subset_window P))), hνV A hA,
      inter_eq_left.2 (hAn.trans (preimage_mono (nbh_subset_window P)))] at h1
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rw [← mul_assoc cΦ⁻¹, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.pos.le,
      ← mul_assoc] at h2
    exact h2
  refine ⟨m * D * c, mul_pos (mul_pos hb.pos hD0) hc, M * D * C, fun N => S (B N), fun N => S (B' N),
    fun N => S (T N ∩ F ⁻¹' W) ∪ (slab (k + 1))ᶜ, ?_⟩
  filter_upwards [hbox] with N h
  have hnB : ∀ x ∈ F.symm ⁻¹' (B N), x ∈ K ∧ x ∈ nbh P := fun x hx => by simpa using h.subB hx
  have hnB' : ∀ x ∈ F.symm ⁻¹' (B' N), x ∈ K ∧ x ∈ nbh P := fun x hx => by simpa using h.subB' hx
  have hslab : MeasurableSet (slab (k + 1)) := by
    exact (measurable_pi_apply 0) measurableSet_Icc
  have hCLE : ∀ x y, CausalLE x y ↔ F.symm x ≤ F.symm y := fun x y => by rw [hFle]; simp
  have hopen : ∀ (x : Fin (k + 1 + 1) → ℝ) (j : Fin (k + 1) → ℤ), x + shift j ∈ openSlab (k + 1) →
      x ∈ openSlab (k + 1) := fun x j hx => by
    have : (x + shift j) 0 ∈ Ioo (0 : ℝ) 1 := hx
    rw [show (x + shift j) 0 = x 0 by simp] at this
    exact this
  refine
    { measB := measurableSet_per (hms _ h.measB)
      measB' := measurableSet_per (hms _ h.measB')
      measT := (measurableSet_per (hms _ (h.measT.inter hWm'))).union hslab.compl
      disj := ?_
      subB := ?_
      subB' := ?_
      high := ?_
      low := ?_
      not_lt := ?_
      past := ?_
      massB := ?_
      massB' := ?_
      massS := ?_ }
  · rw [Set.disjoint_left]
    rintro (x : Fin (k + 1 + 1) → ℝ) ⟨j, hj⟩ ⟨j', hj'⟩
    have h1 := inj_of_near (S := nbh P) (P := P) (fun z hz => hz.2.1.trans (by norm_num)) _
      (hnB _ hj).2 (-j + j') (by
        rw [shift_add, shift_neg, ← add_assoc, add_neg_cancel_right]; exact (hnB' _ hj').2)
    have h2 : j' = j := by rw [neg_add_eq_zero] at h1; exact h1.symm
    rw [h2] at hj'
    exact Set.disjoint_left.1 h.disj hj hj'
  · rintro (x : Fin (k + 1 + 1) → ℝ) ⟨j, hj⟩; exact (hK x j).1 (hnB _ hj).1
  · rintro (x : Fin (k + 1 + 1) → ℝ) ⟨j, hj⟩; exact (hK x j).1 (hnB' _ hj).1
  · rintro (x : Fin (k + 1 + 1) → ℝ) ⟨j, hj⟩
    have h1 := h.high _ hj
    rw [Function.comp_apply, Homeomorph.apply_symm_apply, le_state hab, (limits_shift hwp x j).1] at h1
    exact h1.trans (hτ x (hopen x j (hnB _ hj).2.1)).1
  · rintro (x : Fin (k + 1 + 1) → ℝ) ⟨j, hj⟩
    have h1 := h.low _ hj
    rw [Function.comp_apply, Homeomorph.apply_symm_apply, state_le hw hab, (limits_shift hwp x j).2] at h1
    exact (hτ x (hopen x j (hnB' _ hj).2.1)).2.trans h1
  · rintro (x : Fin (k + 1 + 1) → ℝ) ⟨j, hj⟩ (z : Fin (k + 1 + 1) → ℝ) ⟨j', hj'⟩ hlt
    replace hlt : ToricLE z x ∧ ¬ ToricLE x z := hlt
    obtain ⟨h1, h2⟩ := hlt
    have h3 : ToricLE (z + shift j') (x + shift j) :=
      toricLE_trans (toricLE_shift_right z j') (toricLE_trans h1 (toricLE_shift_left x j))
    obtain ⟨i, hi⟩ := h3
    have hi0 := shift_eq_zero_of_nbh (hnB _ hj).2 (hnB' _ hj').2 hi
    rw [hi0, shift_zero', add_zero] at hi
    refine h.not_lt _ hj _ hj' (lt_of_le_not_ge ((hCLE _ _).1 hi) fun h4 => h2 ?_)
    exact toricLE_trans (toricLE_shift_left x j)
      (toricLE_trans (toricLE_of_causalLE ((hCLE _ _).2 h4)) (toricLE_shift_right z j'))
  · rintro (x : Fin (k + 1 + 1) → ℝ) ⟨j, hj⟩ (z : Fin (k + 1 + 1) → ℝ) ⟨j', hj'⟩
      (y : Fin (k + 1 + 1) → ℝ) hlt hyT
    replace hlt : ToricLE y x ∧ ¬ ToricLE x y := hlt
    obtain ⟨h1, h2⟩ := hlt
    have hy1 : y ∉ per (F.symm ⁻¹' (T N ∩ F ⁻¹' W)) := fun h3 => hyT (Or.inl h3)
    have hy2 : y ∈ slab (k + 1) := by by_contra h3; exact hyT (Or.inr h3)
    obtain ⟨i, hi⟩ := toricLE_trans h1 (toricLE_shift_left x j)
    have hys : y + shift i ∈ slab (k + 1) := by
      change (y + shift i) 0 ∈ Icc (0 : ℝ) 1
      rw [show (y + shift i) 0 = y 0 by simp]; exact hy2
    have hyW := past_mem_window (hnB _ hj).2 hys hi
    have hyT' : F.symm (y + shift i) ∉ T N := fun h3 => hy1 ⟨i, h3, by simpa using hyW⟩
    have hlt' : F.symm (y + shift i) < F.symm (x + shift j) :=
      lt_of_le_not_ge ((hCLE _ _).1 hi) fun h4 => h2 (toricLE_trans (toricLE_shift_left x j)
        (toricLE_trans (toricLE_of_causalLE ((hCLE _ _).2 h4)) (toricLE_shift_right y i)))
    have h5 := h.past _ hj _ hj' _ hlt' hyT'
    change ToricLE y z ∧ ¬ ToricLE z y
    refine ⟨toricLE_trans (toricLE_shift_left y i)
      (toricLE_trans (toricLE_of_causalLE ((hCLE _ _).2 h5.le)) (toricLE_shift_right z j')), fun h6 => ?_⟩
    obtain ⟨n, hn⟩ := toricLE_trans (toricLE_shift_right z j') (toricLE_trans h6 (toricLE_shift_left y i))
    have h7 := eq_of_causalLE ((hCLE _ _).2 h5.le) hn
    rw [h7] at h5
    exact lt_irrefl _ h5
  · calc m * D * c / N = m * D * (c / N) := by ring
      _ ≤ m * D * ν.real (B N) := mul_le_mul_of_nonneg_left h.massB (mul_pos hb.pos hD0).le
      _ ≤ _ := hlow _ h.measB fun x hx => (h.subB hx).2
  · calc m * D * c / N = m * D * (c / N) := by ring
      _ ≤ m * D * ν.real (B' N) := mul_le_mul_of_nonneg_left h.massB' (mul_pos hb.pos hD0).le
      _ ≤ _ := hlow _ h.measB' fun x hx => (h.subB' hx).2
  · set A := B N ∪ B' N ∪ T N with hA
    have hAm : MeasurableSet A := (h.measB.union h.measB').union h.measT
    have hsl0 : mass ρ (slab (k + 1))ᶜ = 0 := by
      refine (mass_ac ρ) ?_
      rw [Measure.restrict_apply hslab.compl]
      have : (slab (k + 1))ᶜ ∩ box (k + 1) = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun h1 h2 => h1 ⟨h2.1 0, h2.2 0⟩
      rw [this, measure_empty]
    have hsub : S (B N) ∪ S (B' N) ∪ (S (T N ∩ F ⁻¹' W) ∪ (slab (k + 1))ᶜ) ⊆
        S (A ∩ F ⁻¹' W) ∪ (slab (k + 1))ᶜ := by
      have hBW : ∀ x ∈ F.symm ⁻¹' B N, x ∈ W := fun x hx => nbh_subset_window P (hnB x hx).2
      have hBW' : ∀ x ∈ F.symm ⁻¹' B' N, x ∈ W := fun x hx => nbh_subset_window P (hnB' x hx).2
      rintro (x : Fin (k + 1 + 1) → ℝ) ((⟨j, hj⟩ | ⟨j, hj⟩) | (⟨j, hj⟩ | hx))
      · exact Or.inl ⟨j, Or.inl (Or.inl hj), by simpa using hBW _ hj⟩
      · exact Or.inl ⟨j, Or.inl (Or.inr hj), by simpa using hBW' _ hj⟩
      · exact Or.inl ⟨j, Or.inr hj.1, hj.2⟩
      · exact Or.inr hx
    have h1 : mass ρ (S (B N) ∪ S (B' N) ∪ (S (T N ∩ F ⁻¹' W) ∪ (slab (k + 1))ᶜ)) ≤
        ENNReal.ofReal M * (cΦ⁻¹ * V * ν A) := by
      have h0 : mass ρ (per (F.symm ⁻¹' (A ∩ F ⁻¹' W)) ∪ (slab (k + 1))ᶜ) ≤
          ENNReal.ofReal M * (cΦ⁻¹ * V * ν A) := by
        refine (measure_union_le _ _).trans ?_
        rw [hsl0, add_zero]
        refine (mass_per_le hb (hms _ (hAm.inter hWm'))).trans ?_
        rw [hvolA, hνV A hAm, mul_assoc cΦ⁻¹]
      exact (measure_mono hsub).trans h0
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hcVt (measure_ne_top ν A))) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at h2
    calc _ ≤ M * (D * ν.real A) := h2
      _ ≤ M * (D * (C / N)) := by have := h.massS; gcongr
      _ = _ := by ring

end boxes

/-! ### The theorem -/

/-- The strict order of the quotient is a measurable relation. -/
lemma measurableSet_toric_lt : MeasurableSet {p : Toric d × Toric d | p.1 < p.2} := by
  have h1 : ∀ j : Fin d → ℤ, MeasurableSet
      {p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) | CausalLE (p.1 + shift j) p.2} := fun j => by
    simp only [causalLE_def]
    exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have h2 : MeasurableSet {p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) | ToricLE p.1 p.2} := by
    simp only [ToricLE, setOf_exists]
    exact MeasurableSet.iUnion h1
  have h3 : MeasurableSet {p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) | ToricLE p.2 p.1} :=
    measurable_swap h2
  exact h2.inter h3.compl

/-- `devProb` is a random variable, for `τ` and `K` measurable: the sets in (a) are events. -/
theorem measurable_devProb_toric {τ : Toric d → ℝ} (hτ : Measurable τ) {K : Set (Toric d)}
    (hK : MeasurableSet K) (η : ℝ) {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → Toric d}
    (hX : ∀ i, Measurable (X i)) (N : ℕ) :
    Measurable fun ω => devProb τ K η (fun i : Fin N => X i ω) :=
  (measurable_devProb hτ hK measurableSet_toric_lt η N).comp (measurable_pi_iff.2 fun i : Fin N => hX i)

/-- An isotone function lies between its lower and its upper limits. -/
lemma IsMaximizer.between {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hu : IsMaximizer ρ u) :
    ∀ x ∈ openSlab d, liminf u (𝓝 x) ≤ u x ∧ u x ≤ limsup u (𝓝 x) := by
  intro x hx
  have hw := isGlobal_ext_of_isotone hu.isotone
  rw [← liminf_congr (ext_eventuallyEq u hx), ← limsup_congr (ext_eventuallyEq u hx),
    ← ext_of_mem u hx]
  exact ⟨liminf_le_of_chron hw fun z hz => hw.isotone _ _ (le_of_lt hz),
    le_limsup_of_chron hw fun z hz => hw.isotone _ _ (le_of_lt hz)⟩

variable {k : ℕ} {ρ u : (Fin (k + 1 + 1) → ℝ) → ℝ} {m M : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Near a jump of the entropic time the ranks do not converge uniformly** (Theorem 16.7), on the
flat slab `[0, 1] × ℝ ^ d / ℤ ^ d` with `d = k + 1 ≥ 1`, so in every space-time dimension `D ≥ 2`.

* `ρ` is a density with `0 < m ≤ ρ ≤ M` almost everywhere (hypothesis (B)), and `mass ρ` its law on
  the fundamental domain.
* `u` is the maximizer of the entropy. Its lower and upper limits at `P` are the two envelopes at `P`,
  and `limsup u (𝓝 P) - liminf u (𝓝 P)` is the jump `j(P) > 0`.
* `τ` is any representative between the two envelopes; `u` itself is one (`IsMaximizer.between`).
* `K` is a neighbourhood of `P` in the quotient. If `K` and `τ` are measurable, the sets in the
  conclusion are events (`measurable_devProb_toric`); the inequalities do not need it.
* `X₀, X₁, …` are independent points of law `mass ρ`, ordered by the causal order of the quotient.
* The conclusion `RanksDeviate` contains (a) and (b) of the article, with the constant `1 - 2η/j(P)`.

Differences from the article: the metric is flat and the sections are the unit torus (the article has
any region with (G)); `η ≥ 0` and `κ` are arbitrary (for `η ≥ j(P)/2` the statement is empty). The
existence of a jump is a hypothesis on `ρ`: for every `D ≥ 5` a density with a jump is given in
`RanksDiscontinuous.lean`, so the statement is not empty; by Theorem 11.1 there is no jump for `D ≤ 4`, which
is not formalized. For the measurability of `devProb` for every such `τ` see `RanksMeasurable.lean`. -/
theorem ranks_not_uniform_of_jump (hb : HasBounds ρ m M) (hu : IsMaximizer ρ u)
    {P : Fin (k + 1 + 1) → ℝ} (hP : P ∈ openSlab (k + 1)) (hj : liminf u (𝓝 P) < limsup u (𝓝 P))
    {τ : Toric (k + 1) → ℝ}
    (hτ : ∀ x ∈ openSlab (k + 1), liminf u (𝓝 x) ≤ τ x ∧ τ x ≤ limsup u (𝓝 x))
    {K : Set (Fin (k + 1 + 1) → ℝ)} (hK : PerSet K) (hKP : K ∈ 𝓝 P) {η : ℝ} (hη : 0 ≤ η)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → Toric (k + 1)} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X Q)
    (hlaw : ∀ i, Q.map (X i) = mass ρ) :
    RanksDeviate Q X τ K η (limsup u (𝓝 P) - liminf u (𝓝 P)) := by
  have hprob : IsProbabilityMeasure (mass ρ) := hb.isProbabilityMeasure
  have hw := isGlobal_ext_of_isotone hu.isotone
  have hwp := periodicSpace_ext hu.periodic
  have heq : ∀ z ∈ openSlab (k + 1), liminf (ext u) (𝓝 z) = liminf u (𝓝 z) ∧
      limsup (ext u) (𝓝 z) = limsup u (𝓝 z) := fun z hz =>
    ⟨liminf_congr (ext_eventuallyEq u hz), limsup_congr (ext_eventuallyEq u hz)⟩
  obtain ⟨e, he, hseg⟩ := jump_along_null_segment hb hu hP hj
  refine ranksDeviate_of_forall hj fun a b h1 hab h2 => ?_
  obtain ⟨ℓ, hℓ, hs⟩ := hseg a b h1 hab h2
  let μ : Measure (Toric (k + 1)) := mass ρ
  have hμ : IsProbabilityMeasure μ := hprob
  refine ranksDeviate_of_boxes (μ := μ) hX hind hlaw hη hab ?_
  refine exists_boxes_toric hb hw hwp hP he hab hℓ (fun s hs' => ?_) (fun x hx => ?_) hK hKP
  · obtain ⟨h3, h4, h5⟩ := hs s hs'
    rw [(heq _ h3).1, (heq _ h3).2]
    exact ⟨h4.le, h5.le⟩
  · rw [(heq _ hx).1, (heq _ hx).2]; exact hτ x hx

/-- The same theorem for the maximizer itself, with the conclusions written out. -/
theorem ranks_not_uniform_of_jump' (hb : HasBounds ρ m M) (hu : IsMaximizer ρ u)
    {P : Fin (k + 1 + 1) → ℝ} (hP : P ∈ openSlab (k + 1)) (hj : liminf u (𝓝 P) < limsup u (𝓝 P))
    {K : Set (Fin (k + 1 + 1) → ℝ)} (hK : PerSet K) (hKP : K ∈ 𝓝 P) {η : ℝ} (hη : 0 ≤ η)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → Toric (k + 1)} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X Q)
    (hlaw : ∀ i, Q.map (X i) = mass ρ) :
    (∀ κ < 1 - 2 * η / (limsup u (𝓝 P) - liminf u (𝓝 P)), ∃ p > 0, ∀ᶠ N : ℕ in atTop,
      p ≤ Q.real {ω | κ ≤ devProb (E := Toric (k + 1)) u K η (fun i : Fin N => X i ω)}) ∧
    (∀ᵐ ω ∂Q, 1 - 2 * η / (limsup u (𝓝 P) - liminf u (𝓝 P)) ≤
      limsup (fun N : ℕ => devProb (E := Toric (k + 1)) u K η (fun i : Fin N => X i ω)) atTop) :=
  ranks_not_uniform_of_jump hb hu hP hj (IsMaximizer.between hu) hK hKP hη hX hind hlaw

end EntropicTime.Ranks
