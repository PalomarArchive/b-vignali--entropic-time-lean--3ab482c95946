module

public import Mathlib
public import EntropicTime.RankDefs

/-!
# Boosts of Minkowski space

For a future timelike covector `p`, a linear map which preserves the causal order and the volume,
and which sends the time axis to the direction `p^♯`. The norms of the map and of its inverse are
bounded uniformly when `p` stays in a compact set of timelike covectors.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace EntropicTime.RankLimit

section Abstract
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The boost with parameters `a = cosh η` and `b`, `‖b‖ = sinh η`, on `ℝ × V`. -/
noncomputable def boostLin (a : ℝ) (b : V) : (ℝ × V) →ₗ[ℝ] ℝ × V where
  toFun v := (a * v.1 - ⟪b, v.2⟫, -(v.1 • b) + v.2 + (⟪b, v.2⟫ / (a + 1)) • b)
  map_add' v w := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; module
  map_smul' c v := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul, RingHom.id_apply]
      module

lemma boostLin_apply (a : ℝ) (b : V) (v : ℝ × V) : boostLin a b v =
    (a * v.1 - ⟪b, v.2⟫, -(v.1 • b) + v.2 + (⟪b, v.2⟫ / (a + 1)) • b) := rfl

variable {a : ℝ} {b : V}

lemma boost_inner (ha : 0 < a) (hab : a ^ 2 - ‖b‖ ^ 2 = 1) (v : ℝ × V) :
    ⟪b, (boostLin a b v).2⟫ = a * ⟪b, v.2⟫ - (a ^ 2 - 1) * v.1 := by
  have h : ‖b‖ ^ 2 = a ^ 2 - 1 := by linarith
  have h1 : a + 1 ≠ 0 := by positivity
  simp only [boostLin_apply, inner_add_right, inner_neg_right, inner_smul_right,
    real_inner_self_eq_norm_sq, h]
  field_simp
  ring

/-- The boost with the opposite velocity is the inverse. -/
lemma boost_neg_apply (ha : 0 < a) (hab : a ^ 2 - ‖b‖ ^ 2 = 1) (v : ℝ × V) :
    boostLin a (-b) (boostLin a b v) = v := by
  have h1 : a + 1 ≠ 0 := by positivity
  have h2 := boost_inner ha hab v
  have h3 : (boostLin a b v).1 = a * v.1 - ⟪b, v.2⟫ := rfl
  rw [boostLin_apply a (-b)]
  simp only [inner_neg_left, h2, h3]
  ext
  · simp only []; ring
  · simp only [boostLin_apply]
    have : v.2 = (0 : ℝ) • b + v.2 := by simp
    conv_rhs => rw [this]
    match_scalars
    · field_simp; ring
    · ring

/-- The quadratic form is preserved. -/
lemma boost_q (ha : 0 < a) (hab : a ^ 2 - ‖b‖ ^ 2 = 1) (v : ℝ × V) : q (boostLin a b v) = q v := by
  have h : ‖b‖ ^ 2 = a ^ 2 - 1 := by linarith
  have h1 : a + 1 ≠ 0 := by positivity
  have h2 : ‖(boostLin a b v).2‖ ^ 2 = ‖v.2‖ ^ 2 +
      2 * (⟪b, v.2⟫ / (a + 1) - v.1) * ⟪b, v.2⟫ + (⟪b, v.2⟫ / (a + 1) - v.1) ^ 2 * (a ^ 2 - 1) := by
    have : (boostLin a b v).2 = v.2 + (⟪b, v.2⟫ / (a + 1) - v.1) • b := by
      rw [boostLin_apply]; module
    rw [this, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, h, Real.norm_eq_abs, sq_abs,
      real_inner_comm]
    ring
  rw [q, h2, q, boostLin_apply]
  field_simp
  ring

omit [InnerProductSpace ℝ V] in
lemma boost_norm_lt (ha : 0 < a) (hab : a ^ 2 - ‖b‖ ^ 2 = 1) : ‖b‖ < a :=
  lt_of_pow_lt_pow_left₀ 2 ha.le (by linarith)

lemma boost_causal_of (ha : 0 < a) (hab : a ^ 2 - ‖b‖ ^ 2 = 1) {v : ℝ × V} (hv : Causal v) :
    Causal (boostLin a b v) := by
  have h1 : 0 ≤ (boostLin a b v).1 := by
    have h2 := real_inner_le_norm b v.2
    have h3 := mul_le_mul (boost_norm_lt ha hab).le hv (norm_nonneg _) ha.le
    rw [boostLin_apply]; simp only []; linarith
  have h4 := hv.q_nonneg
  rw [← boost_q ha hab, q] at h4
  exact (sq_le_sq₀ (norm_nonneg _) h1).1 (by linarith)

/-- The causal order is preserved. -/
lemma boost_causal (ha : 0 < a) (hab : a ^ 2 - ‖b‖ ^ 2 = 1) (v : ℝ × V) :
    Causal (boostLin a b v) ↔ Causal v := by
  refine ⟨fun h => ?_, boost_causal_of ha hab⟩
  have := boost_causal_of (b := -b) ha (by simpa using hab) h
  rwa [boost_neg_apply ha hab] at this

end Abstract

section Coordinates
variable {d : ℕ}

/-- The decomposition into time and space, as a linear equivalence. -/
noncomputable def splitLin (d : ℕ) : Pt d ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin d) where
  toFun := split
  invFun := unsplit
  map_add' v w := by ext <;> simp [split]
  map_smul' c v := split_smul c v
  left_inv v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [split, unsplit]
  right_inv := split_unsplit

lemma unsplit_split (v : Pt d) : unsplit (split v) = v := (splitLin d).left_inv v

/-- The boost in coordinates, as a linear equivalence. -/
noncomputable def boostEquiv {a : ℝ} {b : EuclideanSpace ℝ (Fin d)} (ha : 0 < a)
    (hab : a ^ 2 - ‖b‖ ^ 2 = 1) : Pt d ≃ₗ[ℝ] Pt d where
  toFun v := unsplit (boostLin a b (split v))
  invFun v := unsplit (boostLin a (-b) (split v))
  map_add' v w := by
    rw [show split (v + w) = split v + split w from (splitLin d).map_add v w, map_add]
    exact (splitLin d).symm.map_add _ _
  map_smul' c v := by
    rw [split_smul, map_smul]
    exact (splitLin d).symm.map_smul _ _
  left_inv v := by simp only [split_unsplit, boost_neg_apply ha hab, unsplit_split]
  right_inv v := by
    have := boost_neg_apply (b := -b) ha (by simpa using hab) (split v)
    rw [neg_neg] at this
    simp only [split_unsplit, this, unsplit_split]

variable {a : ℝ} {b : EuclideanSpace ℝ (Fin d)}

lemma boostEquiv_apply (ha : 0 < a) (hab : a ^ 2 - ‖b‖ ^ 2 = 1) (v : Pt d) :
    boostEquiv ha hab v = unsplit (boostLin a b (split v)) := rfl

lemma boostEquiv_symm_apply (ha : 0 < a) (hab : a ^ 2 - ‖b‖ ^ 2 = 1) (v : Pt d) :
    (boostEquiv ha hab).symm v = unsplit (boostLin a (-b) (split v)) := rfl

/-- The reflection of space. -/
noncomputable def boostRefl (d : ℕ) : Pt d →ₗ[ℝ] Pt d where
  toFun v := unsplit ((split v).1, -(split v).2)
  map_add' v w := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [split, unsplit]
    ring
  map_smul' c v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [split, unsplit]

lemma boostRefl_apply (v : Pt d) : boostRefl d v = unsplit ((split v).1, -(split v).2) := rfl

lemma boostRefl_comp : boostRefl d ∘ₗ boostRefl d = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  simp [boostRefl_apply, split_unsplit, unsplit_split]

/-- The volume is preserved: the inverse is conjugate to the map by the reflection of space. -/
lemma boost_abs_det (ha : 0 < a) (hab : a ^ 2 - ‖b‖ ^ 2 = 1) :
    |LinearMap.det (boostEquiv ha hab : Pt d →ₗ[ℝ] Pt d)| = 1 := by
  have h1 : ((boostEquiv ha hab).symm : Pt d →ₗ[ℝ] Pt d) =
      boostRefl d ∘ₗ (boostEquiv ha hab : Pt d →ₗ[ℝ] Pt d) ∘ₗ boostRefl d := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, boostEquiv_symm_apply, boostEquiv_apply,
      boostRefl_apply, split_unsplit, boostLin_apply]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [inner_neg_left, inner_neg_right]
    · simp only [inner_neg_left, inner_neg_right]
      module
  have h2 : LinearMap.det (boostRefl d) * LinearMap.det (boostRefl d) = 1 := by
    rw [← LinearMap.det_comp, boostRefl_comp, LinearMap.det_id]
  have h3 := LinearEquiv.det_mul_det_symm (boostEquiv ha hab)
  rw [h1, LinearMap.det_comp, LinearMap.det_comp] at h3
  set D := LinearMap.det (boostEquiv ha hab : Pt d →ₗ[ℝ] Pt d)
  have h4 : D ^ 2 = 1 := by
    calc D ^ 2 = D ^ 2 * (LinearMap.det (boostRefl d) * LinearMap.det (boostRefl d)) := by
          rw [h2, mul_one]
      _ = _ := by rw [← h3]; ring
  exact (sq_eq_sq₀ (abs_nonneg D) zero_le_one).1 (by rw [sq_abs, h4, one_pow])

lemma boost_split_norm_le (v : Pt d) : ‖(split v).2‖ ≤ (d + 1) * ‖v‖ := by
  have h1 : ‖(split v).2‖ ^ 2 ≤ d * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_card_nsmul _ _ (‖v‖ ^ 2) fun i _ => ?_).trans_eq (by simp)
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i.succ) 2
  refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

lemma boost_norm_unsplit_le {Y : ℝ × EuclideanSpace ℝ (Fin d)} {c : ℝ} (h1 : |Y.1| ≤ c)
    (h2 : ‖Y.2‖ ≤ c) : ‖unsplit Y‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans h1)).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [unsplit] using h1
  · simpa [unsplit] using (PiLp.norm_apply_le Y.2 j).trans h2

lemma boost_bound (hab : a ^ 2 - ‖b‖ ^ 2 = 1) (ha : 0 < a) {L : ℝ} (hL : a ≤ L) (v : Pt d) :
    ‖unsplit (boostLin a b (split v))‖ ≤ (2 * L + 1 + L ^ 2) * (d + 1) * ‖v‖ := by
  have hb : ‖b‖ ≤ L := (boost_norm_lt ha hab).le.trans hL
  have hL0 : 0 < L := ha.trans_le hL
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set n := (d + 1) * ‖v‖ with hn
  have h0 : |(split v).1| ≤ n := by
    refine (norm_le_pi_norm v 0).trans ?_
    nlinarith [norm_nonneg v]
  have h1 : ‖(split v).2‖ ≤ n := boost_split_norm_le v
  have hn0 : 0 ≤ n := (abs_nonneg _).trans h0
  have h2 : |⟪b, (split v).2⟫| ≤ L * n :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hb h1 (norm_nonneg _) hL0.le)
  rw [mul_assoc, ← hn]
  refine boost_norm_unsplit_le ?_ ?_
  · rw [boostLin_apply]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos ha]
    have := mul_le_mul hL h0 (abs_nonneg _) hL0.le
    nlinarith [mul_nonneg (sq_nonneg L) hn0]
  · rw [boostLin_apply]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (show 0 < a + 1 by linarith)]
    have h3 : |(split v).1| * ‖b‖ ≤ n * L := mul_le_mul h0 hb (norm_nonneg _) hn0
    have h4 : |⟪b, (split v).2⟫| / (a + 1) ≤ L * n :=
      (div_le_self (abs_nonneg _) (by linarith)).trans h2
    have h5 := mul_le_mul h4 hb (norm_nonneg _) (by positivity)
    nlinarith

/-- **Boosts.** With a bound that is uniform on the compact sets of timelike covectors. -/
theorem exists_boost (d : ℕ) {m M : ℝ} (hm : 0 < m) : ∃ C : ℝ,
    ∀ p : ℝ × EuclideanSpace ℝ (Fin d), Timelike p → m ≤ q p → p.1 ≤ M →
    ∃ φ : Pt d ≃L[ℝ] Pt d, (∀ v, Causal (split (φ v)) ↔ Causal (split v)) ∧
      (∀ v, pair p (split (φ v)) = len p * v 0) ∧ φ (Pi.single 0 1) = unsplit (len p • A p) ∧
      (∀ S, volume (φ '' S) = volume S) ∧ (∀ v, ‖φ v‖ ≤ C * ‖v‖) ∧ ∀ v, ‖φ.symm v‖ ≤ C * ‖v‖ := by
  set L := M / √m with hLdef
  refine ⟨(2 * L + 1 + L ^ 2) * (d + 1), fun p hp hmp hpM => ?_⟩
  have hl := len_pos hp
  have hl2 : len p ^ 2 = q p := Real.sq_sqrt hp.q_pos.le
  have ha : 0 < p.1 / len p := div_pos hp.fst_pos hl
  have hab : (p.1 / len p) ^ 2 - ‖(len p)⁻¹ • p.2‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl)]
    field_simp
    rw [hl2, q]
  have haL : p.1 / len p ≤ L :=
    div_le_div₀ (hp.fst_pos.le.trans hpM) hpM (Real.sqrt_pos.2 hm) (Real.sqrt_le_sqrt hmp)
  have hsp : p.2 = len p • ((len p)⁻¹ • p.2) := by rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  refine ⟨(boostEquiv ha hab).toContinuousLinearEquiv, fun v => ?_, fun v => ?_, ?_, fun S => ?_,
    fun v => boost_bound hab ha haL v,
    fun v => boost_bound (b := -((len p)⁻¹ • p.2)) (by simpa using hab) ha haL v⟩
  · change Causal (split (boostEquiv ha hab v)) ↔ _
    rw [boostEquiv_apply, split_unsplit, boost_causal ha hab]
  · change pair p (split (boostEquiv ha hab v)) = _
    rw [boostEquiv_apply, split_unsplit, pair]
    nth_rewrite 2 [hsp]
    rw [inner_smul_left, boost_inner ha hab, boostLin_apply]
    simp only [split, conj_trivial]
    field_simp
    ring
  · change boostEquiv ha hab _ = _
    rw [boostEquiv_apply]
    congr 1
    have h1 : split (Pi.single 0 1 : Pt d) = (1, 0) := by ext <;> simp [split]
    rw [h1, boostLin_apply, A, ← hl2]
    ext i
    · simp [sharp]; field_simp
    · simp [sharp]; field_simp
  · have h := Measure.addHaar_image_linearMap (volume : Measure (Pt d))
      (boostEquiv ha hab : Pt d →ₗ[ℝ] Pt d) S
    rw [boost_abs_det ha hab, ENNReal.ofReal_one, one_mul] at h
    exact h

end Coordinates

end EntropicTime.RankLimit
