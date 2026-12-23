module

public import Mathlib
public import EntropicTime.ThresholdBij

/-!
# The function is isotone, and its periodic extension
-/

@[expose] public section

open Real Set Filter Topology SmoothFlow
open scoped ContDiff

namespace EntropicTime.Threshold
variable {k : ℕ}

lemma causalLE_iff (x y : Sp k) : CausalLE x y ↔ ‖(split (y - x)).2‖ ≤ y 0 - x 0 := by
  unfold CausalLE Causal; simp [split]

lemma causal_coord {x y : Sp k} (h : CausalLE x y) (i : Fin (k + 1)) :
    |y i.succ - x i.succ| ≤ y 0 - x 0 := by
  rw [causalLE_iff] at h
  exact (PiLp.norm_apply_le (split (y - x)).2 i).trans h

namespace Prof
variable (P : Prof k)

lemma fp_ge {u v s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) : u + v ≤ P.fp u v s := by
  have hA := P.A_nonneg u v s
  rcases hs.eq_or_lt with h | h
  · subst h; simp [fp, S]; linarith
  · have h1 := P.hβ_mem (al v s)
    have h2 := P.eh_mem (t := P.ta v s) (P.y_nonneg (u := u) hv h) (P.p0_mem u v s)
    have hS := S_pos hv h
    have e := P.y_mul_S (u := u) hv h
    have a1 := mul_le_mul_of_nonneg_left h2.2.2 hS.le
    have a2 := mul_nonneg hS.le h2.1
    unfold fp
    nlinarith [mul_nonneg h1.1 a2]

/-- Near the axis, above the null hyperplane. -/
lemma G_axis {x : Sp k} (hv : 0 < VV x) (h : P.Λ * ZZ x < VV x ^ 2) :
    P.G x = UU x + VV x + P.A 0 0 0 (UU x) (VV x) (ZZ x) / 8 := by
  rw [P.G_pos hv]
  rcases (ZZ_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]; simp [fp, S]
  · have : P.Λ ≤ al (VV x) (ZZ x) := by unfold al; rw [le_div_iff₀ h0]; exact h.le
    unfold fp; rw [(P.hβ_one _ this).1]; ring

/-- `G` is differentiable for `v > 0`, axis included, with a causal differential. -/
lemma G_diff_pos {x : Sp k} (hv : 0 < VV x) :
    DifferentiableAt ℝ P.G x ∧ Causal (comps (fderiv ℝ P.G x)) := by
  rcases (ZZ_nonneg x).eq_or_lt with h0 | h0
  swap
  · exact ⟨(P.contDiffAt_G h0).differentiableAt (by simp), (P.timelike_G h0).causal⟩
  have hs : DifferentiableAt ℝ (un fun u v s => u + v + P.A 0 0 0 u v s / 8) (tri x) := by
    have h1 := fun i t => (P.ha_smooth i).differentiable (by simp) t
    have hA : DifferentiableAt ℝ (un (P.A 0 0 0)) (tri x) := by
      unfold un A
      exact (((((h1 0 _).comp (tri x) differentiableAt_fst).const_mul P.ε).mul
        ((h1 0 _).comp (tri x) differentiableAt_snd.fst))).mul
          ((h1 0 _).comp (tri x) differentiableAt_snd.snd)
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p.1 + p.2.1) (tri x) :=
      differentiableAt_fst.fun_add differentiableAt_snd.fst
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => un (P.A 0 0 0) p * 8⁻¹) (tri x) :=
      hA.mul_const _
    simp only [← div_eq_mul_inv] at h3
    exact h2.fun_add h3
  have hd := hasFDerivAt_tri (x := x) (hasFDerivAt_un hs
    (((hasDerivAt_id (UU x)).add_const (VV x)).fun_add ((dA_u P (u := UU x) (v := VV x) (s := ZZ x)
      0 0 0).div_const 8))
    (((hasDerivAt_id (VV x)).const_add (UU x)).fun_add ((dA_v P (u := UU x) (v := VV x) (s := ZZ x)
      0 0 0).div_const 8))
    (((dA_s P (u := UU x) (v := VV x) (s := ZZ x) 0 0 0).div_const 8).const_add (UU x + VV x)))
  have he : P.G =ᶠ[𝓝 x] fun x => UU x + VV x + P.A 0 0 0 (UU x) (VV x) (ZZ x) / 8 := by
    have c1 := (contDiff_VV.continuous.tendsto x).eventually (lt_mem_nhds hv)
    have c2 : ∀ᶠ z : Sp k in 𝓝 x, P.Λ * ZZ z < VV z ^ 2 := by
      refine ((contDiff_ZZ.continuous.const_mul P.Λ).tendsto x).eventually_lt
        ((contDiff_VV.continuous.pow 2).tendsto x) ?_
      rw [← h0]; simp; positivity
    filter_upwards [c1, c2] with z h1 h2 using P.G_axis h1 h2
  have hd' := hd.congr_of_eventuallyEq he
  refine ⟨hd'.differentiableAt, ?_⟩
  rw [hd'.fderiv]
  have a1 := abs_le.1 (P.A_small (i := 1) (j := 0) (l := 0) (by norm_num) (by norm_num) (by norm_num)
    (UU x) (VV x) (ZZ x))
  have a2 := abs_le.1 (P.A_small (i := 0) (j := 1) (l := 0) (by norm_num) (by norm_num) (by norm_num)
    (UU x) (VV x) (ZZ x))
  simp only [zero_add]
  refine (timelike_cov ?_ ?_).causal
  · linarith
  · refine lt_of_eq_of_lt (b := 0) (mul_eq_zero_of_right _ h0.symm) ?_
    exact mul_pos (by linarith) (by linarith)

lemma G_mono_pos {x y : Sp k} (hx : 0 < VV x) (hy : 0 < VV y) (h : CausalLE x y) : P.G x ≤ P.G y := by
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, 0 < VV (x + t • (y - x)) := fun t ht => by
    have : VV (x + t • (y - x)) = (1 - t) * VV x + t * VV y := by simp [VV]; ring
    rw [this]
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using hx
    · have := mul_pos h0 hy; have := mul_nonneg (sub_nonneg.2 ht.2) hx.le; linarith
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => P.G (x + t • (y - x)))
      (fderiv ℝ P.G (x + t • (y - x)) (y - x)) t := fun t ht => by
    have h1 := (((hasDerivAt_id t).smul_const (y - x)).const_add x)
    exact (P.G_diff_pos (hv t ht)).1.hasFDerivAt.comp_hasDerivAt t
      (h1.congr_deriv (one_smul ℝ _))
  have hm : MonotoneOn (fun t : ℝ => P.G (x + t • (y - x))) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hd t ht').deriv, apply_eq_pair]
    exact pair_nonneg (P.G_diff_pos (hv t ht')).2 h
  have := hm (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) zero_le_one
  simpa using this

lemma causal_refl {x y : Sp k} (h : CausalLE x y) : CausalLE (refl y) (refl x) := by
  rw [causalLE_iff] at *
  rw [refl_zero, refl_zero]
  have : ‖(split (refl x - refl y)).2‖ = ‖(split (y - x)).2‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (split (refl x - refl y)).2 i = -(sg i.succ * (split (y - x)).2 i) := by
      simp [split, refl]; ring
    rw [this, norm_neg, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, sg_abs, one_mul]
  rw [this]; linarith

/-- **`G` is isotone.** -/
theorem G_mono {x y : Sp k} (h : CausalLE x y) : P.G x ≤ P.G y := by
  have h1 := abs_le.1 (causal_coord h 0)
  have h0 : 0 ≤ y 0 - x 0 := (abs_nonneg _).trans (causal_coord h 0)
  rw [Fin.succ_zero_eq_one] at h1
  have hV : VV x ≤ VV y := by unfold VV; linarith
  have key1 : ∀ z : Sp k, 0 ≤ VV z → 2 * z 0 - 1 ≤ P.G z := fun z hz => by
    rw [← uv_eq]
    rcases hz.eq_or_lt with e | e
    · rw [P.G_zero e.symm]
    · rw [P.G_pos e]; exact P.fp_ge e (ZZ_nonneg z)
  have key2 : ∀ z : Sp k, VV z ≤ 0 → P.G z ≤ 2 * z 0 - 1 := fun z hz => by
    have := key1 (refl z) (by rw [VV_refl]; linarith)
    rw [P.G_refl, refl_zero] at this; linarith
  by_cases hx : 0 < VV x
  · exact P.G_mono_pos hx (hx.trans_le hV) h
  push Not at hx
  by_cases hy : VV y < 0
  · have := P.G_mono_pos (x := refl y) (y := refl x) (by rw [VV_refl]; linarith)
      (by rw [VV_refl]; linarith) (causal_refl h)
    rw [P.G_refl, P.G_refl] at this; linarith
  push Not at hy
  linarith [key1 y hy, key2 x hx]

lemma G_abs {x : Sp k} (hx : x ∈ slab (k + 1)) : |P.G x| ≤ 1 := by
  have h0 : x 0 ∈ Icc (0 : ℝ) 1 := hx
  by_cases h : x ∈ Ext k
  · rw [P.G_ext h, uv_eq]; exact abs_le.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩
  · unfold Ext at h
    simp only [mem_ofPred_eq, not_or, not_lt] at h
    have h1 := abs_le.1 h.1; have h2 := abs_le.1 h.2.1
    have h3 := abs_le.1 (P.G_close x)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The periodic extension -/

/-- The representative of `x` in the fundamental domain. -/
noncomputable def fr (x : Sp k) : Sp k := Fin.cons (x 0) fun i => Int.fract (x i.succ)
@[simp] lemma fr_zero (x : Sp k) : fr x 0 = x 0 := rfl
@[simp] lemma fr_succ (x : Sp k) (i : Fin (k + 1)) : fr x i.succ = Int.fract (x i.succ) := by simp [fr]

lemma fr_eq {x : Sp k} (h : ∀ i : Fin (k + 1), x i.succ ∈ Ico (0 : ℝ) 1) : fr x = x := by
  funext i
  refine Fin.cases (by simp) (fun i => ?_) i
  rw [fr_succ, Int.fract_eq_self.2 (h i)]

lemma fr_add (x : Sp k) (n : Fin (k + 1) → ℤ) : fr (x + shift n) = fr x := by
  funext i
  refine Fin.cases (by simp [shift]) (fun i => ?_) i
  rw [fr_succ, fr_succ]; simp [shift]

lemma measurable_fr : Measurable (fr (k := k)) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact measurable_pi_apply 0
  · simp only [fr_succ]; exact measurable_fract.comp (measurable_pi_apply _)

/-- **The entropic time of the example**, on the slab `[0, 1] × ℝ ^ (k + 1) / ℤ ^ (k + 1)`. -/
noncomputable def ut (x : Sp k) : ℝ := (1 + P.G (fr x)) / 2

lemma cyl_coord {x : Sp k} (hx : x ∈ Cyl k) (i : Fin (k + 1)) : x i.succ ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
  have h1 := abs_le.1 hx.1
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.succ_zero_eq_one]
    exact ⟨by linarith, by linarith⟩
  · have h2 : (x j.succ.succ - 1 / 2) ^ 2 ≤ ZZ x :=
      Finset.single_le_sum (f := fun j : Fin k => (x j.succ.succ - 1 / 2) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h3 : (x j.succ.succ - 1 / 2) ^ 2 ≤ 1 / 8 := h2.trans hx.2
    exact ⟨by nlinarith, by nlinarith⟩

/-- In a neighbourhood of the fundamental domain the periodic extension is `G`. -/
lemma G_fr {x : Sp k} (h : ∀ i : Fin (k + 1), x i.succ ∈ Ioo (-(1 / 8) : ℝ) (9 / 8)) :
    P.G (fr x) = P.G x := by
  by_cases h1 : x ∈ Cyl k
  · rw [fr_eq fun i => ⟨by linarith [(cyl_coord h1 i).1], by linarith [(cyl_coord h1 i).2]⟩]
  by_cases h2 : fr x ∈ Cyl k
  · exfalso
    have : fr x = x := by
      refine fr_eq fun i => ?_
      have h3 := cyl_coord h2 i
      rw [fr_succ] at h3
      have h4 := h i
      have h5 := Int.fract_add_floor (x i.succ)
      have h6 : ⌊x i.succ⌋ = 0 := by
        have a1 : (⌊x i.succ⌋ : ℝ) < 1 := by linarith [h3.1, h4.2]
        have a2 : (-1 : ℝ) < ⌊x i.succ⌋ := by linarith [h3.2, h4.1]
        have b1 : ⌊x i.succ⌋ < 1 := by exact_mod_cast a1
        have b2 : -1 < ⌊x i.succ⌋ := by exact_mod_cast a2
        omega
      rw [h6] at h5
      simp only [Int.cast_zero, add_zero] at h5
      rw [← h5]; exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    exact h1 (this ▸ h2)
  · rw [P.G_ext (ext_of_not_cyl h1), P.G_ext (ext_of_not_cyl h2), uv_eq, uv_eq, fr_zero]

lemma fr_step {x y : Sp k} (h : CausalLE x y) (hs : y 0 - x 0 ≤ 1 / 16) : P.G (fr x) ≤ P.G (fr y) := by
  set n : Fin (k + 1) → ℤ := fun i => -⌊x i.succ⌋ with hn
  have hx : x + shift n = fr x := by
    funext i
    refine Fin.cases (by simp [shift]) (fun i => ?_) i
    have h1 := Int.self_sub_floor (x i.succ)
    rw [fr_succ]; simp [shift, hn]; linarith
  have h1 : CausalLE (fr x) (y + shift n) := by
    rw [← hx]; unfold CausalLE at *; rwa [add_sub_add_right_eq_sub]
  rw [← fr_add y n, P.G_fr (x := y + shift n) fun i => ?_]
  · exact P.G_mono h1
  · have h2 := abs_le.1 (causal_coord h1 i)
    have h3 := Int.fract_nonneg (x i.succ); have h4 := Int.fract_lt_one (x i.succ)
    rw [fr_succ] at h2
    have h5 : (y + shift n) 0 - fr x 0 = y 0 - x 0 := by simp [shift]
    rw [h5] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

lemma ut_iso : IsIsotone P.ut := by
  constructor
  · intro x hx
    have := abs_le.1 (P.G_abs (x := fr x) hx)
    unfold ut
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · intro x hx y hy h
    have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := hx
    have hy0 : y 0 ∈ Icc (0 : ℝ) 1 := hy
    have key : ∀ j : ℕ, P.G (fr x) ≤ P.G (fr (x + ((j : ℝ) / 16) • (y - x))) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        refine ih.trans (P.fr_step ?_ ?_)
        · rw [causalLE_iff] at *
          have e : x + (((j + 1 : ℕ) : ℝ) / 16) • (y - x) - (x + ((j : ℝ) / 16) • (y - x)) =
              (1 / 16 : ℝ) • (y - x) := by push_cast; module
          rw [e, split_smul, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
          simp; linarith
        · simp; linarith [hx0.1, hy0.2]
    have := key 16
    norm_num at this
    unfold ut; linarith

lemma ut_periodic : Periodic P.ut := fun x _ n => by unfold ut; rw [fr_add]

lemma ut_faces (x : Sp k) : (x 0 = 0 → P.ut x = 0) ∧ (x 0 = 1 → P.ut x = 1) := by
  have h : x 0 = 0 ∨ x 0 = 1 → fr x ∈ Ext k := fun h => by
    by_contra hx
    unfold Ext at hx
    simp only [mem_ofPred_eq, not_or, not_lt] at hx
    have h1 := abs_le.1 hx.1; have h2 := abs_le.1 hx.2.1
    have h3 := uv_eq (fr x)
    rw [fr_zero] at h3
    rcases h with h | h <;> rw [h] at h3 <;> linarith
  constructor
  · intro h0
    unfold ut; rw [P.G_ext (h (Or.inl h0)), uv_eq, fr_zero, h0]; norm_num
  · intro h0
    unfold ut; rw [P.G_ext (h (Or.inr h0)), uv_eq, fr_zero, h0]; norm_num

/-- The differential of the entropic time inside the box. -/
noncomputable def pp (x : Sp k) : ℝ × EuclideanSpace ℝ (Fin (k + 1)) :=
  (1 / 2 : ℝ) • comps (fderiv ℝ P.G x)

lemma grad_ut {x : Sp k} (hx : x ∈ Oo k) (h : ∀ i, x i ∈ Ioo (0 : ℝ) 1) : grad P.ut x = P.pp x := by
  have hu : P.ut =ᶠ[𝓝 x] fun x => (1 / 2 : ℝ) * P.G x + 1 / 2 := by
    have h1 : ∀ᶠ z : Sp k in 𝓝 x, ∀ i, z i ∈ Ioo (0 : ℝ) 1 :=
      eventually_all.2 fun i => ((continuous_apply i).tendsto x).eventually (isOpen_Ioo.mem_nhds (h i))
    filter_upwards [h1] with z hz
    unfold ut
    rw [fr_eq fun i => Ioo_subset_Ico_self (hz i.succ)]; ring
  have hs : slab (k + 1) ∈ 𝓝 x := by
    filter_upwards [((continuous_apply 0).tendsto x).eventually (isOpen_Ioo.mem_nhds (h 0))] with z hz
    exact Ioo_subset_Icc_self hz
  have hf : fderiv ℝ P.ut x = (1 / 2 : ℝ) • fderiv ℝ P.G x := by
    rw [hu.fderiv_eq, fderiv_add_const, fderiv_const_mul ((P.contDiffAt_G hx).differentiableAt (by simp))]
  unfold grad pp comps
  rw [fderivWithin_of_mem_nhds hs, hf]
  ext <;> simp

end Prof
end EntropicTime.Threshold
