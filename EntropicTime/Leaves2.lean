module

public import Mathlib
public import EntropicTime.Leaves
public import EntropicTime.Flow

/-!
# Local volume slicing

Let `u` be a temporal solution on the slab `[0, 1] × ℝ ^ d / ℤ ^ d`, of class `C²` in the interior, for a
density `ρ` of class `C¹` in the interior. In coordinates `(s, y)` adapted to the leaves of `u`
(`u = s`) with zero shift, the product `ρ α √(det h)` does not depend on `s`, where `α` is the lapse
and `h` the metric induced on the leaves (Corollary 17.9).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace EntropicTime.Leaves

variable {d : ℕ}

/-! ## From the weak equation to the pointwise equation -/

/-- The interior of the slab. -/
def interiorSlab (d : ℕ) : Set (Fin (d + 1) → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1}

lemma isOpen_interiorSlab : IsOpen (interiorSlab d) := isOpen_openSlab

lemma interiorSlab_subset : interiorSlab d ⊆ slab d := fun _ hx => ⟨hx.1.le, hx.2.le⟩

lemma shift_mem_interior {x : Fin (d + 1) → ℝ} (hx : x ∈ interiorSlab d) (k : Fin d → ℤ) :
    x + shift k ∈ interiorSlab d := by
  simpa [interiorSlab, shift] using hx

/-- A periodic bump function around `c`: positive at `c`, supported near the translates of `c`. -/
noncomputable def bump (c : Fin (d + 1) → ℝ) (η : ℝ) (x : Fin (d + 1) → ℝ) : ℝ :=
  Real.smoothTransition
    (η - ((x 0 - c 0) ^ 2 + ∑ j : Fin d, (1 - Real.cos (2 * Real.pi * (x j.succ - c j.succ)))))

lemma bump_nonneg (c : Fin (d + 1) → ℝ) (η : ℝ) (x : Fin (d + 1) → ℝ) : 0 ≤ bump c η x :=
  Real.smoothTransition.nonneg _

lemma bump_self_pos (c : Fin (d + 1) → ℝ) {η : ℝ} (hη : 0 < η) : 0 < bump c η c := by
  refine Real.smoothTransition.pos_of_pos ?_
  simpa using hη

lemma contDiff_bump (c : Fin (d + 1) → ℝ) (η : ℝ) : ContDiff ℝ 1 (bump c η) := by
  refine Real.smoothTransition.contDiff.comp ?_
  fun_prop

lemma bump_periodic (c : Fin (d + 1) → ℝ) (η : ℝ) : Periodic (bump c η) := by
  intro x _ k
  have h0 : (x + shift k) 0 = x 0 := by simp [shift]
  have h1 : ∀ j : Fin d, (x + shift k) j.succ = x j.succ + (k j : ℝ) := fun j => by simp [shift]
  have h2 : ∀ j : Fin d, Real.cos (2 * Real.pi * ((x + shift k) j.succ - c j.succ)) =
      Real.cos (2 * Real.pi * (x j.succ - c j.succ)) := fun j => ?_
  · unfold bump
    simp only [h0, h2]
  rw [h1, show 2 * Real.pi * (x j.succ + (k j : ℝ) - c j.succ) =
    2 * Real.pi * (x j.succ - c j.succ) + (k j : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

/-- Where the argument of the bump is at least `0`, some translate of `x` is close to `c`. -/
lemma exists_shift_near {c x : Fin (d + 1) → ℝ} {r : ℝ} (hr : 0 < r)
    (h : (x 0 - c 0) ^ 2 + ∑ j : Fin d, (1 - Real.cos (2 * Real.pi * (x j.succ - c j.succ))) ≤ r ^ 2) :
    ∃ k : Fin d → ℤ, x + shift k ∈ closedBall c r := by
  have hterm : ∀ j : Fin d, 0 ≤ 1 - Real.cos (2 * Real.pi * (x j.succ - c j.succ)) := fun j => by
    linarith [Real.cos_le_one (2 * Real.pi * (x j.succ - c j.succ))]
  refine ⟨fun j => -round (x j.succ - c j.succ), ?_⟩
  rw [mem_closedBall, dist_pi_le_iff hr.le]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Real.dist_eq]
    refine abs_le_of_sq_le_sq ?_ hr.le
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hterm j
    simp only [Pi.add_apply, shift, Fin.cons_zero, add_zero]
    linarith
  · set t := x j.succ - c j.succ with ht
    set s := t - round t with hs
    have hs1 : |s| ≤ 1 / 2 := abs_sub_round t
    have h1 : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * s) := by
      rw [show 2 * Real.pi * s = 2 * Real.pi * t - (round t : ℝ) * (2 * Real.pi) by
        rw [hs]; ring, Real.cos_sub_int_mul_two_pi]
    have hπ := Real.pi_pos
    have h2 : Real.cos (2 * Real.pi * s) ≤ 1 - 2 / Real.pi ^ 2 * (2 * Real.pi * s) ^ 2 := by
      refine Real.cos_le_one_sub_mul_cos_sq ?_
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith
    have h3 : 2 / Real.pi ^ 2 * (2 * Real.pi * s) ^ 2 = 8 * s ^ 2 := by field_simp; ring
    have h4 := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j) (Finset.mem_univ j)
    rw [← ht, h1] at h4
    have h5 : (x + shift fun j => -round (x j.succ - c j.succ)) j.succ - c j.succ = s := by
      simp [shift, hs, ht]; ring
    rw [Real.dist_eq, h5]
    refine abs_le_of_sq_le_sq ?_ hr.le
    nlinarith [sq_nonneg (x 0 - c 0), sq_nonneg s]

/-- Integration by parts on the slab for a periodic field and a periodic test function that vanishes
on the faces. -/
lemma integral_divergence_periodic {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)}
    (hXc : ContinuousOn X (slab d)) (hXp : ∀ x ∈ slab d, ∀ k, X (x + shift k) = X x)
    (hd : ∀ x ∈ interiorSlab d, DifferentiableAt ℝ X x)
    {φ : (Fin (d + 1) → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab d)) (hφp : Periodic φ)
    (hφ0 : ∀ x : Fin (d + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0)
    (hi : IntegrableOn (fun x => φ x * SmoothFlow.divergence X x) (box d)) :
    ∫ x in box d, (φ x * SmoothFlow.divergence X x + fderivWithin ℝ φ (slab d) x (X x)) = 0 := by
  let f' : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) := fun x =>
    φ x • fderiv ℝ X x + (fderivWithin ℝ φ (slab d) x).smulRight (X x)
  have hsum : ∀ x, ∑ i, f' x (Pi.single i 1) i =
      φ x * SmoothFlow.divergence X x + fderivWithin ℝ φ (slab d) x (X x) := by
    intro x
    have h1 : ∑ i, f' x (Pi.single i 1) i = φ x * ∑ i, fderiv ℝ X x (Pi.single i 1) i +
        ∑ i, fderivWithin ℝ φ (slab d) x (Pi.single i 1) * X x i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rfl
    rw [h1, SmoothFlow.divergence]
    congr 1
    conv_rhs => rw [← Finset.univ_sum_single (X x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (X x i) : Fin (d + 1) → ℝ) = X x i • Pi.single i (1 : ℝ) by
      rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]
  have hi2 : IntegrableOn (fun x => fderivWithin ℝ φ (slab d) x (X x)) (box d) :=
    (((hφ.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).clm_apply hXc).mono
      box_subset_slab).integrableOn_compact isCompact_box
  have key := integral_divergence_of_hasFDerivAt_off_countable (0 : Fin (d + 1) → ℝ) 1 zero_le_one
    (fun x => φ x • X x) f' ∅ countable_empty
    ((hφ.continuousOn.smul hXc).mono box_subset_slab) (by
      intro x hx
      have hx0 : x 0 ∈ Ioo (0 : ℝ) 1 := hx.1 0 (mem_univ _)
      have h1 := ((hφ.differentiableOn one_ne_zero x
        ⟨hx0.1.le, hx0.2.le⟩).hasFDerivWithinAt).hasFDerivAt (slab_mem_nhds hx0)
      exact h1.smul (hd x hx0).hasFDerivAt)
    ((hi.add hi2).congr (ae_of_all _ fun x => (hsum x).symm))
  have h2 : ∫ x in box d, (φ x * SmoothFlow.divergence X x + fderivWithin ℝ φ (slab d) x (X x)) =
      ∫ x in Icc (0 : Fin (d + 1) → ℝ) 1, ∑ i, f' x (Pi.single i 1) i :=
    integral_congr_ae (ae_of_all _ fun x => (hsum x).symm)
  rw [h2, key]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine sub_eq_zero.2 (setIntegral_congr_fun measurableSet_Icc fun x hx => ?_)
  revert x
  refine Fin.cases ?_ (fun j => ?_) i
  · intro x _
    have e0 := hφ0 (Fin.insertNth 0 ((0 : Fin (d + 1) → ℝ) 0) x) (Or.inl (by simp))
    have e1 := hφ0 (Fin.insertNth 0 ((1 : Fin (d + 1) → ℝ) 0) x) (Or.inr (by simp))
    simp only [e0, e1, zero_smul]
  · intro x hx
    have hz : (Fin.insertNth j.succ ((0 : Fin (d + 1) → ℝ) j.succ) x : Fin (d + 1) → ℝ) ∈ slab d := by
      have h3 : j.succ.succAbove (⟨0, j.pos⟩ : Fin d) = 0 := by
        ext; simp [Fin.succAbove, Fin.lt_def]
      have h4 : (Fin.insertNth j.succ ((0 : Fin (d + 1) → ℝ) j.succ) x : Fin (d + 1) → ℝ) 0 =
          x ⟨0, j.pos⟩ := by
        conv_lhs => rw [← h3]
        exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) _ _ _ _
      change (_ : ℝ) ∈ Icc (0 : ℝ) 1
      rw [h4]
      exact ⟨hx.1 _, hx.2 _⟩
    have h5 : (Fin.insertNth j.succ ((1 : Fin (d + 1) → ℝ) j.succ) x : Fin (d + 1) → ℝ) =
        Fin.insertNth j.succ ((0 : Fin (d + 1) → ℝ) j.succ) x + shift (Pi.single j 1) := by
      funext i
      refine Fin.succAboveCases j.succ ?_ (fun k => ?_) i
      · simp [shift]
      · have h7 : shift (Pi.single j (1 : ℤ)) (j.succ.succAbove k) = 0 := by
          have hne : j.succ.succAbove k ≠ j.succ := Fin.succAbove_ne _ _
          generalize j.succ.succAbove k = l at hne
          revert hne
          refine Fin.cases (fun _ => by simp [shift]) (fun m hm => ?_) l
          have : m ≠ j := fun h => hm (by rw [h])
          simp [shift, this]
        rw [Pi.add_apply, h7]
        simp
    have h6 : X (Fin.insertNth j.succ ((1 : Fin (d + 1) → ℝ) j.succ) x) =
        X (Fin.insertNth j.succ ((0 : Fin (d + 1) → ℝ) j.succ) x) := by
      rw [h5, hXp _ hz]
    simp only [h6]
    rw [h5, hφp _ hz]

/-- The field `A(du)`, whose integral curves are orthogonal to the leaves. -/
noncomputable def field (u : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  unsplit (A (grad u x))

lemma grad_eq_of_interior (u : (Fin (d + 1) → ℝ) → ℝ) {x : Fin (d + 1) → ℝ}
    (hx : x ∈ interiorSlab d) : grad u x =
      (fderiv ℝ u x (Pi.single 0 1), WithLp.toLp 2 fun i => fderiv ℝ u x (Pi.single i.succ 1)) := by
  simp only [grad, fderivWithin_of_mem_nhds (slab_mem_nhds hx)]

/-- `A(du)` is of class `C¹` in the interior if `u` is of class `C²` there. -/
lemma contDiffOn_field {u : (Fin (d + 1) → ℝ) → ℝ} (h2 : ContDiffOn ℝ 2 u (interiorSlab d))
    (ht : ∀ x ∈ slab d, Timelike (grad u x)) : ContDiffOn ℝ 1 (field u) (interiorSlab d) := by
  have hf : ∀ v, ContDiffOn ℝ 1 (fun x => fderiv ℝ u x v) (interiorSlab d) := fun v =>
    (h2.fderiv_of_isOpen isOpen_interiorSlab (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hq : ContDiffOn ℝ 1 (fun x => q (grad u x)) (interiorSlab d) := by
    have h3 : ContDiffOn ℝ 1 (fun x => fderiv ℝ u x (Pi.single 0 1) ^ 2 -
        ∑ i : Fin d, fderiv ℝ u x (Pi.single i.succ 1) ^ 2) (interiorSlab d) :=
      ((hf _).pow 2).sub (ContDiffOn.sum fun i _ => (hf _).pow 2)
    refine h3.congr fun x hx => ?_
    rw [grad_eq_of_interior u hx]
    simp [q, EuclideanSpace.norm_sq_eq]
  have hqi : ContDiffOn ℝ 1 (fun x => (q (grad u x))⁻¹) (interiorSlab d) :=
    hq.inv fun x hx => (ht x (interiorSlab_subset hx)).q_pos.ne'
  rw [contDiffOn_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · refine (hqi.mul (hf (Pi.single 0 1))).congr fun x hx => ?_
    simp [field, unsplit, A, sharp, grad_eq_of_interior u hx]
  · refine (hqi.mul (hf (Pi.single j.succ 1)).neg).congr fun x hx => ?_
    simp [field, unsplit, A, sharp, grad_eq_of_interior u hx]

/-- **From the weak equation to the pointwise equation.** If `ρ` is of class `C¹` and `u` of class `C²`
in the interior of the slab, a temporal solution satisfies `div (ρ A(du)) = 0` at every interior
point. -/
theorem divergence_current_eq_zero {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hu : IsTemporalSolution ρ u) (hρ1 : ContDiffOn ℝ 1 ρ (interiorSlab d))
    (hu2 : ContDiffOn ℝ 2 u (interiorSlab d)) {c : Fin (d + 1) → ℝ} (hc : c ∈ interiorSlab d) :
    SmoothFlow.divergence (current ρ u) c = 0 := by
  set X := current ρ u with hX
  have hX1 : ContDiffOn ℝ 1 X (interiorSlab d) := hρ1.smul (contDiffOn_field hu2 hu.timelike)
  have hXc : ContinuousOn X (slab d) := continuousOn_current hρ.continuousOn hu.smooth hu.timelike
  have hXp : ∀ x ∈ slab d, ∀ k, X (x + shift k) = X x := fun x hx k => by
    simp only [hX, current, hρ.periodic x hx k, grad_periodic hu.periodic hx k]
  have hXd : ∀ x ∈ interiorSlab d, DifferentiableAt ℝ X x := fun x hx =>
    (hX1.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_interiorSlab.mem_nhds hx)
  have hDc : ContinuousOn (SmoothFlow.divergence X) (interiorSlab d) := by
    have h := hX1.continuousOn_fderiv_of_isOpen isOpen_interiorSlab le_rfl
    unfold SmoothFlow.divergence
    exact continuousOn_finsetSum _ fun i _ =>
      (continuous_apply i).comp_continuousOn (h.clm_apply continuousOn_const)
  have hDp : ∀ x ∈ interiorSlab d, ∀ k,
      SmoothFlow.divergence X (x + shift k) = SmoothFlow.divergence X x := fun x hx k => by
    have h1 : fderiv ℝ X (x + shift k) = fderiv ℝ X x := by
      rw [← fderiv_comp_add_right]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [isOpen_interiorSlab.mem_nhds hx] with y hy
      exact hXp y (interiorSlab_subset hy) k
    simp only [SmoothFlow.divergence, h1]
  -- it is enough to treat points of the fundamental domain
  wlog hcb : c ∈ box d generalizing c
  · obtain ⟨k, hk⟩ := exists_shift_mem_box (interiorSlab_subset hc)
    rw [← hDp c hc k]
    exact this (shift_mem_interior hc k) hk
  by_contra hne
  set a := SmoothFlow.divergence X c with ha
  have hnhds : {x | x ∈ interiorSlab d ∧ 0 < a * SmoothFlow.divergence X x} ∈ 𝓝 c := by
    have h1 : ContinuousAt (fun x => a * SmoothFlow.divergence X x) c :=
      continuousAt_const.mul (hDc.continuousAt (isOpen_interiorSlab.mem_nhds hc))
    have h2 : 0 < a * SmoothFlow.divergence X c := mul_self_pos.2 hne
    exact inter_mem (isOpen_interiorSlab.mem_nhds hc) (h1.eventually (lt_mem_nhds h2))
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 hnhds
  set φ := bump c (r ^ 2) with hφ
  have hφ1 : ContDiffOn ℝ 1 φ (slab d) := (contDiff_bump c _).contDiffOn
  -- where `φ` does not vanish locally, `a div X > 0`
  have hout : ∀ x : Fin (d + 1) → ℝ, x ∉ interiorSlab d ∨ a * SmoothFlow.divergence X x ≤ 0 →
      r ^ 2 < (x 0 - c 0) ^ 2 +
        ∑ j : Fin d, (1 - Real.cos (2 * Real.pi * (x j.succ - c j.succ))) := by
    intro x hx
    by_contra hcon
    obtain ⟨k, hk⟩ := exists_shift_near hr (not_lt.1 hcon)
    have h1 := hball hk
    have h2 : x ∈ interiorSlab d := by simpa [interiorSlab, shift] using h1.1
    rcases hx with hx | hx
    · exact hx h2
    · have h3 := h1.2
      rw [hDp x h2 k] at h3
      exact absurd h3 (not_lt.2 hx)
  have hφz : ∀ x : Fin (d + 1) → ℝ, x ∉ interiorSlab d ∨ a * SmoothFlow.divergence X x ≤ 0 →
      φ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith [hout x hx])
  have hφ0 : ∀ x : Fin (d + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0 := by
    intro x hx
    refine hφz x (Or.inl fun h => ?_)
    rcases hx with hx | hx
    · exact h.1.ne' hx
    · exact h.2.ne hx
  have hcont : ContinuousOn (fun x => φ x * SmoothFlow.divergence X x) (slab d) := by
    intro x _
    by_cases hx : x ∈ interiorSlab d
    · exact ((contDiff_bump c _).continuous.continuousAt.mul
        (hDc.continuousAt (isOpen_interiorSlab.mem_nhds hx))).continuousWithinAt
    · have h1 : (fun x => φ x * SmoothFlow.divergence X x) =ᶠ[𝓝 x] fun _ => 0 := by
        have h2 : Continuous fun x : Fin (d + 1) → ℝ => (x 0 - c 0) ^ 2 +
          ∑ j : Fin d, (1 - Real.cos (2 * Real.pi * (x j.succ - c j.succ))) := by fun_prop
        filter_upwards [h2.continuousAt.eventually (lt_mem_nhds (hout x (Or.inl hx)))] with y hy
        have : φ y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [this, zero_mul]
      exact (continuousAt_const.congr h1.symm).continuousWithinAt
  have hi : IntegrableOn (fun x => φ x * SmoothFlow.divergence X x) (box d) :=
    (hcont.mono box_subset_slab).integrableOn_compact isCompact_box
  have hi2 : IntegrableOn (fun x => fderivWithin ℝ φ (slab d) x (X x)) (box d) :=
    (((hφ1.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).clm_apply hXc).mono
      box_subset_slab).integrableOn_compact isCompact_box
  have h1 := integral_divergence_periodic hXc hXp hXd hφ1 (bump_periodic c _) hφ0 hi
  rw [integral_add hi hi2, hu.weak_eq φ hφ1 (bump_periodic c _) hφ0, add_zero] at h1
  -- the integrand times `a` is non-negative, so it vanishes on the box
  have h2 : ∫ x in box d, a * (φ x * SmoothFlow.divergence X x) = 0 := by
    rw [MeasureTheory.integral_const_mul, h1, mul_zero]
  have h3 : ∀ x, 0 ≤ a * (φ x * SmoothFlow.divergence X x) := by
    intro x
    by_cases hx : a * SmoothFlow.divergence X x ≤ 0
    · rw [hφz x (Or.inr hx)]; simp
    · have := mul_nonneg (bump_nonneg c (r ^ 2) x) (not_le.1 hx).le
      calc 0 ≤ φ x * (a * SmoothFlow.divergence X x) := this
        _ = _ := by ring
  have h4 := (integral_eq_zero_iff_of_nonneg h3 (hi.const_mul a)).1 h2
  have hint : (interior (box d)).Nonempty := by
    refine ⟨fun _ => 1 / 2, ?_⟩
    rw [mem_interior_iff_mem_nhds, box, ← pi_univ_Icc]
    refine set_pi_mem_nhds finite_univ fun i _ => Icc_mem_nhds ?_ ?_ <;>
      simp only [Pi.zero_apply, Pi.one_apply] <;> norm_num
  have hcl : box d ⊆ closure (interior (box d)) := by
    have hconv : Convex ℝ (box d) := convex_Icc _ _
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure
  have h5 := Measure.eqOn_of_ae_eq h4 (continuousOn_const.mul (hcont.mono box_subset_slab))
    continuousOn_const hcl hcb
  simp only [Pi.zero_apply] at h5
  have h6 : 0 < φ c := bump_self_pos c (by positivity)
  have h7 : 0 < a * (φ c * SmoothFlow.divergence X c) := by
    rw [← ha]; have := mul_self_pos.2 hne; nlinarith
  exact h7.ne' h5

/-! ## The slicing -/

/-- The component `g (∂_i Ψ, ∂_j Ψ)` of the Minkowski metric in the coordinates `Ψ`. -/
noncomputable def metricComp (Ψ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (x : Fin (d + 1) → ℝ)
    (i j : Fin (d + 1)) : ℝ :=
  mink (split (fderiv ℝ Ψ x (Pi.single i 1))) (split (fderiv ℝ Ψ x (Pi.single j 1)))

/-- The lapse `α = √g(∂_s, ∂_s)` of the coordinates `Ψ (s, y)`, for a zero shift. -/
noncomputable def lapse (Ψ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (x : Fin (d + 1) → ℝ) : ℝ :=
  √(metricComp Ψ x 0 0)

/-- The metric `h_{ij} = -g(∂_i, ∂_j)` induced on the leaves (positive definite, the signature of `g`
being `(+, -, …, -)`), in the coordinates `y`. -/
noncomputable def induced (Ψ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (x : Fin (d + 1) → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => -metricComp Ψ x i.succ j.succ

/-- `Ψ` is a system of coordinates `x = (s, y)` of class `C²` on the open set `W`, with values in the
interior of the slab, adapted to the leaves of `u` (`u (Ψ (s, y)) = s`: the leaves are `s = constant`)
and with zero shift (`∂_s Ψ` is orthogonal to the leaves). -/
structure IsAdapted (u : (Fin (d + 1) → ℝ) → ℝ) (W : Set (Fin (d + 1) → ℝ))
    (Ψ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) : Prop where
  isOpen : IsOpen W
  smooth : ContDiffOn ℝ 2 Ψ W
  mapsTo : MapsTo Ψ W (interiorSlab d)
  det_ne_zero : ∀ x ∈ W, (fderiv ℝ Ψ x).det ≠ 0
  leaf : ∀ x ∈ W, u (Ψ x) = x 0
  zero_shift : ∀ x ∈ W, ∀ i : Fin d, metricComp Ψ x 0 i.succ = 0

lemma mink_split (v w : Fin (d + 1) → ℝ) :
    mink (split v) (split w) = v 0 * w 0 - ∑ i : Fin d, v i.succ * w i.succ := by
  simp [mink, split, PiLp.inner_apply, mul_comm]

/-- For a zero shift, `α² det h = (det DΨ)²`. -/
lemma metric_det (Ψ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (x : Fin (d + 1) → ℝ)
    (h0 : ∀ i : Fin d, metricComp Ψ x 0 i.succ = 0) :
    metricComp Ψ x 0 0 * (induced Ψ x).det = (fderiv ℝ Ψ x).det ^ 2 := by
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j => fderiv ℝ Ψ x (Pi.single j 1) i
  let η : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal (Fin.cons 1 fun _ => -1)
  let G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun i j => metricComp Ψ x i j
  have hG : G = M.transpose * η * M := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [G, Matrix.of_apply, metricComp, mink_split, η, Matrix.mul_diagonal,
      Matrix.transpose_apply, M, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  have hη : η.det = (-1) ^ d := by
    simp [η, Matrix.det_diagonal, Fin.prod_univ_succ]
  have h1 : G.det = (-1) ^ d * (fderiv ℝ Ψ x).det ^ 2 := by
    rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hη, SmoothFlow.det_eq_matrix]
    ring
  have h2 : G.det = metricComp Ψ x 0 0 * ((-1) ^ d * (induced Ψ x).det) := by
    have h3 : G.submatrix Fin.succ Fin.succ = -(induced Ψ x) := by
      ext i j; simp [G, induced]
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (d + 1))]
    · have : G.submatrix Fin.succ (Fin.succAbove 0) = -(induced Ψ x) := by
        rw [← h3]; congr 1
      rw [this, Matrix.det_neg]
      simp [G]
    · intro j _ hj
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
      have : G 0 k.succ = 0 := h0 k
      rw [this]; simp
    · simp
  have h4 : ((-1 : ℝ) ^ d) ≠ 0 := by positivity
  have h5 := h1.symm.trans h2
  refine mul_left_cancel₀ h4 ?_
  linarith

variable {u : (Fin (d + 1) → ℝ) → ℝ} {W : Set (Fin (d + 1) → ℝ)}
  {Ψ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)}

lemma IsAdapted.differentiableAt (hΨ : IsAdapted u W Ψ) {x : Fin (d + 1) → ℝ} (hx : x ∈ W) :
    DifferentiableAt ℝ Ψ x :=
  (hΨ.smooth.differentiableOn two_ne_zero x hx).differentiableAt (hΨ.isOpen.mem_nhds hx)

/-- A vector orthogonal to all vectors is zero. -/
lemma eq_zero_of_mink {z : ℝ × EuclideanSpace ℝ (Fin d)} (h : ∀ w, mink z w = 0) : z = 0 := by
  have h1 := h (sharp z)
  simp only [mink, sharp, inner_neg_right, real_inner_self_eq_norm_sq, sub_neg_eq_add] at h1
  have h2 : z.1 = 0 := by nlinarith [sq_nonneg ‖z.2‖, sq_nonneg z.1]
  have h3 : ‖z.2‖ = 0 := by nlinarith [sq_nonneg ‖z.2‖, sq_nonneg z.1]
  exact Prod.ext h2 (norm_eq_zero.1 h3)

/-- In adapted coordinates with zero shift, `∂_s Ψ = A(du)`, and the lapse is `1 / |du|`. -/
theorem IsAdapted.deriv_zero (hΨ : IsAdapted u W Ψ) (hs : ContDiffOn ℝ 1 u (slab d))
    (ht : ∀ x ∈ slab d, Timelike (grad u x)) {x : Fin (d + 1) → ℝ} (hx : x ∈ W) :
    fderiv ℝ Ψ x (Pi.single 0 1) = field u (Ψ x) ∧
      metricComp Ψ x 0 0 = (q (grad u (Ψ x)))⁻¹ := by
  have hin := hΨ.mapsTo hx
  set p := grad u (Ψ x) with hp
  have hpt : Timelike p := ht _ (interiorSlab_subset hin)
  set L := fderiv ℝ Ψ x with hL
  -- the differential of `u ∘ Ψ`
  have hdu : ∀ v, pair p (split (L v)) = v 0 := by
    intro v
    have h1 : HasFDerivAt u (fderivWithin ℝ u (slab d) (Ψ x)) (Ψ x) :=
      (hs.differentiableOn one_ne_zero _ (interiorSlab_subset hin)).hasFDerivWithinAt.hasFDerivAt
        (slab_mem_nhds hin)
    have h2 := h1.comp x (hΨ.differentiableAt hx).hasFDerivAt
    have h3 : HasFDerivAt (u ∘ Ψ)
        (ContinuousLinearMap.proj 0 : (Fin (d + 1) → ℝ) →L[ℝ] ℝ) x := by
      refine (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq ?_
      filter_upwards [hΨ.isOpen.mem_nhds hx] with y hy
      exact hΨ.leaf y hy
    have h4 := congrArg (fun T => T v) (h2.unique h3)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h4
    rw [← h4, fderivWithin_eq_pair]
  have hps : ∀ w, pair p w = mink (sharp p) w := fun w => by
    simp [pair, mink, sharp, inner_neg_left]
  set T := split (L (Pi.single 0 1)) with hT
  set c := metricComp Ψ x 0 0 with hc
  -- `T - c p^♯` is orthogonal to the image of `L`, that is, to all vectors
  have hsurj : Function.Surjective L := by
    have h1 : IsUnit L.det := (hΨ.det_ne_zero x hx).isUnit
    have h2 := (LinearMap.isUnit_iff_isUnit_det (L : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ))).2 h1
    exact ((Module.End.isUnit_iff _).1 h2).2
  have hbil : ∀ v, mink T (split (L v)) = c * v 0 := by
    intro v
    have h1 : ∀ i, mink T (split (L (Pi.single i 1))) = c * (Pi.single i (1 : ℝ) : Fin (d + 1) → ℝ) 0 := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Pi.single_eq_same, mul_one, hc, metricComp, hT, hL]
      · have := hΨ.zero_shift x hx j
        simpa [metricComp] using this
    have h2 : L v = ∑ i, v i • L (Pi.single i 1) := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_smul, ← Pi.single_smul]; simp
    have h3 : ∀ w : Fin (d + 1) → ℝ, mink T (split w) =
        T.1 * w 0 - ∑ i : Fin d, T.2 i * w i.succ := fun w => by
      simp [mink, split, PiLp.inner_apply, mul_comm]
    have h4 : mink T (split (L v)) = ∑ i, v i * mink T (split (L (Pi.single i 1))) := by
      rw [h2]
      simp only [h3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum,
        Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h4]
    simp only [h1]
    rw [Finset.sum_eq_single (0 : Fin (d + 1))]
    · simp; ring
    · intro i _ hi; simp [hi.symm]
    · simp
  have hzero : T - c • sharp p = 0 := by
    refine eq_zero_of_mink fun w => ?_
    obtain ⟨v, hv⟩ := hsurj (unsplit w)
    have h1 : split (L v) = w := by rw [hv, split_unsplit]
    have h2 : mink (T - c • sharp p) w = mink T w - c * mink (sharp p) w := by
      simp [mink, inner_sub_left, inner_smul_left]; ring
    rw [h2, ← hps, ← h1, hbil, hdu, sub_self]
  have hTc : T = c • sharp p := sub_eq_zero.1 hzero
  have hq := hpt.q_pos.ne'
  have hcq : c = (q p)⁻¹ := by
    have h1 : pair p T = 1 := by rw [hT, hdu]; simp
    rw [hTc, pair_smul_right, pair_sharp, mink_self] at h1
    exact eq_inv_of_mul_eq_one_left h1
  refine ⟨?_, hcq⟩
  have h1 : T = A p := by rw [hTc, hcq]; rfl
  rw [field, ← h1, hT]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [unsplit, split]

/-- The equation `div (ρ A(du)) = 0`, in the form `dρ (V) = -ρ div V` with `V = A(du)`. -/
lemma fderiv_density_field {ρ u : (Fin (d + 1) → ℝ) → ℝ}
    (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u) (hρ1 : ContDiffOn ℝ 1 ρ (interiorSlab d))
    (hu2 : ContDiffOn ℝ 2 u (interiorSlab d)) {z : Fin (d + 1) → ℝ} (hz : z ∈ interiorSlab d) :
    fderiv ℝ ρ z (field u z) = -(ρ z * SmoothFlow.divergence (field u) z) := by
  have hV1 : DifferentiableAt ℝ (field u) z :=
    ((contDiffOn_field hu2 hu.timelike).differentiableOn one_ne_zero _ hz).differentiableAt
      (isOpen_interiorSlab.mem_nhds hz)
  have hρd : DifferentiableAt ℝ ρ z :=
    (hρ1.differentiableOn one_ne_zero _ hz).differentiableAt (isOpen_interiorSlab.mem_nhds hz)
  have hdiv := divergence_current_eq_zero hρ hu hρ1 hu2 hz
  have h1 : SmoothFlow.divergence (current ρ u) z =
      ρ z * SmoothFlow.divergence (field u) z + fderiv ℝ ρ z (field u z) := by
    have h2 : fderiv ℝ (current ρ u) z =
        ρ z • fderiv ℝ (field u) z + (fderiv ℝ ρ z).smulRight (field u z) :=
      (hρd.hasFDerivAt.smul hV1.hasFDerivAt).fderiv
    rw [SmoothFlow.divergence, SmoothFlow.divergence, h2, Finset.mul_sum]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    congr 1
    conv_rhs => rw [← Finset.univ_sum_single (field u z)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (field u z i) : Fin (d + 1) → ℝ) = field u z i • Pi.single i (1 : ℝ) by
      rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]
  rw [hdiv] at h1
  linarith

/-- The Jacobian of the coordinates satisfies `∂_s (ρ(Ψ) det DΨ) = 0`. -/
lemma IsAdapted.hasDerivAt_flux (hΨ : IsAdapted u W Ψ) {ρ : (Fin (d + 1) → ℝ) → ℝ}
    (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u) (hρ1 : ContDiffOn ℝ 1 ρ (interiorSlab d))
    (hu2 : ContDiffOn ℝ 2 u (interiorSlab d)) (y : Fin (d + 1) → ℝ) {s : ℝ}
    (hx : line y s ∈ W) :
    HasDerivAt (fun s => ρ (Ψ (line y s)) * (fderiv ℝ Ψ (line y s)).det) 0 s := by
  set x := line y s with hxdef
  have hin := hΨ.mapsTo hx
  set V := field u with hV
  have hV1 : DifferentiableAt ℝ V (Ψ x) :=
    ((contDiffOn_field hu2 hu.timelike).differentiableOn one_ne_zero _ hin).differentiableAt
      (isOpen_interiorSlab.mem_nhds hin)
  have hρd : DifferentiableAt ℝ ρ (Ψ x) :=
    (hρ1.differentiableOn one_ne_zero _ hin).differentiableAt (isOpen_interiorSlab.mem_nhds hin)
  have hΨd := hΨ.differentiableAt hx
  have hline : HasDerivAt (line y) (Pi.single 0 1) s := hasDerivAt_update y 0 s
  -- the derivative of `DΨ` along the line is `DV ∘ DΨ`
  have hΨat : ContDiffAt ℝ 2 Ψ x := hΨ.smooth.contDiffAt (hΨ.isOpen.mem_nhds hx)
  have hD2 : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) x) x :=
    ((hΨat.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ Ψ x := hΨat.isSymmSndFDerivAt (by simp)
  have hDV : fderiv ℝ (fderiv ℝ Ψ) x (Pi.single 0 1) = (fderiv ℝ V (Ψ x)).comp (fderiv ℝ Ψ x) := by
    ext1 v
    rw [hsymm (Pi.single 0 1) v]
    have h1 : HasFDerivAt (fun z => fderiv ℝ Ψ z (Pi.single 0 1))
        ((fderiv ℝ V (Ψ x)).comp (fderiv ℝ Ψ x)) x := by
      refine (hV1.hasFDerivAt.comp x hΨd.hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hΨ.isOpen.mem_nhds hx] with z hz
      exact (hΨ.deriv_zero hu.smooth hu.timelike hz).1
    have h2 := (hD2.clm_apply (hasFDerivAt_const (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ) x))
    have h3 := congrArg (fun T => T v) (h2.unique h1)
    simpa using h3
  set M : ℝ → (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) := fun r => fderiv ℝ Ψ (line y r) with hM
  have hMd : HasDerivAt M ((fderiv ℝ V (Ψ x)).comp (M s)) s := by
    have := hD2.comp_hasDerivAt s hline
    rwa [hDV] at this
  -- factor out `M s`
  let e := ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero (M s) (hΨ.det_ne_zero x hx)
  have he : (e : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) = M s :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  let S := (e.symm : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ))
  have hS : (M s).comp S = ContinuousLinearMap.id ℝ _ := by rw [← he]; ext1 v; simp [S]
  have hS' : S.comp (M s) = ContinuousLinearMap.id ℝ _ := by rw [← he]; ext1 v; simp [S]
  have hN : HasDerivAt (fun r => (M r).comp S) (fderiv ℝ V (Ψ x)) s := by
    have h1 := hMd.clm_comp (hasDerivAt_const s S)
    refine h1.congr_deriv ?_
    rw [ContinuousLinearMap.comp_assoc, hS]
    simp
  have hdet : HasDerivAt (fun r => (M r).det) (SmoothFlow.divergence V (Ψ x) * (M s).det) s := by
    have h1 := (SmoothFlow.hasDerivWithinAt_det_clm (s := univ) (t := s)
      (M := fun r => (M r).comp S) hS hN.hasDerivWithinAt).hasDerivAt univ_mem
    have h2 := h1.mul_const (M s).det
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))
    have h3 : M r = ((M r).comp S).comp (M s) := by
      rw [ContinuousLinearMap.comp_assoc, hS']; simp
    change (M r).det = ((M r).comp S).det * (M s).det
    conv_lhs => rw [h3]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have hρΨ : HasDerivAt (fun r => ρ (Ψ (line y r))) (fderiv ℝ ρ (Ψ x) (V (Ψ x))) s := by
    have h1 := (hρd.hasFDerivAt.comp x hΨd.hasFDerivAt).comp_hasDerivAt s hline
    simp only [ContinuousLinearMap.comp_apply] at h1
    rwa [(hΨ.deriv_zero hu.smooth hu.timelike hx).1] at h1
  refine (hρΨ.mul hdet).congr_deriv ?_
  have h3 : fderiv ℝ ρ (Ψ x) (V (Ψ x)) = -(ρ (Ψ x) * SmoothFlow.divergence V (Ψ x)) :=
    fderiv_density_field hρ hu hρ1 hu2 hin
  rw [h3]
  change -(ρ (Ψ x) * SmoothFlow.divergence V (Ψ x)) * (M s).det +
    ρ (Ψ x) * (SmoothFlow.divergence V (Ψ x) * (M s).det) = 0
  ring

/-- **Local volume slicing** (Corollary 17.9, Corollary E (a), on the flat slab). Let `ρ` be a density of
class `C¹` in the interior of the slab `[0, 1] × ℝ ^ d / ℤ ^ d` and `u` a temporal solution, of class `C²`
in the interior; by `slab_calibration`, `u` is the entropic time of `ρ`. Let `Ψ (s, y)` be coordinates of
class `C²` adapted to the leaves of `u` with zero shift, on an open set `W`. Then on each segment
`{(s, y) : s between s₁ and s₂}` contained in `W`, the quantity `ρ α √(det h)` does not depend on `s`:

`ρ (Ψ (s, y)) * lapse (s, y) * √(det h (s, y)) = C(y)`.

Moreover the lapse is `1 / |du|` and `det h > 0`. The existence of such coordinates (the flow of
`A(du)`) is not part of the statement; `flow_slicing` below is the
same conservation law without coordinates. -/
theorem local_volume_slicing {ρ : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hu : IsTemporalSolution ρ u) (hρ1 : ContDiffOn ℝ 1 ρ (interiorSlab d))
    (hu2 : ContDiffOn ℝ 2 u (interiorSlab d)) (hΨ : IsAdapted u W Ψ) :
    (∀ x ∈ W, lapse Ψ x = (len (grad u (Ψ x)))⁻¹ ∧ 0 < (induced Ψ x).det) ∧
    ∀ (y : Fin (d + 1) → ℝ) (s₁ s₂ : ℝ), (∀ s ∈ uIcc s₁ s₂, line y s ∈ W) →
      ρ (Ψ (line y s₁)) * lapse Ψ (line y s₁) * √(induced Ψ (line y s₁)).det =
        ρ (Ψ (line y s₂)) * lapse Ψ (line y s₂) * √(induced Ψ (line y s₂)).det := by
  have hpos : ∀ x ∈ W, 0 < metricComp Ψ x 0 0 := fun x hx => by
    rw [(hΨ.deriv_zero hu.smooth hu.timelike hx).2]
    exact inv_pos.2 (hu.timelike _ (interiorSlab_subset (hΨ.mapsTo hx))).q_pos
  have hdet : ∀ x ∈ W, 0 < (induced Ψ x).det := fun x hx => by
    have h1 := metric_det Ψ x (hΨ.zero_shift x hx)
    have h2 : 0 < (fderiv ℝ Ψ x).det ^ 2 := by have := hΨ.det_ne_zero x hx; positivity
    rw [← h1] at h2
    exact (mul_pos_iff_of_pos_left (hpos x hx)).1 h2
  have hJ : ∀ x ∈ W, ρ (Ψ x) * lapse Ψ x * √(induced Ψ x).det =
      |ρ (Ψ x) * (fderiv ℝ Ψ x).det| := fun x hx => by
    rw [mul_assoc, lapse, ← Real.sqrt_mul (hpos x hx).le, metric_det Ψ x (hΨ.zero_shift x hx),
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (hρ.pos _ (interiorSlab_subset (hΨ.mapsTo hx)))]
  refine ⟨fun x hx => ⟨?_, hdet x hx⟩, fun y s₁ s₂ hW => ?_⟩
  · rw [lapse, (hΨ.deriv_zero hu.smooth hu.timelike hx).2, Real.sqrt_inv, len]
  · rw [hJ _ (hW _ left_mem_uIcc), hJ _ (hW _ right_mem_uIcc)]
    congr 1
    have hc : ∀ s ∈ uIcc s₁ s₂, HasDerivWithinAt
        (fun s => ρ (Ψ (line y s)) * (fderiv ℝ Ψ (line y s)).det) 0 (uIcc s₁ s₂) s := fun s hs =>
      (hΨ.hasDerivAt_flux hρ hu hρ1 hu2 y (hW s hs)).hasDerivWithinAt
    have h1 := (convex_uIcc s₁ s₂).norm_image_sub_le_of_norm_hasDerivWithin_le hc
      (C := 0) (fun _ _ => by simp) right_mem_uIcc left_mem_uIcc
    rw [zero_mul] at h1
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h1 (norm_nonneg _)))

/-! ## The same statement for the flow, without coordinates -/

/-- `u` grows at the rate `1` along the trajectories of `A(du)`. -/
lemma time_along {u : (Fin (d + 1) → ℝ) → ℝ} (hs : ContDiffOn ℝ 1 u (slab d))
    (ht : ∀ x ∈ slab d, Timelike (grad u x)) {γ : ℝ → (Fin (d + 1) → ℝ)} {T : ℝ}
    (h : SmoothFlow.Sol (field u) (interiorSlab d) γ T) {t : ℝ} (htT : t ∈ Icc 0 T) :
    u (γ t) = u (γ 0) + t := by
  have hc : ContinuousOn (fun t => u (γ t) - t) (Icc 0 T) :=
    (hs.continuousOn.comp h.cont fun t ht => interiorSlab_subset (h.mem t ht)).sub continuousOn_id
  have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => u (γ t) - t) 0 (Ici t) t := by
    intro t ht'
    have hin := h.mem t (Ico_subset_Icc_self ht')
    have h1 : HasFDerivAt u (fderivWithin ℝ u (slab d) (γ t)) (γ t) :=
      (hs.differentiableOn one_ne_zero _ (interiorSlab_subset hin)).hasFDerivWithinAt.hasFDerivAt
        (slab_mem_nhds hin)
    have h2 := h1.comp_hasDerivWithinAt t (h.deriv t ht')
    rw [field, fderivWithin_eq_pair, split_unsplit,
      pair_A_self (ht _ (interiorSlab_subset hin))] at h2
    exact (h2.sub (hasDerivWithinAt_id t _)).congr_deriv (sub_self _)
  have := constant_of_has_deriv_right_zero hc hd t htT
  simp only [sub_zero] at this
  linarith

lemma exists_field_bound {u : (Fin (d + 1) → ℝ) → ℝ} (hs : ContDiffOn ℝ 1 u (slab d))
    (hper : Periodic u) (ht : ∀ x ∈ slab d, Timelike (grad u x)) :
    ∃ B, ∀ x ∈ slab d, ‖field u x‖ ≤ B := by
  have h1 : Continuous (unsplit : ℝ × EuclideanSpace ℝ (Fin d) → _) := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [unsplit, Fin.cons_zero]; fun_prop
    · simp only [unsplit, Fin.cons_succ]; fun_prop
  obtain ⟨B, hB⟩ := isCompact_box.exists_bound_of_continuousOn
    ((h1.comp_continuousOn (continuousOn_A hs ht)).mono (box_subset_slab (d := d)))
  refine ⟨B, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := exists_shift_mem_box hx
  have h2 := hB _ hk
  simp only [Function.comp, grad_periodic hper hx k] at h2
  exact h2

/-- **The flow of `A(du)` transports the leaves and preserves the flux `ρ A(du)`** (local volume
slicing without coordinates). Let `ρ` be of class `C¹` and the temporal solution `u` of class `C²` in the
interior of the slab, `x` an interior point and `0 ≤ T < 1 - u x`. There is a local flow `Φ` of `A(du)`
near `x`: for all `y` near `x` and `t ∈ [0, T]`, `Φ t y` is in the interior,
`∂_t Φ t y = A(du) (Φ t y)` and `u (Φ t y) = u y + t`, so `Φ t` maps the leaf `{u = h}` into `{u = h + t}`.
It is differentiable in space at `x`, and its Jacobian `J t` satisfies `ρ (Φ t x) J t = ρ x`. -/
theorem flow_slicing {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hu : IsTemporalSolution ρ u) (hρ1 : ContDiffOn ℝ 1 ρ (interiorSlab d))
    (hu2 : ContDiffOn ℝ 2 u (interiorSlab d)) {x : Fin (d + 1) → ℝ} (hx : x ∈ interiorSlab d)
    {T : ℝ} (hT0 : 0 ≤ T) (hT1 : u x + T < 1) :
    ∃ Φ : ℝ → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ), (∀ y, Φ 0 y = y) ∧
      (∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 T, Φ t y ∈ interiorSlab d ∧
        HasDerivAt (fun t => Φ t y) (field u (Φ t y)) t ∧ u (Φ t y) = u y + t) ∧
      ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (Φ t) x ∧
        ρ (Φ t x) * (fderiv ℝ (Φ t) x).det = ρ x := by
  have hV := contDiffOn_field hu2 hu.timelike
  obtain ⟨B, hB⟩ := exists_field_bound hu.smooth hu.periodic hu.timelike
  have hux : 0 < u x := by
    obtain ⟨m, M, hm⟩ := exists_isTimeFunction hu
    have h1 := hm.line_growth x (left_mem_Icc.2 zero_le_one) ⟨hx.1.le, hx.2.le⟩ hx.1.le
    rw [show line x (x 0) = x from Function.update_eq_self 0 x,
      hm.bottom (line x 0) (by simp [line])] at h1
    have := mul_pos hm.pos hx.1
    linarith
  -- a trajectory cannot leave the interior before `u` reaches `1`
  obtain ⟨γ, hγ0, hγ⟩ := SmoothFlow.exists_sol isOpen_interiorSlab hV
    (fun z hz => hB z (interiorSlab_subset hz)) hx hT0 (by
      intro S hS γ hγ0 hγ p hp
      have hev : ∀ᶠ t in 𝓝[<] S, t ∈ Ioo 0 S := Ioo_mem_nhdsLT hS.1
      have hmem : ∀ᶠ t in 𝓝[<] S, γ t ∈ slab d ∧ u (γ t) = u x + t := by
        filter_upwards [hev] with t ht
        have h1 := hγ t ht.2
        have h2 : t ∈ Icc 0 t := ⟨ht.1.le, le_rfl⟩
        exact ⟨interiorSlab_subset (h1.mem t h2), by
          rw [time_along hu.smooth hu.timelike h1 h2, hγ0]⟩
      have hcl : IsClosed (slab d) := isClosed_Icc.preimage (continuous_apply 0)
      have hps : p ∈ slab d := hcl.mem_of_tendsto hp (hmem.mono fun t ht => ht.1)
      have h3 : Tendsto (fun t => u (γ t)) (𝓝[<] S) (𝓝 (u p)) :=
        (hu.smooth.continuousOn p hps).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hp, hmem.mono fun t ht => ht.1⟩)
      have h4 : Tendsto (fun t => u (γ t)) (𝓝[<] S) (𝓝 (u x + S)) := by
        have h5 : Tendsto (fun t => u x + t) (𝓝[<] S) (𝓝 (u x + S)) :=
          (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
        exact h5.congr' (hmem.mono fun t ht => ht.2.symm)
      have h6 := tendsto_nhds_unique h3 h4
      refine ⟨lt_of_le_of_ne hps.1 fun h => ?_, lt_of_le_of_ne hps.2 fun h => ?_⟩
      · rw [hu.bottom p h.symm] at h6; linarith [hS.1]
      · rw [hu.top p h] at h6; linarith [hS.2])
  obtain ⟨Φ, h0, h1, h2, ⟨e, he, h3⟩, h4⟩ := SmoothFlow.local_flow isOpen_interiorSlab hV hγ hT0
  rw [hγ0] at h1 h2 h3 h4
  refine ⟨Φ, h0, ?_, fun t ht => ?_⟩
  · filter_upwards [h1] with y hy t ht
    refine ⟨(hy t ht).1, (hy t ht).2, ?_⟩
    have h5 : SmoothFlow.Sol (field u) (interiorSlab d) (fun t => Φ t y) T :=
      ⟨fun s hs => (hy s hs).2.continuousAt.continuousWithinAt, fun s hs => (hy s hs).1,
        fun s hs => (hy s (Ico_subset_Icc_self hs)).2.hasDerivWithinAt⟩
    have h6 := time_along hu.smooth hu.timelike h5 ht
    simpa only [h0] using h6
  · obtain ⟨M, hM, -, hdet⟩ := h4 t ht
    have hMx : HasFDerivAt (Φ t) M x := by
      have h5 := hM.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      refine h5.congr_fderiv ?_
      ext1 v; simp
    refine ⟨hMx.differentiableAt, ?_⟩
    rw [hMx.fderiv, hdet, h2 t ht]
    -- `log ρ` has the derivative `-div V` along the trajectory
    have hsub : ∀ s ∈ uIcc 0 t, s ∈ Icc 0 T := fun s hs => by
      rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
    have hld : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => Real.log (ρ (Φ s x)))
        (-SmoothFlow.divergence (field u) (γ s)) s := by
      intro s hs
      have hs' := hsub s hs
      obtain ⟨h5, h6⟩ := h3 s ⟨hs'.1, by linarith [hs'.2]⟩
      have h7 : DifferentiableAt ℝ ρ (Φ s x) :=
        (hρ1.differentiableOn one_ne_zero _ h5).differentiableAt (isOpen_interiorSlab.mem_nhds h5)
      have h8 := h7.hasFDerivAt.comp_hasDerivAt s h6
      have h9 : ρ (Φ s x) ≠ 0 := (hρ.pos _ (interiorSlab_subset h5)).ne'
      refine (h8.log h9).congr_deriv ?_
      rw [fderiv_density_field hρ hu hρ1 hu2 h5, ← h2 s hs']
      change -(ρ (Φ s x) * _) / ρ (Φ s x) = _
      field_simp
    have hdc : ContinuousOn (SmoothFlow.divergence (field u)) (interiorSlab d) := by
      have h := hV.continuousOn_fderiv_of_isOpen isOpen_interiorSlab le_rfl
      unfold SmoothFlow.divergence
      exact continuousOn_finsetSum _ fun i _ =>
        (continuous_apply i).comp_continuousOn (h.clm_apply continuousOn_const)
    have hint : IntervalIntegrable (fun s => -SmoothFlow.divergence (field u) (γ s)) volume 0 t :=
      ((hdc.comp (hγ.cont.mono hsub) fun s hs => hγ.mem s (hsub s hs)).neg).intervalIntegrable
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt hld hint
    rw [intervalIntegral.integral_neg, h0, h2 t ht] at h5
    have h6 : 0 < ρ (γ t) := hρ.pos _ (interiorSlab_subset (hγ.mem t ht))
    have h7 : 0 < ρ x := hρ.pos _ (interiorSlab_subset hx)
    rw [show ∫ s in (0 : ℝ)..t, SmoothFlow.divergence (field u) (γ s) =
      Real.log (ρ x) - Real.log (ρ (γ t)) by linarith, Real.exp_sub, Real.exp_log h6,
      Real.exp_log h7]
    field_simp

end EntropicTime.Leaves
