module

public import Mathlib
public import EntropicTime.Sobolev10

/-!
# Complements: uniqueness of the maximizer as a function

`Duality.lean` and `Trajectories.lean` show that two maximizers have the same differential almost
everywhere. Here the functions themselves are shown to be equal almost everywhere for the measure
`μ = ρ dx`, for every density `ρ ≥ 0`, which may vanish on a set of positive measure and need not be
bounded.

* Part 1 (Lemma 2.5): the law of a maximizer `u` under `μ` is the uniform law on `[0, 1]`, and two
  maximizers agree `μ`-almost everywhere (Corollary 7.13, Theorem 2.6(a)). No trajectories are used.
* Part 2: for a measure foliated by trajectories, the value of a maximizer is the parameter of the
  trajectory (`value_eq_parameter`, first proved in the independent verification of `Duality.lean`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.Complement
open EntropicTime.Sobolev

variable {d : ℕ}

/-! ## Part 1: relabeling and lattice -/

/-- A class of functions stable by minimum, maximum and relabeling, such as the periodic functions. -/
structure IsStable (P : ((Fin (d + 1) → ℝ) → ℝ) → Prop) : Prop where
  inf : ∀ u v, P u → P v → P fun x => min (u x) (v x)
  sup : ∀ u v, P u → P v → P fun x => max (u x) (v x)
  comp : ∀ u, P u → ∀ g : ℝ → ℝ, P fun x => g (u x)

lemma isStable_periodic : IsStable (d := d) Periodic where
  inf u v hu hv x hx k := by simp only [hu x hx k, hv x hx k]
  sup u v hu hv x hx k := by simp only [hu x hx k, hv x hx k]
  comp u hu g x hx k := by simp only [hu x hx k]

/-- `u` maximizes the entropy for `μ` among the isotone functions of the class `P`, and the maximum is
finite. -/
structure IsMax (μ : Measure (Fin (d + 1) → ℝ)) (P : ((Fin (d + 1) → ℝ) → ℝ) → Prop)
    (u : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  isotone : IsIsotone u
  mem : P u
  entropy_le : ∀ σ, IsIsotone σ → P σ → entropy μ (grad σ) ≤ entropy μ (grad u)
  ne_bot : entropy μ (grad u) ≠ ⊥
  ne_top : entropy μ (grad u) ≠ ⊤

section
variable {μ : Measure (Fin (d + 1) → ℝ)} {P : ((Fin (d + 1) → ℝ) → ℝ) → Prop}
  {u v : (Fin (d + 1) → ℝ) → ℝ}

lemma ae_of_volume (hμ : μ ≪ volume.restrict (openSlab d)) {Q : (Fin (d + 1) → ℝ) → Prop}
    (h : ∀ᵐ x, x ∈ openSlab d → Q x) : ∀ᵐ x ∂μ, x ∈ openSlab d ∧ Q x := by
  refine hμ.ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_openSlab, ae_restrict_of_ae h] with x h1 h2
  exact ⟨h1, h2 h1⟩

lemma aesm_grad_ac (hμ : μ ≪ volume.restrict (openSlab d)) (σ : (Fin (d + 1) → ℝ) → ℝ) :
    AEStronglyMeasurable (grad σ) μ := by
  refine ((measurable_grad_indicator σ).aestronglyMeasurable (μ := μ)).congr ?_
  filter_upwards [hμ.ae_le (ae_restrict_mem measurableSet_openSlab)] with x hx
  exact indicator_of_mem hx _

lemma aem_isotone (hμ : μ ≪ volume.restrict (openSlab d)) (hu : IsIsotone u) : AEMeasurable u μ := by
  refine (((isGlobal_ext_of_isotone hu).aemeasurable.mono_measure Measure.restrict_le_self).mono_ac
    hμ).congr ?_
  filter_upwards [hμ.ae_le (ae_restrict_mem measurableSet_openSlab)] with x hx
  exact ext_of_mem u hx

/-- A field with finite entropy is timelike almost everywhere, with `log (q p)` integrable. -/
lemma of_entropy_finite {p : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)}
    (hp : AEStronglyMeasurable p μ) (h1 : entropy μ p ≠ ⊥) (h2 : entropy μ p ≠ ⊤) :
    (∀ᵐ x ∂μ, Timelike (p x)) ∧ Integrable (fun x => 1 / 2 * Real.log (q (p x))) μ := by
  have hneg : ∫⁻ x, (-F (p x)).toENNReal ∂μ ≠ ⊤ := fun htop => h1 (by
    rw [entropy, eintegral, htop]; simp)
  refine of_entropy_ne_bot hp (fun htop => h2 ?_) h1
  rw [entropy, eintegral, htop, ← EReal.coe_ennreal_toReal hneg]; simp

lemma IsMax.timelike (hμ : μ ≪ volume.restrict (openSlab d)) (hu : IsMax μ P u) :
    (∀ᵐ x ∂μ, Timelike (grad u x)) ∧ Integrable (fun x => 1 / 2 * Real.log (q (grad u x))) μ :=
  of_entropy_finite (aesm_grad_ac hμ u) hu.ne_bot hu.ne_top

lemma isIsotone_comp (hu : IsIsotone u) {g : ℝ → ℝ} (hg : MonotoneOn g (Icc 0 1))
    (h0 : g 0 = 0) (h1 : g 1 = 1) : IsIsotone fun x => g (u x) := by
  refine ⟨fun x hx => ?_, fun x hx y hy h => hg (hu.mem_Icc x hx) (hu.mem_Icc y hy) (hu.isotone x hx y hy h)⟩
  have h := hu.mem_Icc x hx
  constructor
  · rw [← h0]; exact hg (by simp) h h.1
  · rw [← h1]; exact hg h (by simp) h.2

lemma grad_comp {x : Fin (d + 1) → ℝ} (hx : x ∈ openSlab d) (hu : DifferentiableAt ℝ u x) {g : ℝ → ℝ}
    {g' : ℝ} (hg : HasDerivAt g g' (u x)) : grad (fun x => g (u x)) x = g' • grad u x := by
  have h : HasFDerivAt (fun x => g (u x)) (g' • fderiv ℝ u x) x := hg.comp_hasFDerivAt x hu.hasFDerivAt
  rw [grad_eq _ hx, grad_eq _ hx, h.fderiv]
  ext i <;> simp

lemma log_q_smul {p : ℝ × EuclideanSpace ℝ (Fin d)} {a : ℝ} (ha : 0 < a) (hp : Timelike p) :
    Timelike (a • p) ∧ 1 / 2 * Real.log (q (a • p)) = Real.log a + 1 / 2 * Real.log (q p) := by
  constructor
  · simp only [Timelike, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      smul_eq_mul]
    exact mul_lt_mul_of_pos_left hp ha
  · rw [q_smul, Real.log_mul (by positivity) hp.q_pos.ne', Real.log_pow]; push_cast; ring

/-- `log (1 + x) ≥ x - 2 x²` for `|x| ≤ 1/2`. -/
lemma sub_sq_le_log {x : ℝ} (hx : |x| ≤ 1 / 2) : x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have h3 : 0 < 1 + x := by linarith
  have h4 := Real.one_sub_inv_le_log_of_pos h3
  refine le_trans ?_ h4
  rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring, le_div_iff₀ h3]
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2 * x by linarith)]

/-- **Variation by relabeling** (Lemma 2.5(a)): if `u` is a maximizer, `∫ φ'(u) dμ = 0` for every
`φ` of class `C¹` with `φ(0) = φ(1) = 0`. -/
theorem IsMax.integral_deriv_eq_zero [IsProbabilityMeasure μ] (hμ : μ ≪ volume.restrict (openSlab d))
    (hP : IsStable P) (hu : IsMax μ P u) {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hc : Continuous f') (h0 : f 0 = 0) (h1 : f 1 = 0) : ∫ x, f' (u x) ∂μ = 0 := by
  obtain ⟨hT, hi⟩ := hu.timelike hμ
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hM1 : ∀ t ∈ Icc (0 : ℝ) 1, |f' t| ≤ |M| + 1 := fun t ht => by
    have := hM t ht; rw [Real.norm_eq_abs] at this; linarith [le_abs_self M]
  set K := |M| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hin : ∀ᵐ x ∂μ, x ∈ openSlab d ∧ DifferentiableAt ℝ u x :=
    ae_of_volume hμ (ae_differentiableAt_of_isotone hu.isotone)
  have hb : ∀ᵐ x ∂μ, |f' (u x)| ≤ K := hin.mono fun x hx =>
    hM1 _ (hu.isotone.mem_Icc x (openSlab_subset hx.1))
  have hm : AEMeasurable (fun x => f' (u x)) μ := hc.measurable.comp_aemeasurable (aem_isotone hμ hu.isotone)
  have hfi : Integrable (fun x => f' (u x)) μ :=
    (integrable_const K).mono' hm.aestronglyMeasurable (hb.mono fun x hx => by simpa using hx)
  set I := ∫ x, f' (u x) ∂μ with hI
  -- the inequality for each small parameter
  have key : ∀ e : ℝ, |e| * K ≤ 1 / 2 → e * I ≤ e ^ 2 * (2 * K ^ 2) := by
    intro e he
    have hsm : ∀ t ∈ Icc (0 : ℝ) 1, |e * f' t| ≤ 1 / 2 := fun t ht => by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hM1 t ht) (abs_nonneg e)).trans he
    let g : ℝ → ℝ := fun t => t + e * f t
    have hg : ∀ t, HasDerivAt g (1 + e * f' t) t := fun t => (hasDerivAt_id t).add ((hf t).const_mul e)
    have hgm : MonotoneOn g (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ => (hg t).continuousAt.continuousWithinAt)
        (fun t _ => (hg t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hg t).deriv]; linarith [(abs_le.1 (hsm t (Ioo_subset_Icc_self ht))).1]
    have hσ := isIsotone_comp hu.isotone hgm (by simp [g, h0]) (by simp [g, h1])
    have hle := hu.entropy_le _ hσ (hP.comp u hu.mem g)
    have hall : ∀ᵐ x ∂μ, |e * f' (u x)| ≤ 1 / 2 := hin.mono fun x hx =>
      hsm _ (hu.isotone.mem_Icc x (openSlab_subset hx.1))
    have hlog : Integrable (fun x => Real.log (1 + e * f' (u x))) μ := by
      refine (integrable_const (Real.log 2)).mono'
        (Real.measurable_log.comp_aemeasurable ((hm.const_mul e).const_add 1)).aestronglyMeasurable ?_
      filter_upwards [hall] with x hx
      obtain ⟨a1, a2⟩ := abs_le.1 hx
      have h2 : Real.log (1 / 2) ≤ Real.log (1 + e * f' (u x)) :=
        Real.log_le_log (by norm_num) (by linarith)
      have h3 : Real.log (1 + e * f' (u x)) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      rw [one_div, Real.log_inv] at h2
      exact abs_le.2 ⟨h2, h3⟩
    have hgr : ∀ᵐ x ∂μ, Timelike (grad (fun x => g (u x)) x) ∧
        1 / 2 * Real.log (q (grad (fun x => g (u x)) x)) =
          Real.log (1 + e * f' (u x)) + 1 / 2 * Real.log (q (grad u x)) := by
      filter_upwards [hin, hT, hall] with x hx h2 h3
      rw [grad_comp hx.1 hx.2 (hg (u x))]
      exact log_q_smul (by linarith [(abs_le.1 h3).1]) h2
    have hi' : Integrable (fun x => 1 / 2 * Real.log (q (grad (fun x => g (u x)) x))) μ :=
      (hlog.add hi).congr (hgr.mono fun x hx => hx.2.symm)
    rw [entropy_eq_integral (hgr.mono fun x hx => hx.1) hi', entropy_eq_integral hT hi,
      EReal.coe_le_coe_iff, integral_congr_ae (hgr.mono fun x hx => hx.2), integral_add hlog hi] at hle
    have h4 : ∫ x, (e * f' (u x) - e ^ 2 * (2 * K ^ 2)) ∂μ ≤ ∫ x, Real.log (1 + e * f' (u x)) ∂μ := by
      refine integral_mono_ae ((hfi.const_mul e).sub (integrable_const _)) hlog ?_
      filter_upwards [hall, hb] with x h5 h6
      refine le_trans ?_ (sub_sq_le_log h5)
      have h7 : (f' (u x)) ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h6 2
      nlinarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg e)]
    rw [integral_sub (hfi.const_mul e) (integrable_const _), MeasureTheory.integral_const_mul] at h4
    simp only [MeasureTheory.integral_const, probReal_univ, smul_eq_mul, one_mul] at h4
    linarith
  -- the two signs
  have hpos : ∀ e : ℝ, 0 < e → e * K ≤ 1 / 2 → |I| ≤ e * (2 * K ^ 2) := fun e he h2 => by
    have h3 := key e (by rwa [abs_of_pos he])
    have h4 := key (-e) (by rwa [abs_neg, abs_of_pos he])
    refine abs_le.2 ⟨?_, ?_⟩
    · by_contra hcon
      nlinarith [mul_pos he (show 0 < -(e * (2 * K ^ 2)) - I by linarith)]
    · by_contra hcon
      nlinarith [mul_pos he (show 0 < I - e * (2 * K ^ 2) by linarith)]
  by_contra hne
  have hI0 : 0 < |I| := abs_pos.2 hne
  have h5 := hpos (min (1 / (2 * K)) (|I| / (4 * K ^ 2))) (by positivity) (by
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hK0.le).trans (le_of_eq ?_); field_simp)
  have h6 : min (1 / (2 * K)) (|I| / (4 * K ^ 2)) * (2 * K ^ 2) ≤ |I| / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (le_of_eq ?_); field_simp; norm_num
  linarith

/-- The mean of a maximizer is `1/2`. -/
lemma IsMax.mean [IsProbabilityMeasure μ] (hμ : μ ≪ volume.restrict (openSlab d))
    (hP : IsStable P) (hu : IsMax μ P u) : Integrable u μ ∧ ∫ x, u x ∂μ = 1 / 2 := by
  have hui : Integrable u μ := by
    refine (integrable_const (1 : ℝ)).mono' (aem_isotone hμ hu.isotone).aestronglyMeasurable ?_
    filter_upwards [hμ.ae_le (ae_restrict_mem measurableSet_openSlab)] with x hx
    have := hu.isotone.mem_Icc x (openSlab_subset hx)
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  refine ⟨hui, ?_⟩
  have h := hu.integral_deriv_eq_zero hμ hP (f := fun t => t - t ^ 2) (f' := fun t => 1 - 2 * t)
    (fun t => by
      have h := (hasDerivAt_id t).sub (hasDerivAt_pow 2 t)
      refine h.congr_deriv ?_; norm_num) (by fun_prop) (by simp) (by simp)
  rw [integral_sub (integrable_const 1) (hui.const_mul 2), MeasureTheory.integral_const_mul] at h
  simp at h; linarith

/-- **The law of a maximizer is uniform** (Lemma 2.5(a)): `u_# μ = Leb [0, 1]`. -/
theorem IsMax.map_eq [IsProbabilityMeasure μ] (hμ : μ ≪ volume.restrict (openSlab d))
    (hP : IsStable P) (hu : IsMax μ P u) : μ.map u = volume.restrict (Icc (0 : ℝ) 1) := by
  have hm := aem_isotone hμ hu.isotone
  have : IsProbabilityMeasure (μ.map u) := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun k => ?_
  rw [integral_map hm k.continuous.aestronglyMeasurable]
  set m := ∫ t in (0 : ℝ)..1, k t
  have h := hu.integral_deriv_eq_zero hμ hP (f := fun t => (∫ s in (0 : ℝ)..t, k s) - t * m)
    (f' := fun t => k t - m) (fun t => by
      have h := (intervalIntegral.integral_hasDerivAt_right (k.continuous.intervalIntegrable 0 t)
        (k.continuous.stronglyMeasurableAtFilter _ _) k.continuous.continuousAt).sub
        ((hasDerivAt_id t).mul_const m)
      refine h.congr_deriv ?_; ring) (by fun_prop) (by simp) (by simp [m])
  have hki : Integrable (fun x => k (u x)) μ :=
    (integrable_const ‖k‖).mono' (k.continuous.measurable.comp_aemeasurable hm).aestronglyMeasurable
      (ae_of_all _ fun x => k.norm_coe_le_norm _)
  rw [integral_sub hki (integrable_const _)] at h
  simp only [MeasureTheory.integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  linarith

/-- The differentials of the minimum and of the maximum are those of the two functions. -/
lemma ae_grad_min_max (hμ : μ ≪ volume.restrict (openSlab d)) (hu : IsIsotone u) (hv : IsIsotone v)
    (hn : IsIsotone fun x => min (u x) (v x)) (hx : IsIsotone fun x => max (u x) (v x)) :
    ∀ᵐ x ∂μ, (grad (fun x => min (u x) (v x)) x = grad u x ∧ grad (fun x => max (u x) (v x)) x = grad v x) ∨
      (grad (fun x => min (u x) (v x)) x = grad v x ∧ grad (fun x => max (u x) (v x)) x = grad u x) := by
  have h := ae_of_volume hμ (((ae_differentiableAt_of_isotone hu).and
    (ae_differentiableAt_of_isotone hv)).and ((ae_differentiableAt_of_isotone hn).and
      (ae_differentiableAt_of_isotone hx)) |>.mono fun x hx h =>
        (⟨hx.1.1 h, hx.1.2 h, hx.2.1 h, hx.2.2 h⟩ : DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x ∧
          DifferentiableAt ℝ (fun x => min (u x) (v x)) x ∧
          DifferentiableAt ℝ (fun x => max (u x) (v x)) x))
  filter_upwards [h] with x ⟨hs, h1, h2, h3, h4⟩
  rcases lt_trichotomy (u x) (v x) with hlt | he | hlt
  · have hev := h1.continuousAt.eventually_lt h2.continuousAt hlt
    exact Or.inl ⟨grad_congr hs (EventuallyEq.fderiv_eq (hev.mono fun y hy => min_eq_left hy.le)),
      grad_congr hs (EventuallyEq.fderiv_eq (hev.mono fun y hy => max_eq_right hy.le))⟩
  · refine Or.inl ⟨grad_congr hs ?_, grad_congr hs ?_⟩
    · exact (fderiv_eq_of_le (fun y => min_le_left _ _) (by simp [he]) h3 h1).symm
    · exact fderiv_eq_of_le (fun y => le_max_right _ _) (by simp [he]) h2 h4
  · have hev := h2.continuousAt.eventually_lt h1.continuousAt hlt
    exact Or.inr ⟨grad_congr hs (EventuallyEq.fderiv_eq (hev.mono fun y hy => min_eq_right hy.le)),
      grad_congr hs (EventuallyEq.fderiv_eq (hev.mono fun y hy => max_eq_left hy.le))⟩

/-- **Uniqueness of the maximizer as a function** (Lemma 2.5(b), Corollary 7.13): two maximizers are
equal almost everywhere for `μ`. The measure `μ` is any probability that is absolutely continuous on the
open slab: its density may vanish on a set of positive measure, and no bound is assumed. -/
theorem IsMax.ae_eq [IsProbabilityMeasure μ] (hμ : μ ≪ volume.restrict (openSlab d))
    (hP : IsStable P) (hu : IsMax μ P u) (hv : IsMax μ P v) : u =ᵐ[μ] v := by
  have hn : IsIsotone fun x => min (u x) (v x) :=
    ⟨fun x hx => ⟨le_min (hu.isotone.mem_Icc x hx).1 (hv.isotone.mem_Icc x hx).1,
      (min_le_left _ _).trans (hu.isotone.mem_Icc x hx).2⟩,
      fun x hx y hy h => min_le_min (hu.isotone.isotone x hx y hy h) (hv.isotone.isotone x hx y hy h)⟩
  have hx : IsIsotone fun x => max (u x) (v x) :=
    ⟨fun x hx => ⟨(hu.isotone.mem_Icc x hx).1.trans (le_max_left _ _),
      max_le (hu.isotone.mem_Icc x hx).2 (hv.isotone.mem_Icc x hx).2⟩,
      fun x hx y hy h => max_le_max (hu.isotone.isotone x hx y hy h) (hv.isotone.isotone x hx y hy h)⟩
  have hPn := hP.inf u v hu.mem hv.mem
  have hPx := hP.sup u v hu.mem hv.mem
  obtain ⟨tu, iu⟩ := hu.timelike hμ
  obtain ⟨tv, iv⟩ := hv.timelike hμ
  have hgr := ae_grad_min_max hμ hu.isotone hv.isotone hn hx
  set N := fun x => min (u x) (v x)
  set X := fun x => max (u x) (v x)
  have hint : ∀ w : (Fin (d + 1) → ℝ) → ℝ, (∀ᵐ x ∂μ, grad w x = grad u x ∨ grad w x = grad v x) →
      (∀ᵐ x ∂μ, Timelike (grad w x)) ∧ Integrable (fun x => 1 / 2 * Real.log (q (grad w x))) μ := by
    intro w hw
    refine ⟨?_, (iu.norm.add iv.norm).mono' (aem_logq (aesm_grad_ac hμ w)).aestronglyMeasurable ?_⟩
    · filter_upwards [hw, tu, tv] with x h1 h2 h3
      rcases h1 with h1 | h1 <;> rw [h1] <;> assumption
    · filter_upwards [hw] with x h1
      simp only [Pi.add_apply]
      rcases h1 with h1 | h1 <;> rw [h1]
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨tn, i_n⟩ := hint N (hgr.mono fun x h => h.imp (fun h => h.1) fun h => h.1)
  obtain ⟨tx, ix⟩ := hint X (hgr.mono fun x h => (h.imp (fun h => h.2) fun h => h.2).symm)
  have e1 := entropy_eq_integral tu iu
  have e2 := entropy_eq_integral tv iv
  have e3 := entropy_eq_integral tn i_n
  have e4 := entropy_eq_integral tx ix
  have huv := le_antisymm (hv.entropy_le u hu.isotone hu.mem) (hu.entropy_le v hv.isotone hv.mem)
  have l3 := hu.entropy_le N hn hPn
  have l4 := hu.entropy_le X hx hPx
  have hsum : ∫ x, 1 / 2 * Real.log (q (grad N x)) ∂μ + ∫ x, 1 / 2 * Real.log (q (grad X x)) ∂μ =
      ∫ x, 1 / 2 * Real.log (q (grad u x)) ∂μ + ∫ x, 1 / 2 * Real.log (q (grad v x)) ∂μ := by
    rw [← integral_add i_n ix, ← integral_add iu iv]
    refine integral_congr_ae (hgr.mono fun x h => ?_)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2]
    ring
  have hN : entropy μ (grad N) = entropy μ (grad u) := by
    rw [e1, e2, EReal.coe_eq_coe_iff] at huv
    rw [e4, e1, EReal.coe_le_coe_iff] at l4
    rw [e3, e1, EReal.coe_le_coe_iff] at l3
    rw [e3, e1, EReal.coe_eq_coe_iff]; linarith
  have hX : entropy μ (grad X) = entropy μ (grad u) := by
    rw [e1, e2, EReal.coe_eq_coe_iff] at huv
    rw [e4, e1, EReal.coe_le_coe_iff] at l4
    rw [e3, e1, EReal.coe_le_coe_iff] at l3
    rw [e4, e1, EReal.coe_eq_coe_iff]; linarith
  have mN : IsMax μ P N := ⟨hn, hPn, fun σ h1 h2 => hN ▸ hu.entropy_le σ h1 h2, hN ▸ hu.ne_bot,
    hN ▸ hu.ne_top⟩
  have mX : IsMax μ P X := ⟨hx, hPx, fun σ h1 h2 => hX ▸ hu.entropy_le σ h1 h2, hX ▸ hu.ne_bot,
    hX ▸ hu.ne_top⟩
  obtain ⟨jn, an⟩ := mN.mean hμ hP
  obtain ⟨jx, ax⟩ := mX.mean hμ hP
  have h0 : ∫ x, (X x - N x) ∂μ = 0 := by rw [integral_sub jx jn, an, ax, sub_self]
  have h1 : 0 ≤ fun x => X x - N x := fun x => sub_nonneg.2 (min_le_max)
  filter_upwards [(integral_eq_zero_iff_of_nonneg h1 (jx.sub jn)).1 h0] with x h2
  have h3 : max (u x) (v x) = min (u x) (v x) := sub_eq_zero.1 h2
  exact le_antisymm ((le_max_left _ _).trans (h3.le.trans (min_le_right _ _)))
    ((le_max_right _ _).trans (h3.le.trans (min_le_left _ _)))

end

/-! ### The flat slab `[0, 1] × ℝ ^ d / ℤ ^ d` with a density -/

section
variable {ρ : (Fin (d + 1) → ℝ) → ℝ}

lemma mass_ac (ρ : (Fin (d + 1) → ℝ) → ℝ) : mass ρ ≪ volume.restrict (openSlab d) := by
  refine (withDensity_absolutelyContinuous _ _).trans ?_
  have h : (box d ∩ openSlab d : Set _) =ᵐ[volume] box d := by
    have h1 := (ae_restrict_iff' measurableSet_box).1 (ae_box_interior (d := d))
    filter_upwards [h1] with x hx
    exact Iff.intro (fun h => h.1) (fun h => ⟨h, (hx h).2⟩)
  rw [← Measure.restrict_congr_set h]
  exact Measure.absolutelyContinuous_of_le (Measure.restrict_mono inter_subset_right le_rfl)

/-- If `ρ log ρ` is integrable, the entropy of an isotone function is not `+∞`. -/
lemma entropy_ne_top (hρ : AEMeasurable ρ (volume.restrict (box d)))
    (hρ0 : ∀ᵐ x ∂(volume.restrict (box d)), 0 ≤ ρ x)
    (hlog : IntegrableOn (fun x => ρ x * Real.log (ρ x)) (box d)) {σ : (Fin (d + 1) → ℝ) → ℝ}
    (hσ : IsIsotone σ) (hσ' : Periodic σ) : entropy (mass ρ) (grad σ) ≠ ⊤ := by
  have h1 : ∫⁻ x, (F (grad σ x)).toENNReal ∂(mass ρ) ≠ ⊤ := by
    rw [lintegral_mass hρ]
    have h2 : ∫⁻ x in box d, ENNReal.ofReal (ρ x) * (F (grad σ x)).toENNReal ≤
        ∫⁻ x in box d, (‖ρ x * Real.log (ρ x)‖ₑ + (1 + ENNReal.ofReal (fderiv ℝ (reg σ) x (e₀ d)))) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hρ0, ae_box (ae_reg hσ)] with x h3 h4
      have h5 : fderiv ℝ (reg σ) x (e₀ d) = (grad σ x).1 := by rw [← h4.2.2.2.2, grad_eq _ h4.1]
      rw [h5]
      by_cases hT : Timelike (grad σ x)
      · have h6 := hT.fst_pos
        rw [F_of_timelike hT, EReal.real_coe_toENNReal, ← ENNReal.ofReal_mul h3,
          Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h6.le,
          ← ENNReal.ofReal_add (abs_nonneg _) (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h7 : 1 / 2 * Real.log (q (grad σ x)) ≤ Real.log (grad σ x).1 := by
          have h8 : Real.log (q (grad σ x)) ≤ Real.log ((grad σ x).1 ^ 2) :=
            Real.log_le_log hT.q_pos (by unfold q; nlinarith [sq_nonneg ‖(grad σ x).2‖])
          rw [Real.log_pow] at h8; push_cast at h8; linarith
        rcases h3.eq_or_lt with h8 | h8
        · rw [← h8]; simp; linarith
        · have h9 := Real.log_le_sub_one_of_pos (div_pos h6 h8)
          rw [Real.log_div h6.ne' h8.ne'] at h9
          have h10 := mul_le_mul_of_nonneg_left (h7.trans (by linarith :
            Real.log (grad σ x).1 ≤ Real.log (ρ x) + ((grad σ x).1 / ρ x - 1))) h3
          have h11 : ρ x * (Real.log (ρ x) + ((grad σ x).1 / ρ x - 1)) =
              ρ x * Real.log (ρ x) + (grad σ x).1 - ρ x := by field_simp; ring
          linarith [le_abs_self (ρ x * Real.log (ρ x))]
      · simp [F_of_not_timelike hT]
    refine ne_top_of_le_ne_top ?_ h2
    rw [lintegral_add_left' hlog.1.eNorm, lintegral_add_left measurable_const]
    refine ENNReal.add_ne_top.2 ⟨hlog.2.ne, ENNReal.add_ne_top.2 ⟨by simp [volume_box], ?_⟩⟩
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_slope_le (isReg_reg hσ hσ'))
  rw [entropy, eintegral]
  intro h
  by_cases h3 : ∫⁻ x, (-F (grad σ x)).toENNReal ∂(mass ρ) = ⊤
  · rw [h3] at h; simp at h
  · rw [← EReal.coe_ennreal_toReal h1, ← EReal.coe_ennreal_toReal h3, ← EReal.coe_sub] at h
    exact EReal.coe_ne_top _ h

lemma isMax_of_isMaximizer (hρ : AEMeasurable ρ (volume.restrict (box d)))
    (hρ0 : ∀ᵐ x ∂(volume.restrict (box d)), 0 ≤ ρ x)
    (hlog : IntegrableOn (fun x => ρ x * Real.log (ρ x)) (box d)) {u : (Fin (d + 1) → ℝ) → ℝ}
    [IsProbabilityMeasure (mass ρ)] (hu : IsMaximizer ρ u) : IsMax (mass ρ) Periodic u := by
  refine ⟨hu.isotone, hu.periodic, hu.entropy_le, ?_, entropy_ne_top hρ hρ0 hlog hu.isotone hu.periodic⟩
  have h1 : grad (fun x : Fin (d + 1) → ℝ => x 0) =ᵐ[mass ρ] fun _ => (1, 0) := by
    refine mass_ae ?_
    filter_upwards [ae_box_interior] with x hx
    have h2 : HasFDerivAt (fun x : Fin (d + 1) → ℝ => x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).hasFDerivAt
    rw [grad_eq _ (show x ∈ openSlab d from hx.2), h2.fderiv]
    ext i <;> simp
  have h3 := hu.entropy_le _ isIsotone_time periodic_time
  rw [entropy_congr h1, entropy_eq_integral (ae_of_all _ fun _ => by simp [Timelike])
    (integrable_const _)] at h3
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h3

/-- **Uniqueness of the entropic time for a density `ρ ≥ 0`** (Corollary 7.13, and Theorem 2.6(a) if
`ρ > 0`), on the flat slab `[0, 1] × ℝ ^ d / ℤ ^ d`, for every `d`. Let `ρ ≥ 0` be measurable, of integral
one, with `ρ log ρ` integrable. Two maximizers of the entropy among all isotone functions with values in
`[0, 1]` are equal almost everywhere for `ρ dx`; if `ρ > 0` almost everywhere they are equal almost
everywhere. Moreover the values of a maximizer are uniformly distributed on `[0, 1]`.

Differences with the article: the region is the flat slab with toric sections, instead of a globally
hyperbolic slab with a general metric; the functional differs from `𝓢_ρ` by the finite constant
`(1 / D) ∫ ρ log ρ`. The statement is about given maximizers: existence is `Sobolev.exists_isMaximizer`,
for a density between two positive bounds. -/
theorem maximizer_unique (hρ : AEMeasurable ρ (volume.restrict (box d)))
    (hρ0 : ∀ᵐ x ∂(volume.restrict (box d)), 0 ≤ ρ x) (hρ1 : ∫ x in box d, ρ x = 1)
    (hlog : IntegrableOn (fun x => ρ x * Real.log (ρ x)) (box d)) {u v : (Fin (d + 1) → ℝ) → ℝ}
    (hu : IsMaximizer ρ u) (hv : IsMaximizer ρ v) :
    (∀ᵐ x ∂(volume.restrict (box d)), 0 < ρ x → u x = v x) ∧
    ((∀ᵐ x ∂(volume.restrict (box d)), 0 < ρ x) → u =ᵐ[volume.restrict (box d)] v) ∧
    (mass ρ).map u = volume.restrict (Icc (0 : ℝ) 1) := by
  have hi : IntegrableOn ρ (box d) := by
    by_contra h; rw [integral_undef h] at hρ1; exact zero_ne_one hρ1
  have : IsProbabilityMeasure (mass ρ) := by
    refine ⟨?_⟩
    rw [mass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hρ0, hρ1, ENNReal.ofReal_one]
  have mu := isMax_of_isMaximizer hρ hρ0 hlog hu
  have h := mu.ae_eq (mass_ac ρ) isStable_periodic (isMax_of_isMaximizer hρ hρ0 hlog hv)
  have h' : ∀ᵐ x ∂(volume.restrict (box d)), 0 < ρ x → u x = v x := by
    rw [EventuallyEq, mass, ae_withDensity_iff' hρ.ennreal_ofReal] at h
    exact h.mono fun x hx hp => hx (ENNReal.ofReal_pos.2 hp).ne'
  exact ⟨h', fun hp => by filter_upwards [h', hp] with x h1 h2 using h1 h2,
    mu.map_eq (mass_ac ρ) isStable_periodic⟩

end

/-! ## Part 2: along the trajectories

The next three statements were first proved in the independent verification of `Duality.lean` and
`Trajectories.lean`. Here `μ` need not be absolutely continuous. -/

/-- A monotone `f : (0,1) → [0,1]` with `f' = 1` almost everywhere is the identity. -/
lemma eq_id_of_deriv_eq_one {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo 0 1))
    (h01 : ∀ s ∈ Ioo (0 : ℝ) 1, f s ∈ Icc (0 : ℝ) 1)
    (hd : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), HasDerivAt f 1 s) :
    ∀ s ∈ Ioo (0 : ℝ) 1, f s = s := by
  -- growth on `[a, b]`
  have key : ∀ a b, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a ≤ b → b - a ≤ f b - f a := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
    have h1 := (hf.mono (show uIcc a b ⊆ Ioo 0 1 by
      rwa [uIcc_of_le hab])).intervalIntegral_deriv_mem_uIcc.2
    rw [max_eq_right (sub_nonneg.2 (hf ha hb hab))] at h1
    have h2 : ∫ x in a..b, deriv f x = ∫ _ in a..b, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h3 := (ae_restrict_iff' measurableSet_Ioo).1 hd
      filter_upwards [h3] with x hx hx'
      rw [uIoc_of_le hab] at hx'
      exact (hx (hsub ⟨hx'.1.le, hx'.2⟩)).deriv
    rw [h2] at h1
    simpa using h1
  intro s hs
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set b := max s (1 - ε / 2) with hb
    have hb1 : b ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_le (le_max_left _ _), max_lt hs.2 (by linarith)⟩
    linarith [key s b hs hb1 (le_max_left _ _), (h01 b hb1).2, le_max_right s (1 - ε / 2)]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set a := min s (ε / 2) with ha
    have ha1 : a ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hs.1 (by linarith), (min_le_left _ _).trans_lt hs.2⟩
    linarith [key a s ha1 hs (min_le_left _ _), (h01 a ha1).1, min_le_right s (ε / 2)]

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure (Fin (d + 1) → ℝ)}
  {p : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)} {α : Measure Ω}
  {Γ : Ω × ℝ → (Fin (d + 1) → ℝ)}

/-- If `dσ = p` almost everywhere, the value of `σ` is the parameter of the trajectory. -/
theorem value_eq_parameter [SFinite α] (h : IsFoliated μ p α Γ) (ht : ∀ᵐ x ∂μ, Timelike (p x))
    {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) (he : grad σ =ᵐ[μ] p) :
    ∀ᵐ ω ∂α, ∀ s ∈ Ioo (0 : ℝ) 1, σ (Γ (ω, s)) = s := by
  have h1 : ∀ᵐ x ∂μ, grad σ x = p x ∧ Timelike (p x) := he.and ht
  rw [← h.map_eq] at h1
  have h2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map h.measurable.aemeasurable h1)
  filter_upwards [h2, h.interior, h.causal, h.deriv] with ω h3 hi hc hd
  have hin : ∀ s ∈ Ioo (0 : ℝ) 1, Γ (ω, s) ∈ slab d := fun s hs => ⟨(hi s hs).1.le, (hi s hs).2.le⟩
  refine eq_id_of_deriv_eq_one (f := fun s => σ (Γ (ω, s)))
    (fun s hs s' hs' hss => hσ.isotone _ (hin s hs) _ (hin s' hs') (hc s hs s' hs' hss))
    (fun s hs => hσ.mem_Icc _ (hin s hs)) ?_
  filter_upwards [h3, hd, ae_restrict_mem measurableSet_Ioo] with s h4 h5 hs
  have hdiff : DifferentiableWithinAt ℝ σ (slab d) (Γ (ω, s)) := by
    by_contra hn
    have h0 : grad σ (Γ (ω, s)) = 0 := by
      ext <;> simp [grad, fderivWithin_zero_of_not_differentiableWithinAt hn]
    have := h4.2
    rw [← h4.1, h0] at this
    simp [Timelike] at this
  have h6 := (hdiff.hasFDerivWithinAt.hasFDerivAt (slab_mem_nhds (hi s hs))).comp_hasDerivAt s h5
  rw [fderivWithin_eq_pair, split_unsplit, h4.1, pair_A_self h4.2] at h6
  exact h6

/-- **Uniqueness of the maximizer as a function**, `μ`-almost everywhere (Corollary 7.13 for foliated
measures; `μ` may vanish on open sets). -/
theorem foliated_maximizer_unique [IsProbabilityMeasure α] (h : IsFoliated μ p α Γ)
    (hp : Measurable p) (ht : ∀ᵐ x ∂μ, Timelike (p x))
    (hpi : Integrable (fun x => 1 / 2 * Real.log (q (p x))) μ)
    {σ σ' : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) (hσ' : IsIsotone σ')
    (hm : Measurable σ) (hm' : Measurable σ')
    (h1 : entropy μ (grad σ) = entropy μ p) (h2 : entropy μ (grad σ') = entropy μ p) :
    σ =ᵐ[μ] σ' := by
  have e1 := value_eq_parameter h ht hσ ((h.calibration hp ht hpi hσ).2.1 h1)
  have e2 := value_eq_parameter h ht hσ' ((h.calibration hp ht hpi hσ').2.1 h2)
  rw [EventuallyEq, ← h.map_eq, ae_map_iff h.measurable.aemeasurable (measurableSet_eq_fun hm hm'),
    Measure.ae_prod_iff_ae_ae (p := fun z => σ (Γ z) = σ' (Γ z))
      (h.measurable (measurableSet_eq_fun hm hm'))]
  filter_upwards [e1, e2] with ω a b
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [a s hs, b s hs]
end

end EntropicTime.Complement
