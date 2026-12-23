module

public import Mathlib
public import EntropicTime.Duality
public import EntropicTime.Trajectories

/-!
# A jump without defect, part 1: the flow of a scalar field

A scalar differential equation `R' = g (t, R)` for `0 ≤ t ≤ 1`, with values in an interval `(0, L)`.
The field is of class `C¹` in `R`, but it may be singular at the two ends `0` and `L`; the solutions
are supposed not to come near them (the barriers `low` and `high`). Mathlib has the theorem of
Picard and Lindelöf but no differentiability with respect to the initial value; it is proved here in
this scalar case, with the formula `∂R/∂y = exp (∫ ∂g/∂R)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Jump

/-- `R` solves `R' = g (t, R)` on `[a, b]`, with values in `(0, L)`. -/
def IsSol (L : ℝ) (g : ℝ × ℝ → ℝ) (a b : ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc a b, R t ∈ Ioo 0 L ∧ HasDerivWithinAt R (g (t, R t)) (Icc a b) t

/-- A decreasing scalar field on `[0, 1] × (0, L)`, of class `C¹` in the second variable, with
barriers at the two ends of the interval. -/
structure FlowData (L : ℝ) (g gr : ℝ × ℝ → ℝ) : Prop where
  pos : 0 < L
  hasDeriv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo 0 L, HasDerivAt (fun r => g (t, r)) (gr (t, r)) r
  cont : ContinuousOn g (Icc 0 1 ×ˢ Ioo 0 L)
  cont_deriv : ContinuousOn gr (Icc 0 1 ×ˢ Ioo 0 L)
  neg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo 0 L, g (t, r) < 0
  low : ∀ δ > 0, ∃ ε > 0, ∀ a b R, 0 ≤ a → a ≤ b → b ≤ 1 → IsSol L g a b R → δ ≤ R a → ε ≤ R b
  high : ∀ δ > 0, ∃ ε > 0, ∀ a b R, 0 ≤ a → a ≤ b → b ≤ 1 → IsSol L g a b R → R b ≤ L - δ →
    R a ≤ L - ε

variable {L : ℝ} {g gr : ℝ × ℝ → ℝ}

lemma IsSol.mono {a b a' b' : ℝ} {R : ℝ → ℝ} (h : IsSol L g a b R) (ha : a ≤ a') (hb : b' ≤ b) :
    IsSol L g a' b' R := fun t ht =>
  ⟨(h t ⟨ha.trans ht.1, ht.2.trans hb⟩).1,
    (h t ⟨ha.trans ht.1, ht.2.trans hb⟩).2.mono (Icc_subset_Icc ha hb)⟩

lemma IsSol.continuousOn {a b : ℝ} {R : ℝ → ℝ} (h : IsSol L g a b R) : ContinuousOn R (Icc a b) :=
  fun t ht => (h t ht).2.continuousWithinAt

lemma IsSol.antitoneOn {R : ℝ → ℝ} (h : FlowData L g gr) (hR : IsSol L g 0 1 R) :
    AntitoneOn R (Icc 0 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hR.continuousOn
    (f' := fun t => g (t, R t)) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Icc] at ht ⊢
    exact (hR t (Ioo_subset_Icc_self ht)).2.mono Ioo_subset_Icc_self
  · rw [interior_Icc] at ht
    exact (h.neg t (Ioo_subset_Icc_self ht) _ (hR t (Ioo_subset_Icc_self ht)).1).le

/-- On a compact set of values the field is Lipschitz, uniformly in time. -/
lemma FlowData.lipschitz (h : FlowData L g gr) {ε b : ℝ} (hε : 0 < ε) (hb : b < L) :
    ∃ K : ℝ≥0, (∀ t ∈ Icc (0 : ℝ) 1, LipschitzOnWith K (fun r => g (t, r)) (Icc ε b)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc ε b, |gr (t, r)| ≤ K := by
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc ε b ⊆ Icc 0 1 ×ˢ Ioo 0 L :=
    prod_mono le_rfl fun r hr => ⟨hε.trans_le hr.1, hr.2.trans_lt hb⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (h.cont_deriv.mono hsub)
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc ε b, |gr (t, r)| ≤ C.toNNReal := fun t ht r hr =>
    (hC (t, r) ⟨ht, hr⟩).trans (Real.le_coe_toNNReal C)
  refine ⟨C.toNNReal, fun t ht => ?_, hK⟩
  refine (convex_Icc ε b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := fun r => gr (t, r))
    (fun r hr => (h.hasDeriv t ht r (hsub ⟨ht, hr⟩ : (t, r) ∈ _).2).hasDerivWithinAt)
    fun r hr => ?_
  exact hK t ht r hr

/-- Existence of the solution from every initial value. -/
lemma FlowData.exists_sol (h : FlowData L g gr) {y : ℝ} (hy : y ∈ Ioo 0 L) :
    ∃ R : ℝ → ℝ, R 0 = y ∧ IsSol L g 0 1 R := by
  obtain ⟨ε₀, hε₀, hlow⟩ := h.low y hy.1
  set ε := min (ε₀ / 2) (y / 2) with hεd
  have hε : 0 < ε := lt_min (by linarith) (by linarith [hy.1])
  have hε1 : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hεy : ε < y := (min_le_right _ _).trans_lt (by linarith [hy.1])
  obtain ⟨K, hK, -⟩ := h.lipschitz hε hy.2
  have hsub : ∀ r ∈ Icc ε y, r ∈ Ioo 0 L := fun r hr => ⟨hε.trans_le hr.1, hr.2.trans_lt hy.2⟩
  let cl : ℝ → ℝ := fun r => (projIcc ε y hεy.le r : ℝ)
  have hcl : ∀ r, cl r ∈ Icc ε y := fun r => (projIcc ε y hεy.le r).2
  have hcle : ∀ r ∈ Icc ε y, cl r = r := fun r hr => by simp [cl, projIcc_of_mem hεy.le hr]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (h.cont.mono (prod_mono (le_refl (Icc (0 : ℝ) 1)) hsub))
  have hpl : IsPicardLindelof (fun t r => g (t, cl r)) (tmin := 0) (tmax := 1)
      ⟨0, by simp⟩ y M.toNNReal 0 M.toNNReal K := by
    refine ⟨fun t ht => ?_, fun r _ => ?_, fun t ht r _ => ?_, by simp⟩
    · have h1 : LipschitzWith 1 cl :=
        (LipschitzWith.subtype_val _).comp (LipschitzWith.projIcc hεy.le) |>.weaken (by simp)
      have := (hK t ht).comp (h1.lipschitzOnWith (s := Metric.closedBall y M.toNNReal))
        fun r _ => hcl r
      simpa [Function.comp_def] using this
    · exact h.cont.comp (by fun_prop) fun t ht => ⟨ht, hsub _ (hcl r)⟩
    · exact (hM (t, cl r) ⟨ht, hcl r⟩).trans (Real.le_coe_toNNReal M)
  obtain ⟨R, hR0, hR⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hR0 : R 0 = y := hR0
  have hRc : ContinuousOn R (Icc 0 1) := fun t ht => (hR t ht).continuousWithinAt
  have hanti : AntitoneOn R (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hRc
      (f' := fun t => g (t, cl (R t))) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht ⊢
      exact (hR t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
    · rw [interior_Icc] at ht
      exact (h.neg t (Ioo_subset_Icc_self ht) _ (hsub _ (hcl _))).le
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, R t ≤ y := fun t ht => by
    rw [← hR0]; exact hanti (by simp) ht ht.1
  have hgt : ∀ t ∈ Icc (0 : ℝ) 1, ε < R t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t₁, ht₁, ht₁'⟩ := hcon
    set S := Icc (0 : ℝ) 1 ∩ R ⁻¹' Iic ε with hS
    have hSc : IsClosed S := hRc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hSb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    have hs := hSc.csInf_mem ⟨t₁, ht₁, ht₁'⟩ hSb
    set s := sInf S
    have hbefore : ∀ t ∈ Ico 0 s, ε < R t := fun t ht => by
      by_contra hc
      exact absurd (csInf_le hSb (show t ∈ S from ⟨⟨ht.1, ht.2.le.trans hs.1.2⟩, not_lt.1 hc⟩))
        (not_le.2 ht.2)
    have hs0 : 0 < s := by
      refine lt_of_le_of_ne hs.1.1 fun h0 => ?_
      have := hs.2
      rw [← h0, mem_preimage, hR0, mem_Iic] at this
      linarith
    have hge : ε ≤ R s := by
      have h1 : Tendsto R (𝓝[Ico 0 s] s) (𝓝 (R s)) :=
        (hRc s hs.1).mono fun t ht => ⟨ht.1, ht.2.le.trans hs.1.2⟩
      have : (𝓝[Ico 0 s] s).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hs0]; infer_instance
      exact ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with t ht
                                 exact (hbefore t ht).le)
    have hin : ∀ t ∈ Icc 0 s, R t ∈ Icc ε y := fun t ht => by
      refine ⟨?_, hle t ⟨ht.1, ht.2.trans hs.1.2⟩⟩
      rcases ht.2.eq_or_lt with rfl | h2
      · exact hge
      · exact (hbefore t ⟨ht.1, h2⟩).le
    have hsol : IsSol L g 0 s R := fun t ht => by
      refine ⟨hsub _ (hin t ht), ?_⟩
      have := (hR t ⟨ht.1, ht.2.trans hs.1.2⟩).mono (Icc_subset_Icc_right hs.1.2)
      rwa [hcle _ (hin t ht)] at this
    have h3 := hlow 0 s R le_rfl hs0.le hs.1.2 hsol hR0.ge
    have h4 : R s ≤ ε := hs.2
    linarith
  refine ⟨R, hR0, fun t ht => ?_⟩
  have hin : R t ∈ Icc ε y := ⟨(hgt t ht).le, hle t ht⟩
  refine ⟨hsub _ hin, ?_⟩
  have := hR t ht
  rwa [hcle _ hin] at this

/-- The flow: `flow h t y` is the value at time `t` of the solution equal to `y` at time `0`. -/
noncomputable def flow (h : FlowData L g gr) (t y : ℝ) : ℝ :=
  if hy : y ∈ Ioo 0 L then (h.exists_sol hy).choose t else 0

lemma flow_zero (h : FlowData L g gr) {y : ℝ} (hy : y ∈ Ioo 0 L) : flow h 0 y = y := by
  simp only [flow, hy, dite_true]; exact (h.exists_sol hy).choose_spec.1

lemma flow_isSol (h : FlowData L g gr) {y : ℝ} (hy : y ∈ Ioo 0 L) :
    IsSol L g 0 1 (fun t => flow h t y) := by
  have := (h.exists_sol hy).choose_spec.2
  have e : (fun t => flow h t y) = (h.exists_sol hy).choose := by ext t; simp only [flow, hy, dite_true]
  rwa [e]

lemma flow_mem (h : FlowData L g gr) {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo 0 L) :
    flow h t y ∈ Ioo 0 L := (flow_isSol h hy t ht).1

lemma flow_deriv (h : FlowData L g gr) {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo 0 L) :
    HasDerivWithinAt (fun t => flow h t y) (g (t, flow h t y)) (Icc 0 1) t := (flow_isSol h hy t ht).2

lemma flow_le (h : FlowData L g gr) {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo 0 L) :
    flow h t y ≤ y := by
  conv_rhs => rw [← flow_zero h hy]
  exact IsSol.antitoneOn h (flow_isSol h hy) (by simp) ht ht.1

/-- The solutions from a compact set of labels stay in a compact set. -/
lemma flow_mem_compact (h : FlowData L g gr) {a : ℝ} (ha : 0 < a) :
    ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ioo 0 L, a ≤ y → ε ≤ flow h t y := by
  obtain ⟨ε, hε, H⟩ := h.low a ha
  refine ⟨ε, hε, fun t ht y hy hay => H 0 t _ le_rfl ht.1 ht.2 ((flow_isSol h hy).mono le_rfl ht.2) ?_⟩
  simpa [flow_zero h hy] using hay

lemma flow_injective (h : FlowData L g gr) {t y y' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo 0 L)
    (hy' : y' ∈ Ioo 0 L) (he : flow h t y = flow h t y') : y = y' := by
  obtain ⟨ε, hε, H⟩ := flow_mem_compact h (lt_min hy.1 hy'.1)
  have hb : max y y' < L := max_lt hy.2 hy'.2
  obtain ⟨K, hK, -⟩ := h.lipschitz hε hb
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, flow h s y ∈ Icc ε (max y y') := fun s hs =>
    ⟨H s hs y hy (min_le_left _ _), (flow_le h hs hy).trans (le_max_left _ _)⟩
  have hm' : ∀ s ∈ Icc (0 : ℝ) 1, flow h s y' ∈ Icc ε (max y y') := fun s hs =>
    ⟨H s hs y' hy' (min_le_right _ _), (flow_le h hs hy').trans (le_max_right _ _)⟩
  have h01 : ∀ s ∈ Icc 0 t, s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have key := ODE_solution_unique_of_mem_Icc_left (v := fun t r => g (t, r)) (K := K)
    (s := fun _ => Icc ε (max y y')) (a := 0) (b := t) (f := fun s => flow h s y)
    (g := fun s => flow h s y')
    (fun s hs => hK s (h01 s (Ioc_subset_Icc_self hs)))
    ((flow_isSol h hy).continuousOn.mono h01)
    (fun s hs => ((flow_deriv h (h01 s (Ioc_subset_Icc_self hs)) hy).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsLE hs.1) fun x hx => h01 x ⟨hx.1, hx.2.trans hs.2⟩)))
    (fun s hs => hm s (h01 s (Ioc_subset_Icc_self hs)))
    ((flow_isSol h hy').continuousOn.mono h01)
    (fun s hs => ((flow_deriv h (h01 s (Ioc_subset_Icc_self hs)) hy').mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsLE hs.1) fun x hx => h01 x ⟨hx.1, hx.2.trans hs.2⟩)))
    (fun s hs => hm' s (h01 s (Ioc_subset_Icc_self hs))) he
  have := key (left_mem_Icc.2 ht.1)
  simpa [flow_zero h hy, flow_zero h hy'] using this

lemma flow_lt (h : FlowData L g gr) {t y y' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo 0 L)
    (hy' : y' ∈ Ioo 0 L) (hlt : y < y') : flow h t y < flow h t y' := by
  by_contra hcon
  have hcont : ContinuousOn (fun s => flow h s y' - flow h s y) (Icc 0 t) :=
    ((flow_isSol h hy').continuousOn.sub (flow_isSol h hy).continuousOn).mono
      (Icc_subset_Icc_right ht.2)
  have := intermediate_value_Icc' ht.1 hcont
  obtain ⟨s, hs, hs0⟩ := this (show (0 : ℝ) ∈ Icc _ _ from
    ⟨by linarith [not_lt.1 hcon], by simp [flow_zero h hy, flow_zero h hy', hlt.le]⟩)
  exact hlt.ne (flow_injective h ⟨hs.1, hs.2.trans ht.2⟩ hy hy' (by
    simp only at hs0; linarith))

/-- The logarithmic form of the difference of two solutions: the quotient of the distances is the
exponential of an integral of difference quotients of the field. -/
lemma flow_sub (h : FlowData L g gr) {t y y' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo 0 L)
    (hy' : y' ∈ Ioo 0 L) (hlt : y < y') {f : ℝ → ℝ} {η : ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hη : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (flow h s y) (flow h s y'), |gr (s, r) - f s| ≤ η) :
    |Real.log ((flow h t y' - flow h t y) / (y' - y)) - ∫ s in (0 : ℝ)..t, f s| ≤ η := by
  set E : ℝ → ℝ := fun s => flow h s y' - flow h s y with hE
  have hEpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < E s := fun s hs => sub_pos.2 (flow_lt h hs hy hy' hlt)
  have hfi : IntervalIntegrable f volume 0 1 := (hf.mono (by simp)).intervalIntegrable
  -- the function `log E - ∫ f` has a small derivative
  set G : ℝ → ℝ := fun s => Real.log (E s) - ∫ τ in (0 : ℝ)..s, f τ
  have hG : ∀ s ∈ Icc (0 : ℝ) 1, ∃ d, |d| ≤ η ∧ HasDerivWithinAt G d (Icc 0 1) s := by
    intro s hs
    have h1 := ((flow_deriv h hs hy').sub (flow_deriv h hs hy)).log (hEpos s hs).ne'
    have h2 : HasDerivWithinAt (fun s => ∫ τ in (0 : ℝ)..s, f τ) (f s) (Icc 0 1) s := by
      have : Fact (s ∈ Icc (0 : ℝ) 1) := ⟨hs⟩
      refine intervalIntegral.integral_hasDerivWithinAt_right
        (hfi.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hs.2))
        (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hf s hs)
    have h3 := h1.sub h2
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun r => g (s, r)) (fun r => gr (s, r))
      (flow_lt h hs hy hy' hlt)
      (fun r hr => (h.hasDeriv s hs r ⟨(flow_mem h hs hy).1.trans_le hr.1,
        hr.2.trans_lt (flow_mem h hs hy').2⟩).continuousAt.continuousWithinAt)
      (fun r hr => h.hasDeriv s hs r ⟨(flow_mem h hs hy).1.trans hr.1,
        hr.2.trans (flow_mem h hs hy').2⟩)
    refine ⟨_, ?_, h3⟩
    have := hη s hs ξ (Ioo_subset_Icc_self hξ)
    rwa [hξe] at this
  choose! d hd hGd using hG
  have h4 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hGd
    (fun s hs => hd s hs) (left_mem_Icc.2 zero_le_one) ht
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hd 0 (by simp))
  have hE0 : E 0 = y' - y := by simp [hE, flow_zero h hy, flow_zero h hy']
  have h5 : G t - G 0 = Real.log ((flow h t y' - flow h t y) / (y' - y)) - ∫ s in (0 : ℝ)..t, f s := by
    rw [Real.log_div (hEpos t ht).ne' (sub_pos.2 hlt).ne', ← hE0]
    simp only [G, intervalIntegral.integral_same]
    ring
  rw [← h5]
  refine h4.trans ?_
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right hη0 ht.2

lemma tendsto_fst_within {A B : Set ℝ} {t₀ y₀ : ℝ} (_ : t₀ ∈ A) :
    Tendsto (fun z : ℝ × ℝ => z.1) (𝓝[A ×ˢ B] (t₀, y₀)) (𝓝[A] t₀) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with z hz using hz.1)

lemma flow_lipschitz (h : FlowData L g gr) {a b : ℝ} (ha : 0 < a) (hb : b < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc a b, ∀ y' ∈ Icc a b,
      |flow h t y' - flow h t y| ≤ C * |y' - y| := by
  obtain ⟨ε, hε, H⟩ := flow_mem_compact h ha
  obtain ⟨K, -, hK⟩ := h.lipschitz hε hb
  have hin : ∀ y ∈ Icc a b, y ∈ Ioo 0 L := fun y hy => ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc a b, ∀ y' ∈ Icc a b, y < y' →
      |flow h t y' - flow h t y| ≤ Real.exp K * |y' - y| := by
    intro t ht y hy y' hy' hlt
    have h1 := flow_sub h ht (hin y hy) (hin y' hy') hlt (f := fun _ => 0) (η := K)
      continuousOn_const (fun s hs r hr => by
        rw [sub_zero]
        exact hK s hs r ⟨(H s hs y (hin y hy) hy.1).trans hr.1,
          hr.2.trans ((flow_le h hs (hin y' hy')).trans hy'.2)⟩)
    have h2 : 0 < flow h t y' - flow h t y := sub_pos.2 (flow_lt h ht (hin y hy) (hin y' hy') hlt)
    have h3 : 0 < y' - y := sub_pos.2 hlt
    rw [intervalIntegral.integral_zero, sub_zero] at h1
    have h4 := (Real.log_le_iff_le_exp (div_pos h2 h3)).1 ((le_abs_self _).trans h1)
    rw [div_le_iff₀ h3] at h4
    rwa [abs_of_pos h2, abs_of_pos h3]
  refine ⟨Real.exp K, (Real.exp_pos _).le, fun t ht y hy y' hy' => ?_⟩
  rcases lt_trichotomy y y' with hlt | rfl | hlt
  · exact key t ht y hy y' hy' hlt
  · simp
  · rw [abs_sub_comm, abs_sub_comm y']; exact key t ht y' hy' y hy hlt

/-- The flow is continuous in both variables. -/
lemma continuousOn_flow (h : FlowData L g gr) :
    ContinuousOn (fun z : ℝ × ℝ => flow h z.1 z.2) (Icc 0 1 ×ˢ Ioo 0 L) := by
  rintro ⟨t₀, y₀⟩ ⟨ht₀, hy₀⟩
  simp only at ht₀ hy₀
  obtain ⟨a, ha, hay⟩ := exists_between hy₀.1
  obtain ⟨b, hyb, hb⟩ := exists_between hy₀.2
  obtain ⟨C, hC, H⟩ := flow_lipschitz h ha hb
  have h1 : Tendsto (fun z : ℝ × ℝ => C * |z.2 - y₀|) (𝓝[Icc 0 1 ×ˢ Ioo 0 L] (t₀, y₀)) (𝓝 0) := by
    have : ContinuousAt (fun z : ℝ × ℝ => C * |z.2 - y₀|) (t₀, y₀) := by fun_prop
    simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℝ × ℝ => flow h z.1 y₀) (𝓝[Icc 0 1 ×ˢ Ioo 0 L] (t₀, y₀))
      (𝓝 (flow h t₀ y₀)) :=
    ((flow_isSol h hy₀).continuousOn t₀ ht₀).tendsto.comp
      (tendsto_fst_within ht₀)
  have h3 : Tendsto (fun z : ℝ × ℝ => flow h z.1 z.2 - flow h z.1 y₀)
      (𝓝[Icc 0 1 ×ˢ Ioo 0 L] (t₀, y₀)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    have hn : ∀ᶠ z : ℝ × ℝ in 𝓝[Icc 0 1 ×ˢ Ioo 0 L] (t₀, y₀), z.2 ∈ Icc a b :=
      mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds hay hyb))
    filter_upwards [self_mem_nhdsWithin, hn] with z hz hz2
    exact H z.1 hz.1 y₀ ⟨hay.le, hyb.le⟩ z.2 hz2
  simpa [ContinuousWithinAt] using h3.add h2

/-- The derivative of the flow with respect to the label. -/
noncomputable def jac (h : FlowData L g gr) (t y : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, gr (s, flow h s y))

lemma jac_pos (h : FlowData L g gr) (t y : ℝ) : 0 < jac h t y := Real.exp_pos _

lemma continuousOn_gr_flow (h : FlowData L g gr) :
    ContinuousOn (fun z : ℝ × ℝ => gr (z.1, flow h z.1 z.2)) (Icc 0 1 ×ˢ Ioo 0 L) :=
  h.cont_deriv.comp (continuousOn_fst.prodMk (continuousOn_flow h))
    fun _ hz => ⟨hz.1, flow_mem h hz.1 hz.2⟩

lemma continuousOn_jac (h : FlowData L g gr) :
    ContinuousOn (fun z : ℝ × ℝ => jac h z.1 z.2) (Icc 0 1 ×ˢ Ioo 0 L) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let F : (Icc (0 : ℝ) 1 ×ˢ Ioo 0 L : Set (ℝ × ℝ)) → ℝ → ℝ := fun z s =>
    gr ((projIcc 0 1 zero_le_one s : ℝ), flow h (projIcc 0 1 zero_le_one s : ℝ) z.1.2)
  have hF : Continuous F.uncurry := by
    have : F.uncurry = (fun z : ℝ × ℝ => gr (z.1, flow h z.1 z.2)) ∘
        fun w : (Icc (0 : ℝ) 1 ×ˢ Ioo 0 L : Set (ℝ × ℝ)) × ℝ =>
          ((projIcc 0 1 zero_le_one w.2 : ℝ), w.1.1.2) := rfl
    rw [this]
    refine (continuousOn_gr_flow h).comp_continuous ?_ fun w => ⟨(projIcc 0 1 zero_le_one w.2).2, w.1.2.2⟩
    exact ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd).prodMk (by fun_prop)
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hF (s := fun z => z.1.1) (by fun_prop)
  refine (Real.continuous_exp.comp h1).congr fun z => ?_
  simp only [Function.comp, jac, Set.domRestrict_apply, F]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le z.2.1.1] at hs
  have : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans z.2.1.2⟩
  simp only [projIcc_of_mem zero_le_one this]

/-- **Differentiability with respect to the initial value.** -/
theorem hasDerivAt_flow (h : FlowData L g gr) {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo 0 L) :
    HasDerivAt (fun y => flow h t y) (jac h t y) y := by
  obtain ⟨a, ha, hay⟩ := exists_between hy.1
  obtain ⟨b, hyb, hb⟩ := exists_between hy.2
  obtain ⟨C, hC, H⟩ := flow_lipschitz h ha hb
  obtain ⟨ε, hε, He⟩ := flow_mem_compact h ha
  have hin : ∀ y ∈ Icc a b, y ∈ Ioo 0 L := fun y hy => ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (h.cont_deriv.mono (prod_mono (le_refl (Icc (0 : ℝ) 1)) fun r (hr : r ∈ Icc ε b) =>
      ⟨hε.trans_le hr.1, hr.2.trans_lt hb⟩))
  have hcf : ContinuousOn (fun s => gr (s, flow h s y)) (Icc 0 1) :=
    (continuousOn_gr_flow h).comp (f := fun s => (s, y)) (by fun_prop) fun s hs => ⟨hs, hy⟩
  rw [hasDerivAt_iff_tendsto_slope]
  have hlog : Tendsto (fun y' => Real.log (slope (fun y => flow h t y) y y')) (𝓝[≠] y)
      (𝓝 (∫ s in (0 : ℝ)..t, gr (s, flow h s y))) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ, Hu⟩ := Metric.uniformContinuousOn_iff.1 hu (η / 2) (by linarith)
    have h1 : ∀ᶠ y' in 𝓝[≠] y, C * |y' - y| < δ := by
      have : Tendsto (fun y' => C * |y' - y|) (𝓝 y) (𝓝 0) := by
        have : Continuous (fun y' => C * |y' - y|) := by fun_prop
        simpa using this.tendsto y
      exact (this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ)
    filter_upwards [self_mem_nhdsWithin, h1, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hay hyb)]
      with y' hne hd hy'
    have hyab : y ∈ Icc a b := ⟨hay.le, hyb.le⟩
    have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, (r ∈ Icc (flow h s y) (flow h s y') ∨
        r ∈ Icc (flow h s y') (flow h s y)) → |gr (s, r) - gr (s, flow h s y)| ≤ η / 2 := by
      intro s hs r hr
      have hm : ∀ w ∈ Icc a b, flow h s w ∈ Icc ε b := fun w hw =>
        ⟨He s hs w (hin w hw) hw.1, (flow_le h hs (hin w hw)).trans hw.2⟩
      have h2 := hm y hyab
      have h3 := hm y' hy'
      have h4 := H s hs y hyab y' hy'
      have h5 : |r - flow h s y| ≤ |flow h s y' - flow h s y| := by
        rcases hr with hr | hr
        · rw [abs_of_nonneg (by linarith [hr.1]), abs_of_nonneg (by linarith [hr.1, hr.2])]
          linarith [hr.2]
        · rw [abs_of_nonpos (by linarith [hr.2]), abs_of_nonpos (by linarith [hr.1, hr.2])]
          linarith [hr.1]
      have hrm : r ∈ Icc ε b := by
        rcases hr with hr | hr
        · exact ⟨h2.1.trans hr.1, hr.2.trans h3.2⟩
        · exact ⟨h3.1.trans hr.1, hr.2.trans h2.2⟩
      have := Hu (s, r) ⟨hs, hrm⟩ (s, flow h s y) ⟨hs, h2⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        exact (h5.trans h4).trans_lt hd)
      exact this.le
    rw [Real.dist_eq]
    refine lt_of_le_of_lt ?_ (half_lt_self hη)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := flow_sub h ht (hin y' hy') hy hlt (η := η / 2) hcf
        (fun s hs r hr => hbd s hs r (Or.inr hr))
      rwa [slope_comm, slope_def_field]
    · have := flow_sub h ht hy (hin y' hy') hlt (η := η / 2) hcf
        (fun s hs r hr => hbd s hs r (Or.inl hr))
      rwa [slope_def_field]
  refine ((Real.continuous_exp.tendsto _).comp hlog).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hay hyb)]
    with y' hne hy'
  refine Real.exp_log ?_
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [slope_comm, slope_def_field]
    exact div_pos (sub_pos.2 (flow_lt h ht (hin y' hy') hy hlt)) (sub_pos.2 hlt)
  · rw [slope_def_field]
    exact div_pos (sub_pos.2 (flow_lt h ht hy (hin y' hy') hlt)) (sub_pos.2 hlt)

/-- Near the end `L` the labels are controlled by the values. -/
lemma flow_near_top (h : FlowData L g gr) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ioo 0 L, flow h t y ≤ L - δ → y ≤ L - ε := by
  obtain ⟨ε, hε, H⟩ := h.high δ hδ
  refine ⟨ε, hε, fun t ht y hy hle => ?_⟩
  have := H 0 t _ le_rfl ht.1 ht.2 ((flow_isSol h hy).mono le_rfl ht.2) hle
  simpa [flow_zero h hy] using this

lemma flow_surjOn (h : FlowData L g gr) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    SurjOn (fun y => flow h t y) (Ioo 0 L) (Ioo 0 L) := by
  intro r hr
  obtain ⟨ε, hε, H⟩ := flow_near_top h (sub_pos.2 hr.2)
  obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt hr.2 (sub_lt_self L hε))
  have hb : b ∈ Ioo 0 L := ⟨hr.1.trans ((le_max_left _ _).trans_lt hb1), hb2⟩
  have h1 : r ≤ flow h t b := by
    by_contra hc
    have := H t ht b hb (by linarith)
    linarith [(le_max_right r (L - ε)).trans_lt hb1]
  have h2 : flow h t r ≤ r := flow_le h ht hr
  have hrb : r ≤ b := ((le_max_left _ _).trans_lt hb1).le
  obtain ⟨y, hy, hye⟩ := intermediate_value_Icc hrb (f := fun y => flow h t y)
    (fun y hy => (hasDerivAt_flow h ht ⟨hr.1.trans_le hy.1, hy.2.trans_lt hb2⟩).continuousAt.continuousWithinAt)
    ⟨h2, h1⟩
  exact ⟨y, ⟨hr.1.trans_le hy.1, hy.2.trans_lt hb2⟩, hye⟩

/-- The label of the solution that passes at `r` at time `t`. -/
noncomputable def lab (h : FlowData L g gr) (t r : ℝ) : ℝ :=
  Function.invFunOn (fun y => flow h t y) (Ioo 0 L) r

lemma lab_mem (h : FlowData L g gr) {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo 0 L) :
    lab h t r ∈ Ioo 0 L := Function.invFunOn_mem (flow_surjOn h ht hr)

lemma flow_lab (h : FlowData L g gr) {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo 0 L) :
    flow h t (lab h t r) = r := Function.invFunOn_eq (flow_surjOn h ht hr)

lemma lab_flow (h : FlowData L g gr) {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo 0 L) :
    lab h t (flow h t y) = y :=
  flow_injective h ht (lab_mem h ht (flow_mem h ht hy)) hy (flow_lab h ht (flow_mem h ht hy))

lemma flow_strictMono (h : FlowData L g gr) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun y => flow h t y) (Ioo 0 L) := fun _ hy _ hy' hlt => flow_lt h ht hy hy' hlt

lemma continuousOn_lab (h : FlowData L g gr) :
    ContinuousOn (fun z : ℝ × ℝ => lab h z.1 z.2) (Icc 0 1 ×ˢ Ioo 0 L) := by
  rintro ⟨t₀, r₀⟩ ⟨ht₀, hr₀⟩
  simp only at ht₀ hr₀
  have hm := lab_mem h ht₀ hr₀
  have hc : ∀ b ∈ Ioo 0 L, Tendsto (fun z : ℝ × ℝ => z.2 - flow h z.1 b)
      (𝓝[Icc 0 1 ×ˢ Ioo 0 L] (t₀, r₀)) (𝓝 (r₀ - flow h t₀ b)) := fun b hb => by
    refine (continuous_snd.continuousAt.continuousWithinAt.tendsto).sub ?_
    exact ((flow_isSol h hb).continuousOn t₀ ht₀).tendsto.comp
      (tendsto_fst_within ht₀)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a', ha', ha''⟩ := exists_between (max_lt ha hm.1)
    have ha0 : a' ∈ Ioo 0 L := ⟨(le_max_right _ _).trans_lt ha', ha''.trans hm.2⟩
    have h1 : 0 < r₀ - flow h t₀ a' := by
      have := flow_lt h ht₀ ha0 hm ha''
      rw [flow_lab h ht₀ hr₀] at this; linarith
    filter_upwards [self_mem_nhdsWithin, (hc a' ha0).eventually (lt_mem_nhds h1)] with z hz hz'
    refine ((le_max_left _ _).trans_lt ha').trans ?_
    refine (flow_strictMono h hz.1).lt_iff_lt ha0 (lab_mem h hz.1 hz.2) |>.1 ?_
    simp only [flow_lab h hz.1 hz.2]; linarith
  · obtain ⟨b', hb', hb''⟩ := exists_between (lt_min hb hm.2)
    have hb0 : b' ∈ Ioo 0 L := ⟨hm.1.trans hb', hb''.trans_le (min_le_right _ _)⟩
    have h1 : r₀ - flow h t₀ b' < 0 := by
      have := flow_lt h ht₀ hm hb0 hb'
      rw [flow_lab h ht₀ hr₀] at this; linarith
    filter_upwards [self_mem_nhdsWithin, (hc b' hb0).eventually (gt_mem_nhds h1)] with z hz hz'
    refine lt_of_lt_of_le ?_ (hb''.le.trans (min_le_left _ _))
    refine (flow_strictMono h hz.1).lt_iff_lt (lab_mem h hz.1 hz.2) hb0 |>.1 ?_
    simp only [flow_lab h hz.1 hz.2]; linarith

end EntropicTime.Jump
