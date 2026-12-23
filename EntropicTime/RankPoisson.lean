module

public import Mathlib
public import EntropicTime.RankMain

/-!
# The Poisson version of the convergence of the ranks and of the leaves

`RankMain.lean` treats `N` independent points of law `ρ dx`. Al-Jiddah's Conjecture 7.1(a) is
written for a Poisson process whose intensity tends to infinity. Here the sample is a Poisson
process on the slab `[0, 1] × ℝ ^ d / ℤ ^ d` with intensity measure `ν ρ dx`, and `ν → ∞`.
So `ν` is the mean number of points; the constant intensity of the conjecture is `ν`
divided by the volume, which does not change the condition on `ε`.

* `poissonLaw ρ ν` is the law of this process, on the space `Σ n, Fin n → Pt d` of finite
  configurations: the number of points has the Poisson law of parameter `ν` and, given this number,
  the points are independent of law `ρ dx`. `poissonLaw_laplace` computes its Laplace functional,
  which characterizes the Poisson process with intensity measure `ν ρ dx` (classical, not
  formalized), and
  `map_count_eq_poissonLaw` gives the usual construction with a random number of terms of an
  independent sequence.
* `poisson_ranks_converge`, `poisson_leaves_converge`: the ranks converge to the temporal solution
  `u`, and the smoothed leaves to the leaves of `u`, with the same kernels as in `Leaves.lean`. The
  leaves need `ε → 0` and `ν ε ^ (d + 1) / log ν → ∞`.

The existence of the temporal solution `u` (with zero multiplier) is a hypothesis, as in `RankMain`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.RankLimit

/-- Finite configurations of (labelled) points. -/
abbrev Config (d : ℕ) := Σ n : ℕ, (Fin n → Pt d)

/-- The law of the Poisson process with intensity measure `ν ρ dx`. -/
noncomputable def poissonLaw {d : ℕ} (ρ : Pt d → ℝ) (ν : ℝ≥0) : Measure (Config d) :=
  Measure.sum fun n => poissonMeasure ν {n} •
    (Measure.pi fun _ : Fin n => mass ρ).map (Sigma.mk (β := fun n => Fin n → Pt d) n)

section Law
variable {d : ℕ} {ρ : Pt d → ℝ}

lemma measurable_sigmaMk (n : ℕ) :
    Measurable (Sigma.mk (β := fun n => Fin n → Pt d) n) :=
  fun _ hs => (MeasurableSpace.measurableSet_iInf.1 hs) n

lemma tsum_poisson (ν : ℝ≥0) : ∑' n : ℕ, poissonMeasure ν {n} = 1 := by
  have h := Measure.tsum_indicator_apply_singleton (poissonMeasure ν) univ MeasurableSet.univ
  simpa using h

/-- A probability for the process is the Poisson mean of the probabilities given the count. (The set
is arbitrary; measures of sets that are not measurable are outer measures.) -/
lemma poissonLaw_le (ν : ℝ≥0) (s : Set (Config d)) {a : ℕ → ℝ≥0∞}
    (h : ∀ n, (Measure.pi fun _ : Fin n => mass ρ) {x | (⟨n, x⟩ : Config d) ∈ s} ≤ a n) :
    poissonLaw ρ ν s ≤ ∑' n, poissonMeasure ν {n} * a n := by
  let t : Set (Config d) := {c | c.2 ∈ toMeasurable (Measure.pi fun _ : Fin c.1 => mass ρ)
    {x | (⟨c.1, x⟩ : Config d) ∈ s}}
  have ht : MeasurableSet t := MeasurableSpace.measurableSet_iInf.2 fun n =>
    measurableSet_toMeasurable (Measure.pi fun _ : Fin n => mass ρ) {x | (⟨n, x⟩ : Config d) ∈ s}
  have hst : s ⊆ t := fun c hc => subset_toMeasurable (Measure.pi fun _ : Fin c.1 => mass ρ)
    {x | (⟨c.1, x⟩ : Config d) ∈ s} hc
  refine (measure_mono hst).trans ?_
  rw [poissonLaw, Measure.sum_apply _ ht]
  refine tsum_le_tsum fun n => ?_
  rw [smul_apply, Measure.map_apply (measurable_sigmaMk n) ht, smul_eq_mul]
  refine mul_le_mul_right ?_ _
  exact (measure_toMeasurable _).le.trans (h n)

theorem isProbabilityMeasure_poissonLaw (hρ : IsDensity ρ) (ν : ℝ≥0) :
    IsProbabilityMeasure (poissonLaw ρ ν) := by
  have := isProbabilityMeasure_mass hρ
  refine ⟨?_⟩
  rw [poissonLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.map_apply (measurable_sigmaMk _) MeasurableSet.univ,
    preimage_univ, measure_univ, smul_eq_mul, mul_one]
  exact tsum_poisson ν

/-- **The Laplace functional.** For `0 ≤ f ≤ 1` measurable, the mean of the product of `f` over the
points is `exp (-ν ∫ (1 - f) ρ dx)`. This characterizes the Poisson process of intensity measure
`ν ρ dx` (classical, not formalized). -/
theorem poissonLaw_laplace (hρ : IsDensity ρ) (ν : ℝ≥0) {f : Pt d → ℝ} (hf : Measurable f)
    (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ 1) :
    ∫ c, ∏ i, f (c.2 i) ∂(poissonLaw ρ ν) = Real.exp (-(ν * ∫ z, (1 - f z) ∂(mass ρ))) := by
  have := isProbabilityMeasure_mass hρ
  have := isProbabilityMeasure_poissonLaw hρ ν
  have hm : Measurable fun c : Config d => ∏ i, f (c.2 i) := by
    intro s hs
    refine MeasurableSpace.measurableSet_iInf.2 fun n => ?_
    have : Measurable fun x : Fin n → Pt d => ∏ i, f (x i) := by fun_prop
    exact this hs
  have hi : Integrable (fun c : Config d => ∏ i, f (c.2 i)) (poissonLaw ρ ν) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun c => by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => h0 _)]
      exact Finset.prod_le_one₀ (fun i _ => h0 _) fun i _ => h1 _)
  have hfi : Integrable f (mass ρ) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (h0 z)]; exact h1 z)
  rw [poissonLaw] at hi ⊢
  rw [integral_sum_measure hi]
  have h2 : ∀ n : ℕ, ∫ c : Config d, ∏ i, f (c.2 i) ∂(poissonMeasure ν {n} •
      (Measure.pi fun _ : Fin n => mass ρ).map (Sigma.mk (β := fun n => Fin n → Pt d) n)) =
      Real.exp (-ν) * ((ν * ∫ z, f z ∂(mass ρ)) ^ n / n.factorial) := by
    intro n
    rw [integral_smul_measure, integral_map (measurable_sigmaMk n).aemeasurable
      hm.aestronglyMeasurable]
    have h3 := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (_ : Fin n) z => f z)
      (μ := fun _ => mass ρ)
    simp only [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← measureReal_def, poissonMeasure_real_singleton, mul_pow]
    ring
  simp only [h2]
  rw [tsum_mul_left, ← congrFun NormedSpace.exp_eq_tsum_div, ← Real.exp_eq_exp_ℝ, ← Real.exp_add,
    integral_sub (integrable_const _) hfi]
  congr 1
  simp
  ring

lemma preimage_count {Ω : Type*} (X : ℕ → Ω → Pt d) (M : Ω → ℕ) (s : Set (Config d)) :
    (fun ω => (⟨M ω, fun i => X i ω⟩ : Config d)) ⁻¹' s = ⋃ n, M ⁻¹' {n} ∩
      (fun ω (i : Fin n) => X i ω) ⁻¹' (Sigma.mk (β := fun n => Fin n → Pt d) n ⁻¹' s) := by
  ext ω
  simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
  exact ⟨fun h => ⟨M ω, rfl, h⟩, fun ⟨n, h1, h2⟩ => by subst h1; exact h2⟩

lemma measurable_count {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → Pt d} {M : Ω → ℕ}
    (hX : ∀ i, Measurable (X i)) (hM : Measurable M) :
    Measurable fun ω => (⟨M ω, fun i => X i ω⟩ : Config d) := fun s hs => by
  rw [preimage_count X M s]
  refine MeasurableSet.iUnion fun n => (hM (measurableSet_singleton n)).inter ?_
  have h : Measurable fun ω (i : Fin n) => X i ω := by fun_prop
  exact h (measurable_sigmaMk n hs)

/-- **The usual construction.** If `X 0, X 1, …` are independent of law `ρ dx` and `M` is an
independent Poisson variable of parameter `ν`, the first `M` points form a Poisson process. -/
theorem map_count_eq_poissonLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Pt d} {M : Ω → ℕ} {ν : ℝ≥0}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = mass ρ)
    (hM : Measurable M) (hMlaw : P.map M = poissonMeasure ν)
    (hMX : IndepFun M (fun ω i => X i ω) P) :
    P.map (fun ω => (⟨M ω, fun i => X i ω⟩ : Config d)) = poissonLaw ρ ν := by
  have hXn : ∀ n : ℕ, Measurable fun ω (i : Fin n) => X i ω := fun n => by fun_prop
  have hms : ∀ (s : Set (Config d)), MeasurableSet s → ∀ n, MeasurableSet
      (M ⁻¹' {n} ∩ (fun ω (i : Fin n) => X i ω) ⁻¹' (Sigma.mk (β := fun n => Fin n →
          Pt d) n ⁻¹' s)) := fun s hs n =>
    (hM (measurableSet_singleton n)).inter (hXn n (measurable_sigmaMk n hs))
  ext s hs
  rw [Measure.map_apply (measurable_count hX hM) hs, preimage_count X M s,
      measure_iUnion ?_ (hms s hs), poissonLaw,
    Measure.sum_apply _ hs]
  · refine tsum_congr fun n => ?_
    have h2 : P.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ : Fin n => mass ρ := by
      have h3 := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n => (hX i).aemeasurable)).1
        (hind.precomp Fin.val_injective)
      simpa only [hlaw, Function.comp_def] using h3
    have h4 : IndepFun M (fun ω (i : Fin n) => X i ω) P :=
      hMX.comp (φ := id) (ψ := fun (x : ℕ → Pt d) (i : Fin n) => x i) measurable_id (by fun_prop)
    rw [h4.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton n) (measurable_sigmaMk n hs),
      ← Measure.map_apply hM (measurableSet_singleton n), hMlaw,
      ← Measure.map_apply (hXn n) (measurable_sigmaMk n hs), h2, smul_apply,
      Measure.map_apply (measurable_sigmaMk n) hs, smul_eq_mul]
  · intro n m hnm
    refine disjoint_left.2 fun ω h1 h2 => hnm ?_
    exact (show M ω = n from h1.1).symm.trans h2.1

end Law

/-! ### The number of points -/

/-- A Poisson variable of parameter `ν` is below `ν / 2` with probability at most `exp (-ν / 8)`. -/
lemma poisson_low (ν : ℝ≥0) :
    ∑' n : ℕ, poissonMeasure ν {n} * (if (n : ℝ) < ν / 2 then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (-(ν / 8))) := by
  have hs : HasSum (fun n : ℕ => Real.exp (-ν) * Real.exp (ν / 2 * Real.log 2) *
      ((ν / 2 : ℝ) ^ n / n.factorial)) (Real.exp (-ν) * Real.exp (ν / 2 * Real.log 2) *
        Real.exp (ν / 2)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (ν / 2 : ℝ)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_left _
  have h1 : ∀ n : ℕ, poissonMeasure ν {n} * (if (n : ℝ) < ν / 2 then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (-ν) * Real.exp (ν / 2 * Real.log 2) * ((ν / 2 :
          ℝ) ^ n / n.factorial)) := by
    intro n
    split_ifs with hn
    · rw [mul_one, poissonMeasure_singleton]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : (2 : ℝ) ^ n ≤ Real.exp (ν / 2 * Real.log 2) := by
        rw [← Real.exp_log (show (0 : ℝ) < 2 ^ n by positivity), Real.log_pow]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hn.le (Real.log_nonneg one_le_two))
      calc Real.exp (-ν) * ν ^ n / n.factorial = Real.exp (-ν) * 2 ^ n * ((ν / 2 :
          ℝ) ^ n / n.factorial) := by
            rw [div_pow]; field_simp
        _ ≤ _ := by gcongr
    · simp
  refine (tsum_le_tsum h1).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq,
    ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := Real.log_two_lt_d9
  have h3 := ν.2
  change (0 : ℝ) ≤ ν at h3
  nlinarith

/-- An event which is rare for all large numbers of points is rare for the Poisson process. -/
lemma poissonLaw_transfer {d : ℕ} {ρ : Pt d → ℝ} (hρ : IsDensity ρ) (ν : ℝ≥0) (s : Set (Config d))
    {b : ℝ≥0∞} (h : ∀ n : ℕ, (ν : ℝ) / 2 ≤ n →
      (Measure.pi fun _ : Fin n => mass ρ) {x | (⟨n, x⟩ : Config d) ∈ s} ≤ b) :
    poissonLaw ρ ν s ≤ ENNReal.ofReal (Real.exp (-(ν / 8))) + b := by
  have := isProbabilityMeasure_mass hρ
  refine (poissonLaw_le ν s (a := fun n => (if (n : ℝ) < ν / 2 then 1 else 0) + b)
    fun n => ?_).trans ?_
  · split_ifs with hn
    · exact prob_le_one.trans le_self_add
    · rw [zero_add]; exact h n (not_lt.1 hn)
  · simp only [mul_add]
    rw [tsum_add]
    refine add_le_add (poisson_low ν) ?_
    rw [ENNReal.tsum_mul_right, tsum_poisson, one_mul]

/-! ### The ranks and the leaves -/

section Main
variable {d : ℕ} {ρ u : Pt d → ℝ}

/-- Covering by `N` points at the scale `e`, with an explicit range of `(N, e)`. -/
lemma pi_not_covers_le (hρ : IsDensity ρ) : ∃ A ≥ (1 : ℝ), ∀ (N : ℕ) (e : ℝ), A ≤ N → 0 < e → e ≤
    1 →
    A * Real.log N ≤ N * e ^ (d + 1) →
    (Measure.pi fun _ : Fin N => mass ρ) {x | ¬ Leaves.Covers e x} ≤
      ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
  have := isProbabilityMeasure_mass hρ
  obtain ⟨c, hc0, hc⟩ := Leaves.exists_mass_lower hρ
  set C : ℝ := (2 * ((d : ℝ) + 1) + 2) ^ (d + 1) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨max (3 * C / c) (max 1 (max (Real.exp 1) (Real.exp (c / 3)))),
    (le_max_left _ _).trans (le_max_right _ _), fun N e hN he he1 h1 => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨-, hN1, hN2, hN3⟩ := hN
  have hNpos : (0 : ℝ) < N := by linarith
  have h3 : 1 ≤ Real.log N := (Real.le_log_iff_exp_le hNpos).2 hN2
  have h3' : c / 3 ≤ Real.log N := (Real.le_log_iff_exp_le hNpos).2 hN3
  replace h1 : 3 * C / c * Real.log N ≤ N * e ^ (d + 1) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans h1
  set n : ℕ := ⌈2 * ((d : ℝ) + 1) / e⌉₊ + 1 with hn
  have hn0 : 0 < n := Nat.succ_pos _
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlow : 2 * ((d : ℝ) + 1) / e < n := by
    rw [hn]; push_cast; linarith [Nat.le_ceil (2 * ((d : ℝ) + 1) / e)]
  have hup : (n : ℝ) ≤ (2 * ((d : ℝ) + 1) + 2) / e := by
    have h5 := (Nat.ceil_lt_add_one (show 0 ≤ 2 * ((d : ℝ) + 1) / e by positivity)).le
    have h6 : 1 ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
    rw [hn]; push_cast
    have h7 : (2 * ((d : ℝ) + 1) + 2) / e = 2 * ((d : ℝ) + 1) / e + 2 * (1 / e) := by ring
    rw [h7]; linarith
  have hnε : ((d : ℝ) + 1) / n < e / 2 := by
    rw [div_lt_iff₀ he] at hlow
    rw [div_lt_div_iff₀ hn0' two_pos]; linarith
  have hnD : (n : ℝ) ^ (d + 1) ≤ C / e ^ (d + 1) := by
    rw [hC, ← div_pow]; exact pow_le_pow_left₀ hn0'.le hup _
  have hexp : 3 * Real.log N ≤ N * (c / (n : ℝ) ^ (d + 1)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc0] at h1
    have h8 : c * e ^ (d + 1) / C ≤ c / (n : ℝ) ^ (d + 1) := by
      rw [div_le_div_iff₀ hC0 (by positivity)]
      have := (le_div_iff₀ (by positivity : 0 < e ^ (d + 1))).1 hnD
      nlinarith
    calc 3 * Real.log N ≤ N * (c * e ^ (d + 1) / C) := by
          rw [← mul_div_assoc, le_div_iff₀ hC0]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 hNpos.le
  have hnN : (n : ℝ) ^ (d + 1) ≤ N := by
    have h9 : c ≤ N * (c / (n : ℝ) ^ (d + 1)) := by linarith
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h9
    nlinarith
  -- the points as the first terms of an infinite sequence
  let P : Measure (ℕ → Pt d) := Measure.infinitePi fun _ => mass ρ
  have hX : ∀ i : ℕ, Measurable fun ω : ℕ → Pt d => ω i := fun i => measurable_pi_apply i
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → Pt d) => ω i) P :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have hlaw : ∀ i : ℕ, P.map (fun ω => ω i) = mass ρ := fun i =>
    (measurePreserving_eval_infinitePi (fun _ => mass ρ) i).map_eq
  have hmap : P.map (fun ω (i : Fin N) => ω i) = Measure.pi fun _ : Fin N => mass ρ := by
    have h3 := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin N => (hX i).aemeasurable)).1
      (hind.precomp Fin.val_injective)
    simpa only [hlaw, Function.comp_def] using h3
  have hms : MeasurableSet {x : Fin N → Pt d | ∃ k : Fin (d + 1) → Fin n,
      ∀ i, x i ∉ Leaves.cell n k} := by
    simp only [ofPred_exists, ofPred_forall]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun i =>
      (measurableSet_Icc.compl : MeasurableSet (Leaves.cell n k)ᶜ).preimage (measurable_pi_apply i)
  calc (Measure.pi fun _ : Fin N => mass ρ) {x | ¬ Leaves.Covers e x}
      ≤ (Measure.pi fun _ : Fin N => mass ρ) {x | ∃ k : Fin (d + 1) → Fin n,
          ∀ i, x i ∉ Leaves.cell n k} := by
        refine measure_mono fun x hx => ?_
        by_contra hcon
        refine hx (Leaves.covers_of_cells hn0 hnε fun k => ?_)
        by_contra hk
        exact hcon ⟨k, fun i hi => hk ⟨i, hi⟩⟩
    _ = P {ω | ∃ k : Fin (d + 1) → Fin n, ∀ i : Fin N, ω i ∉ Leaves.cell n k} := by
        rw [← hmap, Measure.map_apply (by fun_prop) hms]; rfl
    _ ≤ _ := Leaves.prob_empty_cell_le hρ hX hind hlaw hc n N
    _ ≤ ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h10 : Real.exp (-(N * (c / (n : ℝ) ^ (d + 1)))) ≤ ((N : ℝ) ^ 3)⁻¹ := by
          rw [← Real.exp_log (pow_pos hNpos 3), ← Real.exp_neg, Real.log_pow]
          refine Real.exp_le_exp.2 ?_
          push_cast; linarith
        calc _ ≤ (N : ℝ) * ((N : ℝ) ^ 3)⁻¹ :=
              mul_le_mul hnN h10 (Real.exp_pos _).le hNpos.le
          _ = _ := by field_simp

/-- `exp (-θ √x) ≤ 1 / x ^ 2` for `x` large. -/
lemma eventually_exp_sqrt_le {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-(θ * √x)) ≤ 1 / x ^ 2 := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 θ hθ).comp
    Real.tendsto_sqrt_atTop).eventually (gt_mem_nhds one_pos)
  filter_upwards [h, eventually_gt_atTop 0] with x h1 h2
  simp only [Function.comp] at h1
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (√x) ^ 4 = x ^ 2 by rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt h2.le],
        neg_mul] at h1
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h1.le

/-- The ranks for a fixed number of points, with a polynomial bound of the exceptional event. -/
lemma pi_ranks_le (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ > 0, ∃ A ≥ (1 : ℝ), ∀ N : ℕ, A ≤ (N : ℝ) →
      (Measure.pi fun _ : Fin N => mass ρ) {x | ¬ Leaves.rankDev u δ x ≤
        Real.exp (-(θ * N))} ≤ ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
  obtain ⟨θ, hθ, θ', hθ', h⟩ := ranks_converge hρ hu hδ
  obtain ⟨N₀, h0⟩ := eventually_atTop.1 h
  obtain ⟨x₀, h1⟩ := eventually_atTop.1 (eventually_exp_sqrt_le hθ')
  refine ⟨θ, hθ, max 1 (max N₀ x₀), le_max_left _ _, fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  exact (h0 N (by exact_mod_cast hN.2.1)).trans (ENNReal.ofReal_le_ofReal (h1 _ hN.2.2))

/-- The leaves for a fixed number `N` of points, uniformly in the scale `e`. -/
lemma pi_leaves_le (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u) {K : ℝ → ℝ} {R η s : ℝ}
    (hK : Leaves.IsKernel K R) (hη : 0 < η) (hs : 0 < s) :
    ∃ θ > 0, ∃ A ≥ (1 : ℝ), ∀ (N : ℕ) (e : ℝ), A ≤ N → 0 < e → e ≤ 1 / A →
      A * Real.log N ≤ N * e ^ (d + 1) →
      (Measure.pi fun _ : Fin N => mass ρ) {x | ¬ Leaves.leafDev K e u η s x ≤
        Real.exp (-(θ * N))} ≤ ENNReal.ofReal (2 / (N : ℝ) ^ 2) := by
  have := isProbabilityMeasure_mass hρ
  obtain ⟨m, M, hm⟩ := Leaves.exists_isTimeFunction hu
  have hm0 := hm.pos
  set a := min η (s * m) with ha
  have ha0 : 0 < a := lt_min hη (by positivity)
  obtain ⟨θ, hθ, A₁, hA₁, h1⟩ := pi_ranks_le hρ hu (half_pos ha0)
  obtain ⟨A₂, hA₂, h2⟩ := pi_not_covers_le hρ
  set B := |√2 * M * R| / (a / 2) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨θ, hθ, A₁ + A₂ + B, by linarith, fun N e hN he heA hlog => ?_⟩
  have hA0 : 0 < A₁ + A₂ + B := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have he1 : e * (A₁ + A₂ + B) ≤ 1 := (le_div_iff₀ hA0).1 heA
  have he2 : e ≤ 1 := by nlinarith
  have he3 : a / 2 + √2 * M * R * e ≤ a := by
    have h3 : B * e ≤ 1 := by nlinarith
    rw [hB, div_mul_eq_mul_div, div_le_one (half_pos ha0)] at h3
    have := mul_le_mul_of_nonneg_right (le_abs_self (√2 * M * R)) he.le
    linarith
  have hmem : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => mass ρ), ∀ i, x i ∈ box d := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin N => mass ρ) i).ae
      ((mass_ac ρ).ae_le (ae_restrict_mem measurableSet_box))
  have hsub : {x : Fin N → Pt d | ¬ Leaves.leafDev K e u η s x ≤ Real.exp (-(θ * N))} ≤ᵐ[
      Measure.pi fun _ : Fin N => mass ρ] ({x | ¬ Leaves.rankDev u (a / 2) x ≤
        Real.exp (-(θ * N))} ∪ {x | ¬ Leaves.Covers e x} : Set (Fin N → Pt d)) := by
    filter_upwards [hmem] with x hx h4
    by_contra hcon
    have hcon' := not_or.1 hcon
    refine h4 (le_trans ?_ (not_not.1 hcon'.1))
    exact Leaves.leafDev_le_rankDev hm hK he (fun i => box_subset_slab (hx i)) (not_not.1 hcon'.2)
      (he3.trans (min_le_left _ _)) ((div_le_iff₀ hm0).2 (he3.trans (min_le_right _ _)))
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  rw [show 2 / (N : ℝ) ^ 2 = 1 / (N : ℝ) ^ 2 + 1 / (N : ℝ) ^ 2 by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (h1 N (by linarith)) (h2 N e (by linarith) he he2 (le_trans ?_ hlog))
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hN1)

/-- The numerical bound of the exceptional events. -/
lemma poisson_error (C : ℝ) : ∀ᶠ ν : ℝ≥0 in atTop,
    ENNReal.ofReal (Real.exp (-(ν / 8))) + ENNReal.ofReal (C / ((ν : ℝ) / 2) ^ 2) ≤
      ENNReal.ofReal (1 / ν) := by
  have hν : Tendsto (fun ν : ℝ≥0 => (ν : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (hν.atTop_div_const (show (0 : ℝ) < 8 by norm_num))
  filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num)),
    hν.eventually_ge_atTop (8 * |C| + 1)] with ν h2 h3
  have hν0 : (0 : ℝ) < ν := by linarith [abs_nonneg C]
  simp only [Function.comp, pow_one] at h2
  have h4 : Real.exp (-(ν / 8 : ℝ)) ≤ 1 / 2 * (1 / ν) := by
    rw [mul_one_div, le_div_iff₀ hν0]; linarith
  have h5 : C / ((ν : ℝ) / 2) ^ 2 ≤ 1 / 2 * (1 / ν) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hν0]
    nlinarith [le_abs_self C]
  calc _ ≤ ENNReal.ofReal (1 / 2 * (1 / ν)) + ENNReal.ofReal (1 / 2 * (1 / ν)) :=
        add_le_add (ENNReal.ofReal_le_ofReal h4) (ENNReal.ofReal_le_ofReal h5)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

lemma exp_count_le {θ : ℝ} (hθ : 0 < θ) {ν : ℝ≥0} {n : ℕ} (hn : (ν : ℝ) / 2 ≤ n) :
    Real.exp (-(θ * n)) ≤ Real.exp (-(θ / 2 * ν)) := Real.exp_le_exp.2 (by nlinarith)

/-- The condition on the scale passes from `ν` to the number of points `n ≥ ν / 2`, because
`log n / n` decreases. -/
lemma scale_count {A ν n x : ℝ} (hA : 0 ≤ A) (hν : 2 * Real.exp 1 ≤ ν) (hn : ν / 2 ≤ n)
    (h : 2 * A ≤ ν * x / Real.log ν) : A * Real.log n ≤ n * x := by
  have he1 := Real.add_one_le_exp (1 : ℝ)
  have hν0 : 0 < ν := by linarith
  have hn0 : 0 < n := by linarith
  have h6 : Real.log n / n ≤ Real.log (ν / 2) / (ν / 2) :=
    Real.log_div_self_antitoneOn (show Real.exp 1 ≤ _ by linarith)
      (show Real.exp 1 ≤ _ by linarith) hn
  have h7 : Real.log (ν / 2) ≤ Real.log ν := Real.log_le_log (by positivity) (by linarith)
  have h8 : 0 < Real.log ν := Real.log_pos (by linarith)
  rw [le_div_iff₀ h8] at h
  have h9 : Real.log n / n ≤ 2 * Real.log ν / ν := by
    refine h6.trans ?_
    rw [div_le_div_iff₀ (by positivity) hν0]
    nlinarith
  rw [div_le_div_iff₀ hn0 hν0] at h9
  have h10 : A * Real.log n * ν ≤ n * x * ν := by
    have := mul_le_mul_of_nonneg_left h9 hA
    have := mul_le_mul_of_nonneg_left h hn0.le
    linarith
  exact le_of_mul_le_mul_right h10 hν0

/-- **Convergence of the ranks for a Poisson process of intensity `ν ρ dx`.** For `ν` large, outside
an event of probability at most `1 / ν`, the conditional probability, given the points, that some
normalized rank deviates from `u` by more than `δ` is at most `exp (-θ ν)`. -/
theorem poisson_ranks_converge (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u) {δ : ℝ}
    (hδ : 0 < δ) : ∃ θ > 0, ∀ᶠ ν : ℝ≥0 in atTop,
      poissonLaw ρ ν {c | ¬ Leaves.rankDev u δ c.2 ≤ Real.exp (-(θ * ν))} ≤
        ENNReal.ofReal (1 / ν) := by
  obtain ⟨θ, hθ, A, hA, h⟩ := pi_ranks_le hρ hu hδ
  have hν : Tendsto (fun ν : ℝ≥0 => (ν : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  refine ⟨θ / 2, by positivity, ?_⟩
  filter_upwards [poisson_error 1, hν.eventually_ge_atTop (2 * A)] with ν h1 h2
  refine (poissonLaw_transfer hρ ν _ fun n hn => ?_).trans h1
  refine (measure_mono (s := {x | ¬ Leaves.rankDev u δ x ≤ Real.exp (-(θ / 2 * ν))})
    (t := {x | ¬ Leaves.rankDev u δ x ≤ Real.exp (-(θ * n))})
    fun x hx hx' => hx (hx'.trans (exp_count_le hθ hn))).trans
    ((h n (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_))
  have : (0 : ℝ) < ν := by linarith
  gcongr

attribute [local irreducible] Leaves.leafDev Leaves.rankDev in
/-- **Al-Jiddah's Conjecture 7.1 (a) for a Poisson process on the slab** `[0, 1] × ℝ ^ d / ℤ ^ d`
with intensity measure `ν ρ dx` (that is, a conformally flat metric and a constant intensity), given
a temporal solution `u` with zero multiplier. If `ε → 0` and `ν ε ^ D / log ν → ∞`, `D = d + 1`,
then:

(a) for `ν` large, outside an event of probability at most `1 / ν`, the conditional probability,
given the points, that `sup_{h ∈ [η, 1 - η]} d_H (smoothed leaf at level h, {u = h}) > s` is at most
`exp (-θ ν)`;
(b) this conditional probability tends to `0` in probability as `ν → ∞`. -/
theorem poisson_leaves_converge (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    {K : ℝ → ℝ} {R η s : ℝ} {ε : ℝ≥0 → ℝ} (hK : Leaves.IsKernel K R) (hε : ∀ ν, 0 < ε ν)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hεν : Tendsto (fun ν : ℝ≥0 => ν * ε ν ^ (d + 1) / Real.log ν) atTop atTop)
    (hη : 0 < η) (hs : 0 < s) :
    (∃ θ > 0, ∀ᶠ ν : ℝ≥0 in atTop,
      poissonLaw ρ ν {c | ¬ Leaves.leafDev K (ε ν) u η s c.2 ≤ Real.exp (-(θ * ν))} ≤
        ENNReal.ofReal (1 / ν)) ∧
    ∀ κ > 0, Tendsto (fun ν : ℝ≥0 =>
      poissonLaw ρ ν {c | κ ≤ Leaves.leafDev K (ε ν) u η s c.2}) atTop (𝓝 0) := by
  have hν : Tendsto (fun ν : ℝ≥0 => (ν : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have ha : ∃ θ > 0, ∀ᶠ ν : ℝ≥0 in atTop,
      poissonLaw ρ ν {c | ¬ Leaves.leafDev K (ε ν) u η s c.2 ≤ Real.exp (-(θ * ν))} ≤
        ENNReal.ofReal (1 / ν) := by
    obtain ⟨θ, hθ, A, hA, h⟩ := pi_leaves_le hρ hu hK hη hs
    refine ⟨θ / 2, by positivity, ?_⟩
    filter_upwards [poisson_error 2, hν.eventually_ge_atTop (2 * A),
      hν.eventually_ge_atTop (2 * Real.exp 1), hεν.eventually_ge_atTop (2 * A),
      hε0.eventually (gt_mem_nhds (show 0 < 1 / A by positivity))] with ν h1 h2 h3 h4 h5
    have hν0 : (0 : ℝ) < ν := by linarith
    refine (poissonLaw_transfer hρ ν _ fun n hn => ?_).trans h1
    refine (measure_mono
      (s := {x | ¬ Leaves.leafDev K (ε ν) u η s x ≤ Real.exp (-(θ / 2 * ν))})
      (t := {x | ¬ Leaves.leafDev K (ε ν) u η s x ≤ Real.exp (-(θ * n))})
      fun x hx hx' => hx (hx'.trans (exp_count_le hθ hn))).trans
      ((h n (ε ν) (by linarith) (hε ν) h5.le ?_).trans (ENNReal.ofReal_le_ofReal ?_))
    · exact scale_count (by linarith) (by linarith) hn h4
    · gcongr
  refine ⟨ha, fun κ hκ => ?_⟩
  obtain ⟨θ, hθ, h⟩ := ha
  have h1 : Tendsto (fun ν : ℝ≥0 => ENNReal.ofReal (1 / ν)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hν)
    rwa [ENNReal.ofReal_zero] at this
  have h2 : ∀ᶠ ν : ℝ≥0 in atTop, Real.exp (-(θ * ν)) < κ :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hν.const_mul_atTop hθ)).eventually
      (gt_mem_nhds hκ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h, h2] with ν h3 h4
  exact (measure_mono (s := {c : Config d | κ ≤ Leaves.leafDev K (ε ν) u η s c.2})
    (t := {c : Config d | ¬ Leaves.leafDev K (ε ν) u η s c.2 ≤ Real.exp (-(θ * ν))})
    fun c hc hc' => absurd (le_trans hc hc') (not_le.2 h4)).trans h3

/-- `poisson_ranks_converge` for the first `M ν` points of an independent sequence, where the number
of points `M ν` is an independent Poisson variable of parameter `ν`. -/
theorem ranks_converge_poisson_count {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Pt d} {M : ℝ≥0 → Ω → ℕ} (hρ : IsDensity ρ)
    (hu : IsTemporalSolution ρ u) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = mass ρ) (hM : ∀ ν, Measurable (M ν))
    (hMlaw : ∀ ν, P.map (M ν) = poissonMeasure ν)
    (hMX : ∀ ν, IndepFun (M ν) (fun ω i => X i ω) P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ > 0, ∀ᶠ ν : ℝ≥0 in atTop,
      P {ω | ¬ Leaves.rankDev u δ (fun i : Fin (M ν ω) => X i ω) ≤ Real.exp (-(θ * ν))} ≤
        ENNReal.ofReal (1 / ν) := by
  obtain ⟨θ, hθ, h⟩ := poisson_ranks_converge hρ hu hδ
  refine ⟨θ, hθ, h.mono fun ν h1 => ?_⟩
  rw [← map_count_eq_poissonLaw hX hind hlaw (hM ν) (hMlaw ν) (hMX ν)] at h1
  exact (Measure.le_map_apply (measurable_count hX (hM ν)).aemeasurable _).trans h1

/-- `poisson_leaves_converge` for the first `M ν` points of an independent sequence, where the
number of points `M ν` is an independent Poisson variable of parameter `ν`. -/
theorem leaves_converge_poisson_count {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Pt d} {M : ℝ≥0 → Ω → ℕ} (hρ : IsDensity ρ)
    (hu : IsTemporalSolution ρ u) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = mass ρ) (hM : ∀ ν, Measurable (M ν))
    (hMlaw : ∀ ν, P.map (M ν) = poissonMeasure ν)
    (hMX : ∀ ν, IndepFun (M ν) (fun ω i => X i ω) P)
    {K : ℝ → ℝ} {R η s : ℝ} {ε : ℝ≥0 → ℝ} (hK : Leaves.IsKernel K R) (hε : ∀ ν, 0 < ε ν)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hεν : Tendsto (fun ν : ℝ≥0 => ν * ε ν ^ (d + 1) / Real.log ν) atTop atTop)
    (hη : 0 < η) (hs : 0 < s) :
    (∃ θ > 0, ∀ᶠ ν : ℝ≥0 in atTop,
      P {ω | ¬ Leaves.leafDev K (ε ν) u η s (fun i : Fin (M ν ω) => X i ω) ≤
        Real.exp (-(θ * ν))} ≤ ENNReal.ofReal (1 / ν)) ∧
    ∀ κ > 0, Tendsto (fun ν : ℝ≥0 =>
      P {ω | κ ≤ Leaves.leafDev K (ε ν) u η s (fun i : Fin (M ν ω) => X i ω)}) atTop (𝓝 0) := by
  obtain ⟨⟨θ, hθ, h⟩, h'⟩ := poisson_leaves_converge hρ hu hK hε hε0 hεν hη hs
  have key : ∀ (ν : ℝ≥0) (t : Set (Config d)),
      P ((fun ω => (⟨M ν ω, fun i => X i ω⟩ : Config d)) ⁻¹' t) ≤ poissonLaw ρ ν t := fun ν t => by
    rw [← map_count_eq_poissonLaw hX hind hlaw (hM ν) (hMlaw ν) (hMX ν)]
    exact Measure.le_map_apply (measurable_count hX (hM ν)).aemeasurable _
  exact ⟨⟨θ, hθ, h.mono fun ν h1 => (key ν _).trans h1⟩, fun κ hκ =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h' κ hκ)
      (fun _ => zero_le)
      fun ν => key ν {c | κ ≤ Leaves.leafDev K (ε ν) u η s c.2}⟩

end Main
end EntropicTime.RankLimit
