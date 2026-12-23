module

public import Mathlib
public import EntropicTime.RankLower
public import EntropicTime.RankUpper

/-!
# Uniform convergence of the ranks on the flat slab

The two bounds (`lower` and `upper`), applied to a tilted current, give the uniform convergence of
the ranks of a random linear extension to the temporal solution `u`, with a rate (`ranks_converge`).
The smoothed leaves then converge to the leaves of `u` (`smoothed_leaves_converge'`): this is the
version with a fixed number `N` of independent points of Conjecture 7.1(a) of Al-Jiddah on the slab
`[0, 1] × ℝ ^ d / ℤ ^ d` with a conformally flat metric (up to a constant, the density `ρ` is the
conformal factor to the power `D = d + 1`), given a temporal solution with zero multiplier. The
Poisson version is in `RankPoisson.lean`. The existence of the solution is a hypothesis; it is proved
for the densities that depend on time only (`ranks_uniform_density` treats the constant density) and
for an example that depends on space (`RankWave.lean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.RankLimit

section Assembly
variable {d : ℕ} {ρ u : Pt d → ℝ}

lemma HighProb.mono {A B : ∀ N : ℕ, (Fin N → Pt d) → Prop} (hA : HighProb ρ A)
    (h : ∀ᶠ N in atTop, ∀ x, A N x → B N x) : HighProb ρ B := by
  obtain ⟨θ, hθ, h1⟩ := hA
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [h1, h] with N h2 h3
  refine le_trans (measure_mono ?_) h2
  intro x hx hA
  exact hx (h3 x hA)

lemma tendsto_sqrt_nat : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma HighProb.and {A B : ∀ N : ℕ, (Fin N → Pt d) → Prop} (hA : HighProb ρ A) (hB : HighProb ρ B) :
    HighProb ρ fun N x => A N x ∧ B N x := by
  obtain ⟨θ, hθ, h1⟩ := hA
  obtain ⟨θ', hθ', h2⟩ := hB
  set t := min θ θ' with ht
  have ht0 : 0 < t := lt_min hθ hθ'
  refine ⟨t / 2, by positivity, ?_⟩
  have h3 : ∀ᶠ N : ℕ in atTop, Real.log 2 ≤ t / 2 * √(N : ℝ) :=
    (tendsto_sqrt_nat.const_mul_atTop (by positivity)).eventually_ge_atTop _
  filter_upwards [h1, h2, h3] with N h4 h5 h6
  have h7 : ∀ θ'' ≥ t, Real.exp (-(θ'' * √(N : ℝ))) ≤ Real.exp (-(t * √(N : ℝ))) := fun θ'' h =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)))
  calc _ ≤ Measure.pi (fun _ : Fin N => mass ρ) ({x | ¬ A N x} ∪ {x | ¬ B N x}) :=
        measure_mono fun x hx => by
          by_cases h : A N x
          · exact Or.inr fun h' => hx ⟨h, h'⟩
          · exact Or.inl h
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add h4 h5)
    _ = ENNReal.ofReal (Real.exp (-(θ * √(N : ℝ))) + Real.exp (-(θ' * √(N : ℝ)))) :=
        (ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal <| by
        have h8 := h7 θ (min_le_left _ _)
        have h9 := h7 θ' (min_le_right _ _)
        have h10 : 2 * Real.exp (-(t * √(N : ℝ))) ≤ Real.exp (-(t / 2 * √(N : ℝ))) := by
          calc _ = Real.exp (Real.log 2 + -(t * √(N : ℝ))) := by
                rw [Real.exp_add, Real.exp_log (by norm_num)]
            _ ≤ _ := Real.exp_le_exp.2 (by linarith)
        linarith

lemma highProb_finset {ι : Type*} (F : Finset ι) {A : ι → ∀ N : ℕ, (Fin N → Pt d) → Prop}
    (h : ∀ i ∈ F, HighProb ρ (A i)) : HighProb ρ fun N x => ∀ i ∈ F, A i N x := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, Eventually.of_forall fun N => by simp⟩
  | insert i F _ ih =>
    refine ((h i (Finset.mem_insert_self i F)).and
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono (Eventually.of_forall fun N x hx =>
          ?_)
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hx.1
    · exact hx.2 j hj

/-- **Decay for one test function.** -/
theorem tilt_decay (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    {g : Pt d → ℝ} (hg : Continuous g)
    (hg0 : ∀ z, 0 ≤ g z) (b : Bool) {a s₁ : ℝ} (ha : 0 < a) (hs₁ : 0 < s₁) :
    ∃ s ∈ Ioo 0 s₁, ∃ θ > 0, HighProb ρ fun N x =>
      volume (followed s x fun σ => a ≤ (if b then -1 else 1) * ∫ z in box d, (σ z - u z) * g z) ≤
        ENNReal.ofReal (Real.exp (-(θ * N))) * volume (labelings (rel (torusR d) x) 0 1) := by
  obtain ⟨c, hc⟩ := exists_isSlabConst d
  obtain ⟨K, hK, hKσ⟩ := exists_test_field hu hg hg0 b
  obtain ⟨ε₀, hε₀, C, hC, hε⟩ := tilted_bound hρ hu hK
  -- the parameter `ε`
  obtain ⟨ε, hε1, hε2, hε3⟩ : ∃ ε, 0 < ε ∧ ε < ε₀ ∧ C * ε ≤ a / 2 := by
    refine ⟨min (ε₀ / 2) (a / (2 * C)), by positivity, (min_le_left _ _).trans_lt (by linarith), ?_⟩
    calc C * min (ε₀ / 2) (a / (2 * C)) ≤ C * (a / (2 * C)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = a / 2 := by field_simp
  obtain ⟨hYc, hYt, hE⟩ := hε ε ⟨hε1, hε2⟩
  have hη : 0 < ε * a / 8 := by positivity
  obtain ⟨s, hs, hU⟩ := upper hρ hYc hYt hc (1 + ε * (flux u K - a)) hη hs₁
  refine ⟨s, hs, ε * a / 4, by positivity, ?_⟩
  refine (hU.and (lower hρ hu hc hη)).mono (Eventually.of_forall fun N x hx => ?_)
  obtain ⟨h1, h2⟩ := hx
  have hsub : followed s x (fun σ => a ≤ (if b then -1 else 1) * ∫ z in box d, (σ z - u z) * g z) ⊆
      followed s x fun σ => flux σ (fun z => ρ z • tilted ρ u K ε z) ≤ 1 + ε * (flux u K - a) := by
    rintro l ⟨hl, σ, hσ, hf, hQ⟩
    refine ⟨hl, σ, hσ, hf, (flux_tilted_le hρ hu hK ε hσ).trans ?_⟩
    have := mul_le_mul_of_nonneg_left
      (show flux σ K ≤ flux u K - a by linarith [hKσ σ hσ]) hε1.le
    linarith
  have hpos := (lvolOn_mem (r := rel (torusR d) x) one_pos le_rfl le_rfl (admissible_unit univ)
    (fun i _ => by simp)).1
  simp only [mem_univ, true_and, piecewise_univ] at hpos
  have hfin : volume (labelings (rel (torusR d) x) 0 1) ≠ ∞ := by
    have hs : labelings (rel (torusR d) x) 0 1 ⊆ Icc 0 1 := fun l hl => ⟨hl.2.1, hl.2.2⟩
    exact ((measure_mono hs).trans_lt isCompact_Icc.measure_lt_top).ne
  refine (measure_mono hsub).trans (h1.trans ?_)
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.exp_log (ENNReal.toReal_pos hpos.ne' hfin), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  change _ ≤ _ + lvol (rel (torusR d) x)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h3 : C * ε ^ 2 ≤ ε * a / 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left
    (show dualEnergy ρ (tilted ρ u K ε) + c + (1 + ε * (flux u K - a)) - 1 + ε * a / 8 ≤
      energy ρ u + c - ε * a / 8 - ε * a / 4 by nlinarith) hN
  linarith

lemma highProb_mem_box (hρ : IsDensity ρ) :
    HighProb ρ fun N x => ∀ i : Fin N, x i ∈ box d := by
  have := isProbabilityMeasure_mass hρ
  refine ⟨1, one_pos, Eventually.of_forall fun N => ?_⟩
  have h : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => mass ρ), ∀ i, x i ∈ box d := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin N => mass ρ) i).ae
      ((mass_ac ρ).ae_le (ae_restrict_mem measurableSet_box))
  rw [show Measure.pi (fun _ : Fin N => mass ρ) {x | ¬ ∀ i, x i ∈ box d} = 0 from h]
  exact zero_le

/-- **Uniform convergence of the ranks, with a rate**: for a sample of size `N` outside an event of
probability `exp (-θ √N)`, the conditional probability that some rank deviates by more than `δ` is
at most `exp (-θ' N)`. -/
theorem ranks_converge (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ > 0, HighProb ρ fun N x => Leaves.rankDev u δ x ≤ Real.exp (-(θ * N)) := by
  obtain ⟨F, a, s₁, ha, hs₁, hF, hT⟩ := exists_tests hu (half_pos hδ)
  have h1 : ∀ k : (Pt d → ℝ) × Bool, ∃ s θ : ℝ, k.1 ∈ F → s ∈ Ioo 0 s₁ ∧ 0 < θ ∧
      HighProb ρ fun N x => volume (followed s x fun σ =>
        a ≤ (if k.2 then -1 else 1) * ∫ z in box d, (σ z - u z) * k.1 z) ≤
        ENNReal.ofReal (Real.exp (-(θ * N))) * volume (labelings (rel (torusR d) x) 0 1) := by
    intro k
    by_cases hk : k.1 ∈ F
    · obtain ⟨s, hs, θ, hθ, h⟩ := tilt_decay hρ hu (hF _ hk).1 (hF _ hk).2 k.2 ha hs₁
      exact ⟨s, θ, fun _ => ⟨hs, hθ, h⟩⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose s θ hsθ using h1
  let G : Finset ((Pt d → ℝ) × Bool) := F ×ˢ Finset.univ
  have hG : ∀ k ∈ G, k.1 ∈ F := fun k hk => (Finset.mem_product.1 hk).1
  obtain ⟨t, ht, htθ⟩ : ∃ t > 0, ∀ k ∈ G, t ≤ θ k := by
    rcases G.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨k, hk, hmin⟩ := G.exists_min_image θ h
      exact ⟨θ k, (hsθ k (hG k hk)).2.1, hmin⟩
  refine ⟨t / 2, by positivity, ?_⟩
  have h2 := highProb_finset G fun k hk => (hsθ k (hG k hk)).2.2
  have h3 : ∀ᶠ N : ℕ in atTop, Real.log (2 * G.card + 1) ≤ t / 2 * N :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).eventually_ge_atTop _
  refine (h2.and (highProb_mem_box hρ)).mono ?_
  filter_upwards [rankDev_le_labels (d := d) (u := u) hδ, h3] with N h4 h5 x hx
  obtain ⟨hx1, hx2⟩ := hx
  refine (h4 x).trans ?_
  set V := volume (labelings (rel (torusR d) x) 0 1) with hV
  have hpos : 0 < V := by
    have := (lvolOn_mem (r := rel (torusR d) x) one_pos le_rfl le_rfl (admissible_unit univ)
      (fun i _ => by simp)).1
    simpa only [mem_univ, true_and, piecewise_univ] using this
  have hfin : V ≠ ∞ := by
    have hs : labelings (rel (torusR d) x) 0 1 ⊆ Icc 0 1 := fun l hl => ⟨hl.2.1, hl.2.2⟩
    exact ((measure_mono hs).trans_lt isCompact_Icc.measure_lt_top).ne
  have hcov : {l | l ∈ labelings (rel (torusR d) x) 0 1 ∧ ∃ i, δ / 2 < |l i - u (x i)|} ⊆
      ⋃ k ∈ G, followed (s k) x fun σ =>
        a ≤ (if k.2 then -1 else 1) * ∫ z in box d, (σ z - u z) * k.1 z := by
    rintro l ⟨hl, hdev⟩
    obtain ⟨g, hg, b, hgb⟩ := hT N x hx2 l (fun i => ⟨hl.2.1 i, hl.2.2 i⟩) hdev
    have hk : (g, b) ∈ G := Finset.mem_product.2 ⟨hg, Finset.mem_univ _⟩
    have hs := (hsθ (g, b) hg).1
    obtain ⟨σ, hσ, hf⟩ := exists_profile hx2 hl hs.1
    exact mem_iUnion₂.2 ⟨(g, b), hk, hl, σ, hσ, hf, hgb _ hs σ hσ hf⟩
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hvol : volume {l | l ∈ labelings (rel (torusR d) x) 0 1 ∧ ∃ i, δ / 2 < |l i - u (x i)|} ≤
      ENNReal.ofReal (G.card * Real.exp (-(t * N))) * V := by
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (Real.exp (-(t * N))) * V)
      fun k hk => (hx1 k hk).trans ?_).trans_eq ?_
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (neg_le_neg (mul_le_mul_of_nonneg_right (htθ k hk) hN)))) _
    · rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  have hratio : (volume {l | l ∈ labelings (rel (torusR d) x) 0 1 ∧
      ∃ i, δ / 2 < |l i - u (x i)|}).toReal / V.toReal ≤ G.card * Real.exp (-(t * N)) := by
    rw [div_le_iff₀ (ENNReal.toReal_pos hpos.ne' hfin)]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hvol
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hlast : (2 * G.card + 1) * Real.exp (-(t * N)) ≤ Real.exp (-(t / 2 * N)) := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 * G.card + 1 by positivity), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have := Real.exp_pos (-(t * N))
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Pt d}

/-- From the product measure to a sequence of independent points. -/
lemma HighProb.sequence (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = mass ρ) {A : ∀ N : ℕ, (Fin N → Pt d) → Prop} (h : HighProb ρ A) :
    ∃ θ > 0, ∀ᶠ N : ℕ in atTop, P {ω | ¬ A N fun i => X i ω} ≤
      ENNReal.ofReal (Real.exp (-(θ * √N))) := by
  obtain ⟨θ, hθ, h1⟩ := h
  refine ⟨θ, hθ, h1.mono fun N hN => ?_⟩
  have h2 : P.map (fun ω (i : Fin N) => X i ω) = Measure.pi fun _ : Fin N => mass ρ := by
    have h3 := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin N => (hX i).aemeasurable)).1
      (hind.precomp Fin.val_injective)
    simpa only [hlaw, Function.comp_def] using h3
  rw [← h2] at hN
  have h4 : Measurable fun ω (i : Fin N) => X i ω := by fun_prop
  exact (Measure.le_map_apply h4.aemeasurable _).trans hN

/-- The ranks converge uniformly, in probability: this is the hypothesis `hrank` of `Leaves.smoothed_leaves_converge`. -/
theorem ranks_tendsto (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = mass ρ) :
    ∀ δ > 0, ∀ κ > 0, Tendsto (fun N : ℕ =>
      P {ω | κ ≤ Leaves.rankDev u δ (fun i : Fin N => X i ω)}) atTop (𝓝 0) := by
  intro δ hδ κ hκ
  obtain ⟨θ, hθ, h⟩ := ranks_converge hρ hu hδ
  obtain ⟨θ', hθ', h1⟩ := h.sequence hX hind hlaw
  have h2 : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.exp (-(θ' * √(N : ℝ))))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_sqrt_nat.const_mul_atTop hθ'))
    simpa using this
  have h3 : ∀ᶠ N : ℕ in atTop, Real.exp (-(θ * N)) < κ :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hθ)).eventually (gt_mem_nhds hκ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h1, h3] with N h4 h5
  refine le_trans (measure_mono ?_) h4
  intro ω hω h6
  exact absurd (le_trans hω h6) (not_le.2 h5)

/-- The ranks converge uniformly, almost surely and at an exponential rate: this is the hypothesis `hrank` of
`Leaves.smoothed_leaves_exponential`. -/
theorem ranks_exponential (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = mass ρ) :
    ∀ δ > 0, ∃ θ > 0, ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      Leaves.rankDev u δ (fun i : Fin N => X i ω) ≤ Real.exp (-(θ * N)) := by
  intro δ hδ
  obtain ⟨θ, hθ, h⟩ := ranks_converge hρ hu hδ
  obtain ⟨θ', hθ', h1⟩ := h.sequence hX hind hlaw
  refine ⟨θ, hθ, ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h1
  -- `exp (-θ' √N)` is summable
  have hsum : Summable fun N : ℕ => Real.exp (-(θ' * √(N : ℝ))) := by
    have h2 : Tendsto (fun N : ℕ => (√(N : ℝ)) ^ 4 * Real.exp (-θ' * √(N : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 θ' hθ').comp tendsto_sqrt_nat
      refine this.congr fun N => ?_
      simp only [Function.comp]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine Summable.of_norm_bounded_eventually_nat (g := fun N : ℕ => 1 / (N : ℝ) ^ 2)
      (Real.summable_one_div_nat_pow.2 one_lt_two) ?_
    filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with N h3 h4
    have h5 : (0 : ℝ) < N := by exact_mod_cast h4
    rw [show (√(N : ℝ)) ^ 4 = (N : ℝ) ^ 2 by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt h5.le]] at h3
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, le_div_iff₀ (by positivity), mul_comm, ← neg_mul]
    exact h3.le
  have hfin : ∑' N : ℕ, P {ω | ¬ (N₀ ≤ N → Leaves.rankDev u δ (fun i : Fin N => X i ω) ≤
      Real.exp (-(θ * N)))} ≠ ∞ := by
    refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum fun N => ?_)
    by_cases hN : N₀ ≤ N
    · simpa [hN] using hN₀ N hN
    · simp [hN]
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω, eventually_ge_atTop N₀] with N h2 h3
  by_contra h4
  exact h2 fun h5 => h4 (h5 h3)

/-- **The fixed-`N` version of Al-Jiddah's conjecture 7.1 (a)** on the slab, for a density with a
temporal solution, with no hypothesis on the ranks. -/
theorem smoothed_leaves_converge' (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    {K : ℝ → ℝ} {R η s : ℝ}
    {ε : ℕ → ℝ} (hK : Leaves.IsKernel K R) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = mass ρ) (hε : ∀ N, 0 < ε N) (hε0 : Tendsto ε atTop (𝓝 0))
    (hεN : Tendsto (fun N : ℕ => N * ε N ^ (d + 1) / Real.log N) atTop atTop)
    (hη : 0 < η) (hs : 0 < s) :
    (∀ κ > 0, Tendsto (fun N : ℕ =>
      P {ω | κ ≤ Leaves.leafDev K (ε N) u η s (fun i : Fin N => X i ω)}) atTop (𝓝 0)) ∧
    ∃ θ > 0, ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      Leaves.leafDev K (ε N) u η s (fun i : Fin N => X i ω) ≤ Real.exp (-(θ * N)) :=
  ⟨Leaves.smoothed_leaves_converge hρ hu hK hX hind hlaw hε hε0 hεN
    (ranks_tendsto hρ hu hX hind hlaw) hη hs,
   Leaves.smoothed_leaves_exponential hρ hu hK hX hind hlaw hε hε0 hεN
    (ranks_exponential hρ hu hX hind hlaw) hη hs⟩

/-- **The uniform density**: the ranks converge to the time coordinate. No existence hypothesis. -/
theorem ranks_uniform_density (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = volume.restrict (box d)) :
    ∀ δ > 0, ∃ θ > 0, ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      Leaves.rankDev (fun z => z 0) δ (fun i : Fin N => X i ω) ≤ Real.exp (-(θ * N)) := by
  obtain ⟨h1, h2⟩ := isTemporalSolution_of_time_density (d := d) (r := fun _ => 1) continuous_const
    (fun _ => one_pos) (by simp)
  have h3 : mass (fun _ : Pt d => (1 : ℝ)) = volume.restrict (box d) := by simp [mass]
  refine ranks_exponential (ρ := fun _ => 1) h1 ?_ hX hind (by simpa [h3] using hlaw)
  simpa using h2

end Assembly

end EntropicTime.RankLimit
