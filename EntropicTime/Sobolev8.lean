module

public import Mathlib
public import EntropicTime.Sobolev7

/-!
# Existence and uniqueness of the maximizer: extraction of a convergent maximizing sequence
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Convolution

namespace EntropicTime.Sobolev

/-! ### An extraction lemma -/

/-- **Extraction by strict convexity.** Let `K 0 ⊇ K 1 ⊇ …` be non-empty classes, stable under
midpoints, of functions with non-negative components on a space of finite measure. One can choose
`a n ∈ K n` such that the components converge almost everywhere in `[0, ∞]`, that is,
`exp (- Φ / 2)` converges. The choice almost minimizes `∫ ∑ exp (- Φ)`, and the midpoint identity
`exp (-(a + b) / 2) = (exp (-a) + exp (-b)) / 2 - (exp (-a / 2) - exp (-b / 2))² / 2` shows that
`exp (- Φ / 2)` is a Cauchy sequence in `L²`. -/
theorem exists_convergent {Ω α ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype ι] (K : ℕ → Set α) (hK : Antitone K) (hne : ∀ n, (K n).Nonempty)
    (Φ : α → Ω → ι → ℝ) (hm : ∀ n, ∀ a ∈ K n, ∀ i, AEMeasurable (fun x => Φ a x i) μ)
    (h0 : ∀ n, ∀ a ∈ K n, ∀ᵐ x ∂μ, ∀ i, 0 ≤ Φ a x i)
    (hmid : ∀ n, ∀ a ∈ K n, ∀ b ∈ K n, ∃ c ∈ K n, ∀ᵐ x ∂μ, ∀ i, Φ c x i = (Φ a x i + Φ b x i) / 2) :
    ∃ a : ℕ → α, (∀ n, a n ∈ K n) ∧
      ∀ᵐ x ∂μ, ∀ i, ∃ l : ℝ, Tendsto (fun n => Real.exp (-(Φ (a n) x i) / 2)) atTop (𝓝 l) := by
  have hK0 : ∀ n, K n ⊆ K 0 := fun n => hK (Nat.zero_le n)
  let J : α → ℝ := fun a => ∫ x, ∑ i, Real.exp (-(Φ a x i)) ∂μ
  have hexp : ∀ a ∈ K 0, ∀ i, Integrable (fun x => Real.exp (-(Φ a x i))) μ := fun a ha i => by
    refine Integrable.of_bound (hm 0 a ha i).neg.exp.aestronglyMeasurable 1 ?_
    filter_upwards [h0 0 a ha] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; linarith [hx i]
  have hJ0 : ∀ a, 0 ≤ J a := fun a => integral_nonneg fun x =>
    Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  let I : ℕ → ℝ := fun n => sInf (J '' K n)
  have hbd : ∀ n, BddBelow (J '' K n) := fun n => ⟨0, by rintro _ ⟨a, _, rfl⟩; exact hJ0 a⟩
  have hImono : Monotone I := fun n k h =>
    csInf_le_csInf (hbd n) ((hne k).image J) (image_mono (hK h))
  have hex : ∀ n : ℕ, ∃ a ∈ K n, J a < I n + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := exists_lt_of_csInf_lt ((hne n).image J)
      (show I n < I n + 1 / ((n : ℝ) + 1) from lt_add_of_pos_right _ (by positivity))
    exact ⟨a, ha, h⟩
  choose a haK haJ using hex
  have hIbd : BddAbove (range I) := by
    obtain ⟨b, hb⟩ := hne 0
    refine ⟨∑ _i : ι, μ.real univ + 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (csInf_le (hbd n) ⟨a n, haK n, rfl⟩).trans ?_
    have h1 : J (a n) ≤ ∫ _x, ∑ _i : ι, (1 : ℝ) ∂μ := by
      refine integral_mono_ae (integrable_finsetSum _ fun i _ => hexp _ (hK0 n (haK n)) i)
        (integrable_const _) ?_
      filter_upwards [h0 n _ (haK n)] with x hx
      exact Finset.sum_le_sum fun i _ => Real.exp_le_one_iff.2 (by linarith [hx i])
    refine h1.trans ?_
    simp [mul_comm]
  obtain ⟨S, hS⟩ : ∃ S, Tendsto I atTop (𝓝 S) := ⟨_, tendsto_atTop_ciSup hImono hIbd⟩
  -- the functions `exp (- Φ / 2)` in `L²`
  let H : ℕ → Ω → EuclideanSpace ℝ ι := fun n x => WithLp.toLp 2 fun i => Real.exp (-(Φ (a n) x i) / 2)
  have hHm : ∀ n, AEStronglyMeasurable (H n) μ := fun n => by
    refine (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
      (AEMeasurable.aestronglyMeasurable (aemeasurable_pi_iff.2 fun i => ?_))
    exact ((hm n _ (haK n) i).neg.div_const 2).exp
  have hHb : ∀ n, MemLp (H n) 2 μ := fun n => by
    refine MemLp.of_bound (hHm n) √(Fintype.card ι) ?_
    filter_upwards [h0 n _ (haK n)] with x hx
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, ‖H n x i‖ ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h2 : Real.exp (-(Φ (a n) x i) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hx i])
          have h3 := Real.exp_pos (-(Φ (a n) x i) / 2)
          simp only [H, Real.norm_of_nonneg h3.le]
          nlinarith
      _ = _ := by simp
  have hkey : ∀ n k, n ≤ k → ∫ x, ‖H k x - H n x‖ ^ 2 ∂μ ≤ I k - I n + 2 * (1 / ((n : ℝ) + 1)) := by
    intro n k hnk
    obtain ⟨c, hc, hce⟩ := hmid n _ (haK n) _ (hK hnk (haK k))
    have h1 : I n ≤ J c := csInf_le (hbd n) ⟨c, hc, rfl⟩
    have i1 : Integrable (fun x => ‖H k x - H n x‖ ^ 2) μ := ((hHb k).sub (hHb n)).integrable_norm_pow two_ne_zero
    have iJ : ∀ b ∈ K 0, Integrable (fun x => ∑ i, Real.exp (-(Φ b x i))) μ := fun b hb =>
      integrable_finsetSum _ fun i _ => hexp b hb i
    have h2 : 2 * J c = J (a n) + J (a k) - ∫ x, ‖H k x - H n x‖ ^ 2 ∂μ := by
      have i2 : Integrable (fun x => ∑ i, Real.exp (-(Φ (a n) x i)) +
        ∑ i, Real.exp (-(Φ (a k) x i))) μ := (iJ _ (hK0 n (haK n))).add (iJ _ (hK0 k (haK k)))
      simp only [J]
      rw [← MeasureTheory.integral_const_mul, ← integral_add (iJ _ (hK0 n (haK n)))
        (iJ _ (hK0 k (haK k))), ← integral_sub i2 i1]
      refine integral_congr_ae ?_
      filter_upwards [hce] with x hx
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hx i]
      simp only [H, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have e1 : ∀ t : ℝ, Real.exp (-t) = Real.exp (-t / 2) ^ 2 := fun t => by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e2 : Real.exp (-((Φ (a n) x i + Φ (a k) x i) / 2)) =
          Real.exp (-(Φ (a n) x i) / 2) * Real.exp (-(Φ (a k) x i) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e2, e1 (Φ (a n) x i), e1 (Φ (a k) x i)]; ring
    have h3 := haJ n
    have h4 := haJ k
    have h5 : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      have : (n : ℝ) ≤ k := by exact_mod_cast hnk
      gcongr
    linarith
  let L : ℕ → Lp (EuclideanSpace ℝ ι) 2 μ := fun n => (hHb n).toLp (H n)
  have hdist : ∀ n k, dist (L k) (L n) ^ 2 = ∫ x, ‖H k x - H n x‖ ^ 2 ∂μ := by
    intro n k
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp,
      ((hHb k).sub (hHb n)).eLpNorm_eq_integral_rpow_norm two_ne_zero (by simp),
      ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    simp
  have hcau : CauchySeq L := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    have h1 : Tendsto (fun n : ℕ => S - I n + 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := (hS.const_sub S).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
      simpa using this
    obtain ⟨N, hN⟩ := (h1.eventually (gt_mem_nhds (show 0 < ε ^ 2 by positivity))).exists
    refine ⟨N, fun k hk => ?_⟩
    have h2 := hkey N k hk
    rw [← hdist] at h2
    have h3 : I k ≤ S := hImono.ge_of_tendsto hS k
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)
  obtain ⟨Λ, hΛ⟩ := cauchySeq_tendsto_of_complete hcau
  obtain ⟨φ, hφ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hΛ).exists_seq_tendsto_ae
  refine ⟨fun n => a (φ n), fun n => hK (hφ.le_apply) (haK _), ?_⟩
  filter_upwards [hae, ae_all_iff.2 fun n => (hHb n).coeFn_toLp] with x hx hx' i
  refine ⟨Λ x i, ?_⟩
  have h1 : Tendsto (fun n => H (φ n) x) atTop (𝓝 (Λ x)) := hx.congr fun n => hx' (φ n)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp h1

variable {d : ℕ}

/-! ### The distributional derivative and the regularization -/

/-- The formula for the derivative of the regularization. -/
lemma fderiv_mol {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) {ε : ℝ} (hε : 0 < ε)
    (x v : Fin (d + 1) → ℝ) :
    fderiv ℝ (mol w ε) x v = ∫ y, fderiv ℝ (ker ε) y v * w (x - y) := by
  have hc := hasCompactSupport_ker (d := d) hε
  have hk : ContDiff ℝ 1 (ker (d := d) ε) := contDiff_ker
  have h1 := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hk
    hw.locallyIntegrable x
  have hi := (hc.fderiv (𝕜 := ℝ)).convolutionExists_left
    ((ContinuousLinearMap.mul ℝ ℝ).precompL (Fin (d + 1) → ℝ))
    (hk.continuous_fderiv one_ne_zero) hw.locallyIntegrable x
  rw [mol, h1.fderiv, convolution, ContinuousLinearMap.integral_apply hi]
  rfl

/-- The kernels are the normalized bump functions of Mathlib. -/
lemma ker_eq {ε : ℝ} (hε : 0 < ε) : ker (d := d) ε =
    (⟨ε, 2 * ε, hε, by linarith⟩ : ContDiffBump (0 : Fin (d + 1) → ℝ)).normed volume := by
  set f : ContDiffBump (0 : Fin (d + 1) → ℝ) := ⟨ε, 2 * ε, hε, by linarith⟩
  set f₁ : ContDiffBump (0 : Fin (d + 1) → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h1 : ∀ y, f₁ (ε⁻¹ • y) = f y := fun y => by
    rw [ContDiffBump.apply, ContDiffBump.apply]
    simp only [f, f₁, sub_zero, inv_one, one_smul, div_one]
    rw [mul_div_assoc, div_self hε.ne', mul_one]
  set c := (ε ^ (d + 1))⁻¹ * (∫ x, f₁ x)⁻¹ * ∫ x, f x
  have hI : ∫ x, f x ≠ 0 := (f.integral_pos).ne'
  have h2 : ∀ y, ker ε y = c * f.normed volume y := fun y => by
    simp only [ker, bump, ContDiffBump.normed_def]
    change (ε ^ (d + 1))⁻¹ * (f₁ (ε⁻¹ • y) / ∫ x, f₁ x) = c * (f y / ∫ x, f x)
    rw [h1]; simp only [c]; field_simp
  have h3 : c = 1 := by
    have := integral_ker (d := d) hε
    simp_rw [h2] at this
    rwa [MeasureTheory.integral_const_mul, ContDiffBump.integral_normed, mul_one] at this
  ext y; rw [h2, h3, one_mul]

/-- **The absolutely continuous part dominates every density below the distributional derivative.**
If `∫ g χ ≤ - ∫ u ∂_v χ` for all test functions `χ ≥ 0`, then `g ≤ ∂_v u` almost everywhere, where
`∂_v u` is the pointwise derivative of the isotone function `u`. -/
lemma le_fderiv_of_weak {u g : (Fin (d + 1) → ℝ) → ℝ} (hu : IsGlobal u) (v : Fin (d + 1) → ℝ)
    (hg : LocallyIntegrable g)
    (h : ∀ χ : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) →
      ∫ x, g x * χ x ≤ -∫ x, u x * fderiv ℝ χ x v) :
    ∀ᵐ x, g x ≤ fderiv ℝ u x v := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεl : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε⟩
  let f : ℕ → ContDiffBump (0 : Fin (d + 1) → ℝ) := fun n =>
    ⟨ε n, 2 * ε n, hε n, by linarith [hε n]⟩
  have hconv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := f) (l := atTop) (K := 2) (by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
      simpa [f, ε] using this) (Eventually.of_forall fun n => le_rfl) hg
  filter_upwards [hconv, hu.ae_differentiableAt] with x hx hxd
  refine le_of_tendsto_of_tendsto' hx ((tendsto_fderiv_mol hu hxd v).comp hεl) fun n => ?_
  let χ : (Fin (d + 1) → ℝ) → ℝ := fun y => ker (ε n) (x - y)
  have hk : ContDiff ℝ 1 (ker (d := d) (ε n)) := contDiff_ker
  have hχ : ContDiff ℝ 1 χ := hk.comp (contDiff_const.sub contDiff_id)
  have hχc : HasCompactSupport χ :=
    (hasCompactSupport_ker (hε n)).comp_homeomorph (Homeomorph.subLeft x)
  have h1 := h χ hχ hχc fun y => ker_nonneg (hε n) _
  have h2 : ∀ y, fderiv ℝ χ y v = -fderiv ℝ (ker (ε n)) (x - y) v := fun y => by
    have h3 : HasFDerivAt (fun y : Fin (d + 1) → ℝ => x - y)
        (-ContinuousLinearMap.id ℝ (Fin (d + 1) → ℝ)) y := (hasFDerivAt_id y).const_sub x
    have h4 := (hk.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y h3
    have h5 : χ = ker (ε n) ∘ fun y => x - y := rfl
    rw [h5, h4.fderiv]; simp
  have e1 : ∫ y, g y * χ y = (ContDiffBump.normed (f n) volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
    rw [convolution_eq_swap]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [χ, ker_eq (hε n), ContinuousLinearMap.lsmul_apply, smul_eq_mul, f]
    ring
  have e2 : -∫ y, u y * fderiv ℝ χ y v = fderiv ℝ (mol u (ε n)) x v := by
    rw [fderiv_mol hu (hε n), ← integral_neg,
      ← integral_sub_left_eq_self (fun y => fderiv ℝ (ker (ε n)) y v * u (x - y)) volume x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [h2, sub_sub_cancel]; ring
  rw [e1, e2] at h1
  exact h1

/-- Limits of isotone functions: if `w n → u` and `∂_v w n → g` almost everywhere, with `v` causal,
then `g ≤ ∂_v u` almost everywhere (part of the derivatives may concentrate and go to the singular
part of `Du`, but nothing is lost in the inequality). -/
lemma le_fderiv_of_tendsto {w : ℕ → (Fin (d + 1) → ℝ) → ℝ} (hw : ∀ n, IsGlobal (w n))
    {u g : (Fin (d + 1) → ℝ) → ℝ} (hu : IsGlobal u)
    (hwu : ∀ᵐ x, Tendsto (fun n => w n x) atTop (𝓝 (u x)))
    {v : Fin (d + 1) → ℝ} (hv : Causal (split v))
    (hg : ∀ᵐ x, Tendsto (fun n => fderiv ℝ (w n) x v) atTop (𝓝 (g x))) :
    ∀ᵐ x, g x ≤ fderiv ℝ u x v := by
  have hgm : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (measurable_fderiv_apply_const ℝ (w n) v).aestronglyMeasurable) hg
  have hpos : ∀ n, ∀ᵐ x, 0 ≤ fderiv ℝ (w n) x v := fun n => by
    filter_upwards [(hw n).ae_differentiableAt] with x hx
    have h1 := (hx.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : (0 : ℝ) < s := hs
    refine smul_nonneg (inv_pos.2 hs).le (sub_nonneg.2 ((hw n).isotone _ _ ?_))
    rw [CausalLE, add_sub_cancel_left, split_smul]
    simp only [Causal, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hv hs.le
  have hg0 : ∀ᵐ x, 0 ≤ g x := by
    filter_upwards [hg, ae_all_iff.2 hpos] with x h1 h2 using ge_of_tendsto' h1 h2
  -- the weak inequality
  have key : ∀ χ : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) →
      Integrable (fun x => g x * χ x) ∧ ∫ x, g x * χ x ≤ -∫ x, u x * fderiv ℝ χ x v := by
    intro χ hχ hc h0
    have hcd : HasCompactSupport fun x => fderiv ℝ χ x v := hc.fderiv_apply (𝕜 := ℝ) _
    have hcc := continuous_fderiv_test hχ v
    have hlim : Tendsto (fun n => -∫ x, w n x * fderiv ℝ χ x v) atTop
        (𝓝 (-∫ x, u x * fderiv ℝ χ x v)) := by
      refine (tendsto_integral_of_dominated_convergence (fun x => ‖fderiv ℝ χ x v‖)
        (fun n => (integrable_mul_test (hw n) hcc hcd).aestronglyMeasurable)
        (hcc.integrable_of_hasCompactSupport hcd).norm (fun n => ae_of_all _ fun x => ?_) ?_).neg
      · rw [norm_mul, Real.norm_of_nonneg ((hw n).mem_Icc x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) ((hw n).mem_Icc x).2
      · filter_upwards [hwu] with x hx using hx.mul_const _
    have hQ := fun n => pointwise_le_weak hχ hc (hw n) h0 hv
    have hQ0 : ∀ n, 0 ≤ᵐ[volume] fun x => fderiv ℝ (w n) x v * χ x := fun n =>
      (hpos n).mono fun x hx => mul_nonneg hx (h0 x)
    have hf0 : 0 ≤ᵐ[volume] fun x => g x * χ x := hg0.mono fun x hx => mul_nonneg hx (h0 x)
    have hfm : AEStronglyMeasurable (fun x => g x * χ x) volume :=
      hgm.mul hχ.continuous.aestronglyMeasurable
    have hL0 : 0 ≤ -∫ x, u x * fderiv ℝ χ x v :=
      ge_of_tendsto' hlim fun n => (integral_nonneg_of_ae (hQ0 n)).trans (hQ n).2
    have hfat : ∫⁻ x, ENNReal.ofReal (g x * χ x) ≤
        ENNReal.ofReal (-∫ x, u x * fderiv ℝ χ x v) := by
      calc _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (fderiv ℝ (w n) x v * χ x)) atTop :=
            lintegral_congr_ae (hg.mono fun x hx =>
              ((ENNReal.tendsto_ofReal (hx.mul_const _)).liminf_eq).symm)
        _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (fderiv ℝ (w n) x v * χ x)) atTop :=
            lintegral_liminf_le' fun n => (hQ n).1.aemeasurable.ennreal_ofReal
        _ ≤ liminf (fun n => ENNReal.ofReal (-∫ x, w n x * fderiv ℝ χ x v)) atTop := by
            refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
            rw [← ofReal_integral_eq_lintegral_ofReal (hQ n).1 (hQ0 n)]
            exact ENNReal.ofReal_le_ofReal (hQ n).2
        _ = _ := (ENNReal.tendsto_ofReal hlim).liminf_eq
    refine ⟨⟨hfm, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal hf0]; exact hfat.trans_lt ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae hf0 hfm]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfat).trans_eq (ENNReal.toReal_ofReal hL0)
  refine le_fderiv_of_weak hu v ?_ fun χ hχ hc h0 => (key χ hχ hc h0).2
  -- local integrability
  refine (locallyIntegrable_iff).2 fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let b : ContDiffBump (0 : Fin (d + 1) → ℝ) :=
    ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  have h1 := (key b b.contDiff b.hasCompactSupport fun x => b.nonneg).1
  refine (h1.integrableOn (s := K)).congr ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [b.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hx)), mul_one]

end EntropicTime.Sobolev
