module

public import Mathlib
public import EntropicTime.Profile

/-!
# The jump in dimension `D ≥ 5`: the building blocks

All profiles and cut-offs of the example, with the list of the properties that are used.
-/

@[expose] public section

open Real Set Filter Topology
open scoped ContDiff

namespace EntropicTime.Threshold

/-- The data of the construction, for `k = D - 2` transverse dimensions:
the amplitude `a`, the balanced oscillating profile `b`, `H`, `V` of Lemma 11.8, and a slow cut-off `β`
in logarithmic scale. `b1, b2` are the derivatives of `b`, and so on; `a i` is the `i`-th derivative. -/
structure Prof (k : ℕ) where
  a : ℕ → ℝ → ℝ
  ε : ℝ
  b : ℝ → ℝ
  b1 : ℝ → ℝ
  b2 : ℝ → ℝ
  H : ℝ → ℝ
  H1 : ℝ → ℝ
  V : ℝ
  β : ℝ → ℝ
  β1 : ℝ → ℝ
  β2 : ℝ → ℝ
  Λ : ℝ
  L : ℝ
  hε : 0 < ε
  ha : ∀ i t, HasDerivAt (a i) (a (i + 1) t) t
  ha_smooth : ∀ i, ContDiff ℝ ∞ (a i)
  ha_small : ∀ i ≤ 2, ∀ j ≤ 2, ∀ l ≤ 2, ∀ u v s, |ε * a i u * a j v * a l s| ≤ 1 / 10 ^ 8
  ha_zero : ∀ i t, 1 / 8 ≤ |t| → a i t = 0
  ha_one : ∀ t, |t| ≤ 1 / 16 → a 0 t = 1
  ha_nonneg : ∀ t, 0 ≤ a 0 t
  ha_even : ∀ t, a 0 (-t) = a 0 t
  hb : ∀ t, HasDerivAt b (b1 t) t
  hb1 : ∀ t, HasDerivAt b1 (b2 t) t
  hH : ∀ t, HasDerivAt H (H1 t) t
  hb_smooth : ContDiff ℝ ∞ b
  hH_smooth : ContDiff ℝ ∞ H
  hb_mem : ∀ t, b t ∈ Icc (1 / 20) (1 / 10)
  hV : V ∈ Ioo (-5) (-4)
  hT : ∀ t, b t + V * b1 t ∈ Icc (1 / 20) 100
  hq : ∀ t, 4 * (b t + b1 t / 2) ^ 2 ≤ 2 * (b t + V * b1 t) - 1 / 10
  hbL : ∀ t, |b1 t| ≤ L ∧ |b2 t| ≤ L
  hHL : ∀ t, L⁻¹ ≤ H t ∧ H t ≤ L ∧ |H1 t| ≤ L
  hode : ∀ t, (b2 t + k * b1 t + (2 * k - 4) * b t + 2) * H t + (2 * b t + b1 t - V) * H1 t = 0
  hβ : ∀ y, HasDerivAt β (β1 y) y
  hβ1 : ∀ y, HasDerivAt β1 (β2 y) y
  hβ_smooth : ContDiff ℝ ∞ β
  hβ_mem : ∀ y, β y ∈ Icc (0 : ℝ) 1
  hβ_zero : ∀ y, |y| ≤ 1 → β y = 0 ∧ β1 y = 0 ∧ β2 y = 0
  hβ_one : ∀ y, Λ ≤ y → β y = 1 ∧ β1 y = 0 ∧ β2 y = 0
  hβ_slow : ∀ y, 0 < y → y * β1 y ∈ Icc (0 : ℝ) (1 / 10 ^ 8)
  hβL : ∀ y, |β1 y| ≤ L ∧ |β2 y| ≤ L
  hΛ : 1 < Λ
  hL : 1 ≤ L

lemma bounded_of_zero {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ} (h : ∀ t, R ≤ |t| → f t = 0) :
    ∃ C, 0 < C ∧ ∀ t, |f t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 1, by positivity, fun t => ?_⟩
  by_cases ht : R ≤ |t|
  · rw [h t ht]; simp
  · push Not at ht
    exact (hC t (abs_le.1 ht.le)).trans (le_max_left _ _)

lemma bounded_of_periodic {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f 1) :
    ∃ C, 0 < C ∧ ∀ t, |f t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C 1, by positivity, fun t => ?_⟩
  obtain ⟨y, hy, hy'⟩ := hp.exists_mem_Ico₀ one_pos t
  rw [hy']
  exact (hC y ⟨hy.1, hy.2.le⟩).trans (le_max_left _ _)

lemma smooth_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 hf).2

lemma smooth_iterate {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : ℕ) : ContDiff ℝ ∞ (deriv^[i] f) := by
  induction i with
  | zero => simpa using hf
  | succ i ih => rw [Function.iterate_succ_apply']; exact smooth_deriv ih

lemma deriv_const_on {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {c : ℝ} (h : ∀ t ∈ U, f t = c) :
    ∀ t ∈ U, deriv f t = 0 := fun t ht => by
  have : f =ᶠ[𝓝 t] fun _ => c := by filter_upwards [hU.mem_nhds ht] with s hs using h s hs
  rw [this.deriv_eq]; simp

/-- A smooth cut-off that is as slow as we want in logarithmic scale. -/
lemma exists_slow {η : ℝ} (hη : 0 < η) : ∃ (β : ℝ → ℝ) (Λ : ℝ), 1 < Λ ∧ ContDiff ℝ ∞ β ∧
    (∀ y, β y ∈ Icc (0 : ℝ) 1) ∧ (∀ y, |y| ≤ 1 → β y = 0 ∧ deriv β y = 0 ∧ deriv (deriv β) y = 0) ∧
    (∀ y, Λ ≤ y → β y = 1 ∧ deriv β y = 0 ∧ deriv (deriv β) y = 0) ∧
    (∀ y, Λ ≤ -y → deriv β y = 0 ∧ deriv (deriv β) y = 0) ∧
    ∀ y, 0 < y → y * deriv β y ∈ Icc 0 η := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hsd : ∀ t, HasDerivAt smoothTransition (deriv smoothTransition t) t := fun t =>
    (hs.differentiable (by simp) t).hasDerivAt
  obtain ⟨M, hM, hMb⟩ := bounded_of_zero (R := 2) (smooth_deriv hs).continuous (fun t ht => by
    rcases le_abs'.1 ht with h | h
    · exact deriv_const_on isOpen_Iio (c := 0) (fun s hs => smoothTransition.zero_of_nonpos
        (le_of_lt hs)) t (show t < 0 by linarith)
    · exact deriv_const_on (isOpen_Ioi (a := (1 : ℝ))) (c := 1)
        (fun s hs => smoothTransition.one_of_one_le (le_of_lt hs)) t (show 1 < t by linarith))
  set δ := η / M with hδ
  have hδ0 : 0 < δ := by positivity
  set β : ℝ → ℝ := fun y => smoothTransition (δ * log y) with hβ
  have hz : ∀ y, |y| ≤ 1 → β y = 0 := fun y hy =>
    smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hδ0.le
      (by rw [← log_abs]; exact log_nonpos (abs_nonneg _) hy))
  have h1 : ∀ y, exp (1 / δ) ≤ |y| → β y = 1 := fun y hy => by
    refine smoothTransition.one_of_one_le ?_
    have : 1 / δ ≤ log |y| := by
      rw [le_log_iff_exp_le (lt_of_lt_of_le (exp_pos _) hy)]; exact hy
    rw [log_abs] at this
    calc (1 : ℝ) = δ * (1 / δ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hδ0.le
  have hsm : ContDiff ℝ ∞ β := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y = 0
    · have : β =ᶠ[𝓝 y] fun _ => 0 := by
        rw [hy]
        filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with z hz'
        exact hz z (abs_le.2 ⟨hz'.1.le, hz'.2.le⟩)
      exact contDiffAt_const.congr_of_eventuallyEq this
    · exact hs.contDiffAt.comp y (contDiffAt_const.mul (contDiffAt_log.2 hy))
  have hcl : ∀ y, |y| ≤ 1 → deriv β y = 0 ∧ deriv (deriv β) y = 0 := by
    have h2 := deriv_const_on isOpen_Ioo (fun t (ht : t ∈ Ioo (-1 : ℝ) 1) =>
      hz t (abs_le.2 ⟨ht.1.le, ht.2.le⟩))
    have h3 := deriv_const_on isOpen_Ioo h2
    have hcc : closure (Ioo (-1 : ℝ) 1) = Icc (-1) 1 := closure_Ioo (by norm_num)
    intro y hy
    have hy' : y ∈ closure (Ioo (-1 : ℝ) 1) := by rw [hcc]; exact abs_le.1 hy
    exact ⟨(isClosed_eq (smooth_deriv hsm).continuous continuous_const).closure_subset_iff.2 h2 hy',
      (isClosed_eq (smooth_deriv (smooth_deriv hsm)).continuous
        continuous_const).closure_subset_iff.2 h3 hy'⟩
  refine ⟨β, exp (1 / δ) + 1, by linarith [exp_pos (1 / δ)], hsm,
    fun y => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun y hy => ⟨hz y hy, hcl y hy⟩, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have h2 := deriv_const_on isOpen_Ioi (fun t (ht : t ∈ Ioi (exp (1 / δ))) =>
      h1 t (le_trans (le_of_lt ht) (le_abs_self _)))
    have hy' : y ∈ Ioi (exp (1 / δ)) := show exp (1 / δ) < y by linarith
    exact ⟨h1 y (by linarith [le_abs_self y]), h2 y hy', deriv_const_on isOpen_Ioi h2 y hy'⟩
  · have h2 := deriv_const_on isOpen_Iio (fun t (ht : t ∈ Iio (-exp (1 / δ))) =>
      h1 t (by rw [← abs_neg]; exact le_trans (by linarith [show t < -exp (1 / δ) from ht]) (le_abs_self _)))
    have hy' : y ∈ Iio (-exp (1 / δ)) := show y < -exp (1 / δ) by linarith
    exact ⟨h2 y hy', deriv_const_on isOpen_Iio h2 y hy'⟩
  · have h2 : HasDerivAt β (deriv smoothTransition (δ * log y) * (δ * y⁻¹)) y :=
      (hsd _).comp y ((hasDerivAt_log hy.ne').const_mul δ)
    rw [h2.deriv]
    have h3 : y * (deriv smoothTransition (δ * log y) * (δ * y⁻¹)) =
        δ * deriv smoothTransition (δ * log y) := by field_simp
    rw [h3]
    have h4 : 0 ≤ deriv smoothTransition (δ * log y) := smoothTransition.monotone.deriv_nonneg
    refine ⟨by positivity, ?_⟩
    have h5 := (le_abs_self _).trans (hMb (δ * log y))
    calc _ ≤ δ * M := mul_le_mul_of_nonneg_left h5 hδ0.le
      _ = η := by rw [hδ]; field_simp

/-- **The building blocks exist** as soon as `k ≥ 3`, that is `D ≥ 5`. -/
theorem exists_prof {k : ℕ} (hk : 3 ≤ k) : Nonempty (Prof k) := by
  have hκ : (1 : ℝ) ≤ (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨b, H, V, hbs, hHs, hbp, hHp, hb, hV, ⟨c, hc, C, hH⟩, hT, hq, hODE⟩ :=
    Oscillating.exists_profile hκ
  obtain ⟨β, Λ, hΛ, hβs, hβm, hβ0, hβ1, hβ1', hβη⟩ := exists_slow (η := 1 / 10 ^ 8) (by positivity)
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ t, HasDerivAt f (deriv f t) t := fun hf t =>
    (hf.differentiable (by simp) t).hasDerivAt
  have hper : ∀ {f : ℝ → ℝ}, Function.Periodic f 1 → Function.Periodic (deriv f) 1 := by
    intro f hf t
    rw [← deriv_comp_add_const, funext hf]
  -- the amplitude
  set θ : ℝ → ℝ := fun t => smoothTransition ((1 / 64 - t ^ 2) * 256) with hθ
  have hθs : ContDiff ℝ ∞ θ := smoothTransition.contDiff.comp (by fun_prop)
  have hθ0 : ∀ t, 1 / 8 ≤ |t| → θ t = 0 := fun t ht => by
    refine smoothTransition.zero_of_nonpos ?_
    have : (1 / 8) ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; gcongr
    nlinarith
  have hθi : ∀ i t, 1 / 8 ≤ |t| → deriv^[i] θ t = 0 := by
    intro i
    have h1 : ∀ i, ∀ t ∈ {t : ℝ | 1 / 8 < |t|}, deriv^[i] θ t = 0 := by
      intro i
      induction i with
      | zero => exact fun t ht => hθ0 t (le_of_lt ht)
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact deriv_const_on (isOpen_lt continuous_const continuous_abs) ih
    intro t ht
    have hcl : IsClosed {t | deriv^[i] θ t = 0} :=
      isClosed_eq (smooth_iterate hθs i).continuous continuous_const
    have h2 : Tendsto (fun n : ℕ => t * (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 t) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1 |>.const_mul t
      simpa using this
    refine hcl.mem_of_tendsto h2 (Eventually.of_forall fun n => h1 i _ ?_)
    have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [mem_ofPred_eq, abs_mul, abs_of_pos (show (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) by linarith)]
    nlinarith
  have hbd : ∀ i, ∃ M, 0 < M ∧ ∀ t, |deriv^[i] θ t| ≤ M := fun i =>
    bounded_of_zero (smooth_iterate hθs i).continuous (hθi i)
  choose M hM hMb using hbd
  set N := M 0 + M 1 + M 2 with hN
  have hMN : ∀ i ≤ 2, ∀ t, |deriv^[i] θ t| ≤ N := by
    intro i hi t
    have := hMb i t
    have := hM 0; have := hM 1; have := hM 2
    interval_cases i <;> linarith
  have hN0 : 0 < N := by have := hM 0; have := hM 1; have := hM 2; linarith
  -- bounds
  obtain ⟨B1, hB1, hB1'⟩ := bounded_of_periodic (smooth_deriv hbs).continuous (hper hbp)
  obtain ⟨B2, hB2, hB2'⟩ := bounded_of_periodic (smooth_deriv (smooth_deriv hbs)).continuous
    (hper (hper hbp))
  obtain ⟨B3, hB3, hB3'⟩ := bounded_of_periodic (smooth_deriv hHs).continuous (hper hHp)
  have hbz : ∀ y, Λ ≤ |y| → deriv β y = 0 ∧ deriv (deriv β) y = 0 := fun y hy => by
    rcases le_abs.1 hy with h | h
    · exact (hβ1 y h).2
    · exact hβ1' y h
  obtain ⟨B4, hB4, hB4'⟩ := bounded_of_zero (smooth_deriv hβs).continuous fun y hy => (hbz y hy).1
  obtain ⟨B5, hB5, hB5'⟩ := bounded_of_zero (smooth_deriv (smooth_deriv hβs)).continuous
    fun y hy => (hbz y hy).2
  have hCc : 0 < C := hc.trans_le ((hH 0).1.trans (hH 0).2)
  have hcinv : 0 < c⁻¹ := inv_pos.2 hc
  set L := 1 + B1 + B2 + B3 + B4 + B5 + C + c⁻¹ with hL
  refine ⟨{
    a := fun i => deriv^[i] θ
    ε := 1 / (10 ^ 8 * N ^ 3)
    b := b, b1 := deriv b, b2 := deriv (deriv b), H := H, H1 := deriv H, V := V
    β := β, β1 := deriv β, β2 := deriv (deriv β), Λ := Λ, L := L
    hε := by positivity
    ha := fun i t => by rw [Function.iterate_succ_apply']; exact hd (smooth_iterate hθs i) t
    ha_smooth := smooth_iterate hθs
    ha_small := ?_
    ha_zero := hθi
    ha_one := ?_
    ha_nonneg := fun t => smoothTransition.nonneg _
    ha_even := fun t => by simp [hθ]
    hb := hd hbs, hb1 := hd (smooth_deriv hbs), hH := hd hHs, hb_smooth := hbs, hH_smooth := hHs
    hb_mem := hb, hV := hV
    hT := ?_, hq := ?_, hbL := ?_, hHL := ?_, hode := ?_
    hβ := hd hβs, hβ1 := hd (smooth_deriv hβs), hβ_smooth := hβs, hβ_mem := hβm
    hβ_zero := hβ0, hβ_one := hβ1, hβ_slow := hβη
    hβL := ?_, hΛ := hΛ, hL := by rw [hL]; linarith }⟩
  · intro i hi j hj l hl u v s
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 1 / (10 ^ 8 * N ^ 3) * N * N * N := by
          gcongr
          · exact hMN i hi u
          · exact hMN j hj v
          · exact hMN l hl s
      _ = _ := by field_simp
  · intro t ht
    refine smoothTransition.one_of_one_le ?_
    have : t ^ 2 ≤ (1 / 16) ^ 2 := by rw [← sq_abs t]; gcongr
    nlinarith
  · intro t
    have h1 := hq t
    have h2 := hb t
    refine ⟨by nlinarith [h1.1, sq_nonneg (2 * b t + deriv b t)], ?_⟩
    by_contra hcon
    push Not at hcon
    have h3 := h1.1
    have h4 : deriv b t < -(99 / 5) := by nlinarith [hV.1, hV.2, h2.1, h2.2]
    nlinarith [hV.1, hV.2, h2.1, h2.2]
  · intro t
    nlinarith [(hq t).1]
  · intro t
    refine ⟨(hB1' t).trans ?_, (hB2' t).trans ?_⟩ <;> rw [hL] <;> linarith
  · intro t
    refine ⟨?_, (hH t).2.trans ?_, (hB3' t).trans ?_⟩
    · rw [inv_le_comm₀ (by rw [hL]; linarith) (hc.trans_le (hH t).1)]
      exact (inv_anti₀ hc (hH t).1).trans (by rw [hL]; linarith)
    · rw [hL]; linarith
    · rw [hL]; linarith
  · intro t
    have h1 := hODE t
    have h2 : HasDerivAt (fun t => (2 * b t + deriv b t - V) * H t)
        ((2 * deriv b t + deriv (deriv b) t) * H t + (2 * b t + deriv b t - V) * deriv H t) t := by
      exact ((((hd hbs t).const_mul 2).add (hd (smooth_deriv hbs) t)).sub_const V).mul (hd hHs t)
    have h3 := h1.unique h2
    linear_combination -h3
  · intro y
    refine ⟨(hB4' y).trans ?_, (hB5' y).trans ?_⟩ <;> rw [hL] <;> linarith

end EntropicTime.Threshold
