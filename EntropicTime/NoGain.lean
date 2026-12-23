module

public import Mathlib
public import EntropicTime.WeakGrad
public import EntropicTime.Moments

/-!
# Sharpness of the threshold and of the gain (Theorem 8.22)

Staircases whose extreme weights spread as they climb (Lemma 8.25), realized on the squares of
`Sharp.lean`, give densities with prescribed moments whose entropic time has no better integrability than
the one of Theorem 8.21, and no guaranteed integrability at all beyond the threshold `1/β + 1/γ = 2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace EntropicTime.Laminate

/-! ### Integrals of a function of the density -/

namespace Patches

variable {I : Set ℝ} {c : ℕ → Plane} {r : ℕ → ℝ} {z₀ : Plane} {C : ℕ → Set Mat}
  {h : ℕ → Plane → Plane} (H : Patches I c r z₀ C h)

include H

lemma volume_cells_le : ∑' j, (2⁻¹ : ℝ≥0∞) * volume (ball (c j) (r j)) ≤ 1 := by
  have hTm : ∀ j, MeasurableSet (null ⁻¹' ball (c j) (r j)) := fun j =>
    measurableSet_ball.preimage continuous_null.measurable
  have hTd : Pairwise (Function.onFun Disjoint fun j => null ⁻¹' ball (c j) (r j)) := fun i j hij =>
    Disjoint.preimage _ ((H.disj hij).mono ball_subset_closedBall ball_subset_closedBall)
  have h1 : ∀ j, (2⁻¹ : ℝ≥0∞) * volume (ball (c j) (r j)) = volume (null ⁻¹' ball (c j) (r j)) :=
    fun j => by
      have := setLIntegral_null (f := fun _ => 1) measurable_const
        (measurableSet_ball (x := c j) (ε := r j))
      simpa using this.symm
  simp only [h1]
  rw [← measure_iUnion hTd hTm]
  calc _ ≤ volume (box 1) := measure_mono (iUnion_subset fun j x hx => by
        have h3 := H.inside j (null x) (ball_subset_closedBall hx)
        rw [null, bg_nul] at h3
        refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
        · exact h3.1.1.le
        · exact h3.2.1.le
        · exact h3.1.2.le
        · exact h3.2.2.le)
    _ = 1 := Sobolev.volume_box

/-- The integral of a function of the density: the background and the squares. -/
lemma lintegral_density_le {F : ℝ → ℝ≥0∞} (hF : Measurable F) {K : ℝ≥0∞}
    (hK : ∀ j, ∫⁻ z in ball (c j) (r j), F (4 * weight (bg + fderiv ℝ (h j) z)) ≤
      K * volume (ball (c j) (r j))) :
    ∫⁻ x in box 1, F (density I h x) ≤ F 1 + K := by
  set f : Plane → ℝ≥0∞ := fun z => F (4 * weight (fderiv ℝ (pair₀ h) z)) with hf
  have hwm : Measurable weight := continuous_weight.measurable
  have hfm : Measurable f :=
    hF.comp ((hwm.comp (measurable_fderiv ℝ (pair₀ h))).const_mul 4)
  have hTm : ∀ j, MeasurableSet (null ⁻¹' ball (c j) (r j)) := fun j =>
    measurableSet_ball.preimage continuous_null.measurable
  have hae : ∀ᵐ x ∂(volume.restrict (box 1)), coord x ∈ Sq :=
    ae_box (Eventually.of_forall fun z hzS => by simpa using hzS)
  have hwbg : 4 * weight bg = 1 := by rw [bg, weight_calMat]; norm_num
  calc _ ≤ ∫⁻ x in box 1, (F 1 + ∑' j, (null ⁻¹' ball (c j) (r j)).indicator (fun x => f (null x)) x) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae, ae_restrict_of_ae (ae_null H.ae_jac), ae_restrict_of_ae
          (ae_null H.ae_mem_KSet)] with x hx hj hK
        have e : density I h x = 4 * weight (fderiv ℝ (pair₀ h) (null x)) := by
          rw [density, wrap_eq ⟨hx.2.1.le, hx.2.2⟩, dens]
          exact ite_eq_left hK.2
        rcases hj with ⟨j, hj, -, -⟩ | ⟨-, h2⟩
        · refine le_add_left ((le_of_eq ?_).trans (le_tsum _ j))
          rw [indicator_of_mem (show x ∈ null ⁻¹' ball (c j) (r j) from hj), e]
        · rw [e, h2.fderiv, hwbg]; exact le_self_add
    _ = F 1 + ∑' j, ∫⁻ x in box 1, (null ⁻¹' ball (c j) (r j)).indicator (fun x => f (null x)) x := by
        have hfn : Measurable fun x => f (null x) := hfm.comp continuous_null.measurable
        rw [lintegral_add_left measurable_const, lintegral_tsum fun j =>
          (hfn.indicator (hTm j)).aemeasurable, setLIntegral_const,
          Sobolev.volume_box, mul_one]
    _ ≤ F 1 + ∑' j, K * ((2⁻¹ : ℝ≥0∞) * volume (ball (c j) (r j))) := by
        refine add_le_add_right (tsum_le_tsum fun j => ?_) _
        calc _ ≤ ∫⁻ x, (null ⁻¹' ball (c j) (r j)).indicator (fun x => f (null x)) x :=
              setLIntegral_le_lintegral _ _
          _ = 2⁻¹ * ∫⁻ z in ball (c j) (r j), f z := by
              rw [lintegral_indicator (hTm j), setLIntegral_null hfm measurableSet_ball]
          _ = 2⁻¹ * ∫⁻ z in ball (c j) (r j), F (4 * weight (bg + fderiv ℝ (h j) z)) := by
              congr 1
              refine lintegral_congr_ae ?_
              filter_upwards [H.ae_ball j] with z hz
              simp only [hf, hz.2.1]
          _ ≤ 2⁻¹ * (K * volume (ball (c j) (r j))) := by gcongr; exact hK j
          _ = _ := by ring
    _ ≤ F 1 + K * 1 := by
        rw [ENNReal.tsum_mul_left]; gcongr; exact H.volume_cells_le
    _ = _ := by rw [mul_one]

end Patches

/-! ### Spreading staircases on the squares -/

/-- The data of a spreading staircase, in terms of the density: at the step `n` the extreme densities are
`v n < u n`, with `√(v n / u n) ≤ 1/4`, starting from the background density `√(u 0 v 0) = 1`; the function
`Ψ ≥ 0` of the density, whose integral is to be finite, is at most `Θ n` between `v n` and `u n`, with
`∑ 2 ^ (-n) Θ n < ∞`; the set `I` contains the weights (a quarter of the density). -/
structure Spread (u v Θ : ℕ → ℝ) (Ψ : ℝ → ℝ) (I : Set ℝ) : Prop where
  v_pos : ∀ n, 0 < v n
  lt : ∀ n, v n < u n
  ratio : ∀ n, √(v n / u n) ≤ 1 / 4
  step : ∀ n, √(u (n + 1) * v (n + 1)) < 2 * √(u n * v n)
  start : u 0 * v 0 = 1
  v_mem : ∀ n, v n / 4 ∈ I
  u_mem : ∀ n, u n / 4 ∈ I
  inter : ∀ n x, v n / 4 < x → x < u n / 4 → x ∈ interior I
  meas : MeasurableSet I
  Ψ_meas : Measurable Ψ
  Ψ_nonneg : ∀ y, 0 ≤ Ψ y
  Ψ_bdd : ∀ a b, 0 < a → ∃ M, ∀ y ∈ Icc a b, Ψ y ≤ M
  Ψ_le : ∀ n, ∀ y ∈ Icc (v n) (u n), Ψ y ≤ Θ n
  summable : Summable fun n => (2⁻¹ : ℝ) ^ n * Θ n
  log_le : ∀ y, 0 < y → |y * Real.log y| ≤ Ψ y + 1

namespace Spread

variable {u v Θ : ℕ → ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ} (S : Spread u v Θ Ψ I)
include S

lemma Θ_nonneg (n : ℕ) : 0 ≤ Θ n := (S.Ψ_nonneg _).trans (S.Ψ_le n _ ⟨le_rfl, (S.lt n).le⟩)

lemma sqrt_mem (n : ℕ) : √(u n * v n) ∈ Ioo (v n) (u n) := by
  have hv := S.v_pos n
  have hu := hv.trans (S.lt n)
  constructor
  · refine Real.lt_sqrt_of_sq_lt ?_
    rw [pow_two]; exact mul_lt_mul_of_pos_right (S.lt n) hv
  · rw [Real.sqrt_lt' hu, pow_two]; exact mul_lt_mul_of_pos_left (S.lt n) hu

lemma quarter : 1 / 4 ∈ I := by
  have h1 := S.sqrt_mem 0
  rw [S.start, Real.sqrt_one] at h1
  exact interior_subset (S.inter 0 _ (by linarith [h1.1]) (by linarith [h1.2]))

/-- The laminate of the spreading staircase with `N` steps: the mass of the top atom, and the mean of `Ψ`. -/
lemma laminate (N : ℕ) : ∃ ν : Measure Mat, IsLaminate (KSet (interior I)) (KSet I) bg ν ∧
    (∀ (f : Mat → ℝ) (q : ℝ), 0 ≤ q → (∀ Z ∈ KSet I, 0 ≤ f Z) →
      (∀ Z ∈ KSet I, su Z = 2 ^ N / 2 → q ≤ f Z) →
        (2⁻¹ : ℝ) ^ N * Real.exp (-(4 * ∑ n ∈ Finset.range N, √(v n / u n))) * q ≤ ∫ Z, f Z ∂ν) ∧
    ∫ Z, Ψ (4 * weight Z) ∂ν ≤ ∑' n, (2⁻¹ : ℝ) ^ n * Θ n := by
  have hv := S.v_pos
  have hu : ∀ n, 0 < u n := fun n => (hv n).trans (S.lt n)
  have hs4 : ∀ n, √(u n / 4 * (v n / 4)) = √(u n * v n) / 4 := fun n => by
    rw [show u n / 4 * (v n / 4) = (u n * v n) * (1 / 4) ^ 2 by ring,
      Real.sqrt_mul (mul_pos (hu n) (hv n)).le, Real.sqrt_sq (by norm_num)]; ring
  have hr4 : ∀ n, √(v n / 4 / (u n / 4)) = √(v n / u n) := fun n => by
    congr 1; have := (hu n).ne'; field_simp
  obtain ⟨m, m', M, hm, hM, hM', hL⟩ := movingStaircase_in (u := fun n => u n / 4)
    (v := fun n => v n / 4) (I := I) (fun n => by have := hv n; positivity)
    (fun n => by have := S.lt n; linarith) (fun n => by rw [hr4]; exact S.ratio n)
    (fun n => by simp only [hs4]; have := S.step n; linarith) S.v_mem S.u_mem S.inter
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) N
  have hb : calMat (1 / 2) (1 / 2) (√(u 0 / 4 * (v 0 / 4)) / (1 / 2 * (1 / 2))) = bg := by
    rw [hs4, S.start, Real.sqrt_one, bg]; congr 1; norm_num
  simp only [hr4] at hM hL
  rw [hb] at hL
  have hsum : Summable fun n => (2⁻¹ : ℝ) ^ n * Θ n := S.summable
  have hK : ∀ {A q x : ℝ}, 0 < A → 0 < q → x ∈ I → q * A * (1 / 2) = x →
      calMat A (1 / 2) q ∈ KSet I := fun hA hq hx e => calMat_mem hA (by norm_num) hq (e ▸ hx)
  have hwN : √(u N / 4 * (v N / 4)) ∈ I := by
    rw [hs4]
    have := S.sqrt_mem N
    exact interior_subset (S.inter N _ (by linarith [this.1]) (by linarith [this.2]))
  have hwN0 : 0 < √(u N / 4 * (v N / 4)) := by
    have := hv N; have := hu N; positivity
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  refine ⟨_, hL, fun f q hq hf hZ => ?_, ?_⟩
  · have h1 := ofReal_integral_eq_lintegral_ofReal (hL.integrable f) (hL.ae_mem.mono fun Z hZ => hf Z hZ)
    have h0 := integral_nonneg_of_ae (hL.ae_mem.mono fun Z hZ => hf Z hZ)
    refine (ENNReal.ofReal_le_ofReal_iff h0).1 ?_
    rw [h1, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    refine le_add_left ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    refine hZ _ (hK (by positivity) (by positivity) hwN (by field_simp)) ?_
    simp [calMat]; ring
  · have hΨ : ∀ Z : Mat, 0 ≤ Ψ (4 * weight Z) := fun Z => S.Ψ_nonneg _
    have h1 := ofReal_integral_eq_lintegral_ofReal (hL.integrable fun Z => Ψ (4 * weight Z))
      (ae_of_all _ hΨ)
    have h2 : 0 ≤ ∑' n, (2⁻¹ : ℝ) ^ n * Θ n := tsum_nonneg fun n => by
      have := S.Θ_nonneg n; positivity
    refine (ENNReal.ofReal_le_ofReal_iff h2).1 ?_
    have a1 : ∀ n, 4 * weight (calMat (√(v n / u n) * (2 ^ n * (1 / 2))) (1 / 2)
        (√(u n / 4 * (v n / 4)) / (2 ^ n * (1 / 2) * (1 / 2)))) = v n := fun n => by
      have h3 : √(v n / u n) * √(u n * v n) = v n := by
        rw [← Real.sqrt_mul (div_pos (hv n) (hu n)).le]
        have := (hu n).ne'
        rw [show v n / u n * (u n * v n) = v n ^ 2 by field_simp, Real.sqrt_sq (hv n).le]
      rw [weight_calMat, hs4]
      calc _ = √(v n / u n) * √(u n * v n) := by field_simp
        _ = v n := h3
    have a2 : ∀ n, 4 * weight (calMat (2 ^ (n + 1) * (1 / 2)) (1 / 2)
        (u n / 4 / (2 ^ (n + 1) * (1 / 2) * (1 / 2)))) = u n := fun n => by
      rw [weight_calMat]; field_simp
    have a3 : 4 * weight (calMat (2 ^ N * (1 / 2)) (1 / 2)
        (√(u N / 4 * (v N / 4)) / (2 ^ N * (1 / 2) * (1 / 2)))) = √(u N * v N) := by
      rw [weight_calMat, hs4]; field_simp
    rw [h1, lintegral_add_measure, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac,
      a3, smul_eq_mul]
    simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, a1, a2, smul_eq_mul]
    calc _ ≤ (∑ n ∈ Finset.range N, ENNReal.ofReal ((2⁻¹ : ℝ) ^ n * Θ n)) +
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ N * Θ N) := by
          refine add_le_add (Finset.sum_le_sum fun n _ => ?_) ?_
          · obtain ⟨p1, p2, p3⟩ := hm n
            have q1 := S.Ψ_le n _ ⟨le_rfl, (S.lt n).le⟩
            have q2 := S.Ψ_le n _ ⟨(S.lt n).le, le_rfl⟩
            have q3 := S.Θ_nonneg n
            rw [← ENNReal.ofReal_mul p1, ← ENNReal.ofReal_mul p2, ← ENNReal.ofReal_add
              (mul_nonneg p1 (S.Ψ_nonneg _)) (mul_nonneg p2 (S.Ψ_nonneg _))]
            refine ENNReal.ofReal_le_ofReal ?_
            calc _ ≤ m n * Θ n + m' n * Θ n := by gcongr
              _ = (m n + m' n) * Θ n := by ring
              _ ≤ _ := by gcongr
          · have q1 := S.Ψ_le N _ ⟨(S.sqrt_mem N).1.le, (S.sqrt_mem N).2.le⟩
            rw [← ENNReal.ofReal_mul hM0]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul hM' q1 (S.Ψ_nonneg _) (by positivity))
      _ = ENNReal.ofReal (∑ n ∈ Finset.range (N + 1), (2⁻¹ : ℝ) ^ n * Θ n) := by
          rw [Finset.sum_range_succ, ENNReal.ofReal_add (Finset.sum_nonneg fun n _ => by
            have := S.Θ_nonneg n; positivity) (by have := S.Θ_nonneg N; positivity),
            ENNReal.ofReal_sum_of_nonneg fun n _ => by have := S.Θ_nonneg n; positivity]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hsum.sum_le_tsum _ fun n _ => by
          have := S.Θ_nonneg n; positivity)

lemma locBounded {ω : ℝ → ℝ} (hωm : Monotone ω) (hω0 : ∀ y, 0 ≤ ω y) :
    LocBounded (KSet I) fun Z => (su Z * ω (su Z), Ψ (4 * weight Z)) := by
  have m1 : Measurable fun Z : Mat => su Z * ω (su Z) :=
    continuous_su.measurable.mul (hωm.measurable.comp continuous_su.measurable)
  have m2 : Measurable fun Z : Mat => Ψ (4 * weight Z) :=
    S.Ψ_meas.comp (continuous_weight.measurable.const_mul 4)
  refine ⟨(m1.prodMk m2).stronglyMeasurable, fun C hC hCc => ?_⟩
  obtain ⟨R, hR⟩ := hCc.exists_bound_of_continuousOn continuous_su.continuousOn
  obtain ⟨a, b, ha, hab⟩ : ∃ a b, 0 < a ∧ ∀ Z ∈ C, 4 * weight Z ∈ Icc a b := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, 1, one_pos, fun Z hZ => absurd hZ (notMem_empty Z)⟩
    · have hc : ContinuousOn (fun Z => 4 * weight Z) C := (continuous_weight.const_mul 4).continuousOn
      obtain ⟨Z₁, h1, h1'⟩ := hCc.exists_isMinOn hne hc
      obtain ⟨Z₂, h2, h2'⟩ := hCc.exists_isMaxOn hne hc
      exact ⟨4 * weight Z₁, 4 * weight Z₂, by have := weight_pos (hC h1); positivity,
        fun Z hZ => ⟨h1' hZ, h2' hZ⟩⟩
  obtain ⟨M, hM⟩ := S.Ψ_bdd a b ha
  refine ⟨max (R * ω R) M, fun Z hZ => ?_⟩
  have h1 := (hC hZ).1
  have h2 : su Z ≤ R := (le_abs_self _).trans (hR Z hZ)
  rw [Prod.norm_def]
  refine max_le_max ?_ ?_
  · rw [Real.norm_of_nonneg (mul_nonneg h1.le (hω0 _))]
    exact mul_le_mul h2 (hωm h2) (hω0 _) (h1.le.trans h2)
  · rw [Real.norm_of_nonneg (S.Ψ_nonneg _)]; exact hM _ (hab Z hZ)

/-- The patches of a spreading staircase: on each square the integral of `s_u ω_j(s_u)` is at least `2`,
and the mean of `Ψ` of the density is bounded. -/
theorem patches {ω : ℕ → ℝ → ℝ} (hωm : ∀ j, Monotone (ω j)) (hω0 : ∀ j y, 0 ≤ ω j y)
    (hbig : ∀ j (R : ℝ), ∃ N : ℕ,
      R ≤ Real.exp (-(4 * ∑ n ∈ Finset.range N, √(v n / u n))) * ω j (2 ^ N / 2)) :
    ∃ (C : ℕ → Set Mat) (h : ℕ → Plane → Plane), Patches I cen rad (1, 0) C h ∧
      (∀ j, 2 ≤ ∫⁻ z in ball (cen j) (rad j), ENNReal.ofReal
        (su (bg + fderiv ℝ (h j) z) * ω j (su (bg + fderiv ℝ (h j) z)))) ∧
      ∀ j, ∫⁻ z in ball (cen j) (rad j), ENNReal.ofReal (Ψ (4 * weight (bg + fderiv ℝ (h j) z))) ≤
        ENNReal.ofReal ((∑' n, (2⁻¹ : ℝ) ^ n * Θ n) + 1) * volume (ball (cen j) (rad j)) := by
  set V : ℕ → ℝ := fun j => volume.real (ball (cen j) (rad j)) with hV
  have hV0 : ∀ j, 0 < V j := fun j => (volume_cell j).2
  choose N hN using fun j => hbig j (2 * (1 + 2 / V j))
  choose ν hL h1 h2 using fun j => S.laminate (N j)
  set G : ℕ → Mat → ℝ × ℝ := fun j Z => (su Z * ω j (su Z), Ψ (4 * weight Z)) with hG
  have hLB : ∀ j, LocBounded (KSet I) (G j) := fun j => S.locBounded (hωm j) (hω0 j)
  obtain ⟨C, h, H, hi⟩ := exists_patches S.quarter hLB hL (ε := fun _ => 1) fun _ => one_pos
  have hint : ∀ j, IntegrableOn (fun x => G j (bg + fderiv ℝ (h j) x)) (ball (cen j) (rad j)) := by
    intro j
    obtain ⟨M, hM⟩ := (hLB j).bdd (C j) (H.sub j) (H.cpt j)
    refine Measure.integrableOn_of_bounded (M := M) measure_ball_lt_top.ne ?_ ?_
    · exact ((hLB j).meas.comp_measurable (measurable_jac bg (h j))).aestronglyMeasurable
    · filter_upwards [H.jac j] with z hz using hM _ hz.2
  have hsu : ∀ j, ∀ᵐ z ∂(volume.restrict (ball (cen j) (rad j))), 0 < su (bg + fderiv ℝ (h j) z) :=
    fun j => (H.jac j).mono fun z hz => (H.sub j hz.2).1
  refine ⟨C, h, H, fun j => ?_, fun j => ?_⟩
  · have a1 : 1 + 2 / V j ≤ ∫ Z, su Z * ω j (su Z) ∂(ν j) := by
      refine le_trans ?_ (h1 j (fun Z => su Z * ω j (su Z)) (2 ^ N j / 2 * ω j (2 ^ N j / 2))
        (mul_nonneg (by positivity) (hω0 _ _)) (fun Z hZ => mul_nonneg hZ.1.le (hω0 _ _))
        (fun Z _ e => by rw [e]))
      have a2 := hN j
      have a3 : (2⁻¹ : ℝ) ^ N j * 2 ^ N j = 1 := by rw [← mul_pow]; norm_num
      calc 1 + 2 / V j ≤ 1 / 2 * (Real.exp (-(4 * ∑ n ∈ Finset.range (N j), √(v n / u n))) *
            ω j (2 ^ N j / 2)) := by linarith
        _ = ((2⁻¹ : ℝ) ^ N j * 2 ^ N j) * (1 / 2 *
            (Real.exp (-(4 * ∑ n ∈ Finset.range (N j), √(v n / u n))) * ω j (2 ^ N j / 2))) := by
            rw [a3, one_mul]
        _ = _ := by ring
    have a2 := (norm_fst_le _).trans (hi j)
    rw [Prod.fst_sub, Prod.smul_fst, fst_integral (hint j), fst_integral ((hL j).integrable (G j)),
      Real.norm_eq_abs] at a2
    simp only [hG, smul_eq_mul, one_mul] at a2
    have a3 : 2 ≤ ∫ z in ball (cen j) (rad j),
        su (bg + fderiv ℝ (h j) z) * ω j (su (bg + fderiv ℝ (h j) z)) := by
      have a4 := (abs_le.1 a2).1
      have a5 := mul_le_mul_of_nonneg_left a1 (hV0 j).le
      have a6 : V j * (1 + 2 / V j) = V j + 2 := by have := hV0 j; field_simp
      simp only [hV] at a5 a6 a4 ⊢
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (hint j).fst
      ((hsu j).mono fun z hz => mul_nonneg hz.le (hω0 _ _))]
    calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal a3
  · have a2 := (norm_snd_le _).trans (hi j)
    rw [Prod.snd_sub, Prod.smul_snd, snd_integral (hint j), snd_integral ((hL j).integrable (G j)),
      Real.norm_eq_abs] at a2
    simp only [hG, smul_eq_mul, one_mul] at a2
    have a3 := (abs_le.1 a2).2
    have a4 := mul_le_mul_of_nonneg_left (h2 j) (hV0 j).le
    rw [← ofReal_integral_eq_lintegral_ofReal (hint j).snd (ae_of_all _ fun z => S.Ψ_nonneg _),
      ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by
        have : 0 ≤ ∑' n, (2⁻¹ : ℝ) ^ n * Θ n := tsum_nonneg fun n => by
          have := S.Θ_nonneg n; positivity
        positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hV] at a3 a4
    linarith

end Spread

/-! ### The entropic times of the examples -/

open Sobolev in
/-- The properties common to all the examples: `ρ > 0` is a measurable periodic density of integral one on
the slab `[0, 1] × ℝ / ℤ`; `u` is its entropic time: it maximizes the entropy among **all** functions
isotone for the causal order with values in `[0, 1]`, and it is the only maximizer; `u` is continuous,
equal to `0` and `1` on the faces, in `W^{1, 1}` (its pointwise differential is its weak differential, and
`∫ |du| ≤ 1`), and locally Lipschitz in the interior of the fundamental domain away from the interior
point `z`. -/
structure IsExample (ρ u : (Fin (1 + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ) : Prop where
  mem : z 0 ∈ Ioo (0 : ℝ) 1 ∧ z 1 ∈ Ioo (0 : ℝ) 1
  measurable : Measurable ρ
  periodic : Periodic ρ
  pos : ∀ x, 0 < ρ x
  integral_eq_one : ∫ x in box 1, ρ x = 1
  isMaximizer : IsMaximizer ρ u
  maximal : ∀ σ, IsIsotone (d := 1) σ → entropy (mass ρ) (grad σ) ≤ entropy (mass ρ) (grad u) ∧
    (entropy (mass ρ) (grad σ) = entropy (mass ρ) (grad u) ↔ EqOn σ u (box 1))
  continuous : Continuous u
  bottom : ∀ x, x 0 = 0 → u x = 0
  top : ∀ x, x 0 = 1 → u x = 1
  lipschitz : ∀ x, x 0 ∈ Ioo (0 : ℝ) 1 → x 1 ∈ Ioo (0 : ℝ) 1 → x ≠ z →
    ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L u U
  hasWeakGrad : HasWeakGrad u
  lintegral_grad : ∫⁻ x in box 1, ENNReal.ofReal ‖grad (d := 1) u x‖ ≤ 1

lemma Patches.isExample {I : Set ℝ} {C : ℕ → Set Mat} {h : ℕ → Plane → Plane}
    (H : Patches I cen rad (1, 0) C h) (hI : MeasurableSet I)
    (hlog : IntegrableOn (fun x => density I h x * Real.log (density I h x)) (box 1)) :
    IsExample (density I h) (timeFn h) (vec (bg (1, 0))) := by
  have hm := measurable_density hI h
  have hpos : ∀ x, 0 < density I h x := fun x => (dens_mem H.quarter h (wrap x)).1
  have hmax := fun σ (hσ : IsIsotone (d := 1) σ) => H.maximal hI hlog hσ
  have hz : bg (1, 0) = (1 / 2, 1 / 2) := by rw [bg_apply]; norm_num
  refine ⟨?_, hm, periodic_of_wrap _, hpos, ?_, ⟨H.isIsotone_timeFn,
    periodic_of_wrap fun p => (pair₀ h (nul p)).1, fun σ hσ _ => (hmax σ hσ).1⟩, hmax,
    H.continuous_timeFn, fun x hx => (H.timeFn_face (Or.inl hx)).trans hx,
    fun x hx => (H.timeFn_face (Or.inr hx)).trans hx,
    fun x _ hx hxz => H.timeFn_locally_lipschitz hx hxz, H.hasWeakGrad, H.lintegral_grad_le⟩
  · rw [hz]; constructor <;> constructor <;> norm_num [vec]
  · have h1 := H.isProbabilityMeasure.measure_univ
    rw [mass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (hpos x).le) hm.aestronglyMeasurable,
      h1, ENNReal.toReal_one]

/-- **The general construction.** From a spreading staircase and non-negative non-decreasing functions
`ω_j` such that `exp (-4 ∑_{n < N} √(v n / u n)) ω_j(2 ^ N / 2)` is unbounded in `N`, for every `j`: a
density `ρ` with `∫ Ψ(ρ) < ∞`, whose entropic time `u` satisfies `∫_U g(|du|) = ∞` for every
neighborhood `U` of `z` and every non-decreasing `g` with `y ω_j(y) ≤ 1 + g(y)` for `j` large. -/
theorem Spread.solution {u v Θ : ℕ → ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ} (S : Spread u v Θ Ψ I)
    {ω : ℕ → ℝ → ℝ} (hωm : ∀ j, Monotone (ω j)) (hω0 : ∀ j y, 0 ≤ ω j y)
    (hbig : ∀ j (R : ℝ), ∃ N : ℕ,
      R ≤ Real.exp (-(4 * ∑ n ∈ Finset.range N, √(v n / u n))) * ω j (2 ^ N / 2)) :
    ∃ (ρ τ : (Fin (1 + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ), IsExample ρ τ z ∧ (∀ x, ρ x / 4 ∈ I) ∧
      IntegrableOn (fun x => Ψ (ρ x)) (box 1) ∧
      ∀ g : ℝ → ℝ, MonotoneOn g (Ici 0) → Measurable g →
        (∀ᶠ j in atTop, ∀ y, 0 < y → y * ω j y ≤ 1 + g y) → ∀ U ∈ 𝓝 z,
          ∫⁻ x in U, ENNReal.ofReal (g ‖grad (d := 1) τ x‖) = ⊤ := by
  obtain ⟨C, h, H, h1, h2⟩ := S.patches hωm hω0 hbig
  have hm := measurable_density S.meas h
  have hpos : ∀ x, 0 < density I h x := fun x => (dens_mem H.quarter h (wrap x)).1
  have hΨ : IntegrableOn (fun x => Ψ (density I h x)) (box 1) := by
    refine ⟨(S.Ψ_meas.comp hm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => S.Ψ_nonneg _)]
    exact (H.lintegral_density_le S.Ψ_meas.ennreal_ofReal h2).trans_lt (by finiteness)
  have hlog : IntegrableOn (fun x => density I h x * Real.log (density I h x)) (box 1) := by
    have hfin : IntegrableOn (fun _ : Fin (1 + 1) → ℝ => (1 : ℝ)) (box 1) :=
      integrableOn_const isCompact_box.measure_lt_top.ne
    refine Integrable.mono' (hΨ.add hfin) (hm.mul (Real.measurable_log.comp hm)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    exact S.log_le _ (hpos x)
  refine ⟨density I h, timeFn h, vec (bg (1, 0)), H.isExample S.meas hlog,
    fun x => (dens_mem H.quarter h (wrap x)).2, hΨ, fun g hg hgm hgω U hU => ?_⟩
  refine H.lintegral_eq_top hg hgm ?_ hU
  filter_upwards [hgω] with j hj
  have h3 : ∀ᵐ z ∂(volume.restrict (ball (cen j) (rad j))), 0 < su (bg + fderiv ℝ (h j) z) :=
    (H.jac j).mono fun z hz => (H.sub j hz.2).1
  have h5 : (2 : ℝ≥0∞) ≤
      1 + ∫⁻ z in ball (cen j) (rad j), ENNReal.ofReal (g (su (bg + fderiv ℝ (h j) z))) := by
    calc _ ≤ _ := h1 j
      _ ≤ ∫⁻ z in ball (cen j) (rad j), (1 + ENNReal.ofReal (g (su (bg + fderiv ℝ (h j) z)))) := by
          refine lintegral_mono_ae (h3.mono fun z hz => ?_)
          refine (ENNReal.ofReal_le_ofReal (hj _ hz)).trans ?_
          refine ENNReal.ofReal_add_le.trans ?_
          rw [ENNReal.ofReal_one]
      _ = volume (ball (cen j) (rad j)) +
            ∫⁻ z in ball (cen j) (rad j), ENNReal.ofReal (g (su (bg + fderiv ℝ (h j) z))) := by
          rw [lintegral_add_left measurable_const]; simp
      _ ≤ _ := by gcongr; exact (volume_cell j).1
  rw [← one_add_one_eq_two] at h5
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h5

end EntropicTime.Laminate
