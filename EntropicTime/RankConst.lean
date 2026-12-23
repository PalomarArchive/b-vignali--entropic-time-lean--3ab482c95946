module

public import Mathlib
public import EntropicTime.RankDefs
public import EntropicTime.RankVolume
public import EntropicTime.RankProb
public import EntropicTime.RankCoarse

/-!
# Convergence of the ranks: the constant of the thin slabs

`exists_isSlabConst`: there is a constant `c` such that a Poisson sample of intensity one in a
slab of Minkowski space of thickness `T` has mean log-volume `c - log T + o(1)` per point.

* Poisson samples are handled through the weights `exp (-μ) μ ^ n / n!` (`poi`); `ppp S F` is the
  mean of the functional `F` over a Poisson sample of `S`, and `ppp_lvolOn` is the restriction
  property.
* `tileLog d T K` is the mean log-volume for the tile `{0 ≤ t < T, 0 ≤ t + x i < K}` with null
  sides, and `sT d T K = tileLog d T K / (T K ^ d) + log T`.
* `sT_lateral`: two widths differ by at most `C T / K`, one-sided and for all widths. It follows
  from the gluing of tiles along null cuts (`tileLog_ge_lateral`) and from the omission of the
  relations between disjoint tiles (`tileLog_le_lateral`). No limit in `K` is needed.
* `sT_stack`: tiles piled up in time. With the coarse bound, `exists_const` follows, with `c =
  sup_{T ≥ 1} inf_K sT d T K`.
* `depoisson` replaces the Poisson number of points by a fixed number, and `meanLog_column_le`
  compares the straight column with the tile that it contains; the rest is estimated by the coarse
  bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.RankLimit

namespace Const

open Coarse

/-! ### Poisson mixtures -/

section Poisson

/-- At most quadratic growth. -/
def Quad (f : ℕ → ℝ) : Prop := ∃ A : ℝ, ∀ n, |f n| ≤ A * ((n : ℝ) ^ 2 + 1)

lemma Quad.add {f g : ℕ → ℝ} (hf : Quad f) (hg : Quad g) : Quad fun n => f n + g n := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun n => (abs_add_le _ _).trans (by linarith [hA n, hB n])⟩

lemma Quad.mul_const {f : ℕ → ℝ} (hf : Quad f) (c : ℝ) : Quad fun n => f n * c := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨A * |c|, fun n => ?_⟩
  rw [abs_mul]
  nlinarith [mul_le_mul_of_nonneg_right (hA n) (abs_nonneg c)]

lemma quad_const (c : ℝ) : Quad fun _ => c :=
  ⟨|c|, fun n => by nlinarith [abs_nonneg c, mul_nonneg (abs_nonneg c) (sq_nonneg (n : ℝ))]⟩

lemma quad_natCast : Quad fun n => (n : ℝ) :=
  ⟨1, fun n => by rw [abs_of_nonneg (Nat.cast_nonneg n)]; nlinarith [sq_nonneg ((n : ℝ) - 1)]⟩

lemma quad_sq : Quad fun n => (n : ℝ) ^ 2 :=
  ⟨1, fun n => by rw [abs_of_nonneg (sq_nonneg _)]; linarith⟩

lemma Quad.of_le {f g : ℕ → ℝ} (hg : Quad g) (h : ∀ n, |f n| ≤ |g n|) : Quad f := by
  obtain ⟨A, hA⟩ := hg
  exact ⟨A, fun n => (h n).trans (hA n)⟩

/-- The Poisson weight. -/
noncomputable def pw (μ : ℝ) (n : ℕ) : ℝ := Real.exp (-μ) * μ ^ n / n.factorial

lemma pw_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ) : 0 ≤ pw μ n := by unfold pw; positivity

lemma hasSum_pw (μ : ℝ) : HasSum (pw μ) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (μ : ℝ)).mul_left (Real.exp (-μ))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h.congr_fun fun n => by rw [pw, mul_div_assoc]

lemma pw_succ (μ : ℝ) (n : ℕ) : pw μ (n + 1) * ((n + 1 : ℕ) : ℝ) = μ * pw μ n := by
  unfold pw; rw [Nat.factorial_succ]; push_cast; field_simp; ring

lemma hasSum_pw_id (μ : ℝ) : HasSum (fun n => pw μ n * (n : ℝ)) μ := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [← pw_succ] using (hasSum_pw μ).mul_left μ

lemma hasSum_pw_sq (μ : ℝ) : HasSum (fun n => pw μ n * (n : ℝ) ^ 2) (μ ^ 2 + μ) := by
  rw [← hasSum_nat_add_iff' 1]
  have h := ((hasSum_pw_id μ).add (hasSum_pw μ)).mul_left μ
  convert h using 1
  · funext n
    have := pw_succ μ n
    push_cast at *
    linear_combination ((n : ℝ) + 1) * this
  · simp; ring

lemma poi_eq (μ : ℝ) (f : ℕ → ℝ) : poi μ f = ∑' n, pw μ n * f n := rfl

lemma Quad.summable {f : ℕ → ℝ} (hf : Quad f) {μ : ℝ} (hμ : 0 ≤ μ) :
    Summable fun n => pw μ n * f n := by
  obtain ⟨A, hA⟩ := hf
  refine Summable.of_norm_bounded
    (g := fun n => (pw μ n * (n : ℝ) ^ 2 + pw μ n) * A)
    (((hasSum_pw_sq μ).add (hasSum_pw μ)).summable.mul_right A) fun n => ?_
  rw [norm_mul, Real.norm_of_nonneg (pw_nonneg hμ n), Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left (hA n) (pw_nonneg hμ n)]

variable {μ : ℝ}

lemma poi_add (hμ : 0 ≤ μ) {f g : ℕ → ℝ} (hf : Quad f) (hg : Quad g) :
    poi μ (fun n => f n + g n) = poi μ f + poi μ g := by
  simp only [poi_eq, mul_add]; exact (hf.summable hμ).tsum_add (hg.summable hμ)

lemma poi_mul_const (f : ℕ → ℝ) (c : ℝ) : poi μ (fun n => f n * c) = poi μ f * c := by
  simp only [poi_eq, ← mul_assoc]; exact tsum_mul_right

lemma poi_const (c : ℝ) : poi μ (fun _ => c) = c := by
  rw [poi_eq, tsum_mul_right, (hasSum_pw μ).tsum_eq, one_mul]

lemma poi_id : poi μ (fun n => (n : ℝ)) = μ := (hasSum_pw_id μ).tsum_eq

lemma poi_sq : poi μ (fun n => (n : ℝ) ^ 2) = μ ^ 2 + μ := (hasSum_pw_sq μ).tsum_eq

lemma poi_mono (hμ : 0 ≤ μ) {f g : ℕ → ℝ} (hf : Quad f) (hg : Quad g) (h : ∀ n, f n ≤ g n) :
    poi μ f ≤ poi μ g :=
  (hf.summable hμ).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (h n) (pw_nonneg hμ n))
    (hg.summable hμ)

lemma poi_sum (hμ : 0 ≤ μ) {κ : Type*} (t : Finset κ) {f : κ → ℕ → ℝ} (hf : ∀ k ∈ t, Quad (f k)) :
    Quad (fun n => ∑ k ∈ t, f k n) ∧ poi μ (fun n => ∑ k ∈ t, f k n) = ∑ k ∈ t, poi μ (f k) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨by simpa using quad_const 0, by simpa using poi_const (μ := μ) 0⟩
  | insert k t hk ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := hf k (Finset.mem_insert_self k t)
    simp only [Finset.sum_insert hk]
    exact ⟨h3.add h1, by rw [poi_add hμ h3 h1, h2]⟩

/-- **Thinning.** A binomial choice of parameter `p` in a Poisson number of points. -/
lemma poi_thinning (hμ : 0 ≤ μ) {p : ℝ} (h0 : 0 ≤ p) (_h1 : p ≤ 1) {f : ℕ → ℝ} (hf : Quad f) :
    poi μ (fun n => ∑ k ∈ Finset.range (n + 1),
      (n.choose k * p ^ k * (1 - p) ^ (n - k)) * f k) = poi (μ * p) f := by
  have h2 := hf.summable (mul_nonneg hμ h0)
  have h3 := (hasSum_pw (μ * (1 - p))).summable
  have h4 := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h2.norm h3.norm
  rw [(hasSum_pw _).tsum_eq, mul_one] at h4
  rw [poi_eq, poi_eq, h4]
  refine tsum_congr fun n => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have e1 : Real.exp (-μ) = Real.exp (-(μ * p)) * Real.exp (-(μ * (1 - p))) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : μ ^ n = μ ^ k * μ ^ (n - k) := by rw [← pow_add]; congr 1; omega
  unfold pw
  rw [e1, e2, Nat.cast_choose ℝ hkn, mul_pow, mul_pow]
  have := Nat.cast_ne_zero (R := ℝ).2 n.factorial_ne_zero
  field_simp

end Poisson

/-! ### Mean over a Poisson sample of a set -/

section Sample
variable {d : ℕ}

/-- A functional of a finite sample, measurable and of quadratic growth. -/
structure Obs (F : ∀ n : ℕ, (Fin n → Pt d) → ℝ) : Prop where
  meas : ∀ n, Measurable (F n)
  bdd : ∃ A : ℝ, ∀ n x, |F n x| ≤ A * ((n : ℝ) ^ 2 + 1)

/-- Mean over `n` uniform points of `S`. -/
noncomputable def mean (S : Set (Pt d)) (F : ∀ n : ℕ, (Fin n → Pt d) → ℝ) (n : ℕ) : ℝ :=
  ∫ x : Fin n → Pt d, F n x ∂(Measure.pi fun _ => volume[|S])

/-- Mean over a Poisson sample of intensity one of `S`. -/
noncomputable def ppp (S : Set (Pt d)) (F : ∀ n : ℕ, (Fin n → Pt d) → ℝ) : ℝ :=
  poi (volume.real S) (mean S F)

variable {S : Set (Pt d)} [hp : IsProbabilityMeasure (volume[|S])]
  {F G : ∀ n : ℕ, (Fin n → Pt d) → ℝ}

omit hp in
lemma isProbabilityMeasure_cond_volume (h0 : volume S ≠ 0) (h1 : volume S ≠ ∞) :
    IsProbabilityMeasure (volume[|S]) := cond_isProbabilityMeasure_of_finite h0 h1

lemma Obs.integrable (hF : Obs F) (n : ℕ) :
    Integrable (F n) (Measure.pi fun _ : Fin n => volume[|S]) := by
  obtain ⟨A, hA⟩ := hF.bdd
  exact integrable_of_bdd (hF.meas n) (hA n)

lemma Obs.quad (hF : Obs F) : Quad (mean S F) := by
  obtain ⟨A, hA⟩ := hF.bdd
  refine ⟨A, fun n => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n => volume[|S])
    (f := F n) (C := A * ((n : ℝ) ^ 2 + 1)) (Eventually.of_forall (hA n))
  simpa [mean] using this

omit hp in
lemma Obs.add (hF : Obs F) (hG : Obs G) : Obs fun n x => F n x + G n x := by
  obtain ⟨A, hA⟩ := hF.bdd
  obtain ⟨B, hB⟩ := hG.bdd
  exact ⟨fun n => (hF.meas n).add (hG.meas n),
    A + B, fun n x => (abs_add_le _ _).trans (by linarith [hA n x, hB n x])⟩

omit hp in
lemma Obs.mul_const (hF : Obs F) (c : ℝ) : Obs fun n x => F n x * c := by
  obtain ⟨A, hA⟩ := hF.bdd
  refine ⟨fun n => (hF.meas n).mul_const c, A * |c|, fun n x => ?_⟩
  rw [abs_mul]
  nlinarith [mul_le_mul_of_nonneg_right (hA n x) (abs_nonneg c)]

omit hp in
lemma obs_const (c : ℝ) : Obs (d := d) fun _ _ => c :=
  ⟨fun _ => measurable_const, by obtain ⟨A, hA⟩ := quad_const c; exact ⟨A, fun n _ => hA n⟩⟩

lemma ppp_add (hF : Obs F) (hG : Obs G) :
    ppp S (fun n x => F n x + G n x) = ppp S F + ppp S G := by
  unfold ppp
  rw [← poi_add measureReal_nonneg hF.quad hG.quad]
  congr 1; funext n
  exact integral_add (hF.integrable n) (hG.integrable n)

omit hp in
lemma ppp_mul_const (F : ∀ n : ℕ, (Fin n → Pt d) → ℝ) (c : ℝ) :
    ppp S (fun n x => F n x * c) = ppp S F * c := by
  unfold ppp
  rw [← poi_mul_const]
  congr 1; funext n
  exact integral_mul_const _ _

omit hp in
lemma obs_sum {κ : Type*} (t : Finset κ) {F : κ → ∀ n : ℕ, (Fin n → Pt d) → ℝ}
    (hF : ∀ k ∈ t, Obs (F k)) : Obs fun n x => ∑ k ∈ t, F k n x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using obs_const (d := d) 0
  | insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hF k (Finset.mem_insert_self k t)).add (ih fun j hj => hF j (Finset.mem_insert_of_mem
        hj))

lemma ppp_sum {κ : Type*} (t : Finset κ) {F : κ → ∀ n : ℕ, (Fin n → Pt d) → ℝ}
    (hF : ∀ k ∈ t, Obs (F k)) : ppp S (fun n x => ∑ k ∈ t, F k n x) = ∑ k ∈ t, ppp S (F k) := by
  unfold ppp
  rw [← (poi_sum measureReal_nonneg t fun k hk => (hF k hk).quad).2]
  congr 1; funext n
  exact integral_finsetSum _ fun k hk => (hF k hk).integrable n

omit hp in
lemma ae_mem_sample (hS : MeasurableSet S) [IsProbabilityMeasure (volume[|S])] (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => volume[|S]), ∀ i, x i ∈ S := by
  rw [ae_all_iff]
  exact fun i => (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n => volume[|S]) i).ae
    (ae_cond_mem hS)

lemma mean_mono (hS : MeasurableSet S) (hF : Obs F) (hG : Obs G)
    (h : ∀ n x, (∀ i, x i ∈ S) → F n x ≤ G n x) (n : ℕ) : mean S F n ≤ mean S G n :=
  integral_mono_ae (hF.integrable n) (hG.integrable n) <| by
    filter_upwards [ae_mem_sample hS n] with x hx using h n x hx

lemma ppp_mono (hS : MeasurableSet S) (hF : Obs F) (hG : Obs G)
    (h : ∀ n x, (∀ i, x i ∈ S) → F n x ≤ G n x) : ppp S F ≤ ppp S G :=
  poi_mono measureReal_nonneg hF.quad hG.quad (mean_mono hS hF hG h)

omit hp in
lemma obs_card {B : Set (Pt d)} (hB : MeasurableSet B) :
    Obs fun _ x => ∑ i, B.indicator (1 : Pt d → ℝ) (x i) := by
  refine ⟨fun n => Finset.measurable_sum _ fun i _ => measurable_ind hB i, 1, fun n x => ?_⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (ind_mem B _).1)]
  have : ∑ i : Fin n, B.indicator (1 : Pt d → ℝ) (x i) ≤ n := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (ind_mem B (x i)).2
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

omit hp in
lemma obs_natCast : Obs (d := d) fun n _ => (n : ℝ) :=
  ⟨fun _ => measurable_const, by obtain ⟨A, hA⟩ := quad_natCast; exact ⟨A, fun n _ => hA n⟩⟩

lemma ppp_natCast : ppp S (fun n _ => (n : ℝ)) = volume.real S := by
  unfold ppp
  have : mean S (fun n _ => (n : ℝ)) = fun n : ℕ => (n : ℝ) := by funext n; simp [mean]
  rw [this, poi_id]

omit hp in
lemma cond_real_eq (hS : MeasurableSet S) (B : Set (Pt d)) :
    (volume[|S]).real B = (volume.real S)⁻¹ * volume.real (S ∩ B) := by
  rw [Measure.real, cond_apply hS, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl

omit hp in
lemma volume_real_pos (hp : IsProbabilityMeasure (volume[|S])) : 0 < volume.real S := by
  rcases (measureReal_nonneg (μ := volume) (s := S)).eq_or_lt with h | h
  · exfalso
    have h1 : (volume[|S]) univ = 1 := measure_univ
    rcases (ENNReal.toReal_eq_zero_iff _).1 h.symm with h2 | h2
    · simp [cond_eq_zero_of_meas_eq_zero h2] at h1
    · rw [ProbabilityTheory.cond, h2] at h1; simp at h1
  · exact h

lemma ppp_card (hS : MeasurableSet S) {B : Set (Pt d)} (hB : MeasurableSet B) :
    ppp S (fun _ x => ∑ i, B.indicator (1 : Pt d → ℝ) (x i)) = volume.real (S ∩ B) := by
  unfold ppp
  have : mean S (fun _ x => ∑ i, B.indicator (1 : Pt d → ℝ) (x i)) =
      fun n : ℕ => (n : ℝ) * (volume[|S]).real B := by
    funext n; exact (integral_card _ hB).2
  rw [this, poi_mul_const, poi_id, cond_real_eq hS]
  have := volume_real_pos hp
  field_simp

omit hp in
lemma obs_lvolOn {P : Set (Pt d)} (hP : MeasurableSet P) :
    Obs fun _ x => lvolOn (rel (minkR d) x) {i | x i ∈ P} 0 1 := by
  refine ⟨fun n => measurable_lvolOn (measurableSet_minkR d) hP (φ₀ := 0) (φ₁ := 1)
    measurable_zero measurable_one n, 1, fun n x => (abs_lvolOn_unit_le _).trans ?_⟩
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

omit hp in
lemma obs_lvol : Obs (d := d) fun _ x => lvol (rel (minkR d) x) := by
  have := obs_lvolOn (d := d) (P := univ) MeasurableSet.univ
  simpa only [mem_univ, ofPred_true, lvolOn_univ] using this

/-- The points of the sample in `P`: binomial formula. -/
lemma mean_lvolOn (hS : MeasurableSet S) {P : Set (Pt d)} (hP : MeasurableSet P) (hPS : P ⊆ S)
    (n : ℕ) : mean S (fun _ x => lvolOn (rel (minkR d) x) {i | x i ∈ P} 0 1) n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k * (volume.real P / volume.real S) ^ k *
        (1 - volume.real P / volume.real S) ^ (n - k)) * meanLog P k := by
  have h := integral_lvolOn (volume[|S]) (measurableSet_minkR d) hP (φ₀ := 0) (φ₁ := 1)
    measurable_zero measurable_one n ⟨n ^ 2, fun m hm y => (abs_lvolOn_unit_le _).trans ?_⟩
  · have e1 : (volume[|S]).real P = volume.real P / volume.real S := by
      rw [cond_real_eq hS, inter_eq_right.2 hPS]; ring
    have hfin : volume S ≠ ∞ := fun h => by
      have := volume_real_pos hp
      simp [Measure.real, h] at this
    have e2 : (volume[|S])[|P] = volume[|P] := by
      rw [cond_cond_eq_cond_inter' hS hP hfin, inter_eq_right.2 hPS]
    rw [e1, e2] at h
    exact h.trans (Finset.sum_congr rfl fun k _ => by
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => lvolOn_univ))
  · have : (m : ℝ) ≤ n := by exact_mod_cast hm
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

lemma quad_meanLog (P : Set (Pt d)) (h : IsProbabilityMeasure (volume[|P])) : Quad (meanLog P) :=
  obs_lvol.quad (S := P)

/-- **Restriction of a Poisson sample.** -/
lemma ppp_lvolOn (hS : MeasurableSet S) {P : Set (Pt d)} (hP : MeasurableSet P) (hPS : P ⊆ S)
    (h : IsProbabilityMeasure (volume[|P])) :
    ppp S (fun _ x => lvolOn (rel (minkR d) x) {i | x i ∈ P} 0 1) =
      poi (volume.real P) (meanLog P) := by
  have h1 := volume_real_pos hp
  have hfin : volume S ≠ ∞ := fun h => by simp [Measure.real, h] at h1
  have h2 : volume.real P ≤ volume.real S := measureReal_mono hPS hfin
  unfold ppp
  rw [show mean S (fun _ x => lvolOn (rel (minkR d) x) {i | x i ∈ P} 0 1) = _ from
    funext (mean_lvolOn hS hP hPS), poi_thinning h1.le (by positivity) ((div_le_one h1).2 h2)
    (quad_meanLog P h)]
  congr 1; field_simp

end Sample

/-! ### Invariance -/

section Invariance
variable {d : ℕ}

/-- Invariance of the mean log-volume by the affine maps that preserve the order. -/
theorem _root_.EntropicTime.RankLimit.meanLog_image {d : ℕ} (φ : Pt d ≃L[ℝ] Pt d)
    (hφ : ∀ v, Causal (split (φ v)) ↔ Causal (split v)) (z : Pt d) {S : Set (Pt d)}
    (hS : MeasurableSet S) (n : ℕ) : meanLog ((fun v => z + φ v) '' S) n = meanLog S n := by
  let e : Pt d ≃ᵐ Pt d := (φ.toHomeomorph.trans (Homeomorph.addLeft z)).toMeasurableEquiv
  have he : ∀ v, e v = z + φ v := fun v => rfl
  have hes : (fun v => z + φ v) '' S = e '' S := rfl
  set c := ENNReal.ofReal |LinearMap.det ((φ : Pt d →L[ℝ] Pt d) : Pt d →ₗ[ℝ] Pt d)| with hc
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, ENNReal.ofReal_eq_zero, not_le, abs_pos]
    exact φ.toLinearEquiv.isUnit_det'.ne_zero
  have hvol : ∀ A : Set (Pt d), volume (e '' A) = c * volume A := by
    intro A
    have : e '' A = (fun v => z + v) '' (φ '' A) := by rw [image_image]; rfl
    rw [this, image_add_left, measure_preimage_add, hc]
    exact Measure.addHaar_image_continuousLinearEquiv _ φ A
  have hmap : (volume[|S]).map e = volume[|e '' S] := by
    ext A hA
    rw [Measure.map_apply e.measurable hA, cond_apply hS, cond_apply (e.measurableSet_image.2 hS),
      ← image_inter_preimage, hvol, hvol, ENNReal.mul_inv (Or.inl hc0) (Or.inl
          ENNReal.ofReal_ne_top)]
    rw [show c⁻¹ * (volume S)⁻¹ * (c * volume (S ∩ e ⁻¹' A)) =
      (c⁻¹ * c) * ((volume S)⁻¹ * volume (S ∩ e ⁻¹' A)) by ring,
      ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
  have hrel : ∀ x : Fin n → Pt d, rel (minkR d) (fun i => e (x i)) = rel (minkR d) x := by
    intro x
    funext i j
    have h1 : e (x j) - e (x i) = φ (x j - x i) := by rw [he, he, map_sub]; abel
    simp only [rel, minkR, mem_ofPred_eq, CausalLE, h1, hφ, ne_eq, e.injective.eq_iff]
  unfold meanLog
  rw [hes, ← hmap]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin n => volume[|S]) (f := fun _ => e)
    fun _ => e.measurable.aemeasurable
  have hm : Measurable fun (x : Fin n → Pt d) i => e (x i) := measurable_pi_iff.2 fun i =>
    e.measurable.comp (measurable_pi_apply i)
  rw [← hpi, integral_map hm.aemeasurable (obs_lvol.meas n).aestronglyMeasurable]
  simp only [hrel]

/-- A tile with null sides, in general position. -/
def gtile (a : ℝ) (b : Fin d → ℝ) (T K : ℝ) : Set (Pt d) :=
  {z | z 0 ∈ Ico a (a + T) ∧ ∀ i : Fin d, z 0 + z i.succ ∈ Ico (b i) (b i + K)}

lemma tile_eq (T K : ℝ) : tile d T K = gtile 0 0 T K := by simp [tile, gtile]

lemma gtile_eq_image (a : ℝ) (b : Fin d → ℝ) (T K : ℝ) :
    gtile a b T K = (fun v => (Fin.cons a (fun i => b i - a) : Pt d) +
      ContinuousLinearEquiv.refl ℝ (Pt d) v) '' tile d T K := by
  ext z
  simp only [mem_image, ContinuousLinearEquiv.refl_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨z - Fin.cons a (fun i => b i - a), ⟨?_, fun i => ?_⟩, by abel⟩
    · simp only [Pi.sub_apply, Fin.cons_zero]; constructor <;> linarith [h1.1, h1.2]
    · have := h2 i
      simp only [Pi.sub_apply, Fin.cons_zero, Fin.cons_succ]; constructor <;> linarith [this.1,
          this.2]
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, fun i => ?_⟩
    · simp only [Pi.add_apply, Fin.cons_zero]; constructor <;> linarith [h1.1, h1.2]
    · have := h2 i
      simp only [Pi.add_apply, Fin.cons_zero, Fin.cons_succ]; constructor <;> linarith [this.1,
          this.2]

/-- The shear `(t, y) ↦ (t, t + y)`. -/
def shear (d : ℕ) : Pt d →ₗ[ℝ] Pt d where
  toFun z := Fin.cons (z 0) fun i => z 0 + z i.succ
  map_add' x y := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp; ring
  map_smul' c x := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp; ring

lemma det_shear (d : ℕ) : LinearMap.det (shear d) = 1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [LinearMap.toMatrix'_apply]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [shear]
  · intro i j hij
    have hij : i < j := hij
    rw [LinearMap.toMatrix'_apply]
    refine Fin.cases (fun hij => ?_) (fun k hij => ?_) i hij
    · simp [shear, hij.ne]
    · have h0 : j ≠ 0 := (lt_trans (Fin.succ_pos k) hij).ne'
      simp [shear, h0.symm, hij.ne]

lemma volume_shear_preimage (I : Fin (d + 1) → Set ℝ) :
    volume {z : Pt d | z 0 ∈ I 0 ∧ ∀ i : Fin d, z 0 + z i.succ ∈ I i.succ} = ∏ i, volume (I i) := by
  have : {z : Pt d | z 0 ∈ I 0 ∧ ∀ i : Fin d, z 0 + z i.succ ∈ I i.succ} =
      shear d ⁻¹' Set.univ.pi I := by
    ext z; simp [shear, Fin.forall_fin_succ]
  rw [this, Measure.addHaar_preimage_linearMap _ (by rw [det_shear]; norm_num), det_shear,
    ← volume_pi_pi]
  simp

lemma measurableSet_gtile (a : ℝ) (b : Fin d → ℝ) (T K : ℝ) : MeasurableSet (gtile a b T K) := by
  have : gtile a b T K = {z | z 0 ∈ Ico a (a + T)} ∩ ⋂ i : Fin d,
      {z | z 0 + z i.succ ∈ Ico (b i) (b i + K)} := by ext z; simp [gtile]
  rw [this]
  refine (measurableSet_Ico.preimage (measurable_pi_apply 0)).inter (MeasurableSet.iInter fun i =>
      ?_)
  exact measurableSet_Ico.preimage (f := fun z : Pt d => z 0 + z i.succ) (by fun_prop)

variable {T K : ℝ}

lemma volume_gtile (a : ℝ) (b : Fin d → ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K) :
    volume (gtile a b T K) = ENNReal.ofReal (T * K ^ d) := by
  have := volume_shear_preimage (d := d)
    (Fin.cons (Ico a (a + T)) fun i => Ico (b i) (b i + K))
  simp only [Fin.cons_zero, Fin.cons_succ] at this
  rw [gtile, this, Fin.prod_univ_succ]
  simp [ENNReal.ofReal_mul hT, ENNReal.ofReal_pow hK]

lemma volume_real_gtile (a : ℝ) (b : Fin d → ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K) :
    volume.real (gtile a b T K) = T * K ^ d := by
  rw [Measure.real, volume_gtile a b hT hK, ENNReal.toReal_ofReal (by positivity)]

lemma prob_gtile (a : ℝ) (b : Fin d → ℝ) (hT : 0 < T) (hK : 0 < K) :
    IsProbabilityMeasure (volume[|gtile a b T K]) := by
  refine isProbabilityMeasure_cond_volume ?_ ?_ <;> rw [volume_gtile a b hT.le hK.le]
  · rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  · exact ENNReal.ofReal_ne_top

/-- Mean log-volume of a Poisson sample of intensity one in the tile. -/
noncomputable def tileLog (d : ℕ) (T K : ℝ) : ℝ := poi (T * K ^ d) (meanLog (tile d T K))

lemma poi_gtile (a : ℝ) (b : Fin d → ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K) :
    poi (volume.real (gtile a b T K)) (meanLog (gtile a b T K)) = tileLog d T K := by
  rw [volume_real_gtile a b hT hK, tileLog]
  refine congrArg (poi _) (funext fun n => ?_)
  rw [gtile_eq_image]
  exact meanLog_image (ContinuousLinearEquiv.refl ℝ (Pt d))
    (fun v => by rw [ContinuousLinearEquiv.refl_apply]) _
    (by rw [tile_eq]; exact measurableSet_gtile _ _ _ _) n

lemma ppp_gtile (hT : 0 < T) (hK : 0 < K) :
    ppp (tile d T K) (fun _ x => lvol (rel (minkR d) x)) = tileLog d T K := by
  rw [tile_eq, ← poi_gtile 0 0 hT.le hK.le]; rfl

/-- The mean log-volume of a tile depends only on its shape. -/
lemma meanLog_tile_scale {l : ℝ} (hl : 0 < l) (n : ℕ) :
    meanLog (tile d (l * T) (l * K)) n = meanLog (tile d T K) n := by
  let φ : Pt d ≃L[ℝ] Pt d := ContinuousLinearEquiv.smulLeft (Units.mk0 l hl.ne')
  have hφ : ∀ v, φ v = l • v := fun v => rfl
  have h1 : tile d (l * T) (l * K) = (fun v => (0 : Pt d) + φ v) '' tile d T K := by
    ext z
    simp only [zero_add, hφ, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨l⁻¹ • z, ⟨?_, fun i => ?_⟩, by rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        refine ⟨mul_nonneg (inv_pos.2 hl).le h1.1, ?_⟩
        rw [inv_mul_lt_iff₀ hl]; exact h1.2
      · have := h2 i
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
        refine ⟨mul_nonneg (inv_pos.2 hl).le this.1, ?_⟩
        rw [inv_mul_lt_iff₀ hl]; exact this.2
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨mul_nonneg hl.le h1.1, mul_lt_mul_of_pos_left h1.2 hl⟩, fun i => ?_⟩
      have := h2 i
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
      exact ⟨mul_nonneg hl.le this.1, mul_lt_mul_of_pos_left this.2 hl⟩
  rw [h1, meanLog_image φ (fun v => ?_) _ (by rw [tile_eq]; exact measurableSet_gtile _ _ _ _)]
  have h2 : split (φ v) = l • split v := by
    ext i <;> simp [split, hφ]
  rw [h2]
  simp only [Causal, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hl,
    smul_eq_mul]
  exact mul_le_mul_iff_right₀ hl

end Invariance

/-! ### Cuts in several directions -/

section Cuts
variable {n : ℕ} {r : Fin n → Fin n → Prop}

open Classical in
/-- Number of points of `s` that have a relation across the cut after the level `k` of `g`. -/
noncomputable def cross (r : Fin n → Fin n → Prop) (s : Set (Fin n)) (g : Fin n → ℤ) (k : ℤ) : ℝ :=
  (Finset.card {i | i ∈ s ∧ ∃ j ∈ s, (r i j ∧ g i ≤ k ∧ k < g j) ∨ (r j i ∧ g j ≤ k ∧ k < g i)} : ℝ)

lemma cross_disjoint (s : Set (Fin n)) (g g' : Fin n → ℤ) (t : Finset ℤ) (k : ℤ) :
    ∑ k' ∈ t, cross r (s ∩ g' ⁻¹' {k'}) g k ≤ cross r s g k := by
  classical
  unfold cross
  rw [← Nat.cast_sum, ← Finset.card_biUnion]
  · refine Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨k', -, hi, j, hj, h⟩ := hi
    exact ⟨hi.1, j, hj.1, h⟩
  · intro k₁ _ k₂ _ hk
    refine Finset.disjoint_left.2 fun i h1 h2 => hk ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (show g' i = k₁ from h1.1.2).symm.trans h2.1.2

/-- **Cuts by `m` isotone functions.** -/
lemma lvolOn_ge_multicuts [IsStrictOrder (Fin n) r] (t : Finset ℤ) {m : ℕ} (G : Fin m → Fin n → ℤ)
    (s : Set (Fin n)) (hG : ∀ l, ∀ i ∈ s, ∀ j ∈ s, r i j → G l i ≤ G l j)
    (ht : ∀ l, ∀ i ∈ s, G l i ∈ t) :
    ∑ v ∈ Fintype.piFinset (fun _ : Fin m => t), lvolOn r (s ∩ {i | ∀ l, G l i = v l}) 0 1 -
      Real.log 2 * ∑ l, ∑ k ∈ t, cross r s (G l) k ≤ lvolOn r s 0 1 := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have h1 := lvolOn_ge_cuts s (G 0) (hG 0) t (ht 0)
    have h2 : ∀ k ∈ t, _ := fun k (_ : k ∈ t) => ih (fun l => G l.succ) (s ∩ G 0 ⁻¹' {k})
      (fun l i hi j hj => hG l.succ i hi.1 j hj.1) (fun l i hi => ht l.succ i hi.1)
    have h3 := Finset.sum_le_sum h2
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h3
    have h4 : ∑ k ∈ t, ∑ l : Fin m, ∑ k' ∈ t, cross r (s ∩ G 0 ⁻¹' {k}) (G l.succ) k' ≤
        ∑ l : Fin m, ∑ k' ∈ t, cross r s (G l.succ) k' := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun k' _ => cross_disjoint s _ _ t k'
    have h5 : ∑ v ∈ Fintype.piFinset (fun _ : Fin (m + 1) => t),
        lvolOn r (s ∩ {i | ∀ l, G l i = v l}) 0 1 =
        ∑ k ∈ t, ∑ v ∈ Fintype.piFinset (fun _ : Fin m => t),
          lvolOn r (s ∩ G 0 ⁻¹' {k} ∩ {i | ∀ l, G (Fin.succ l) i = v l}) 0 1 := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun v => (v 0, Fin.tail v)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
          ?_
      · intro v hv
        rw [Fintype.mem_piFinset] at hv
        exact Finset.mem_product.2 ⟨hv 0, Fintype.mem_piFinset.2 fun l => hv l.succ⟩
      · intro p hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
        rw [Fintype.mem_piFinset] at h2 ⊢
        exact Fin.cases h1 h2
      · intro v _; exact Fin.cons_self_tail v
      · intro p _; simp
      · intro v _
        congr 1
        ext i
        simp only [mem_inter_iff, mem_ofPred_eq, Fin.forall_fin_succ, mem_preimage,
          mem_singleton_iff, Fin.tail, and_assoc]
    rw [h5, Fin.sum_univ_succ]
    have hlog := Real.log_pos one_lt_two
    have h6 := mul_le_mul_of_nonneg_left h4 hlog.le
    have h1' : ∑ k ∈ t, lvolOn r (s ∩ G 0 ⁻¹' {k}) 0 1 - Real.log 2 * ∑ k ∈ t, cross r s (G 0) k ≤
      lvolOn r s 0 1 := h1
    linarith

/-- Forget the relations between a set and the other points. -/
lemma lvolOn_split [IsStrictOrder (Fin n) r] (s : Set (Fin n)) :
    lvol r ≤ lvolOn r s 0 1 + lvolOn r sᶜ 0 1 := by
  classical
  have h := lvolOn_le_sum (r := r) (fun i => decide (i ∈ s)) {true, false} one_pos
    (admissible_unit univ) (fun i _ => by simp [em])
  rw [lvolOn_univ, Finset.sum_pair (by simp)] at h
  convert h using 3 <;> · ext i; simp

lemma lvolOn_nonpos [IsStrictOrder (Fin n) r] (s : Set (Fin n)) : lvolOn r s 0 1 ≤ 0 :=
  (neg_log_factorial_le s).2

lemma lvol_le_lvolOn [IsStrictOrder (Fin n) r] (s : Set (Fin n)) : lvol r ≤ lvolOn r s 0 1 := by
  linarith [lvolOn_split (r := r) s, lvolOn_nonpos (r := r) sᶜ]

end Cuts

/-! ### Inequalities between the tiles -/

section Tiles
variable {d : ℕ} {T K : ℝ}

lemma minkR_coord {z w : Pt d} (h : (z, w) ∈ minkR d) : z 0 ≤ w 0 ∧ ∀ i : Fin d,
    z 0 + z i.succ ≤ w 0 + w i.succ ∧ w 0 + w i.succ - (z 0 + z i.succ) ≤ 2 * (w 0 - z 0) := by
  have h1 : ‖(split (w - z)).2‖ ≤ w 0 - z 0 := h.1
  refine ⟨by linarith [norm_nonneg (split (w - z)).2], fun i => ?_⟩
  have h2 : |w i.succ - z i.succ| ≤ ‖(split (w - z)).2‖ := by
    simpa [split] using PiLp.norm_apply_le (split (w - z)).2 i
  have h3 := abs_le.1 (h2.trans h1)
  constructor <;> linarith [h3.1, h3.2]

lemma mem_gtile_iff_floor {H : ℝ} (hK : 0 < K) {z : Pt d} (hz : z ∈ tile d T H) (v : Fin d → ℤ) :
    z ∈ gtile 0 (fun l => v l * K) T K ↔ ∀ l : Fin d, ⌊(z 0 + z l.succ) / K⌋ = v l := by
  have h : 0 ≤ z 0 ∧ z 0 < 0 + T := by rw [zero_add]; exact hz.1
  simp only [gtile, mem_ofPred_eq, mem_Ico, h, true_and, and_true, Int.floor_eq_iff, le_div_iff₀ hK,
    div_lt_iff₀ hK, add_mul, one_mul]

/-- The points close to a cut. -/
def band (d : ℕ) (T c : ℝ) (l : Fin d) : Set (Pt d) := {z | |z 0 + z l.succ - c| ≤ 2 * T}

lemma measurableSet_band (T c : ℝ) (l : Fin d) : MeasurableSet (band d T c l) :=
  measurableSet_le (by fun_prop) measurable_const

lemma volume_band_le {H : ℝ} (hT : 0 < T) (hH : 0 < H) (c : ℝ) (l : Fin d) :
    volume.real (tile d T H ∩ band d T c l) ≤ T * H ^ d * (4 * T / H) := by
  classical
  have h := volume_shear_preimage (d := d) (Fin.cons (Ico 0 T) fun j =>
    if j = l then Icc (c - 2 * T) (c + 2 * T) else Ico 0 H)
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (measure_mono ?_) (h.le.trans ?_))
  · rintro z ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun j => ?_⟩
    split_ifs with hj
    · subst hj
      have := abs_le.1 (show |z 0 + z j.succ - c| ≤ 2 * T from h3)
      constructor <;> linarith [this.1, this.2]
    · exact h2 j
  · rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have e : ∀ j, volume (if j = l then Icc (c - 2 * T) (c + 2 * T) else Ico 0 H) =
        ENNReal.ofReal ((if j = l then 4 * T / H else 1) * H) := by
      intro j
      split_ifs
      · rw [Real.volume_Icc]; congr 1; field_simp; ring
      · simp
    simp only [e]
    rw [Real.volume_Ico, sub_zero, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => by
      split_ifs <;> positivity), ← ENNReal.ofReal_mul hT.le, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ l]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp; ring

lemma tileLog_nonpos (hT : 0 < T) (hK : 0 < K) : tileLog d T K ≤ 0 := by
  have := prob_gtile (d := d) 0 0 hT hK
  rw [← tile_eq] at this
  rw [← ppp_gtile hT hK]
  have h := ppp_mono (S := tile d T K) (by rw [tile_eq]; exact measurableSet_gtile _ _ _ _)
    obs_lvol (obs_const 0) fun n x _ => by rw [← lvolOn_univ]; exact lvolOn_nonpos _
  refine h.trans (le_of_eq ?_)
  have := ppp_mul_const (S := tile d T K) (fun _ _ => (0 : ℝ)) 0
  simpa using this

/-- Restriction to a tile in a tile. -/
lemma ppp_tile_gtile {T' H : ℝ} (hT' : 0 < T') (hH : 0 < H) (hT : 0 < T) (hK : 0 < K) (a : ℝ)
    (b : Fin d → ℝ) (h : gtile a b T K ⊆ tile d T' H) :
    ppp (tile d T' H) (fun _ x => lvolOn (rel (minkR d) x) {i | x i ∈ gtile a b T K} 0 1) =
      tileLog d T K := by
  have h1 := prob_gtile (d := d) 0 0 hT' hH
  rw [← tile_eq] at h1
  rw [ppp_lvolOn (by rw [tile_eq]; exact measurableSet_gtile _ _ _ _) (measurableSet_gtile _ _ _ _)
      h
    (prob_gtile a b hT hK), poi_gtile a b hT.le hK.le]

lemma gtile_subset_tile (hK : 0 < K) {H : ℝ} {M : ℕ} (hM : M * K ≤ H) {v : Fin d → ℤ}
    (hv : ∀ l, v l ∈ Finset.Ico (0 : ℤ) M) : gtile 0 (fun l => v l * K) T K ⊆ tile d T H := by
  rintro z ⟨h1, h2⟩
  refine ⟨by simpa using h1, fun l => ?_⟩
  obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 (hv l)
  have h5 : (0 : ℝ) ≤ v l := by exact_mod_cast h3
  have h6 : (v l : ℝ) + 1 ≤ M := by exact_mod_cast h4
  have h7 := h2 l
  constructor
  · nlinarith [h7.1]
  · nlinarith [h7.2]

/-- Many small tiles in a large one. -/
lemma tileLog_le_lateral (hT : 0 < T) (hK : 0 < K) {H : ℝ} (hH : 0 < H) {M : ℕ} (hM : M * K ≤ H) :
    tileLog d T H ≤ M ^ d * tileLog d T K := by
  classical
  have hp := prob_gtile (d := d) 0 0 hT hH
  rw [← tile_eq] at hp
  let I := Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) M
  have hO : ∀ v ∈ I, Obs fun _ x => lvolOn (rel (minkR d) x)
      {i | x i ∈ gtile 0 (fun l => v l * K) T K} 0 1 := fun v _ =>
    obs_lvolOn (measurableSet_gtile _ _ _ _)
  have h := ppp_mono (S := tile d T H) (by rw [tile_eq]; exact measurableSet_gtile _ _ _ _)
    obs_lvol (obs_sum I hO) ?_
  · rw [ppp_gtile hT hH, ppp_sum I hO] at h
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun v hv => ppp_tile_gtile hT hH hT hK 0 _
      (gtile_subset_tile hK hM (Fintype.mem_piFinset.1 hv))]
    simp
  · intro n x hx
    let g : Fin n → Fin d → ℤ := fun i l => ⌊(x i 0 + x i l.succ) / K⌋
    have h1 := lvolOn_le_sum (r := rel (minkR d) x) g (Finset.univ.image g ∪ I) one_pos
      (admissible_unit univ) (fun i _ => by simp)
    rw [lvolOn_univ] at h1
    refine h1.trans ((Finset.sum_le_sum_of_subset_of_nonpos Finset.subset_union_right
      fun v _ _ => lvolOn_nonpos _).trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    ext i
    simp only [mem_inter_iff, mem_univ, true_and, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
      mem_gtile_iff_floor hK (hx i), g, funext_iff]

/-- Cuts of a large tile in small ones. -/
lemma tileLog_ge_lateral (hT : 0 < T) (hK : 0 < K) {m : ℕ} (hm : 0 < m) :
    m ^ d * tileLog d T K - Real.log 2 * (d * (m * (T * (m * K) ^ d * (4 * T / (m * K))))) ≤
      tileLog d T (m * K) := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hH : 0 < m * K := by positivity
  have hp := prob_gtile (d := d) 0 0 hT hH
  rw [← tile_eq] at hp
  have hS : MeasurableSet (tile d T (m * K)) := by rw [tile_eq]; exact measurableSet_gtile _ _ _ _
  let I := Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) m
  have hO : ∀ v ∈ I, Obs fun _ x => lvolOn (rel (minkR d) x)
      {i | x i ∈ gtile 0 (fun l => v l * K) T K} 0 1 := fun v _ =>
    obs_lvolOn (measurableSet_gtile _ _ _ _)
  have hB : ∀ l : Fin d, ∀ k ∈ Finset.Ico (0 : ℤ) m, Obs fun _ x =>
      ∑ i, (band d T ((k + 1) * K) l).indicator (1 : Pt d → ℝ) (x i) := fun l k _ =>
    obs_card (measurableSet_band _ _ _)
  have hB' := fun l (_ : l ∈ (Finset.univ : Finset (Fin d))) => obs_sum _ (hB l)
  have h := ppp_mono hS (((obs_sum I hO)).add ((obs_sum _ hB').mul_const (-Real.log 2))) obs_lvol ?_
  · rw [ppp_gtile hT hH, ppp_add (obs_sum I hO) ((obs_sum _ hB').mul_const _), ppp_mul_const,
      ppp_sum I hO, ppp_sum _ hB', Finset.sum_congr rfl fun v hv => ppp_tile_gtile hT hH hT hK 0 _
      (gtile_subset_tile hK le_rfl (Fintype.mem_piFinset.1 hv)),
      Finset.sum_congr rfl fun l _ => ppp_sum _ (hB l)] at h
    have h2 : ∑ l : Fin d, ∑ k ∈ Finset.Ico (0 : ℤ) m, ppp (tile d T (m * K)) (fun _ x =>
        ∑ i, (band d T ((k + 1) * K) l).indicator (1 : Pt d → ℝ) (x i)) ≤
        d * (m * (T * (m * K) ^ d * (4 * T / (m * K)))) := by
      calc _ ≤ ∑ l : Fin d, ∑ k ∈ Finset.Ico (0 : ℤ) m, T * (m * K) ^ d * (4 * T / (m * K)) :=
            Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => by
              rw [ppp_card hS (measurableSet_band _ _ _)]
              exact volume_band_le hT hH _ l
        _ = _ := by simp
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.log_pos one_lt_two).le
    have h4 : ∑ v ∈ I, tileLog d T K = m ^ d * tileLog d T K := by simp [I]
    rw [h4] at h
    linarith
  · intro n x hx
    have hx' : ∀ i l, 0 ≤ x i 0 + x i (Fin.succ l) ∧ x i 0 + x i (Fin.succ l) < m * K :=
      fun i l => (hx i).2 l
    have h1 := lvolOn_ge_multicuts (r := rel (minkR d) x) (Finset.Ico (0 : ℤ) m)
      (fun l i => ⌊(x i 0 + x i (Fin.succ l)) / K⌋) univ
      (fun l i _ j _ hij => Int.floor_le_floor (div_le_div_of_nonneg_right
        ((minkR_coord hij).2 l).1 hK.le))
      (fun l i _ => Finset.mem_Ico.2 ⟨Int.floor_nonneg.2 (div_nonneg (hx' i l).1 hK.le),
        Int.floor_lt.2 (by rw [div_lt_iff₀ hK]; exact_mod_cast (hx' i l).2)⟩)
    rw [lvolOn_univ] at h1
    refine le_trans ?_ h1
    have h2 : ∑ l : Fin d, ∑ k ∈ Finset.Ico (0 : ℤ) m, cross (rel (minkR d) x) univ
        (fun i => ⌊(x i 0 + x i (Fin.succ l)) / K⌋) k ≤
        ∑ l : Fin d, ∑ k ∈ Finset.Ico (0 : ℤ) m,
          ∑ i, (band d T ((k + 1) * K) l).indicator (1 : Pt d → ℝ) (x i) := by
      refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => ?_
      rw [← card_eq_sum_ind, cross]
      refine Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, mem_univ, true_and] at hi ⊢
      have hlt : ∀ j, ⌊(x j 0 + x j (Fin.succ l)) / K⌋ ≤ k → x j 0 + x j l.succ < (k + 1) * K := by
        intro j hj
        rw [← div_lt_iff₀ hK]
        exact_mod_cast Int.floor_lt.1 (Int.lt_add_one_of_le hj)
      have hge : ∀ j, k < ⌊(x j 0 + x j (Fin.succ l)) / K⌋ → (k + 1) * K ≤ x j 0 + x j l.succ := by
        intro j hj
        rw [← le_div_iff₀ hK]
        exact_mod_cast Int.le_floor.1 (Int.add_one_le_of_lt hj)
      have h0 : ∀ j, 0 ≤ x j 0 ∧ x j 0 < T := fun j => (hx j).1
      change |x i 0 + x i l.succ - (k + 1) * K| ≤ 2 * T
      rw [abs_le]
      obtain ⟨j, ⟨hr, h3, h4⟩ | ⟨hr, h3, h4⟩⟩ := hi
      · have h5 := ((minkR_coord hr).2 l).2
        have := hlt i h3; have := hge j h4; have := h0 i; have := h0 j
        constructor <;> linarith
      · have h5 := ((minkR_coord hr).2 l).2
        have := hlt j h3; have := hge i h4; have := h0 i; have := h0 j
        constructor <;> linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.log_pos one_lt_two).le
    have h4 : ∀ v ∈ I, lvolOn (rel (minkR d) x) (univ ∩
        {i | ∀ l, ⌊(x i 0 + x i (Fin.succ l)) / K⌋ = v l}) 0 1 =
        lvolOn (rel (minkR d) x) {i | x i ∈ gtile 0 (fun l => v l * K) T K} 0 1 := by
      intro v _
      congr 1
      ext i
      simp only [mem_inter_iff, mem_univ, true_and, mem_ofPred_eq, mem_gtile_iff_floor hK (hx i)]
    rw [Finset.sum_congr rfl h4]
    linarith

/-- A thicker tile has more points. -/
lemma tileLog_anti (hT : 0 < T) (hK : 0 < K) {T' : ℝ} (h : T ≤ T') : tileLog d T' K ≤ tileLog d T K
    := by
  have hT' := hT.trans_le h
  have hp := prob_gtile (d := d) 0 0 hT' hK
  rw [← tile_eq] at hp
  rw [← ppp_gtile hT' hK, ← ppp_tile_gtile hT' hK hT hK 0 0]
  · exact ppp_mono (by rw [tile_eq]; exact measurableSet_gtile _ _ _ _) obs_lvol
      (obs_lvolOn (measurableSet_gtile _ _ _ _)) fun n x _ => lvol_le_lvolOn _
  · rintro z ⟨h1, h2⟩
    rw [zero_add] at h1
    exact ⟨⟨h1.1, h1.2.trans_le h⟩, fun l => by simpa using h2 l⟩

/-- Tiles piled up. -/
lemma tileLog_stack (hT : 0 < T) (hK : 0 < K) {M : ℕ} (hM : 0 < M) :
    M * tileLog d T K - M * T * K ^ d * Real.log M ≤ tileLog d (M * T) K := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hT' : 0 < M * T := by positivity
  have hp := prob_gtile (d := d) 0 0 hT' hK
  rw [← tile_eq] at hp
  have hS : MeasurableSet (tile d (M * T) K) := by rw [tile_eq]; exact measurableSet_gtile _ _ _ _
  have hO : ∀ k ∈ Finset.range M, Obs fun _ x => lvolOn (rel (minkR d) x)
      {i | x i ∈ gtile (k * T) 0 T K} 0 1 := fun v _ => obs_lvolOn (measurableSet_gtile _ _ _ _)
  have h := ppp_mono hS ((obs_natCast.mul_const (Real.log (1 / M))).add (obs_sum _ hO)) obs_lvol ?_
  · rw [ppp_gtile hT' hK, ppp_add (obs_natCast.mul_const _) (obs_sum _ hO), ppp_mul_const,
      ppp_natCast, ppp_sum _ hO, Finset.sum_congr rfl fun k hk => ppp_tile_gtile hT' hK hT hK _ _
          ?_,
      tile_eq, volume_real_gtile _ _ hT'.le hK.le, one_div, Real.log_inv] at h
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
      linarith
    · rintro z ⟨h1, h2⟩
      have h3 : (k : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.1 hk
      exact ⟨⟨le_trans (by positivity) h1.1, by nlinarith [h1.2]⟩, fun l => by simpa using h2 l⟩
  · intro n x hx
    have h0 : ∀ i, 0 ≤ x i 0 / T := fun i => div_nonneg (hx i).1.1 hT.le
    have h1 := lvol_ge_levels (r := rel (minkR d) x) (fun i => ⌊x i 0 / T⌋₊)
      (fun i j hij => Nat.floor_le_floor (div_le_div_of_nonneg_right (minkR_coord hij).1 hT.le))
      (M := M) (fun i => (Nat.floor_lt (h0 i)).2 (by rw [div_lt_iff₀ hT]; exact (hx i).1.2))
      (h := 1 / M) (by positivity) (by field_simp; exact le_rfl)
    refine le_trans (le_of_eq ?_) h1
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    ext i
    have h2 : ∀ l : Fin d, 0 ≤ x i 0 + x i l.succ ∧ x i 0 + x i l.succ < K := (hx i).2
    simp only [mem_ofPred_eq, gtile, mem_preimage, mem_singleton_iff, Nat.floor_eq_iff (h0 i),
      le_div_iff₀ hT, div_lt_iff₀ hT, add_mul, one_mul, mem_Ico, Pi.zero_apply, zero_add, h2,
      and_true, implies_true, and_self]

end Tiles

/-! ### The coarse bound for uniform points -/

section Coarse
variable {d : ℕ}

/-- The constant of `coarse_bound'`. -/
noncomputable def coarseC (d : ℕ) : ℝ := 2 + d * Real.log 2 + Real.log (d + 2)

lemma mean_coarse {S P : Set (Pt d)} (hS : MeasurableSet S) (hP : MeasurableSet P) (hPS : P ⊆ S)
    {a : Pt d} {s V : ℝ} (hs : 0 < s) (hV : 0 < V) (hSV : volume S = ENNReal.ofReal V)
    (hSc : S ⊆ cube a s) {n : ℕ} (hn : 1 ≤ n * (1 / V) * s ^ (d + 1)) :
    mean S (fun _ x => lvolOn (rel (minkR d) x) {i | x i ∈ P} 0 1) n ≤
      n * (volume.real P / V) * (-Real.log s - 1 / (d + 1) * Real.log (n * (1 / V)) + coarseC d +
        Real.log (1 / V * s ^ (d + 1) / (volume.real P / V))) := by
  have h0 : volume S ≠ 0 := by rw [hSV, Ne, ENNReal.ofReal_eq_zero, not_le]; exact hV
  have h1 : volume S ≠ ∞ := by rw [hSV]; exact ENNReal.ofReal_ne_top
  have hp := isProbabilityMeasure_cond_volume h0 h1
  have hSr : volume.real S = V := by rw [Measure.real, hSV, ENNReal.toReal_ofReal hV.le]
  have h2 : ((volume[|S]).restrict P).map id ≤
      ENNReal.ofReal (1 / V) • volume.restrict (cube a s) := by
    rw [Measure.map_id, ProbabilityTheory.cond, Measure.restrict_smul, hSV, one_div,
      ENNReal.ofReal_inv_of_pos hV]
    gcongr
    · exact hPS.trans hSc
    · exact Measure.restrict_le_self
  have h := coarse_bound' d (volume[|S]) measurable_id hP hs (one_div_pos.2 hV) h2 hn
  have h3 : (volume[|S]).real P = volume.real P / V := by
    rw [cond_real_eq hS, inter_eq_right.2 hPS, hSr]; ring
  rw [h3] at h
  exact h

lemma tile_subset_cube {T K : ℝ} (hK : 0 < K) :
    tile d T K ⊆ cube (Fin.cons 0 fun _ => -T) (K + T) := by
  rintro z ⟨h1, h2⟩ i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp only [Fin.cons_zero]; constructor <;> linarith [h1.1, h1.2]
  · have := h2 l
    simp only [Fin.cons_succ]; constructor <;> linarith [h1.1, h1.2, this.1, this.2]

/-- Upper bound for the tiles which are wider than thick. -/
lemma tileLog_le_coarse {T K : ℝ} (hT : 0 < T) (hK : T ≤ K) :
    tileLog d T K ≤ T * K ^ d * (coarseC d + d * Real.log 2 - Real.log T) := by
  have hK0 := hT.trans_le hK
  set V := T * K ^ d with hV
  have hV0 : 0 < V := by positivity
  have hvol : volume (tile d T K) = ENNReal.ofReal V := by
    rw [tile_eq, volume_gtile _ _ hT.le hK0.le]
  have hS : MeasurableSet (tile d T K) := by rw [tile_eq]; exact measurableSet_gtile _ _ _ _
  have hp := prob_gtile (d := d) 0 0 hT hK0
  rw [← tile_eq] at hp
  set A := coarseC d + d * Real.log 2 - Real.log T with hA
  have key : ∀ n : ℕ, meanLog (tile d T K) n ≤ (n : ℝ) * (A - 1 / (d + 1)) + V * (1 / (d + 1)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : meanLog (tile d T K) 0 ≤ 0 := integral_nonpos fun x => by
        rw [← lvolOn_univ]; exact lvolOn_nonpos _
      refine this.trans ?_
      simp only [Nat.cast_zero, zero_mul, zero_add]; positivity
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hVs : V ≤ (K + T) ^ (d + 1) := by
        rw [hV, pow_succ, mul_comm]
        gcongr <;> linarith
      have h := mean_coarse hS hS subset_rfl (show 0 < K + T by linarith) hV0 hvol
        (tile_subset_cube hK0) (n := n) (by
          rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hV0]; nlinarith)
      have e1 : volume.real (tile d T K) = V := by
        rw [Measure.real, hvol, ENNReal.toReal_ofReal hV0.le]
      have e2 : mean (tile d T K) (fun _ x => lvolOn (rel (minkR d) x) {i | x i ∈ tile d T K} 0 1) n
          = meanLog (tile d T K) n := by
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_sample hS n] with x hx
        rw [← lvolOn_univ]; congr 1; ext i; simp [hx i]
      rw [e2, e1, div_self hV0.ne', mul_one, div_one] at h
      refine h.trans ?_
      have e3 : Real.log (1 / V * (K + T) ^ (d + 1)) =
          d * Real.log (K + T) + Real.log (K + T) - Real.log T - d * Real.log K := by
        rw [Real.log_mul (by positivity) (by positivity), one_div, Real.log_inv, hV,
          Real.log_mul hT.ne' (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
      have e4 : Real.log (K + T) ≤ Real.log 2 + Real.log K := by
        rw [← Real.log_mul two_ne_zero hK0.ne']
        exact Real.log_le_log (by linarith) (by linarith)
      have e5 : (d : ℝ) * Real.log (K + T) ≤ d * (Real.log 2 + Real.log K) := by gcongr
      have e6 : (n : ℝ) - V ≤ n * Real.log (n * (1 / V)) := by
        have h7 := Real.log_le_sub_one_of_pos (show 0 < V / n by positivity)
        have h8 : Real.log (n * (1 / V)) = -Real.log (V / n) := by
          rw [← Real.log_inv, inv_div, mul_one_div]
        have h9 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) n)
        rw [mul_sub, mul_div_cancel₀ _ (by positivity)] at h9
        rw [h8]; linarith
      have e7 := mul_le_mul_of_nonneg_left e6 (show (0 : ℝ) ≤ 1 / (d + 1) by positivity)
      have e8 : (n : ℝ) * (-Real.log (K + T) + coarseC d +
          Real.log (1 / V * (K + T) ^ (d + 1))) ≤ n * A := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
        rw [e3, hA]; linarith
      linarith
  have h := poi_mono hV0.le (quad_meanLog _ hp)
    ((quad_natCast.mul_const (A - 1 / (d + 1))).add (quad_const (V * (1 / (d + 1))))) key
  rw [poi_add hV0.le (quad_natCast.mul_const _) (quad_const _), poi_mul_const, poi_id,
    poi_const] at h
  refine h.trans (le_of_eq ?_)
  ring

end Coarse

/-! ### One more point -/

section Increment
variable {d : ℕ}

lemma lvolOn_ne_zero {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop) :
    lvolOn r {i | i ≠ 0} 0 1 = lvol fun i j : Fin n => r i.succ j.succ := by
  classical
  have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have h : labelings (fun i j => i ∈ {i : Fin (n + 1) | i ≠ 0} ∧ j ∈ {i : Fin (n + 1) | i ≠ 0} ∧ r
      i j)
      0 1 = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 ⁻¹'
        (Icc (0 : ℝ) 1 ×ˢ labelings (fun i j : Fin n => r i.succ j.succ) 0 1) := by
    ext l
    simp only [labelings, mem_ofPred_eq, mem_preimage, mem_prod, MeasurableEquiv.piFinSuccAbove,
      Fin.forall_fin_succ]
    simp [Fin.succ_ne_zero, Fin.insertNthEquiv]
    tauto
  simp only [lvolOn, piecewise_same, lvol]
  rw [h, mp.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma meanLog_succ (S : Set (Pt d)) (h : IsProbabilityMeasure (volume[|S])) (n : ℕ) :
    meanLog S (n + 1) ≤ meanLog S n ∧ meanLog S n - Real.log (n + 1 : ℕ) ≤ meanLog S (n + 1) := by
  have h1 : meanLog S n = ∫ x : Fin (n + 1) → Pt d, lvolOn (rel (minkR d) x) {i | i ≠ 0} 0 1
      ∂(Measure.pi fun _ => volume[|S]) := by
    have mp := (measurePreserving_snd (μ := volume[|S])
      (ν := Measure.pi fun _ : Fin n => volume[|S])).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => volume[|S]) 0)
    have h2 := integral_map (μ := Measure.pi fun _ : Fin (n + 1) => volume[|S])
      mp.measurable.aemeasurable (f := fun x : Fin n → Pt d => lvol (rel (minkR d) x))
      (obs_lvol.meas n).aestronglyMeasurable
    rw [mp.map_eq] at h2
    rw [meanLog, h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [lvolOn_ne_zero]
    rfl
  have h2 : ∀ x : Fin (n + 1) → Pt d,
      lvolOn (rel (minkR d) x) {i | i ≠ 0} 0 1 - Real.log (n + 1 : ℕ) ≤ lvol (rel (minkR d) x) ∧
      lvol (rel (minkR d) x) ≤ lvolOn (rel (minkR d) x) {i | i ≠ 0} 0 1 := by
    intro x
    have := lvolOn_insert_unit (r := rel (minkR d) x) (s := {i | i ≠ 0}) (i := 0) (by simp)
    have e : insert (0 : Fin (n + 1)) {i | i ≠ 0} = univ := by ext i; simp [em]
    rwa [e, lvolOn_univ] at this
  have hi1 : Integrable (fun x : Fin (n + 1) → Pt d => lvol (rel (minkR d) x))
    (Measure.pi fun _ => volume[|S]) := obs_lvol.integrable (S := S) (n + 1)
  have hi2 : Integrable (fun x : Fin (n + 1) → Pt d => lvolOn (rel (minkR d) x) {i | i ≠ 0} 0 1)
      (Measure.pi fun _ => volume[|S]) := by
    refine integrable_of_bdd ?_ (fun x => abs_lvolOn_unit_le _)
    simp only [lvolOn_ne_zero]
    exact (obs_lvol.meas n).comp (g := fun x : Fin n → Pt d => lvol (rel (minkR d) x))
      (f := fun (x : Fin (n + 1) → Pt d) (i : Fin n) => x i.succ) (by fun_prop)
  rw [h1]
  refine ⟨integral_mono hi1 hi2 fun x => (h2 x).2, ?_⟩
  have := integral_mono (hi2.sub (integrable_const (Real.log (n + 1 : ℕ)))) hi1 fun x => (h2 x).1
  simp only [Pi.sub_apply] at this
  rw [integral_sub hi2 (integrable_const _), integral_const] at this
  rw [probReal_univ, one_smul] at this
  exact this

lemma log_sq_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Real.log (k + 1 : ℕ) ^ 2 ≤ δ * k + (δ + 64 / δ) := by
  have hx : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
  have h1 := Real.log_le_rpow_div hx (show (0 : ℝ) < 1 / 4 by norm_num)
  have h0 : 0 ≤ Real.log (k + 1 : ℕ) := Real.log_natCast_nonneg _
  set y := ((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  have h2 : y ^ 4 = k + 1 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have h3 : Real.log (k + 1 : ℕ) ^ 2 ≤ 16 * y ^ 2 := by
    have : Real.log (k + 1 : ℕ) ≤ 4 * y := by linarith
    nlinarith
  have h4 : 16 * y ^ 2 ≤ δ * (y ^ 2) ^ 2 + 64 / δ := by
    have : 0 ≤ (δ * y ^ 2 - 8) ^ 2 / δ := by positivity
    have e : (δ * y ^ 2 - 8) ^ 2 / δ = δ * (y ^ 2) ^ 2 + 64 / δ - 16 * y ^ 2 := by field_simp; ring
    linarith
  have h5 : (y ^ 2) ^ 2 = k + 1 := by rw [← h2]; ring
  rw [h5] at h4
  linarith

/-- **From a Poisson number of points to a fixed number.** -/
lemma depoisson {g : ℕ → ℝ} (hg : Quad g) (h1 : ∀ n, g (n + 1) ≤ g n)
    (h2 : ∀ n, g n - Real.log (n + 1 : ℕ) ≤ g (n + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, g n ≤ poi n g + ε * n + C := by
  have hanti := antitone_nat_of_succ_le h1
  have h3 : ∀ n k : ℕ, g n - k * Real.log (n + k + 1 : ℕ) ≤ g (n + k) := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have h4 := h2 (n + k)
      have h5 : Real.log (n + k + 1 : ℕ) ≤ Real.log (n + (k + 1) + 1 : ℕ) :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) k)
      rw [← add_assoc] at *
      push_cast at *
      nlinarith
  set B := (ε ^ 2 + 64 / ε ^ 2) / (2 * ε) with hB
  refine ⟨B, fun n => ?_⟩
  have h4 : ∀ k : ℕ, g n + ((k : ℝ) ^ 2 * (-ε / 2) + (k : ℝ) * (ε * n - ε / 2) +
      (-ε / 2 * n ^ 2 - B)) ≤ g k := by
    intro k
    have hsq : 0 ≤ ε / 2 * ((k : ℝ) - n) ^ 2 := by positivity
    have hB0 : 0 ≤ B := by positivity
    have hk : 0 ≤ ε / 2 * k := by positivity
    rcases le_total k n with h | h
    · have := hanti h
      nlinarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have h5 := h3 n j
      have h6 := log_sq_le (show 0 < ε ^ 2 by positivity) (n + j)
      set L := Real.log (n + j + 1 : ℕ)
      have h7 : j * L ≤ ε / 2 * j ^ 2 + L ^ 2 / (2 * ε) := by
        have : 0 ≤ (ε * j - L) ^ 2 / (2 * ε) := by positivity
        have e : (ε * j - L) ^ 2 / (2 * ε) = ε / 2 * j ^ 2 + L ^ 2 / (2 * ε) - j * L := by
          field_simp; ring
        linarith
      have h8 : L ^ 2 / (2 * ε) ≤ ε / 2 * (n + j : ℕ) + B := by
        rw [div_le_iff₀ (by positivity)]
        have : (ε / 2 * (n + j : ℕ) + B) * (2 * ε) =
            ε ^ 2 * (n + j : ℕ) + (ε ^ 2 + 64 / ε ^ 2) := by
          rw [hB]; field_simp
        rw [this]; exact h6
      push_cast at *
      nlinarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have q1 := quad_sq.mul_const (-ε / 2)
  have q2 := quad_natCast.mul_const (ε * n - ε / 2)
  have h5 := poi_mono hn ((quad_const (g n)).add ((q1.add q2).add
    (quad_const (-ε / 2 * n ^ 2 - B)))) hg h4
  rw [poi_add hn (quad_const _) ((q1.add q2).add (quad_const _)), poi_add hn (q1.add q2)
    (quad_const _), poi_add hn q1 q2, poi_mul_const, poi_mul_const, poi_const, poi_const, poi_sq,
    poi_id] at h5
  nlinarith

end Increment

/-! ### The constant -/

section Constant
variable {d : ℕ}

/-- Mean log-volume per point of a tile, normalized by the thickness. -/
noncomputable def sT (d : ℕ) (T K : ℝ) : ℝ := tileLog d T K / (T * K ^ d) + Real.log T

/-- The constant of the lateral cuts. -/
noncomputable def latC (d : ℕ) : ℝ := Real.log 2 * (4 * d)

lemma latC_nonneg (d : ℕ) : 0 ≤ latC d := by
  have := Real.log_pos one_lt_two
  unfold latC; positivity

/-- **Comparison of two widths.** -/
lemma sT_lateral {T K H : ℝ} (hT : 0 < T) (hK : 0 < K) (hH : 0 < H) :
    sT d T K ≤ sT d T H + latC d * (T / K) := by
  have hlim : Tendsto (fun m : ℕ => (1 - H / K * (1 / (m : ℝ))) ^ d * (tileLog d T H / (T * H ^ d)))
      atTop (𝓝 ((1 - H / K * 0) ^ d * (tileLog d T H / (T * H ^ d)))) :=
    ((tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)).pow d).mul_const _
  rw [mul_zero, sub_zero, one_pow, one_mul] at hlim
  suffices h : tileLog d T K / (T * K ^ d) - latC d * (T / K) ≤ tileLog d T H / (T * H ^ d) by
    unfold sT; linarith
  refine ge_of_tendsto hlim ?_
  have hlarge : ∀ᶠ m : ℕ in atTop, H / K ≤ m := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hlarge, eventually_gt_atTop 0] with m h1 hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : H ≤ m * K := by rwa [div_le_iff₀ hK] at h1
  set M := ⌊m * K / H⌋₊ with hM
  have h3 : M * H ≤ m * K := by
    rw [← le_div_iff₀ hH]; exact Nat.floor_le (by positivity)
  have h4 : m * K - H ≤ M * H := by
    have := Nat.lt_floor_add_one (m * K / H)
    rw [div_lt_iff₀ hH] at this
    linarith
  have h5 := (tileLog_ge_lateral (d := d) hT hK hm).trans (tileLog_le_lateral hT hH (by positivity)
      h3)
  have h6 : (m * K - H) ^ d ≤ (M * H) ^ d := pow_le_pow_left₀ (by linarith) h4 d
  have h7 : (M : ℝ) ^ d * tileLog d T H ≤ (m * K - H) ^ d * (tileLog d T H / H ^ d) := by
    have := mul_le_mul_of_nonpos_right h6
      (div_nonpos_of_nonpos_of_nonneg (tileLog_nonpos (d := d) hT hH) (pow_pos hH d).le)
    refine le_trans (le_of_eq ?_) this
    rw [mul_pow]; field_simp
  have h8 := h5.trans h7
  have e1 : (1 - H / K * (1 / (m : ℝ))) ^ d * (tileLog d T H / (T * H ^ d)) =
      (m * K - H) ^ d * (tileLog d T H / H ^ d) / (T * (m * K) ^ d) := by
    have : 1 - H / K * (1 / (m : ℝ)) = (m * K - H) / (m * K) := by field_simp
    rw [this, div_pow]; field_simp
  rw [e1, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h8
  unfold latC
  rw [mul_pow]; field_simp

lemma sT_le {T K : ℝ} (hT : 0 < T) (hK : T ≤ K) : sT d T K ≤ coarseC d + d * Real.log 2 := by
  have h := tileLog_le_coarse (d := d) hT hK
  have : 0 < T * K ^ d := by have := hT.trans_le hK; positivity
  rw [mul_comm, ← div_le_iff₀ this] at h
  unfold sT; linarith

/-- **Piling up**, with a thickness that is not a multiple. -/
lemma sT_stack {T₀ T K : ℝ} (h0 : 0 < T₀) (hT : T₀ ≤ T) (hK : 0 < K) :
    ∃ θ : ℝ, 1 ≤ θ ∧ θ ≤ 1 + T₀ / T ∧ θ * (sT d T₀ K - Real.log θ - Real.log T) + Real.log T ≤
      sT d T K := by
  have hT0 := h0.trans_le hT
  set M := ⌊T / T₀⌋₊ + 1 with hM
  have hMR : (0 : ℝ) < M := by positivity
  have h1 : T ≤ M * T₀ := by
    rw [← div_le_iff₀ h0, hM]; push_cast; exact (Nat.lt_floor_add_one _).le
  have h2 : M * T₀ ≤ T + T₀ := by
    have := Nat.floor_le (div_pos hT0 h0).le
    rw [le_div_iff₀ h0] at this
    rw [hM]; push_cast; linarith
  have h3 := (tileLog_stack (d := d) h0 hK (M := M) (by omega)).trans (tileLog_anti hT0 hK h1)
  refine ⟨M * T₀ / T, (one_le_div hT0).2 h1, ?_, ?_⟩
  · rw [div_le_iff₀ hT0]; field_simp; linarith
  · have hV : 0 < T * K ^ d := by positivity
    have h4 := div_le_div_of_nonneg_right h3 hV.le
    have e : (M * tileLog d T₀ K - M * T₀ * K ^ d * Real.log M) / (T * K ^ d) =
        M * T₀ / T * (tileLog d T₀ K / (T₀ * K ^ d) - Real.log M) := by field_simp
    have e2 : Real.log (M * T₀ / T) = Real.log M + Real.log T₀ - Real.log T := by
      rw [Real.log_div (by positivity) hT0.ne', Real.log_mul hMR.ne' h0.ne']
    rw [e] at h4
    unfold sT
    rw [e2]
    refine le_trans (le_of_eq ?_) (add_le_add_left h4 _)
    ring

/-- The constant, defined from the tiles: supremum over the thickness `T ≥ 1` of the infimum over
the
width. -/
lemma exists_const (d : ℕ) : ∃ c : ℝ, (∀ T K : ℝ, 1 ≤ T → 0 < K → sT d T K ≤ c + latC d * (T / K)) ∧
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∀ K > 0, c - ε ≤ sT d T K := by
  let I : ℝ → ℝ := fun T => sInf ((fun K => sT d T K) '' Ioi 0)
  have hbd : ∀ T, 0 < T → BddBelow ((fun K => sT d T K) '' Ioi 0) := by
    intro T hT
    refine ⟨sT d T 1 - latC d * (T / 1), ?_⟩
    rintro _ ⟨K, hK, rfl⟩
    linarith [sT_lateral (d := d) hT one_pos (show 0 < K from hK)]
  have hI1 : ∀ T K, 0 < T → 0 < K → I T ≤ sT d T K := fun T K hT hK =>
    csInf_le (hbd T hT) ⟨K, hK, rfl⟩
  have hI2 : ∀ T K, 0 < T → 0 < K → sT d T K ≤ I T + latC d * (T / K) := by
    intro T K hT hK
    rw [← sub_le_iff_le_add]
    refine le_csInf ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
    rintro _ ⟨H, hH, rfl⟩
    linarith [sT_lateral (d := d) hT hK (show 0 < H from hH)]
  have hbd2 : BddAbove (I '' Ici 1) := by
    refine ⟨coarseC d + d * Real.log 2, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    have hT0 : 0 < T := one_pos.trans_le hT
    exact (hI1 T T hT0 hT0).trans (sT_le hT0 le_rfl)
  refine ⟨sSup (I '' Ici 1), fun T K hT hK => ?_, fun ε hε => ?_⟩
  · have := le_csSup hbd2 ⟨T, hT, rfl⟩
    linarith [hI2 T K (one_pos.trans_le hT) hK]
  · set c := sSup (I '' Ici 1) with hc
    obtain ⟨_, ⟨T₀, hT₀, rfl⟩, h1⟩ := exists_lt_of_lt_csSup (⟨_, 1, mem_Ici.2 le_rfl, rfl⟩ :
      (I '' Ici 1).Nonempty) (show c - ε / 2 < c by linarith)
    have h0 : 0 < T₀ := one_pos.trans_le hT₀
    -- the error of the piling
    have hlim : Tendsto (fun T : ℝ => (|c - ε / 2| + 1) * (T₀ * T⁻¹) + 2 * (T₀ * T⁻¹) +
        T₀ * (Real.log T / T)) atTop (𝓝 ((|c - ε / 2| + 1) * (T₀ * 0) + 2 * (T₀ * 0) + T₀ * 0)) :=
            by
      have h2 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul T₀
      have h3 : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      exact ((h2.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)
    simp only [mul_zero, add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε)), eventually_ge_atTop T₀] with T h2
        h3 K hK
    have hT0 : 0 < T := h0.trans_le h3
    obtain ⟨θ, h4, h5, h6⟩ := sT_stack (d := d) h0 h3 hK
    refine le_trans ?_ h6
    have h7 := hI1 T₀ K h0 hK
    have hr : T₀ / T ≤ 1 := (div_le_one hT0).2 h3
    have hr0 : 0 < T₀ / T := by positivity
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg (hT₀.trans h3)
    have h8 : Real.log θ ≤ T₀ / T := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < θ by linarith)]
    have h9 : θ * Real.log θ ≤ 2 * (T₀ / T) :=
      mul_le_mul (by linarith) h8 (Real.log_nonneg h4) zero_le_two
    have h10 : (θ - 1) * Real.log T ≤ T₀ / T * Real.log T :=
      mul_le_mul_of_nonneg_right (by linarith) hlogT
    have h11 : θ * (c - ε / 2) ≤ θ * sT d T₀ K :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h12 : -(|c - ε / 2| * (T₀ / T)) ≤ (θ - 1) * (c - ε / 2) := by
      have : (θ - 1) * |c - ε / 2| ≤ T₀ / T * |c - ε / 2| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      nlinarith [neg_abs_le (c - ε / 2)]
    have e : T₀ * (Real.log T / T) = T₀ / T * Real.log T := by ring
    rw [e, ← div_eq_mul_inv] at h2
    nlinarith

/-! ### The straight column -/

/-- The tile `gtile 0 1 1 (κ - 1)` in the column. -/
lemma gtile_subset_column {κ : ℝ} : gtile (d := d) 0 1 1 (κ - 1) ⊆ column d κ := by
  rintro z ⟨h1, h2⟩
  rw [zero_add] at h1
  refine ⟨h1, fun l => ?_⟩
  have := h2 l
  simp only [Pi.one_apply] at this
  constructor <;> linarith [h1.1, h1.2, this.1, this.2]

lemma column_eq_pi (κ : ℝ) : column d κ =
    Set.univ.pi (Fin.cons (Ico (0 : ℝ) 1) fun _ => Ico 0 κ : Fin (d + 1) → Set ℝ) := by
  ext z; simp [column, Fin.forall_fin_succ]

lemma measurableSet_column (κ : ℝ) : MeasurableSet (column d κ) := by
  rw [column_eq_pi]
  exact MeasurableSet.univ_pi fun i => Fin.cases measurableSet_Ico (fun _ => measurableSet_Ico) i

lemma volume_column {κ : ℝ} (hκ : 0 ≤ κ) : volume (column d κ) = ENNReal.ofReal (κ ^ d) := by
  rw [column_eq_pi, volume_pi_pi, Fin.prod_univ_succ]
  simp [ENNReal.ofReal_pow hκ]

/-- Upper bound for a fixed number of points in the tile of thickness one. -/
lemma meanLog_unit_tile_le {c : ℝ}
    (hc : ∀ T K : ℝ, 1 ≤ T → 0 < K → sT d T K ≤ c + latC d * (T / K)) {κ : ℝ} (hκ : 0 < κ) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, meanLog (tile d 1 κ) k ≤
      k * (c + latC d / κ + ε - 1 / (d + 1) * Real.log (k / κ ^ d)) + C := by
  have hp := prob_gtile (d := d) 0 0 one_pos hκ
  rw [← tile_eq] at hp
  obtain ⟨B, hB⟩ := depoisson (quad_meanLog _ hp) (fun n => (meanLog_succ _ hp n).1)
    (fun n => (meanLog_succ _ hp n).2) hε
  set c₁ := c + latC d / κ + ε with hc₁
  have hκd : 0 < κ ^ d := by positivity
  refine ⟨|B| + |c₁| * κ ^ d, by positivity, fun k => ?_⟩
  rcases lt_or_ge (k : ℝ) (κ ^ d) with hk | hk
  · have h1 : meanLog (tile d 1 κ) k ≤ 0 := integral_nonpos fun x => by
      rw [← lvolOn_univ]; exact lvolOn_nonpos _
    have h2 : Real.log (k / κ ^ d) ≤ 0 :=
      Real.log_nonpos (by positivity) ((div_le_one hκd).2 hk.le)
    have h3 : 0 ≤ k * (-(1 / (d + 1) * Real.log (k / κ ^ d))) := by
      refine mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.2 ?_)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
    have h4 : -(|c₁| * κ ^ d) ≤ k * c₁ := by
      have : (k : ℝ) * |c₁| ≤ κ ^ d * |c₁| := mul_le_mul_of_nonneg_right hk.le (abs_nonneg _)
      nlinarith [neg_abs_le c₁, mul_le_mul_of_nonneg_left (neg_abs_le c₁) (Nat.cast_nonneg (α := ℝ)
          k)]
    nlinarith [abs_nonneg B]
  · have hk0 : (0 : ℝ) < k := hκd.trans_le hk
    set T := ((k : ℝ) / κ ^ d) ^ (1 / (d + 1 : ℝ)) with hT
    have hr : 1 ≤ (k : ℝ) / κ ^ d := (one_le_div hκd).2 hk
    have hT1 : 1 ≤ T := Real.one_le_rpow hr (by positivity)
    have hT0 : 0 < T := one_pos.trans_le hT1
    have hTp : T ^ (d + 1) = k / κ ^ d := by
      rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      push_cast
      rw [one_div_mul_cancel (by positivity), Real.rpow_one]
    have hV : T * (T * κ) ^ d = k := by
      rw [mul_pow, ← mul_assoc, ← pow_succ', hTp]; field_simp
    have hlog : Real.log T = 1 / (d + 1) * Real.log (k / κ ^ d) := Real.log_rpow (by positivity) _
    have h1 := hc T (T * κ) hT1 (by positivity)
    have h2 : tileLog d T (T * κ) = poi k (meanLog (tile d 1 κ)) := by
      rw [tileLog, hV]
      refine congrArg (poi _) (funext fun n => ?_)
      have := meanLog_tile_scale (d := d) (T := 1) (K := κ) hT0 n
      rwa [mul_one] at this
    rw [sT, hV, h2, hlog, show T / (T * κ) = 1 / κ by field_simp, mul_one_div,
      ← le_sub_iff_add_le, div_le_iff₀ hk0] at h1
    have h3 := hB k
    have h4 : 0 ≤ |c₁| * κ ^ d := by positivity
    rw [hc₁]
    linarith [le_abs_self B]

end Constant

section Final
variable {d : ℕ}

/-- The sum and the mean of the binomial weights. -/
lemma binomial_weights (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k * p ^ k * (1 - p) ^ (n - k)) = 1 ∧
    ∑ k ∈ Finset.range (n + 1), (n.choose k * p ^ k * (1 - p) ^ (n - k)) * (k : ℝ) = n * p := by
  constructor
  · have := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ n)
    simpa [Polynomial.eval_finsetSum, bernsteinPolynomial] using this
  · have := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ n)
    simp only [Polynomial.eval_finsetSum, bernsteinPolynomial, nsmul_eq_mul, Polynomial.eval_mul,
      Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- Upper bound in the column, before the limit in `κ`. -/
lemma meanLog_column_le {c : ℝ}
    (hc : ∀ T K : ℝ, 1 ≤ T → 0 < K → sT d T K ≤ c + latC d * (T / K)) {κ : ℝ} (hκ : 1 < κ) {ε : ℝ}
    (hε : 0 < ε) {p : ℝ} (hp : p = (κ - 1) ^ d / κ ^ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    meanLog (column d κ) n ≤ n * (p * (c + latC d / (κ - 1) + ε) +
      ((1 - p) * coarseC d - (1 - p) * Real.log (1 - p)) -
        1 / (d + 1) * Real.log (n / κ ^ d)) + C := by
  have hκ0 : 0 < κ := one_pos.trans hκ
  have hκ1 : 0 < κ - 1 := by linarith
  obtain ⟨C, hC0, hC⟩ := meanLog_unit_tile_le hc hκ1 hε
  refine ⟨C, hC0, fun n => ?_⟩
  set c₁ := c + latC d / (κ - 1) + ε with hc₁
  set S := column d κ with hSdef
  set P := gtile (d := d) 0 1 1 (κ - 1) with hPdef
  have hS : MeasurableSet S := measurableSet_column κ
  have hP : MeasurableSet P := measurableSet_gtile _ _ _ _
  have hPS : P ⊆ S := gtile_subset_column
  have hV : 0 < κ ^ d := by positivity
  have hSV : volume S = ENNReal.ofReal (κ ^ d) := volume_column hκ0.le
  have hSr : volume.real S = κ ^ d := by rw [Measure.real, hSV, ENNReal.toReal_ofReal hV.le]
  have hPr : volume.real P = (κ - 1) ^ d := by
    rw [hPdef, volume_real_gtile _ _ zero_le_one hκ1.le, one_mul]
  have hfin : volume S ≠ ∞ := by rw [hSV]; exact ENNReal.ofReal_ne_top
  have hprob : IsProbabilityMeasure (volume[|S]) := isProbabilityMeasure_cond_volume
    (by rw [hSV, Ne, ENNReal.ofReal_eq_zero, not_le]; exact hV) hfin
  have hpos := integral_nonpos (μ := Measure.pi fun _ : Fin n => volume[|S])
    (f := fun x => lvol (rel (minkR d) x)) fun x => by
      change lvol _ ≤ 0
      rw [← lvolOn_univ]; exact lvolOn_nonpos _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, zero_add]; exact hpos.trans hC0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hV]; exact pow_le_pow_left₀ hκ1.le (by linarith) d
  set L := Real.log (n / κ ^ d) with hL
  -- the two parts
  have h1 : meanLog S n ≤ mean S (fun _ x => lvolOn (rel (minkR d) x) {i | x i ∈ P} 0 1) n +
      mean S (fun _ x => lvolOn (rel (minkR d) x) {i | x i ∈ S \ P} 0 1) n := by
    have h := mean_mono hS obs_lvol ((obs_lvolOn hP).add (obs_lvolOn (hS.diff hP)))
      (fun m x hx => ?_) n
    · refine h.trans (le_of_eq ?_)
      exact integral_add ((obs_lvolOn hP).integrable n) ((obs_lvolOn (hS.diff hP)).integrable n)
    · have h2 := lvolOn_split (r := rel (minkR d) x) {i | x i ∈ P}
      have e : {i | x i ∈ P}ᶜ = {i | x i ∈ S \ P} := by ext i; simp [hx i]
      rwa [e] at h2
  -- the tile
  have h2 : mean S (fun _ x => lvolOn (rel (minkR d) x) {i | x i ∈ P} 0 1) n ≤
      n * p * (c₁ - 1 / (d + 1) * L) + C := by
    rw [mean_lvolOn hS hP hPS, hPr, hSr, ← hp]
    have hPm : ∀ k, meanLog P k = meanLog (tile d 1 (κ - 1)) k := fun k => by
      rw [hPdef, gtile_eq_image]
      exact meanLog_image (ContinuousLinearEquiv.refl ℝ (Pt d))
        (fun v => by rw [ContinuousLinearEquiv.refl_apply]) _
        (by rw [tile_eq]; exact measurableSet_gtile _ _ _ _) k
    have hV' : 0 < (κ - 1) ^ d := by positivity
    have h3 : ∀ k : ℕ, meanLog P k ≤
        k * (c₁ - 1 / (d + 1) * L - 1 / (d + 1)) + (1 / (d + 1) * (n * p) + C) := by
      intro k
      rw [hPm]
      refine (hC k).trans ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [Nat.cast_zero, zero_mul, zero_add]
        have : 0 ≤ 1 / ((d : ℝ) + 1) * (n * p) := by positivity
        linarith
      · have hkR : (0 : ℝ) < k := by exact_mod_cast hk
        have h4 := Real.log_le_sub_one_of_pos (show 0 < n * p / k by rw [hp]; positivity)
        have h5 : Real.log (n * p / k) = L - Real.log (k / (κ - 1) ^ d) := by
          rw [hL, ← Real.log_div (by positivity) (by positivity), hp]
          congr 1; field_simp
        rw [h5] at h4
        have h6 := mul_le_mul_of_nonneg_left h4 hkR.le
        rw [mul_sub (k : ℝ) (n * p / k), mul_div_cancel₀ _ hkR.ne'] at h6
        have h7 := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 1 / (d + 1) by positivity)
        linarith
    have hw : ∀ k, 0 ≤ (n.choose k * p ^ k * (1 - p) ^ (n - k) : ℝ) := fun k => by
      have : 0 ≤ 1 - p := by linarith
      positivity
    refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h3 k) (hw k)).trans (le_of_eq
        ?_)
    obtain ⟨w1, w2⟩ := binomial_weights n p
    simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [w1, w2]; ring
  -- the rest
  have h3 : mean S (fun _ x => lvolOn (rel (minkR d) x) {i | x i ∈ S \ P} 0 1) n ≤
      n * ((1 - p) * coarseC d - (1 - p) * Real.log (1 - p) - (1 - p) * (1 / (d + 1) * L)) := by
    have hcube : S ⊆ cube 0 κ := by
      rintro z ⟨h1, h2⟩ i
      refine Fin.cases ?_ (fun l => ?_) i
      · simp only [Pi.zero_apply]; constructor <;> linarith [h1.1, h1.2]
      · simpa using h2 l
    have h := mean_coarse hS (hS.diff hP) sdiff_subset hκ0 hV hSV hcube (n := n) (by
      rw [pow_succ]
      have : n * (1 / κ ^ d) * (κ ^ d * κ) = n * κ := by field_simp
      rw [this]; nlinarith)
    have e1 : volume.real (S \ P) / κ ^ d = 1 - p := by
      rw [measureReal_sdiff hPS hP (measure_ne_top_of_subset subset_rfl hfin), hSr, hPr, hp];
          field_simp
    rw [e1] at h
    refine h.trans (le_of_eq ?_)
    rcases eq_or_ne (1 - p) 0 with h0 | h0
    · rw [h0]; simp
    · have e2 : Real.log (1 / κ ^ d * κ ^ (d + 1) / (1 - p)) = Real.log κ - Real.log (1 - p) := by
        rw [Real.log_div (by positivity) h0]
        congr 2; rw [pow_succ]; field_simp
      rw [e2, mul_one_div, ← hL]; ring
  refine h1.trans ((add_le_add h2 h3).trans (le_of_eq ?_))
  ring

theorem _root_.EntropicTime.RankLimit.exists_isSlabConst (d : ℕ) : ∃ c, IsSlabConst d c := by
  obtain ⟨c, hc1, hc2⟩ := exists_const d
  refine ⟨c, ⟨fun a b ha hab ε hε => ?_, fun ε hε => ?_⟩⟩
  · obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hc2 ε hε)
    filter_upwards [eventually_ge_atTop (T₁ / a), eventually_gt_atTop 0] with T h1 h2
    filter_upwards [eventually_gt_atTop 0] with K hK τ hτ
    have hτ0 : 0 < τ := (mul_pos ha h2).trans_le hτ.1
    have h3 := hT₁ τ (by rw [div_le_iff₀ ha] at h1; linarith [hτ.1]) K hK
    have hV : 0 < τ * K ^ d := by positivity
    rw [sT, ← sub_le_iff_le_add, le_div_iff₀ hV] at h3
    change _ ≤ tileLog d τ K
    linarith
  · -- the limit in `κ`
    let p : ℝ → ℝ := fun κ => (κ - 1) ^ d / κ ^ d
    have hp : Tendsto p atTop (𝓝 1) := by
      have h1 : Tendsto (fun κ : ℝ => (1 - κ⁻¹) ^ d) atTop (𝓝 ((1 - 0) ^ d)) :=
        (tendsto_const_nhds.sub tendsto_inv_atTop_zero).pow d
      rw [sub_zero, one_pow] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with κ hκ
      simp only [p]; rw [← div_pow]; congr 1; field_simp
    have hq : Tendsto (fun κ => 1 - p κ) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    have hl : Tendsto (fun κ => (1 - p κ) * Real.log (1 - p κ)) atTop (𝓝 0) := by
      have := (Real.continuous_mul_log.tendsto 0).comp hq
      rw [zero_mul] at this
      exact this
    have hm : Tendsto (fun κ : ℝ => latC d / (κ - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    have hlim : Tendsto (fun κ => p κ * (c + latC d / (κ - 1) + ε / 2) +
        ((1 - p κ) * coarseC d - (1 - p κ) * Real.log (1 - p κ))) atTop
        (𝓝 (1 * (c + 0 + ε / 2) + (0 * coarseC d - 0))) :=
      (hp.mul ((tendsto_const_nhds.add hm).add tendsto_const_nhds)).add
        ((hq.mul_const _).sub hl)
    have hlt : 1 * (c + 0 + ε / 2) + (0 * coarseC d - 0) < c + ε := by linarith
    filter_upwards [hlim.eventually (gt_mem_nhds hlt), eventually_gt_atTop 1] with κ h1 h2
    obtain ⟨C, -, hC⟩ := meanLog_column_le hc1 h2 (half_pos hε) (p := p κ) rfl
    refine ⟨C, fun n => (hC n).trans ?_⟩
    have := mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg (α := ℝ) n)
    linarith

end Final
end Const

end EntropicTime.RankLimit
