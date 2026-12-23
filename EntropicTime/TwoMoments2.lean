module

public import Mathlib
public import EntropicTime.TwoMoments
public import EntropicTime.Sobolev10

/-!
# Existence and uniqueness of the maximizer with two exponential moments (Theorem 8.21)

`TwoMoments.two_exponential_moments` is about every maximizer. Here we prove, on the flat slab, that the
maximizer exists as soon as `ρ > 0` and `ρ ln ρ ∈ L¹`, and that it is unique when there are two exponential
moments, so that Theorem 8.21 is complete. The proofs repeat those of `Sobolev9` and `Sobolev10`, where
the density had two bounds, with `∂_t σ / ρ` in place of `∂_t σ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Moments

open Sobolev

variable {d : ℕ}

/-- `F p - ln r ≤ ε p_t / r - ln ε - 1`. -/
lemma half_log_le_div {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : Timelike p) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) : 1 / 2 * Real.log (q p) - Real.log r ≤ ε * (p.1 / r) - Real.log ε - 1 := by
  have h := half_log_q_le hp (div_pos hε hr)
  rw [Real.log_div hε.ne' hr.ne', show ε / r * p.1 = ε * (p.1 / r) by ring] at h
  linarith

lemma integral_affine₂ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g h : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) {a b : ℝ} :
    ∫ x, (a * f x - b - 1 - (g x - h x)) ∂μ =
      a * (∫ x, f x ∂μ) - b - 1 - (∫ x, g x ∂μ - ∫ x, h x ∂μ) := by
  rw [← integral_sub hg hh]
  exact integral_affine hf (hg.sub hh)

section
variable {ρ : (Fin (d + 1) → ℝ) → ℝ} (hb : IsLogDensity ρ)
include hb

lemma IsLogDensity.aemeasurable_mass : AEMeasurable ρ (mass ρ) := hb.aemeasurable.mono_ac (mass_ac ρ)

/-- `ln ρ` is integrable for the measure `ρ dx`. -/
lemma IsLogDensity.integrable_log : Integrable (fun x => Real.log (ρ x)) (mass ρ) := by
  refine ⟨hb.aemeasurable_mass.log.aestronglyMeasurable, ?_⟩
  have h1 := hb.log.2
  rw [HasFiniteIntegral] at h1 ⊢
  rw [lintegral_mass hb.aemeasurable]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) h1
  filter_upwards [hb.pos] with x hx
  rw [eNorm_mul, Real.eNorm_of_nonneg hx.le]

lemma lintegral_slope_mass_log {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) (hσ' : Periodic σ) :
    ∫⁻ x, ENNReal.ofReal ((grad σ x).1 / ρ x) ∂(mass ρ) ≤ 1 := by
  rw [lintegral_mass hb.aemeasurable]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_slope_le (isReg_reg hσ hσ'))
  filter_upwards [hb.pos, ae_box (ae_reg hσ)] with x h1 h2
  have h3 : fderiv ℝ (reg σ) x (e₀ d) = (grad σ x).1 := by rw [← h2.2.2.2.2, grad_eq _ h2.1]
  rw [h3, ← ENNReal.ofReal_mul h1.le]
  congr 1; field_simp

lemma slope_div_nonneg {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) :
    0 ≤ᵐ[mass ρ] fun x => (grad σ x).1 / ρ x := by
  filter_upwards [causal_grad_ae hσ, mass_ae hb.pos] with x h1 h2 using div_nonneg h1.fst_nonneg h2.le

lemma integrable_slope_log {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) (hσ' : Periodic σ) :
    Integrable (fun x => (grad σ x).1 / ρ x) (mass ρ) := by
  refine ⟨((continuous_fst.comp_aestronglyMeasurable (aesm_grad' ρ σ)).aemeasurable.div
    hb.aemeasurable_mass).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (slope_div_nonneg hb hσ)]
  exact (lintegral_slope_mass_log hb hσ hσ').trans_lt ENNReal.one_lt_top

lemma integral_slope_le_log {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) (hσ' : Periodic σ) :
    ∫ x, (grad σ x).1 / ρ x ∂(mass ρ) ≤ 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (slope_div_nonneg hb hσ)
    (integrable_slope_log hb hσ hσ').aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one]; exact lintegral_slope_mass_log hb hσ hσ')

lemma val_le_log {σ : (Fin (d + 1) → ℝ) → ℝ} (h : Adm ρ σ) :
    val ρ σ ≤ 1 + ∫ x, Real.log (ρ x) ∂(mass ρ) := by
  have h1 := integrable_slope_log hb h.isotone h.periodic
  refine le_trans (integral_mono_ae h.integrable (h1.add hb.integrable_log) ?_) ?_
  · filter_upwards [h.timelike, mass_ae hb.pos] with x hx hr
    have := half_log_le_div hx hr one_pos
    simp only [Real.log_one, one_mul] at this
    simp only [Pi.add_apply]
    linarith
  · rw [integral_add' h1 hb.integrable_log]
    linarith [integral_slope_le_log hb h.isotone h.periodic]

lemma adm_time_log : Adm ρ (fun x : Fin (d + 1) → ℝ => x 0) ∧ val ρ (fun x => x 0) = 0 := by
  have := hb.isProbabilityMeasure
  have h1 : grad (fun x : Fin (d + 1) → ℝ => x 0) =ᵐ[mass ρ] fun _ => (1, 0) := by
    refine mass_ae ?_
    filter_upwards [ae_box_interior] with x hx
    have h2 : HasFDerivAt (fun x : Fin (d + 1) → ℝ => x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).hasFDerivAt
    rw [grad_eq _ (show x ∈ openSlab d from hx.2), h2.fderiv]
    ext i <;> simp
  have h3 : (fun x => 1 / 2 * Real.log (q (grad (fun x : Fin (d + 1) → ℝ => x 0) x)))
      =ᵐ[mass ρ] fun _ => 0 := h1.mono fun x hx => by simp only [hx]; simp [q]
  refine ⟨⟨isIsotone_time, periodic_time, ?_, ?_⟩, ?_⟩
  · filter_upwards [h1] with x hx; rw [hx]; simp [Timelike]
  · exact (integrable_zero _ _ _).congr h3.symm
  · rw [val, integral_congr_ae h3, integral_zero]

/-- Midpoints: concavity of the entropy. -/
lemma adm_mid_log {a b : (Fin (d + 1) → ℝ) → ℝ} (ha : Adm ρ a) (hb' : Adm ρ b) :
    Adm ρ (fun x => (a x + b x) / 2) ∧
      (val ρ a + val ρ b) / 2 ≤ val ρ (fun x => (a x + b x) / 2) ∧
      ∀ᵐ x ∂(mass ρ), grad (fun x => (a x + b x) / 2) x = (1 / 2 : ℝ) • (grad a x + grad b x) := by
  set c : (Fin (d + 1) → ℝ) → ℝ := fun x => (a x + b x) / 2
  have hc : IsIsotone c := by
    refine ⟨fun x hx => ?_, fun x hx y hy h => ?_⟩
    · have h3 := ha.isotone.mem_Icc x hx; have h4 := hb'.isotone.mem_Icc x hx
      constructor <;> simp only [c] <;> linarith [h3.1, h3.2, h4.1, h4.2]
    · have := ha.isotone.isotone x hx y hy h
      have := hb'.isotone.isotone x hx y hy h
      simp only [c]; linarith
  have hcp : Periodic c := fun x hx k => by simp only [c, ha.periodic x hx k, hb'.periodic x hx k]
  have hg : ∀ᵐ x ∂(mass ρ), grad c x = (1 / 2 : ℝ) • (grad a x + grad b x) := by
    refine mass_ae ?_
    filter_upwards [ae_box (ae_differentiableAt_of_isotone ha.isotone),
      ae_box (ae_differentiableAt_of_isotone hb'.isotone)] with x h3 h4
    have h5 : HasFDerivAt c ((1 / 2 : ℝ) • (fderiv ℝ a x + fderiv ℝ b x)) x := by
      have := (h3.2.hasFDerivAt.add h4.2.hasFDerivAt).const_mul (1 / 2 : ℝ)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp only [c, Pi.add_apply]; ring
    rw [grad_eq c h3.1, h5.fderiv, grad_eq a h3.1, grad_eq b h3.1]
    ext i <;> simp
    ring
  have hpt : ∀ᵐ x ∂(mass ρ), Timelike (grad c x) ∧
      (1 / 2 * Real.log (q (grad a x)) + 1 / 2 * Real.log (q (grad b x))) / 2 ≤
        1 / 2 * Real.log (q (grad c x)) := by
    filter_upwards [hg, ha.timelike, hb'.timelike] with x h1 h2 h3
    have hT : Timelike (grad c x) := by
      rw [h1]
      have h4 := norm_add_le (grad a x).2 (grad b x).2
      have h2 : ‖(grad a x).2‖ < (grad a x).1 := h2
      have h3 : ‖(grad b x).2‖ < (grad b x).1 := h3
      simp only [Timelike, Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add, norm_smul,
        smul_eq_mul, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
      linarith
    refine ⟨hT, ?_⟩
    have h5 := log_q_le h2 (timelike_A hT)
    have h6 := log_q_le h3 (timelike_A hT)
    have h7 := (log_q_eq_iff hT (timelike_A hT)).2 rfl
    have h8 : pair (grad c x) (A (grad c x)) = 1 / 2 * (pair (grad a x) (A (grad c x)) +
        pair (grad b x) (A (grad c x))) := by
      conv_lhs => rw [show pair (grad c x) (A (grad c x)) =
        pair ((1 / 2 : ℝ) • (grad a x + grad b x)) (A (grad c x)) by rw [← h1]]
      rw [pair_smul_left, pair_add_left]
    linarith
  have hi : Integrable (fun x => 1 / 2 * Real.log (q (grad c x))) (mass ρ) := by
    have h1 := (((ha.integrable.add hb'.integrable).div_const 2).norm.add (integrable_slope_log hb hc hcp)).add
      hb.integrable_log.norm
    refine h1.mono' (aem_logq (aesm_grad' ρ c)).aestronglyMeasurable ?_
    filter_upwards [hpt, mass_ae hb.pos] with x hx hr
    have h2 := half_log_le_div hx.1 hr one_pos
    simp only [Real.log_one, one_mul] at h2
    have h3 : 0 < (grad c x).1 / ρ x := div_pos hx.1.fst_pos hr
    have h8 := le_abs_self (Real.log (ρ x))
    have h9 := abs_nonneg (Real.log (ρ x))
    have h4 := neg_abs_le ((1 / 2 * Real.log (q (grad a x)) + 1 / 2 * Real.log (q (grad b x))) / 2)
    have h5 := abs_nonneg ((1 / 2 * Real.log (q (grad a x)) + 1 / 2 * Real.log (q (grad b x))) / 2)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> linarith [hx.2]
  refine ⟨⟨hc, hcp, hpt.mono fun x hx => hx.1, hi⟩, ?_, hg⟩
  have h1 : (val ρ a + val ρ b) / 2 = ∫ x, (1 / 2 * Real.log (q (grad a x)) +
      1 / 2 * Real.log (q (grad b x))) / 2 ∂(mass ρ) := by
    rw [integral_div, integral_add ha.integrable hb'.integrable]; rfl
  rw [h1]
  exact integral_mono_ae ((ha.integrable.add hb'.integrable).div_const 2) hi
    (hpt.mono fun x hx => hx.2)

/-- **A maximizing sequence whose differentials converge almost everywhere.** -/
theorem exists_maximizing_log : ∃ (S : ℝ) (a : ℕ → (Fin (d + 1) → ℝ) → ℝ)
    (p : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)),
    (∀ σ, Adm ρ σ → val ρ σ ≤ S) ∧ (∀ n, Adm ρ (a n)) ∧ (∀ n : ℕ, S - 1 / ((n : ℝ) + 1) ≤ val ρ (a n)) ∧
    (∀ᵐ x ∂(mass ρ), ∃ l, Tendsto (fun n => a n x) atTop (𝓝 l)) ∧
    ∀ᵐ x ∂(mass ρ), Tendsto (fun n => grad (a n) x) atTop (𝓝 (p x)) := by
  have := hb.isProbabilityMeasure
  let R : Set ℝ := {r | ∃ σ, Adm ρ σ ∧ val ρ σ = r}
  have hRn : R.Nonempty := ⟨_, _, (adm_time_log hb).1, rfl⟩
  have hRb : BddAbove R := ⟨_, by rintro _ ⟨σ, h, rfl⟩; exact val_le_log hb h⟩
  set S := sSup R
  have hS : ∀ σ, Adm ρ σ → val ρ σ ≤ S := fun σ h => le_csSup hRb ⟨σ, h, rfl⟩
  let K : ℕ → Set ((Fin (d + 1) → ℝ) → ℝ) := fun n => {σ | Adm ρ σ ∧ S - 1 / ((n : ℝ) + 1) ≤ val ρ σ}
  have hKa : Antitone K := fun n n' h σ hσ => ⟨hσ.1, by
    have : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr
    linarith [hσ.2]⟩
  have hKn : ∀ n, (K n).Nonempty := fun n => by
    have h0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨σ, h1, rfl⟩, h2⟩ := exists_lt_of_lt_csSup hRn (show S - 1 / ((n : ℝ) + 1) < S by linarith)
    exact ⟨σ, h1, h2.le⟩
  have hbox : ∀ᵐ x ∂(mass ρ), x ∈ slab d :=
    mass_ae ((ae_restrict_mem measurableSet_box).mono fun x hx => box_subset_slab hx)
  obtain ⟨a, haK, hconv⟩ := exists_convergent (μ := mass ρ) K hKa hKn comps
    (fun n σ hσ i => by
      have hg := aesm_grad' ρ σ
      match i with
      | none =>
        refine (measurable_reg hσ.1.isotone).aemeasurable.congr ?_
        exact mass_ae ((ae_box (ae_reg hσ.1.isotone)).mono fun x hx => hx.2.2.2.1)
      | some none => exact (continuous_fst.comp_aestronglyMeasurable hg).aemeasurable
      | some (some i) =>
        exact ((show Continuous fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.1 + z.2 i by
          fun_prop).comp_aestronglyMeasurable hg).aemeasurable)
    (fun n σ hσ => by
      filter_upwards [hbox, causal_grad_ae hσ.1.isotone] with x h1 h2 i
      match i with
      | none => exact (hσ.1.isotone.mem_Icc x h1).1
      | some none => exact h2.fst_nonneg
      | some (some i) =>
        have h3 := abs_comp_le (grad σ x).2 i
        have h2 : ‖(grad σ x).2‖ ≤ (grad σ x).1 := h2
        have := neg_abs_le ((grad σ x).2 i)
        simp only [comps]; linarith)
    (fun n σ hσ τ hτ => by
      obtain ⟨h1, h2, h3⟩ := adm_mid_log hb hσ.1 hτ.1
      refine ⟨_, ⟨h1, by linarith [hσ.2, hτ.2]⟩, ?_⟩
      filter_upwards [h3] with x hx i
      match i with
      | none => rfl
      | some none => simp only [comps, hx, Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
      | some (some i) =>
        simp only [comps, hx, Prod.smul_fst, Prod.fst_add, smul_eq_mul, Prod.smul_snd, Prod.snd_add,
          PiLp.smul_apply, PiLp.add_apply]; ring)
  have hA : ∀ n, Adm ρ (a n) := fun n => (haK n).1
  -- the slopes do not tend to infinity
  have hfin : ∀ᵐ x ∂(mass ρ), ¬ Tendsto (fun n => (grad (a n) x).1) atTop atTop := by
    have hm : ∀ n, AEMeasurable (fun x => ENNReal.ofReal ((grad (a n) x).1 / ρ x)) (mass ρ) := fun n =>
      (integrable_slope_log hb (hA n).isotone (hA n).periodic).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have h1 : ∫⁻ x, liminf (fun n => ENNReal.ofReal ((grad (a n) x).1 / ρ x)) atTop ∂(mass ρ) ≤
        1 := by
      refine (lintegral_liminf_le' hm).trans ?_
      calc _ ≤ liminf (fun _ : ℕ => 1) atTop :=
            liminf_le_liminf (Eventually.of_forall fun n =>
              lintegral_slope_mass_log hb (hA n).isotone (hA n).periodic)
        _ = _ := by simp
    filter_upwards [ae_lt_top' (AEMeasurable.liminf hm)
      (ne_top_of_le_ne_top ENNReal.one_ne_top h1), mass_ae hb.pos] with x hx hr ht
    exact hx.ne (ENNReal.tendsto_ofReal_atTop.comp (ht.atTop_div_const hr)).liminf_eq
  have hcaus : ∀ᵐ x ∂(mass ρ), ∀ n, Causal (grad (a n) x) :=
    ae_all_iff.2 fun n => causal_grad_ae (hA n).isotone
  have hlim : ∀ᵐ x ∂(mass ρ), ∀ i, ∃ l, Tendsto (fun n => comps (a n) x i) atTop (𝓝 l) := by
    filter_upwards [hconv, hfin, hcaus, hbox] with x h1 h2 h3 h4 i
    obtain ⟨l, hl⟩ := h1 i
    refine (tendsto_of_exp hl).resolve_left fun ht => ?_
    match i with
    | none =>
      obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop 1).exists
      exact absurd ((hA n).isotone.mem_Icc x h4).2 (not_le.2 hn)
    | some none => exact h2 ht
    | some (some i) =>
      refine h2 ?_
      have h5 := ht.atTop_mul_const (show (0 : ℝ) < 1 / 2 by norm_num)
      refine tendsto_atTop_mono (fun n => ?_) h5
      have h6 := abs_comp_le (grad (a n) x).2 i
      have h7 : ‖(grad (a n) x).2‖ ≤ (grad (a n) x).1 := h3 n
      have := le_abs_self ((grad (a n) x).2 i)
      simp only [comps]; linarith
  refine ⟨S, a, fun x => limUnder atTop fun n => grad (a n) x, hS, hA, fun n => (haK n).2,
    hlim.mono fun x hx => hx none, ?_⟩
  filter_upwards [hlim] with x hx
  refine tendsto_nhds_limUnder ?_
  obtain ⟨l0, h0⟩ := hx (some none)
  choose l hl using fun i => hx (some (some i))
  refine ⟨(l0, WithLp.toLp 2 fun i => l i - l0), h0.prodMk_nhds ?_⟩
  have h1 : Tendsto (fun n => fun i => (grad (a n) x).2 i) atTop (𝓝 fun i => l i - l0) := by
    refine tendsto_pi_nhds.2 fun i => ((hl i).sub h0).congr fun n => ?_
    simp only [comps]; ring
  exact ((PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).tendsto _).comp h1

/-- Upper semicontinuity of the entropy along a sequence whose differentials converge almost
everywhere. -/
theorem limit_entropy_log {S : ℝ} {a : ℕ → (Fin (d + 1) → ℝ) → ℝ}
    {p : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)} (hA : ∀ n, Adm ρ (a n))
    (hval : ∀ n : ℕ, S - 1 / ((n : ℝ) + 1) ≤ val ρ (a n))
    (hp : ∀ᵐ x ∂(mass ρ), Tendsto (fun n => grad (a n) x) atTop (𝓝 (p x))) :
    (∀ᵐ x ∂(mass ρ), Timelike (p x)) ∧ Integrable (fun x => 1 / 2 * Real.log (q (p x))) (mass ρ) ∧
      S ≤ ∫ x, 1 / 2 * Real.log (q (p x)) ∂(mass ρ) := by
  have := hb.isProbabilityMeasure
  have hpm : AEStronglyMeasurable p (mass ρ) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => aesm_grad' ρ (a n)) hp
  have hT : ∀ᵐ x ∂(mass ρ), ∀ n, Timelike (grad (a n) x) := ae_all_iff.2 fun n => (hA n).timelike
  have hcp : ∀ᵐ x ∂(mass ρ), Causal (p x) := by
    filter_upwards [hT, hp] with x h1 h2
    exact le_of_tendsto_of_tendsto' ((continuous_norm.comp continuous_snd).tendsto _ |>.comp h2)
      ((continuous_fst.tendsto _).comp h2) fun n => (h1 n).le
  have hcp0 : 0 ≤ᵐ[mass ρ] fun x => (p x).1 / ρ x := by
    filter_upwards [hcp, mass_ae hb.pos] with x hx hx' using div_nonneg hx.fst_nonneg hx'.le
  -- Fatou for the slopes
  have hs : Integrable (fun x => (p x).1 / ρ x) (mass ρ) := by
    refine ⟨((continuous_fst.comp_aestronglyMeasurable hpm).aemeasurable.div
      hb.aemeasurable_mass).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hcp0]
    refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
    calc _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal ((grad (a n) x).1 / ρ x)) atTop ∂(mass ρ) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hp] with x hx
          exact (ENNReal.tendsto_ofReal (((continuous_fst.tendsto _).comp hx).div_const (ρ x))).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ((grad (a n) x).1 / ρ x) ∂(mass ρ)) atTop :=
          lintegral_liminf_le' fun n => (integrable_slope_log hb (hA n).isotone
            (hA n).periodic).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ => (1 : ℝ≥0∞)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n =>
            lintegral_slope_mass_log hb (hA n).isotone (hA n).periodic)
      _ = _ := by simp
  -- Fatou for the defects
  let G : ℝ → (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun ε x z =>
    ε * (z.1 / ρ x) - Real.log ε - 1 - (1 / 2 * Real.log (q z) - Real.log (ρ x))
  set L := ∫ x, Real.log (ρ x) ∂(mass ρ) with hL
  have hr : ∀ᵐ x ∂(mass ρ), 0 < ρ x := mass_ae hb.pos
  have hG0 : ∀ {ε : ℝ}, 0 < ε → ∀ {x z}, 0 < ρ x → Timelike z → 0 ≤ G ε x z := fun hε x z hx hz => by
    have := half_log_le_div hz hx hε; simp only [G]; linarith
  have hGi : ∀ ε n, Integrable (fun x => G ε x (grad (a n) x)) (mass ρ) := fun ε n =>
    ((((integrable_slope_log hb (hA n).isotone (hA n).periodic).const_mul ε).sub
      (integrable_const _)).sub (integrable_const _)).sub ((hA n).integrable.sub hb.integrable_log)
  have hGv : ∀ {ε : ℝ}, 0 < ε → ∀ n, ∫ x, G ε x (grad (a n) x) ∂(mass ρ) ≤
      ε * 1 - Real.log ε - 1 - (S - L) + 1 / ((n : ℝ) + 1) := fun {ε} hε n => by
    have h1 := (integrable_slope_log hb (hA n).isotone (hA n).periodic).const_mul ε
    simp only [G]
    rw [integral_affine₂ (integrable_slope_log hb (hA n).isotone (hA n).periodic)
      (hA n).integrable hb.integrable_log]
    have h2 := mul_le_mul_of_nonneg_left (integral_slope_le_log hb (hA n).isotone (hA n).periodic) hε.le
    have h3 := hval n
    unfold val at h3
    linarith
  have hfat : ∀ {ε : ℝ}, 0 < ε → ∫⁻ x, liminf (fun n => ENNReal.ofReal (G ε x (grad (a n) x))) atTop
      ∂(mass ρ) ≤ ENNReal.ofReal (ε * 1 - Real.log ε - 1 - (S - L)) := fun {ε} hε => by
    calc _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (G ε x (grad (a n) x)) ∂(mass ρ)) atTop :=
          lintegral_liminf_le' fun n => (hGi ε n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n : ℕ => ENNReal.ofReal
            (ε * 1 - Real.log ε - 1 - (S - L) + 1 / ((n : ℝ) + 1))) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hGi ε n)
            (by filter_upwards [(hA n).timelike, hr] with x hx hx' using hG0 hε hx' hx)]
          exact ENNReal.ofReal_le_ofReal (hGv hε n)
      _ = _ := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add
            (ε * 1 - Real.log ε - 1 - (S - L))
          rw [add_zero] at this
          exact (ENNReal.tendsto_ofReal this).liminf_eq
  have hqc : ∀ x, Tendsto (fun n => grad (a n) x) atTop (𝓝 (p x)) →
      Tendsto (fun n => q (grad (a n) x)) atTop (𝓝 (q (p x))) := fun x hx =>
    (continuous_q.tendsto _).comp hx
  have hpT : ∀ᵐ x ∂(mass ρ), Timelike (p x) := by
    have hm : AEMeasurable (fun x => liminf (fun n => ENNReal.ofReal (G 1 x (grad (a n) x))) atTop)
        (mass ρ) := AEMeasurable.liminf fun n =>
          (hGi 1 n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    filter_upwards [ae_lt_top' hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfat one_pos)), hp,
      hcp, hT, hr] with x h1 h2 h3 h4 h9
    refine h3.timelike_iff.2 (h3.q_nonneg.lt_of_ne fun h0 => ?_)
    have h5 : Tendsto (fun n => G 1 x (grad (a n) x)) atTop atTop := by
      have h6 : Tendsto (fun n => Real.log (q (grad (a n) x))) atTop atBot := by
        refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · rw [h0]; exact hqc x h2
        · exact Eventually.of_forall fun n => (h4 n).q_pos
      have h7 : Tendsto (fun n => -(1 / 2 * Real.log (q (grad (a n) x)) - Real.log (ρ x))) atTop atTop :=
        tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right _ (-Real.log (ρ x))
          (h6.const_mul_atBot (by norm_num)))
      have h8 : Tendsto (fun n => 1 * ((grad (a n) x).1 / ρ x) - Real.log 1 - 1) atTop
          (𝓝 (1 * ((p x).1 / ρ x) - Real.log 1 - 1)) :=
        ((((((continuous_fst.tendsto _).comp h2).div_const (ρ x)).const_mul 1).sub_const _).sub_const _)
      exact (h8.add_atTop h7).congr fun n => by simp only [G]; ring
    exact h1.ne (ENNReal.tendsto_ofReal_atTop.comp h5).liminf_eq
  have hGp : ∀ {ε : ℝ}, 0 < ε → ∫⁻ x, ENNReal.ofReal (G ε x (p x)) ∂(mass ρ) ≤
      ENNReal.ofReal (ε * 1 - Real.log ε - 1 - (S - L)) := fun {ε} hε => by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hfat hε)
    filter_upwards [hp, hpT] with x h1 h2
    refine (ENNReal.tendsto_ofReal ?_).liminf_eq.symm
    exact (((((((continuous_fst.tendsto _).comp h1).div_const (ρ x)).const_mul ε).sub_const _).sub_const _)).sub
      ((((Real.continuousAt_log h2.q_pos.ne').tendsto.comp (hqc x h1)).const_mul _).sub_const _)
  have hLm : AEStronglyMeasurable (fun x => 1 / 2 * Real.log (q (p x))) (mass ρ) :=
    (aem_logq hpm).aestronglyMeasurable
  have hsi : ∀ ε : ℝ, Integrable (fun x => ε * ((p x).1 / ρ x) - Real.log ε - 1) (mass ρ) := fun ε =>
    ((hs.const_mul ε).sub (integrable_const _)).sub (integrable_const _)
  have hGp0 : ∀ {ε : ℝ}, 0 < ε → 0 ≤ᵐ[mass ρ] fun x => G ε x (p x) := fun hε => by
    filter_upwards [hpT, hr] with x hx hx' using hG0 hε hx' hx
  have hGpi : ∀ {ε : ℝ}, 0 < ε → Integrable (fun x => G ε x (p x)) (mass ρ) := fun {ε} hε => by
    refine ⟨(hsi ε).aestronglyMeasurable.sub (hLm.sub hb.integrable_log.aestronglyMeasurable), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hGp0 hε)]
    exact (hGp hε).trans_lt ENNReal.ofReal_lt_top
  have hLi : Integrable (fun x => 1 / 2 * Real.log (q (p x))) (mass ρ) :=
    (((hsi 1).sub (hGpi one_pos)).add hb.integrable_log).congr (ae_of_all _ fun x => by simp only [G, Pi.sub_apply, Pi.add_apply]; ring)
  refine ⟨hpT, hLi, ?_⟩
  -- let `ε` tend to zero
  have key : ∀ {ε : ℝ}, 0 < ε → S - ε * 1 ≤ ∫ x, 1 / 2 * Real.log (q (p x)) ∂(mass ρ) := by
    intro ε hε
    have hnn : 0 ≤ ε * 1 - Real.log ε - 1 - (S - L) := by
      have h2 : ∀ n : ℕ, 0 ≤ ε * 1 - Real.log ε - 1 - (S - L) + 1 / ((n : ℝ) + 1) := fun n =>
        (integral_nonneg_of_ae (by filter_upwards [(hA n).timelike, hr] with x hx hx' using hG0 hε hx' hx)).trans (hGv hε n)
      have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add
            (ε * 1 - Real.log ε - 1 - (S - L))
      have h4 := ge_of_tendsto' h3 h2
      linarith
    have h1 : ∫ x, G ε x (p x) ∂(mass ρ) ≤ ε * 1 - Real.log ε - 1 - (S - L) := by
      rw [integral_eq_lintegral_of_nonneg_ae (hGp0 hε) (hGpi hε).aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hGp hε)).trans_eq (ENNReal.toReal_ofReal hnn)
    simp only [G] at h1
    rw [integral_affine₂ hs hLi hb.integrable_log] at h1
    have h2 : 0 ≤ ∫ x, (p x).1 / ρ x ∂(mass ρ) := integral_nonneg_of_ae hcp0
    have h3 := mul_nonneg hε.le h2
    linarith
  have h1 : Tendsto (fun ε : ℝ => S - ε * 1) (𝓝[>] 0) (𝓝 S) := by
    have : Tendsto (fun ε : ℝ => S - ε * 1) (𝓝 0) (𝓝 (S - 0 * 1)) :=
      (Continuous.tendsto (by fun_prop) 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun ε hε => key hε)

/-- **Existence of a maximizer** (Theorem 2.9, first part, on the flat slab): for a positive density with
`ρ ln ρ` integrable, the entropy has a maximum among all isotone periodic functions. -/
theorem exists_isMaximizer_log : ∃ u, IsMaximizer ρ u := by
  obtain ⟨S, a, p, hS, hA, hval, hv, hp⟩ := exists_maximizing_log hb
  obtain ⟨h1, h2, h3⟩ := limit_entropy_log hb hA hval hp
  obtain ⟨u, hu, hup, hc⟩ := exists_limit (fun n => (hA n).isotone) (fun n => (hA n).periodic)
    (hb.ae_of_mass hv) (hb.ae_of_mass hp)
  have hm : ∀ᵐ x ∂(mass ρ), Timelike (grad u x) ∧
      1 / 2 * Real.log (q (p x)) ≤ 1 / 2 * Real.log (q (grad u x)) := by
    filter_upwards [h1, mass_ae hc] with x hx hx' using half_log_q_mono hx hx'
  have hi : Integrable (fun x => 1 / 2 * Real.log (q (grad u x))) (mass ρ) := by
    refine ((h2.norm.add (integrable_slope_log hb hu hup)).add hb.integrable_log.norm).mono'
      (aem_logq (aesm_grad' ρ u)).aestronglyMeasurable ?_
    filter_upwards [hm, mass_ae hb.pos] with x hx hr
    have h4 := half_log_le_div hx.1 hr one_pos
    simp only [Real.log_one, one_mul] at h4
    have h5 : 0 < (grad u x).1 / ρ x := div_pos hx.1.fst_pos hr
    have h8 := le_abs_self (Real.log (ρ x))
    have h9 := abs_nonneg (Real.log (ρ x))
    have h6 := neg_abs_le (1 / 2 * Real.log (q (p x)))
    have h7 := abs_nonneg (1 / 2 * Real.log (q (p x)))
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> linarith [hx.2]
  have hAu : Adm ρ u := ⟨hu, hup, hm.mono fun x hx => hx.1, hi⟩
  have hSu : S ≤ val ρ u := h3.trans (integral_mono_ae h2 hi (hm.mono fun x hx => hx.2))
  refine ⟨u, hu, hup, fun σ hσ hσ' => ?_⟩
  by_cases hbot : entropy (mass ρ) (grad σ) = ⊥
  · rw [hbot]; exact bot_le
  · obtain ⟨h4, h5⟩ := of_entropy_ne_bot (aesm_grad' ρ σ) (lintegral_F_pos_log hb hσ hσ') hbot
    have hAσ : Adm ρ σ := ⟨hσ, hσ', h4, h5⟩
    rw [hAσ.entropy_eq, hAu.entropy_eq, EReal.coe_le_coe_iff]
    exact (hS σ hAσ).trans hSu

/-- **Uniqueness of the maximizer** (Theorem 2.9, second part, on the flat slab): two maximizers are
equal almost everywhere, and so are their differentials. -/
theorem isMaximizer_unique {u v : (Fin (d + 1) → ℝ) → ℝ}
    (hacu : IsAbsContOnLines u) (hacv : IsAbsContOnLines v) (hu : IsMaximizer ρ u)
    (hv : IsMaximizer ρ v) : v =ᵐ[volume.restrict (box d)] u ∧
      grad v =ᵐ[volume.restrict (box d)] grad u := by
  have := hb.isProbabilityMeasure
  have hcu := isCritical_of_maximizer_log hb hu
  have hg : grad v =ᵐ[volume.restrict (box d)] grad u := hb.ae_of_mass
    ((calibration (aesm_grad' ρ u) (aesm_grad' ρ v) (timelike_log hb hu).1 (timelike_log hb hu).2
      (causal_grad_ae hv.isotone) (hcu.firstVar_le v hv.isotone hv.periodic)).2.1
      (le_antisymm (hu.entropy_le v hv.isotone hv.periodic) (hv.entropy_le u hu.isotone hu.periodic)))
  refine ⟨?_, hg⟩
  have hg' : ∀ᵐ x, x ∈ openSlab d → grad v x = grad u x :=
    ae_slab_of_box hg fun x hx k h => by
      rwa [grad_periodic hv.periodic (openSlab_subset hx),
        grad_periodic hu.periodic (openSlab_subset hx)] at h
  have hfib : ∀ᵐ y : Fin d → ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, v (pt t y) = u (pt t y) := by
    filter_upwards [hacu, hacv, ae_fiber_of_ae hg']
      with y h1 h2 h3 t ht
    rw [h1.2.1 t ht, h2.2.1 t ht]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h3, Measure.ae_ne volume (1 : ℝ)] with τ h4 h5 h6
    rw [uIoc_of_le ht.1.le] at h6
    rw [h4 ⟨h6.1, lt_of_le_of_ne (h6.2.trans ht.2.le) h5⟩]
  have hru := ae_reg hu.isotone
  have hrv := ae_reg hv.isotone
  let S : Set (Fin (d + 1) → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1 → reg v x = reg u x}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {x : Fin (d + 1) → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} :=
      (measurable_pi_apply 0) measurableSet_Ioo
    have h2 := measurableSet_eq_fun (measurable_reg hv.isotone) (measurable_reg hu.isotone)
    have : S = {x : Fin (d + 1) → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}ᶜ ∪ {x | reg v x = reg u x} := by
      ext x; simp only [S, mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [this]; exact h1.compl.union h2
  have hSae : ∀ᵐ x : Fin (d + 1) → ℝ, x ∈ S := by
    rw [← measurePreserving_pt.map_eq, ae_map_iff (p := fun x => x ∈ S) measurable_pt.aemeasurable hS,
      ← Measure.prod_swap, ae_map_iff (p := fun z => pt z.1 z.2 ∈ S) measurable_swap.aemeasurable
        (measurable_pt hS)]
    refine (Measure.ae_prod_iff_ae_ae (p := fun z : (Fin d → ℝ) × ℝ => pt z.2 z.1 ∈ S)
      (measurable_swap (measurable_pt hS))).2 ?_
    filter_upwards [hfib, ae_fiber_of_ae hru, ae_fiber_of_ae hrv] with y h1 h2 h3
    filter_upwards [h2, h3] with t h4 h5 ht
    rw [(h4 ht).2.2.1, (h5 ht).2.2.1]; exact h1 t ht
  filter_upwards [ae_box hru, ae_box hrv, ae_restrict_of_ae hSae] with x h1 h2 h3
  rw [← h1.2.2.2.1, ← h2.2.2.2.1]; exact h3 h1.1

end

/-- **Two exponential moments give a unique Sobolev maximizer** (Theorem 8.21, flat slab
`[0, 1] × ℝ ^ d / ℤ ^ d`, every `d`), complete statement. Let `α > 0`, `s₁ = 1 / β`, `s₂ = 1 / γ` in `[0, ∞)`
with `1 / β + 1 / γ ≤ 2`, `χ = (1 / β + 1 / γ) / 2`. There are an explicit `c > 0` and a constant `C`, that depend
only on `α`, `β`, `γ` and on the bounds `M₁`, `M₂` of the moments, such that for every `d` and every
measurable `ρ > 0` of integral one with `∫ exp (α ρ ^ β) ≤ M₁`, `∫ exp (α ρ ^ (-γ)) ≤ M₂` (bounds
`ρ ≤ M₁`, `1 / ρ ≤ M₂` for the values `β = ∞`, `γ = ∞`), the entropy has a maximizer `u` among all isotone
functions, unique up to a negligible set. It is differentiable almost everywhere with timelike
differential, it belongs to `W^{1,1}` with `D^s u = 0`, its traces on almost every vertical line are `0` and
`1`, and `∫ |du| ω_c(|du|) ≤ C`. No other hypothesis is made. -/
theorem two_exponential_moments_exists {α s₁ s₂ : ℝ} (M₁ M₂ : ℝ) (hα : 0 < α) (hs₁ : 0 ≤ s₁)
    (hs₂ : 0 ≤ s₂) (hs : s₁ + s₂ ≤ 2) :
    0 < gainConst ((s₁ + s₂) / 2) (scaleConst α s₁ s₂ M₁ M₂) ∧
    ∃ C : ℝ, ∀ (d : ℕ) (ρ : (Fin (d + 1) → ℝ) → ℝ), HasExpMoments ρ α s₁ s₂ M₁ M₂ →
      ∃ u : (Fin (d + 1) → ℝ) → ℝ, IsMaximizer ρ u ∧
      (∀ v, IsMaximizer ρ v → v =ᵐ[volume.restrict (box d)] u) ∧
      (∀ᵐ x ∂(volume.restrict (box d)), DifferentiableAt ℝ u x ∧ ‖(grad u x).2‖ < (grad u x).1) ∧
      HasWeakGrad u ∧ IsAbsContOnLines u ∧
      ∫⁻ x in box d, ENNReal.ofReal (normGrad u x) ≤ ENNReal.ofReal √2 ∧
      ∫⁻ x in box d, ENNReal.ofReal (normGrad u x * omega ((s₁ + s₂) / 2)
        (gainConst ((s₁ + s₂) / 2) (scaleConst α s₁ s₂ M₁ M₂)) (normGrad u x)) ≤ ENNReal.ofReal C := by
  obtain ⟨hc, C, H⟩ := two_exponential_moments M₁ M₂ hα hs₁ hs₂ hs
  refine ⟨hc, C, fun d ρ hρ => ?_⟩
  have hL := hρ.isLogDensity hα
  obtain ⟨u, hu⟩ := exists_isMaximizer_log hL
  have h := H d ρ u hρ hu
  exact ⟨u, hu, fun v hv => (isMaximizer_unique hL h.2.2.1 (H d ρ v hρ hv).2.2.1 hu hv).1, h⟩

end EntropicTime.Moments
