module

public import Mathlib
public import EntropicTime.Sobolev8

/-!
# Existence, uniqueness and Sobolev regularity of the maximizer on the flat slab
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Sobolev

variable {d : ℕ}

/-! ### Isotone functions of finite entropy -/

/-- The isotone periodic functions of finite entropy: the differential is timelike almost everywhere
and `F(dσ)` is integrable. -/
structure Adm (ρ σ : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  isotone : IsIsotone σ
  periodic : Periodic σ
  timelike : ∀ᵐ x ∂(mass ρ), Timelike (grad σ x)
  integrable : Integrable (fun x => 1 / 2 * Real.log (q (grad σ x))) (mass ρ)

/-- The entropy of `σ`, as a real number. -/
noncomputable def val (ρ σ : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  ∫ x, 1 / 2 * Real.log (q (grad σ x)) ∂(mass ρ)

lemma Adm.entropy_eq {ρ σ : (Fin (d + 1) → ℝ) → ℝ} (h : Adm ρ σ) :
    entropy (mass ρ) (grad σ) = (val ρ σ : EReal) := entropy_eq_integral h.timelike h.integrable

/-- `F p ≤ ε p_t - log ε - 1`. -/
lemma half_log_q_le {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : Timelike p) {ε : ℝ} (hε : 0 < ε) :
    1 / 2 * Real.log (q p) ≤ ε * p.1 - Real.log ε - 1 := by
  have h4 := hp.fst_pos
  have h5 : Real.log (q p) ≤ Real.log (p.1 ^ 2) := by
    refine Real.log_le_log hp.q_pos ?_
    unfold q; nlinarith [sq_nonneg ‖p.2‖]
  rw [Real.log_pow] at h5
  have h6 := Real.log_le_sub_one_of_pos (mul_pos hε h4)
  rw [Real.log_mul hε.ne' h4.ne'] at h6
  push_cast at h5
  linarith

section
variable {ρ : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
include hb

lemma lintegral_slope_mass {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) (hσ' : Periodic σ) :
    ∫⁻ x, ENNReal.ofReal (grad σ x).1 ∂(mass ρ) ≤ ENNReal.ofReal M := by
  rw [lintegral_mass hb.aemeasurable]
  calc _ ≤ ∫⁻ x in box d, ENNReal.ofReal M * ENNReal.ofReal (fderiv ℝ (reg σ) x (e₀ d)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hb.bounds, ae_box (ae_reg hσ)] with x h1 h2
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal h1.2) (le_of_eq ?_)
        rw [← h2.2.2.2.2, grad_eq _ h2.1]
    _ ≤ ENNReal.ofReal M * 1 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact lintegral_slope_le (isReg_reg hσ hσ')
    _ = _ := mul_one _

omit hb in
lemma slope_nonneg_ae {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) :
    ∀ᵐ x ∂(mass ρ), 0 ≤ (grad σ x).1 := (causal_grad_ae hσ).mono fun _ hx => hx.fst_nonneg

lemma integrable_slope {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) (hσ' : Periodic σ) :
    Integrable (fun x => (grad σ x).1) (mass ρ) := by
  refine ⟨(continuous_fst.comp_aestronglyMeasurable (aesm_grad' ρ σ)), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (slope_nonneg_ae hσ)]
  exact (lintegral_slope_mass hb hσ hσ').trans_lt ENNReal.ofReal_lt_top

lemma integral_slope_le {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) (hσ' : Periodic σ) :
    ∫ x, (grad σ x).1 ∂(mass ρ) ≤ M := by
  rw [integral_eq_lintegral_of_nonneg_ae (slope_nonneg_ae hσ)
    (integrable_slope hb hσ hσ').aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_slope_mass hb hσ hσ')).trans_eq
    (ENNReal.toReal_ofReal (hb.pos.le.trans hb.le))

lemma val_le {σ : (Fin (d + 1) → ℝ) → ℝ} (h : Adm ρ σ) : val ρ σ ≤ M := by
  refine le_trans (integral_mono_ae h.integrable (integrable_slope hb h.isotone h.periodic) ?_)
    (integral_slope_le hb h.isotone h.periodic)
  filter_upwards [h.timelike] with x hx
  have := half_log_q_le hx one_pos
  simp only [Real.log_one, one_mul] at this
  linarith

lemma adm_time : Adm ρ (fun x : Fin (d + 1) → ℝ => x 0) ∧ val ρ (fun x => x 0) = 0 := by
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
lemma adm_mid {a b : (Fin (d + 1) → ℝ) → ℝ} (ha : Adm ρ a) (hb' : Adm ρ b) :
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
    ext i <;> simp <;> ring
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
    have h1 := ((ha.integrable.add hb'.integrable).div_const 2).norm.add (integrable_slope hb hc hcp)
    refine h1.mono' (aem_logq (aesm_grad' ρ c)).aestronglyMeasurable ?_
    filter_upwards [hpt] with x hx
    have h2 := half_log_q_le hx.1 one_pos
    simp only [Real.log_one, one_mul] at h2
    have h3 := hx.1.fst_pos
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

end

/-- A property that holds almost everywhere in the fundamental domain and is invariant under the
translations holds almost everywhere in the slab. -/
lemma ae_slab_of_box {P : (Fin (d + 1) → ℝ) → Prop} (h : ∀ᵐ x ∂(volume.restrict (box d)), P x)
    (hP : ∀ x ∈ openSlab d, ∀ k : Fin d → ℤ, P (x + shift k) → P x) :
    ∀ᵐ x, x ∈ openSlab d → P x := by
  rw [ae_restrict_iff' measurableSet_box] at h
  have h1 : ∀ k : Fin d → ℤ, ∀ᵐ x : Fin (d + 1) → ℝ, _ := fun k =>
    (quasiMeasurePreserving_add_right volume (shift k)).ae h
  filter_upwards [ae_all_iff.2 h1] with x hx hxs
  obtain ⟨k, hk⟩ := exists_shift_mem_box (openSlab_subset hxs)
  exact hP x hxs k (hx k hk)

/-- A covector which is non-negative on a dense family of causal vectors is causal. -/
lemma causal_of_pair_nonneg {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (key : ∀ Y : ℝ × EuclideanSpace ℝ (Fin d), Causal Y → 0 ≤ pair p Y) : Causal p := by
  by_cases h0 : p.2 = 0
  · have := key (1, 0) (by simp [Causal])
    simpa [Causal, h0, pair] using this
  · have hn : 0 < ‖p.2‖ := norm_pos_iff.2 h0
    have := key (1, -(‖p.2‖⁻¹ • p.2)) (by simp [Causal, norm_smul, hn.ne'])
    simp only [pair, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at this
    have h2 : ‖p.2‖⁻¹ * ‖p.2‖ ^ 2 = ‖p.2‖ := by field_simp
    rw [h2] at this
    unfold Causal; linarith

/-- `F` is increasing for the order of the cone. -/
lemma half_log_q_mono {p p' : ℝ × EuclideanSpace ℝ (Fin d)} (hp : Timelike p)
    (h : Causal (p' - p)) : Timelike p' ∧ 1 / 2 * Real.log (q p) ≤ 1 / 2 * Real.log (q p') := by
  have e : p' = p + (p' - p) := by abel
  have h1 : q p ≤ q p' := by
    rw [e, q_add]
    linarith [mink_nonneg hp.causal h, h.q_nonneg]
  have h2 : Causal p' := by
    have h3 := norm_add_le p.2 (p' - p).2
    have hp' : ‖p.2‖ < p.1 := hp
    have h' : ‖(p' - p).2‖ ≤ (p' - p).1 := h
    rw [e]; simp only [Causal, Prod.snd_add, Prod.fst_add]; linarith
  refine ⟨h2.timelike_iff.2 (hp.q_pos.trans_le h1), ?_⟩
  have := Real.log_le_log hp.q_pos h1
  linarith

end EntropicTime.Sobolev
