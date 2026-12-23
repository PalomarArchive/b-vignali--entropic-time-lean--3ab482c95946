module

public import Mathlib
public import EntropicTime.ComplementUnique

/-!
# The functional of the article and the functional of the library

The article maximizes `S_ρ[τ] = ∫ ρ (F(∇τ) - (1/D) log ρ)`, with `D = d + 1`; the library maximizes
`entropy μ (dτ) = ∫ ρ F(∇τ)`, `μ = ρ dx`. If `ρ log ρ` is integrable, the two functionals differ by the
constant `(1/D) ∫ ρ log ρ`, including at the functions of infinite entropy: they have the same maximizers.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.ArticleEntropy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The functional of the article, for the measure `μ = ρ dx` in dimension `D`:
`∫ (F(p) - (1/D) log ρ) dμ`, with values in `[-∞, ∞]`. -/
noncomputable def articleEntropy (D : ℕ) (μ : Measure Ω) (ρ : Ω → ℝ) (p : Ω → ℝ × V) : EReal :=
  eintegral μ fun x => F (p x) - ((1 / D * Real.log (ρ x) : ℝ) : EReal)

lemma toENNReal_sub_le (a : EReal) (b : ℝ) : (a - (b : EReal)).toENNReal ≤ a.toENNReal + ‖b‖ₑ := by
  induction a with
  | bot => simp
  | top => simp
  | coe a =>
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, Real.eNorm_eq_ofReal_abs]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    linarith [neg_abs_le b]

lemma sub_sub_self' (a : EReal) (b : ℝ) : a - (b : EReal) - ((-b : ℝ) : EReal) = a := by
  induction a with
  | bot => simp
  | top => simp
  | coe a => rw [← EReal.coe_sub, ← EReal.coe_sub]; congr 1; ring

lemma neg_sub' (a : EReal) (b : ℝ) : -(a - (b : EReal)) = -a - ((-b : ℝ) : EReal) := by
  induction a with
  | bot => simp
  | top => simp
  | coe a => rw [← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub]; congr 1; ring

lemma lintegral_sub_ne_top {f : Ω → EReal} {g : Ω → ℝ} (hg : Integrable g μ)
    (h : ∫⁻ x, (f x).toENNReal ∂μ ≠ ⊤) : ∫⁻ x, (f x - (g x : EReal)).toENNReal ∂μ ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x => toENNReal_sub_le (f x) (g x))
  rw [lintegral_add_right' _ hg.1.eNorm]
  exact ENNReal.add_ne_top.2 ⟨h, hg.2.ne⟩

lemma lintegral_sub_ne_top_iff {f : Ω → EReal} {g : Ω → ℝ} (hg : Integrable g μ) :
    ∫⁻ x, (f x - (g x : EReal)).toENNReal ∂μ ≠ ⊤ ↔ ∫⁻ x, (f x).toENNReal ∂μ ≠ ⊤ := by
  refine ⟨fun h => ?_, lintegral_sub_ne_top hg⟩
  have := lintegral_sub_ne_top hg.neg h
  simpa only [Pi.neg_apply, sub_sub_self'] using this

/-- The integral with values in `[-∞, ∞]` is changed by a constant if an integrable function is
subtracted. -/
theorem eintegral_sub {f : Ω → EReal} (hf : AEMeasurable f μ) {g : Ω → ℝ} (hg : Integrable g μ) :
    eintegral μ (fun x => f x - (g x : EReal)) = eintegral μ f - ((∫ x, g x ∂μ : ℝ) : EReal) := by
  have h1 := lintegral_sub_ne_top_iff (f := f) hg
  have h2 := lintegral_sub_ne_top_iff (f := fun x => -f x) hg.neg
  simp only [Pi.neg_apply, ← neg_sub'] at h2
  unfold eintegral
  by_cases hn : ∫⁻ x, (-f x).toENNReal ∂μ = ⊤
  · have hn' : ∫⁻ x, (-(f x - (g x : EReal))).toENNReal ∂μ = ⊤ := by
      by_contra h; exact h2.1 h hn
    rw [hn, hn']; simp
  have hn' := h2.2 hn
  by_cases hp : ∫⁻ x, (f x).toENNReal ∂μ = ⊤
  · have hp' : ∫⁻ x, (f x - (g x : EReal)).toENNReal ∂μ = ⊤ := by
      by_contra h; exact h1.1 h hp
    rw [hp, hp', ← EReal.coe_ennreal_toReal hn, ← EReal.coe_ennreal_toReal hn']; simp
  have hp' := h1.2 hp
  -- all the integrals are finite: `f` is real almost everywhere
  have m1 : AEMeasurable (fun x => (f x).toENNReal) μ := hf.ereal_toENNReal
  have m2 : AEMeasurable (fun x => (-f x).toENNReal) μ := hf.neg.ereal_toENNReal
  have hr : ∀ᵐ x ∂μ, f x = ((f x).toReal : EReal) := by
    filter_upwards [ae_lt_top' m1 hp, ae_lt_top' m2 hn] with x h3 h4
    refine (EReal.coe_toReal ?_ ?_).symm
    · intro h; rw [h] at h3; simp at h3
    · intro h; rw [h] at h4; simp at h4
  have hm : AEStronglyMeasurable (fun x => (f x).toReal) μ := hf.ereal_toReal.aestronglyMeasurable
  have key : ∀ k : Ω → ℝ, AEStronglyMeasurable k μ → ∫⁻ x, ENNReal.ofReal (k x) ∂μ ≠ ⊤ →
      ∫⁻ x, ENNReal.ofReal (-k x) ∂μ ≠ ⊤ → Integrable k μ ∧
      ((∫⁻ x, ENNReal.ofReal (k x) ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ x, ENNReal.ofReal (-k x) ∂μ : ℝ≥0∞) : EReal) =
        ((∫ x, k x ∂μ : ℝ) : EReal) := fun k hk a1 a2 => by
    have hi : Integrable k μ := by
      refine ⟨hk, ?_⟩
      have e : ∀ x, ‖k x‖ₑ ≤ ENNReal.ofReal (k x) + ENNReal.ofReal (-k x) := fun x => by
        rw [Real.eNorm_eq_ofReal_abs]
        rcases abs_cases (k x) with h | h <;> rw [h.1]
        · exact le_self_add
        · exact le_add_self
      refine (lintegral_mono e).trans_lt ?_
      rw [lintegral_add_left' hk.aemeasurable.ennreal_ofReal]
      exact ENNReal.add_lt_top.2 ⟨a1.lt_top, a2.lt_top⟩
    refine ⟨hi, ?_⟩
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, EReal.coe_sub,
      EReal.coe_ennreal_toReal a1, EReal.coe_ennreal_toReal a2]
  have e1 : ∫⁻ x, (f x).toENNReal ∂μ = ∫⁻ x, ENNReal.ofReal (f x).toReal ∂μ :=
    lintegral_congr_ae (hr.mono fun x hx => by
      dsimp only; conv_lhs => rw [hx]
      rw [EReal.real_coe_toENNReal])
  have e2 : ∫⁻ x, (-f x).toENNReal ∂μ = ∫⁻ x, ENNReal.ofReal (-(f x).toReal) ∂μ :=
    lintegral_congr_ae (hr.mono fun x hx => by
      dsimp only; conv_lhs => rw [hx]
      rw [← EReal.coe_neg, EReal.real_coe_toENNReal])
  have e3 : ∫⁻ x, (f x - (g x : EReal)).toENNReal ∂μ = ∫⁻ x, ENNReal.ofReal ((f x).toReal - g x) ∂μ :=
    lintegral_congr_ae (hr.mono fun x hx => by
      dsimp only; conv_lhs => rw [hx]
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal])
  have e4 : ∫⁻ x, (-(f x - (g x : EReal))).toENNReal ∂μ =
      ∫⁻ x, ENNReal.ofReal (-((f x).toReal - g x)) ∂μ :=
    lintegral_congr_ae (hr.mono fun x hx => by
      dsimp only; conv_lhs => rw [hx]
      rw [← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal])
  rw [e1] at hp
  rw [e2] at hn
  rw [e3] at hp'
  rw [e4] at hn'
  obtain ⟨i1, k1⟩ := key _ hm hp hn
  obtain ⟨-, k2⟩ := key _ (hm.sub hg.1) hp' hn'
  simp only [Pi.sub_apply] at k2
  rw [e1, e2, e3, e4, k1, k2, integral_sub i1 hg, EReal.coe_sub]

omit [InnerProductSpace ℝ V] in
/-- **The two functionals differ by a constant**: `S_ρ[p] = ∫ F(p) dμ - (1/D) ∫ log ρ dμ`, if `log ρ` is
integrable for `μ = ρ dx`, that is if `ρ log ρ` is integrable. The equality holds in `[-∞, ∞]`, for every
field `p`. -/
theorem articleEntropy_eq (D : ℕ) {ρ : Ω → ℝ} (hρ : Integrable (fun x => Real.log (ρ x)) μ)
    {p : Ω → ℝ × V} (hp : AEMeasurable (fun x => F (p x)) μ) :
    articleEntropy D μ ρ p = entropy μ p - ((1 / D * ∫ x, Real.log (ρ x) ∂μ : ℝ) : EReal) := by
  rw [articleEntropy, eintegral_sub hp (hρ.const_mul _), MeasureTheory.integral_const_mul, entropy]

lemma sub_coe_le_sub_coe {a b : EReal} (r : ℝ) : a - (r : EReal) ≤ b - (r : EReal) ↔ a ≤ b := by
  refine ⟨fun h => ?_, fun h => EReal.sub_le_sub h le_rfl⟩
  have := EReal.sub_le_sub h (le_refl ((-r : ℝ) : EReal))
  rwa [sub_sub_self', sub_sub_self'] at this

omit [InnerProductSpace ℝ V] in
/-- The two functionals order the fields in the same way. -/
theorem articleEntropy_le_iff (D : ℕ) {ρ : Ω → ℝ} (hρ : Integrable (fun x => Real.log (ρ x)) μ)
    {p p' : Ω → ℝ × V} (hp : AEMeasurable (fun x => F (p x)) μ) (hp' : AEMeasurable (fun x => F (p' x)) μ) :
    articleEntropy D μ ρ p ≤ articleEntropy D μ ρ p' ↔ entropy μ p ≤ entropy μ p' := by
  rw [articleEntropy_eq D hρ hp, articleEntropy_eq D hρ hp', sub_coe_le_sub_coe]

/-- `log ρ` is integrable for `ρ dν` if and only if `ρ log ρ` is integrable for `ν`. -/
lemma integrable_log_iff {ν : Measure Ω} {ρ : Ω → ℝ} (hm : AEMeasurable ρ ν) (h0 : 0 ≤ᵐ[ν] ρ) :
    Integrable (fun x => Real.log (ρ x)) (ν.withDensity fun x => ENNReal.ofReal (ρ x)) ↔
      Integrable (fun x => ρ x * Real.log (ρ x)) ν := by
  rw [integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (h0.mono fun x hx => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal hx]

/-- The integral of `log ρ` for `ρ dν` is `∫ ρ log ρ dν`. -/
lemma integral_log {ν : Measure Ω} {ρ : Ω → ℝ} (hm : AEMeasurable ρ ν) (h0 : 0 ≤ᵐ[ν] ρ) :
    ∫ x, Real.log (ρ x) ∂(ν.withDensity fun x => ENNReal.ofReal (ρ x)) = ∫ x, ρ x * Real.log (ρ x) ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (h0.mono fun x hx => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal hx]

/-- **The two functionals have the same maximizers**, in any class `S` of fields. -/
theorem articleEntropy_isMaxOn_iff (D : ℕ) {ρ : Ω → ℝ} (hρ : Integrable (fun x => Real.log (ρ x)) μ)
    {S : Set (Ω → ℝ × V)} (hS : ∀ p ∈ S, AEStronglyMeasurable p μ) {p : Ω → ℝ × V} (hp : p ∈ S) :
    IsMaxOn (articleEntropy D μ ρ) S p ↔ IsMaxOn (entropy μ) S p := by
  simp only [isMaxOn_iff]
  exact forall₂_congr fun p' hp' => articleEntropy_le_iff D hρ (aem_F (hS p' hp')) (aem_F (hS p hp))

open EntropicTime.Sobolev EntropicTime.Complement in
/-- **The entropic times of the article are the maximizers of the library.** Let `ρ ≥ 0` be a density on a
set `R` of the slab `[0, 1] × ℝ^d` (for a flat torus, a fundamental domain), with `ρ log ρ` integrable, and
`μ = ρ dx`. The article maximizes `S_ρ[σ] = ∫_R ρ (F(dσ) - (1/D) log ρ) dx`, `D = d + 1`, and the library
`∫_R ρ F(dσ) dx`, among the functions `σ` of a class `P` (for instance the isotone functions, periodic or not).
* `S_ρ[σ] = ∫_R ρ F(dσ) dx - (1/D) ∫_R ρ log ρ dx` in `[-∞, ∞]`, for every function `σ`.
* So the two functionals have the same maximizers in `P`. -/
theorem same_maximizers {d : ℕ} {R : Set (Fin (d + 1) → ℝ)} {ρ : (Fin (d + 1) → ℝ) → ℝ}
    (hR : volume.restrict R ≪ volume.restrict (openSlab d)) (hm : AEMeasurable ρ (volume.restrict R))
    (h0 : 0 ≤ᵐ[volume.restrict R] ρ) (hlog : IntegrableOn (fun x => ρ x * Real.log (ρ x)) R)
    (P : ((Fin (d + 1) → ℝ) → ℝ) → Prop) :
    (∀ σ : (Fin (d + 1) → ℝ) → ℝ,
      articleEntropy (d + 1) ((volume.restrict R).withDensity fun x => ENNReal.ofReal (ρ x)) ρ (grad σ) =
        entropy ((volume.restrict R).withDensity fun x => ENNReal.ofReal (ρ x)) (grad σ) -
          ((1 / (d + 1 : ℝ) * ∫ x in R, ρ x * Real.log (ρ x) : ℝ) : EReal)) ∧
    ∀ u, (∀ σ, P σ →
        articleEntropy (d + 1) ((volume.restrict R).withDensity fun x => ENNReal.ofReal (ρ x)) ρ (grad σ) ≤
        articleEntropy (d + 1) ((volume.restrict R).withDensity fun x => ENNReal.ofReal (ρ x)) ρ (grad u)) ↔
      ∀ σ, P σ → entropy ((volume.restrict R).withDensity fun x => ENNReal.ofReal (ρ x)) (grad σ) ≤
        entropy ((volume.restrict R).withDensity fun x => ENNReal.ofReal (ρ x)) (grad u) := by
  have hac := (withDensity_absolutelyContinuous (volume.restrict R) fun x => ENNReal.ofReal (ρ x)).trans hR
  have hl := (integrable_log_iff hm h0).2 hlog
  have hF := fun σ => aem_F (aesm_grad_ac hac σ)
  refine ⟨fun σ => ?_, fun u => forall₂_congr fun σ _ => articleEntropy_le_iff _ hl (hF σ) (hF u)⟩
  rw [articleEntropy_eq _ hl (hF σ), integral_log hm h0]
  push_cast; rfl

end EntropicTime.ArticleEntropy
