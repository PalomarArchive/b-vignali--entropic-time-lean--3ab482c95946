module

public import Mathlib
public import EntropicTime.GradAC2

/-!
# The pointwise differential and the distributional derivative, part 3: the Lebesgue decomposition

Main result: `grad_eq_ac_part`. An isotone function `σ` of the slab is differentiable almost everywhere, its
derivative in the sense of distributions is `dσ dx + Z s`, where `dσ` is the pointwise differential, `s` is a
positive measure singular with respect to the Lebesgue measure and `Z` is causal; and `dσ` is the density of
the absolutely continuous part in every such decomposition.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace EntropicTime.GradAC
open EntropicTime.Sobolev

variable {d : ℕ}

/-- **The derivative of `σ` in the sense of distributions, in the open slab, is `g dx + Z s`**, where the
positive measure `s` is singular with respect to the Lebesgue measure `dx`: for every test function `φ` and
every constant vector `V`, `-∫ σ dφ(V) dx = ∫ g(V) φ dx + ∫ Z(V) φ ds`. Every Radon measure with values in the
covectors has the form `Z s`, with `s` its total variation and `Z` its polar; so this is the Lebesgue
decomposition of the derivative, and `g` is the density of its absolutely continuous part. -/
structure IsLebesgueDecomp (σ : (Fin (d + 1) → ℝ) → ℝ)
    (g : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)) (s : Measure (Fin (d + 1) → ℝ))
    (Z : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)) : Prop where
  singular : s ⟂ₘ volume
  finite : IsFiniteMeasureOnCompacts s
  integrable_ac : ∀ φ, IsTest φ → ∀ V, Integrable fun x => pair (g x) (split V) * φ x
  integrable_sing : ∀ φ, IsTest φ → ∀ V, Integrable (fun x => pair (Z x) (split V) * φ x) s
  formula : ∀ φ, IsTest φ → ∀ V, -∫ x, σ x * fderiv ℝ φ x V =
    (∫ x, pair (g x) (split V) * φ x) + ∫ x, pair (Z x) (split V) * φ x ∂s

lemma pair_split_eq (p : ℝ × EuclideanSpace ℝ (Fin d)) (V : Fin (d + 1) → ℝ) :
    pair p (split V) = p.1 * V 0 + ∑ i, p.2 i * V i.succ := by
  simp [pair, split, PiLp.inner_apply, mul_comm]

lemma isOpen_openSlab' : IsOpen (openSlab d) := by
  have : openSlab d = (fun x : Fin (d + 1) → ℝ => x 0) ⁻¹' Ioo 0 1 := by ext; simp [openSlab]
  rw [this]; exact isOpen_Ioo.preimage (continuous_apply 0)

/-- A function whose integral against every test function is zero is zero almost everywhere. -/
lemma ae_zero_of_test (m : Measure (Fin (d + 1) → ℝ)) [IsFiniteMeasureOnCompacts m]
    {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ∀ φ, IsTest φ → Integrable (fun x => f x * φ x) m)
    (h : ∀ φ, IsTest φ → ∫ x, f x * φ x ∂m = 0) : ∀ᵐ x ∂m, x ∈ openSlab d → f x = 0 := by
  refine isOpen_openSlab'.ae_eq_zero_of_integral_contDiff_smul_eq_zero (fun x hx => ?_) fun g h1 h2 h3 => ?_
  · obtain ⟨φ, h1, h2, h3, -, h5⟩ := exists_contDiff_tsupport_subset (n := 1) (isOpen_openSlab'.mem_nhds hx)
    have hφ : IsTest φ := ⟨h3, h2, h1⟩
    have hn : {y | 1 / 2 < φ y} ∈ 𝓝 x :=
      (isOpen_lt continuous_const h3.continuous).mem_nhds (by simp [h5]; norm_num)
    refine ⟨{y | 1 / 2 < φ y}, mem_nhdsWithin_of_mem_nhds hn, ?_⟩
    have hS : MeasurableSet {y | 1 / 2 < φ y} := (isOpen_lt continuous_const h3.continuous).measurableSet
    have h6 : IntegrableOn (fun y => (φ y)⁻¹ * (f y * φ y)) {y | 1 / 2 < φ y} m := by
      refine (hf φ hφ).integrableOn.bdd_mul (c := 2) h3.continuous.measurable.inv.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hS] with y hy
      have hy : 1 / 2 < φ y := hy
      rw [norm_inv, Real.norm_of_nonneg (by linarith)]
      exact (inv_le_comm₀ (by linarith) two_pos).2 (by linarith)
    refine h6.congr ?_
    filter_upwards [ae_restrict_mem hS] with y hy
    have hy : 1 / 2 < φ y := hy
    have : φ y ≠ 0 := by linarith
    field_simp
  · simp only [smul_eq_mul, mul_comm (g _)]
    exact h g ⟨h1.of_le (by simp), h2, h3⟩

section density
variable {α : Type*} [MeasurableSpace α] {μ m : Measure α} [SigmaFinite μ] [SigmaFinite m]

lemma integrable_dens (h : μ ≪ m) {f φ : α → ℝ} :
    Integrable (fun x => (μ.rnDeriv m x).toReal * f x * φ x) m ↔ Integrable (fun x => f x * φ x) μ := by
  rw [← integrable_rnDeriv_smul_iff h]; simp only [smul_eq_mul, mul_assoc]

lemma integral_dens (h : μ ≪ m) (f φ : α → ℝ) :
    ∫ x, (μ.rnDeriv m x).toReal * f x * φ x ∂m = ∫ x, f x * φ x ∂μ := by
  rw [← integral_rnDeriv_smul h]; simp only [smul_eq_mul, mul_assoc]

lemma dens_pos (h : μ ≪ m) : ∀ᵐ x ∂μ, 0 < (μ.rnDeriv m x).toReal := by
  filter_upwards [Measure.rnDeriv_pos h, h.ae_le (Measure.rnDeriv_lt_top μ m)] with x h1 h2
  exact ENNReal.toReal_pos h1.ne' h2.ne

lemma dens_zero {ν : Measure α} (h : μ ≪ m) (hν : ν ≪ m) (hs : μ ⟂ₘ ν) :
    ∀ᵐ x ∂ν, (μ.rnDeriv m x).toReal = 0 := by
  obtain ⟨N, hN, h1, h2⟩ := hs
  have h3 : ∀ᵐ x ∂m, x ∈ N → μ.rnDeriv m x = 0 := by
    rw [← ae_restrict_iff' hN]
    refine (lintegral_eq_zero_iff (Measure.measurable_rnDeriv μ m)).1 ?_
    rw [Measure.setLIntegral_rnDeriv h, h1]
  have h4 : ∀ᵐ x ∂ν, x ∈ N := by rw [ae_iff]; exact h2
  filter_upwards [hν.ae_le h3, h4] with x h5 h6
  rw [h5 h6, ENNReal.toReal_zero]
end density

lemma isLocallyFinite' (s : Measure (Fin (d + 1) → ℝ)) [IsFiniteMeasureOnCompacts s] :
    IsLocallyFiniteMeasure s := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts

lemma sigmaFinite' (s : Measure (Fin (d + 1) → ℝ)) [IsFiniteMeasureOnCompacts s] : SigmaFinite s := by
  have := isLocallyFinite' s; infer_instance

lemma finiteAdd (s t : Measure (Fin (d + 1) → ℝ)) [IsFiniteMeasureOnCompacts s]
    [IsFiniteMeasureOnCompacts t] : IsFiniteMeasureOnCompacts (s + t) :=
  ⟨fun K hK => by
    rw [add_apply]; exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩

/-- **The absolutely continuous part is unique.** -/
theorem IsLebesgueDecomp.unique {σ : (Fin (d + 1) → ℝ) → ℝ}
    {g g' Z Z' : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)} {s s' : Measure (Fin (d + 1) → ℝ)}
    (h : IsLebesgueDecomp σ g s Z) (h' : IsLebesgueDecomp σ g' s' Z') :
    ∀ᵐ x, x ∈ openSlab d → g x = g' x := by
  have := h.finite
  have := h'.finite
  have := finiteAdd s s'
  have := finiteAdd volume (s + s')
  have := sigmaFinite' s
  have := sigmaFinite' s'
  have := sigmaFinite' (volume + (s + s'))
  set m : Measure (Fin (d + 1) → ℝ) := volume + (s + s') with hm
  have a0 : (volume : Measure (Fin (d + 1) → ℝ)) ≪ m := (Measure.le_add_right le_rfl).absolutelyContinuous
  have a1 : s ≪ m := (Measure.le_add_left (Measure.le_add_right le_rfl)).absolutelyContinuous
  have a2 : s' ≪ m := (Measure.le_add_left (Measure.le_add_left le_rfl)).absolutelyContinuous
  have key : ∀ V, ∀ᵐ x, x ∈ openSlab d → pair (g x) (split V) = pair (g' x) (split V) := fun V => by
    have h0 := ae_zero_of_test m
      (f := fun x => (((volume : Measure (Fin (d + 1) → ℝ)).rnDeriv m x).toReal * pair (g x) (split V)
        + (s.rnDeriv m x).toReal * pair (Z x) (split V))
        - (((volume : Measure (Fin (d + 1) → ℝ)).rnDeriv m x).toReal * pair (g' x) (split V)
        + (s'.rnDeriv m x).toReal * pair (Z' x) (split V))) (fun φ hφ => ?_) (fun φ hφ => ?_)
    · filter_upwards [a0.ae_le h0, dens_pos a0, dens_zero a1 a0 h.singular, dens_zero a2 a0 h'.singular]
        with x e0 e1 e2 e3 hx
      have := e0 hx
      rw [e2, e3] at this
      have h5 : ((volume : Measure (Fin (d + 1) → ℝ)).rnDeriv m x).toReal *
        (pair (g x) (split V) - pair (g' x) (split V)) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left e1.ne')
    all_goals
      have i1 := (integrable_dens a0).2 (h.integrable_ac φ hφ V)
      have i2 := (integrable_dens a1).2 (h.integrable_sing φ hφ V)
      have i3 := (integrable_dens a0).2 (h'.integrable_ac φ hφ V)
      have i4 := (integrable_dens a2).2 (h'.integrable_sing φ hφ V)
      simp only [sub_mul, add_mul]
    · exact (i1.add i2).sub (i3.add i4)
    · refine (integral_sub (i1.add i2) (i3.add i4)).trans ?_
      refine (congrArg₂ (· - ·) (integral_add i1 i2) (integral_add i3 i4)).trans ?_
      rw [integral_dens a0, integral_dens a1, integral_dens a0, integral_dens a2, ← h.formula φ hφ V,
        ← h'.formula φ hφ V, sub_self]
  have hall := ae_all_iff.2 fun j : Fin (d + 1) => key (Pi.single j 1)
  filter_upwards [hall] with x h1 hx
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · have := h1 0 hx
    simpa [pair_split_eq, Pi.single_apply, Fin.succ_ne_zero] using this
  · have := h1 i.succ hx
    simpa [pair_split_eq, Pi.single_apply, (Fin.succ_ne_zero _).symm] using this

/-- The basis of timelike directions `e₀`, `e₀ + eᵢ / 2`. -/
noncomputable def dir (d : ℕ) : Fin (d + 1) → Fin (d + 1) → ℝ :=
  Fin.cons (pt 1 0) fun i => pt 1 (Pi.single i (1 / 2))

lemma dir_zero (j : Fin (d + 1)) : dir d j 0 = 1 := by
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [dir]

lemma timelike_dir (j : Fin (d + 1)) : Timelike (split (dir d j)) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · have : (split (dir d 0)).2 = 0 := by ext i; simp [dir, split]
    rw [Timelike, this]; simp [dir, split]
  · have : (split (dir d i.succ)).2 = EuclideanSpace.single i (1 / 2) := by ext k; simp [dir, split]
    rw [Timelike, this]; simp [dir, split]; norm_num

/-- The coefficients of a vector in the basis `dir`. -/
noncomputable def coef (V : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (V 0 - 2 * ∑ i : Fin d, V i.succ) fun i => 2 * V i.succ

lemma pair_eq_sum (p : ℝ × EuclideanSpace ℝ (Fin d)) (V : Fin (d + 1) → ℝ) :
    pair p (split V) = ∑ j, coef V j * pair p (split (dir d j)) := by
  rw [Fin.sum_univ_succ]
  have h0 : pair p (split (dir d 0)) = p.1 := by simp [pair_split_eq, dir]
  have h1 : ∀ i : Fin d, pair p (split (dir d i.succ)) = p.1 + p.2 i / 2 := fun i => by
    simp [pair_split_eq, dir, Pi.single_apply]; ring
  simp only [h0, h1, pair_split_eq, coef, Fin.cons_zero, Fin.cons_succ]
  have h2 : ∀ i : Fin d, 2 * V i.succ * (p.1 + p.2 i / 2) = 2 * p.1 * V i.succ + p.2 i * V i.succ :=
    fun i => by ring
  simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma integrable_test {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) {φ : (Fin (d + 1) → ℝ) → ℝ}
    (hφ : IsTest φ) (V : Fin (d + 1) → ℝ) : Integrable fun x => σ x * fderiv ℝ φ x V := by
  have hw := isGlobal_ext_of_isotone hσ
  have hdi : Integrable fun x => fderiv ℝ φ x V :=
    ((hφ.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφ.compact.fderiv_apply (𝕜 := ℝ) V)
  have i3 : Integrable fun x => rc (ext σ) x * fderiv ℝ φ x V := by
    refine hdi.bdd_mul (c := 1) (measurable_rc hw).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have := (isGlobal_rc hw).mem_Icc x
    rw [Real.norm_of_nonneg this.1]; exact this.2
  refine i3.congr ?_
  filter_upwards [ae_rc hσ] with x hx
  by_cases h : x ∈ openSlab d
  · rw [(hx h).2.1]
  · rw [hφ.fderiv_zero h]; simp

/-- **The pointwise differential is the absolutely continuous part of the derivative**
(Lemma 7.2 of the article, with the Lebesgue decomposition written out). Let `σ` be an isotone function of
the slab `[0, 1] × ℝ^d`.
* `σ` is differentiable at almost every point of the open slab.
* Its derivative in the sense of distributions is `dσ dx + Z s`, where `dσ = grad σ` is the *pointwise*
  differential, the positive measure `s` is carried by the open slab, finite on the compact sets and singular
  with respect to the Lebesgue measure, and `Z` is causal `s`-almost everywhere.
* In every decomposition of this form, `dσ` is the density of the absolutely continuous part.

Differences with the article: the slab is flat; the function is defined on the covering, so that periodic
functions, that is functions on `[0, 1] × 𝕋^d`, are included. -/
theorem grad_eq_ac_part {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) :
    (∀ᵐ x, x ∈ openSlab d → DifferentiableAt ℝ σ x) ∧
    (∃ (s : Measure (Fin (d + 1) → ℝ)) (Z : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)),
      IsLebesgueDecomp σ (grad σ) s Z ∧ Measurable Z ∧ ∀ᵐ x ∂s, x ∈ openSlab d ∧ Causal (Z x)) ∧
    ∀ g s Z, IsLebesgueDecomp σ g s Z → ∀ᵐ x, x ∈ openSlab d → g x = grad σ x := by
  refine (and_iff_right (ae_differentiableAt_of_isotone hσ)).2 ?_
  suffices H : ∃ (s : Measure (Fin (d + 1) → ℝ)) (Z : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)),
      IsLebesgueDecomp σ (grad σ) s Z ∧ Measurable Z ∧ ∀ᵐ x ∂s, x ∈ openSlab d ∧ Causal (Z x) from
    ⟨H, fun g s Z h => by obtain ⟨s', Z', h', -⟩ := H; exact h.unique h'⟩
  choose t t1 t2 t3 t4 using fun j => exists_direction hσ (dir_zero j) (timelike_dir (d := d) j)
  set s : Measure (Fin (d + 1) → ℝ) := Measure.sum t with hs
  have hle : ∀ j, t j ≪ s := fun j => (Measure.le_sum t j).absolutelyContinuous
  have hfin : IsFiniteMeasureOnCompacts s := ⟨fun K hK => by
    rw [hs, Measure.sum_fintype, sum_apply]
    exact ENNReal.sum_lt_top.2 fun j _ => hK.measure_lt_top⟩
  have := sigmaFinite' s
  have := fun j => sigmaFinite' (t j)
  have hsing : s ⟂ₘ volume := Measure.MutuallySingular.sum_left.2 t1
  have hin : ∀ᵐ x ∂s, x ∈ openSlab d := by
    exact (Measure.ae_sum_iff' (p := fun x => x ∈ openSlab d) isOpen_openSlab'.measurableSet).2 t2
  set k : Fin (d + 1) → (Fin (d + 1) → ℝ) → ℝ := fun j x => ((t j).rnDeriv s x).toReal with hk
  have hkm : ∀ j, Measurable (k j) := fun j => (Measure.measurable_rnDeriv _ _).ennreal_toReal
  set Z : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d) :=
    fun x => (k 0 x, WithLp.toLp 2 fun i => 2 * (k i.succ x - k 0 x)) with hZ
  have hZm : Measurable Z := by
    refine (hkm 0).prodMk ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => ?_))
    exact ((hkm i.succ).sub (hkm 0)).const_mul 2
  have hZj : ∀ j x, pair (Z x) (split (dir d j)) = k j x := fun j x => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [pair_split_eq, dir, hZ]
    · simp [pair_split_eq, dir, hZ, Pi.single_apply]; ring
  have hZV : ∀ x V, pair (Z x) (split V) = ∑ j, coef V j * k j x := fun x V => by
    rw [pair_eq_sum]; simp only [hZj]
  have hφi : ∀ φ, IsTest φ → ∀ j, Integrable φ (t j) := fun φ hφ j =>
    have := t3 j
    hφ.smooth.continuous.integrable_of_hasCompactSupport hφ.compact
  have ik : ∀ φ, IsTest φ → ∀ j, Integrable (fun x => k j x * φ x) s ∧
      ∫ x, k j x * φ x ∂s = ∫ x, φ x ∂(t j) := fun φ hφ j =>
    ⟨(integrable_rnDeriv_smul_iff (hle j)).2 (hφi φ hφ j), integral_rnDeriv_smul (hle j)⟩
  have hdec : IsLebesgueDecomp σ (grad σ) s Z := by
    have e1 : ∀ (φ : (Fin (d + 1) → ℝ) → ℝ) V x, pair (grad σ x) (split V) * φ x =
        ∑ j, coef V j * (pair (grad σ x) (split (dir d j)) * φ x) := fun φ V x => by
      rw [pair_eq_sum, Finset.sum_mul]; simp only [mul_assoc]
    have e2 : ∀ (φ : (Fin (d + 1) → ℝ) → ℝ) V x, pair (Z x) (split V) * φ x =
        ∑ j, coef V j * (k j x * φ x) := fun φ V x => by
      rw [hZV, Finset.sum_mul]; simp only [mul_assoc]
    refine ⟨hsing, hfin, fun φ hφ V => ?_, fun φ hφ V => ?_, fun φ hφ V => ?_⟩
    · refine (integrable_congr (ae_of_all _ (e1 φ V))).2 ?_
      exact integrable_finsetSum _ fun j _ => ((t4 j φ hφ).1.const_mul _)
    · refine (integrable_congr (ae_of_all _ (e2 φ V))).2 ?_
      exact integrable_finsetSum _ fun j _ => ((ik φ hφ j).1.const_mul _)
    · have e3 : ∀ x, σ x * fderiv ℝ φ x V = ∑ j, coef V j * (σ x * fderiv ℝ φ x (dir d j)) := fun x => by
        by_cases hx : x ∈ openSlab d
        · simp only [fderiv_eq_pair φ hx]
          rw [pair_eq_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        · simp [hφ.fderiv_zero hx]
      rw [integral_congr_ae (ae_of_all _ (e1 φ V)), integral_congr_ae (ae_of_all _ (e2 φ V)),
        integral_congr_ae (ae_of_all _ e3), integral_finsetSum _ fun j _ => ((t4 j φ hφ).1.const_mul _),
        integral_finsetSum _ fun j _ => ((ik φ hφ j).1.const_mul _),
        integral_finsetSum _ fun j _ => ((integrable_test hσ hφ _).const_mul _)]
      simp only [integral_const_mul]
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(ik φ hφ j).2, ← mul_add, ← (t4 j φ hφ).2, mul_neg]
  refine ⟨s, Z, hdec, hZm, ?_⟩
  -- the polar is causal
  have hpos : ∀ y : EuclideanSpace ℝ (Fin d), y ∈ Metric.ball 0 1 → ∀ᵐ x ∂s, 0 ≤ (Z x).1 + ⟪(Z x).2, y⟫ :=
    fun y hy => by
    set Y : Fin (d + 1) → ℝ := pt 1 (WithLp.ofLp y) with hY
    have hsY : split Y = (1, y) := by simp [hY, split]
    have hYt : Timelike (split Y) := by rw [hsY]; simpa [Timelike] using hy
    obtain ⟨r, -, -, r3, r4⟩ := exists_direction hσ (Y := Y) (by simp [hY]) hYt
    have := finiteAdd s r
    have := sigmaFinite' r
    have := sigmaFinite' (s + r)
    have a1 : s ≪ s + r := (Measure.le_add_right le_rfl).absolutelyContinuous
    have a2 : r ≪ s + r := (Measure.le_add_left le_rfl).absolutelyContinuous
    have h0 := ae_zero_of_test (s + r) (f := fun x => (s.rnDeriv (s + r) x).toReal * pair (Z x) (split Y)
      - (r.rnDeriv (s + r) x).toReal * 1) (fun φ hφ => ?_) (fun φ hφ => ?_)
    · filter_upwards [a1.ae_le h0, dens_pos a1, hin] with x e0 e1 e2
      have h5 := e0 e2
      have h6 : 0 ≤ (r.rnDeriv (s + r) x).toReal := ENNReal.toReal_nonneg
      have h7 : 0 ≤ pair (Z x) (split Y) := by
        by_contra h
        have := mul_neg_of_pos_of_neg e1 (not_le.1 h)
        linarith
      rw [hsY] at h7
      simpa [pair] using h7
    all_goals
      have i0 : Integrable (fun x => 1 * φ x) r := by
        simpa using hφ.smooth.continuous.integrable_of_hasCompactSupport hφ.compact
      have i1 := (integrable_dens a1).2 (hdec.integrable_sing φ hφ Y)
      have i2 := (integrable_dens a2).2 i0
      simp only [sub_mul]
    · exact i1.sub i2
    · have e1 := hdec.formula φ hφ Y
      rw [(r4 φ hφ).2] at e1
      rw [integral_sub i1 i2, integral_dens a1, integral_dens a2]
      simp only [one_mul]
      linarith
  obtain ⟨S, hS, hSd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d))
  have hall : ∀ᵐ x ∂s, ∀ y ∈ Metric.ball 0 1 ∩ S, 0 ≤ (Z x).1 + ⟪(Z x).2, y⟫ :=
    (ae_ball_iff (hS.mono inter_subset_right)).2 fun y hy => hpos y hy.1
  filter_upwards [hin, hall] with x h1 h2
  refine ⟨h1, ?_⟩
  have h3 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ {y | 0 ≤ (Z x).1 + ⟪(Z x).2, y⟫} := by
    rw [← closure_ball _ one_ne_zero]
    refine closure_minimal ((hSd.open_subset_closure_inter Metric.isOpen_ball).trans ?_) ?_
    · exact closure_minimal h2 (isClosed_le continuous_const (by fun_prop))
    · exact isClosed_le continuous_const (by fun_prop)
  rw [Causal]
  rcases eq_or_ne (Z x).2 0 with h | h
  · have := h3 (Metric.mem_closedBall_self zero_le_one)
    simpa [h] using this
  · have hn : 0 < ‖(Z x).2‖ := norm_pos_iff.2 h
    have h4 : -(‖(Z x).2‖⁻¹ • (Z x).2) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [norm_smul, hn.ne']
    have h5 := h3 h4
    have h5 : 0 ≤ (Z x).1 + ⟪(Z x).2, -(‖(Z x).2‖⁻¹ • (Z x).2)⟫ := h5
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hn.ne'] at h5
    linarith

end EntropicTime.GradAC
