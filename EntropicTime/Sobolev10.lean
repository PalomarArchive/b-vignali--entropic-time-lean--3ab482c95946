module

public import Mathlib
public import EntropicTime.Sobolev9

/-!
# Existence and uniqueness of the maximizer on the flat slab, for a density between two bounds

The maximum of the entropy among all isotone periodic functions is attained, at a unique function up
to a negligible set, and this function has the Sobolev regularity of `sobolev_maximizer`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Sobolev

variable {d : ℕ}

lemma tendsto_of_exp {y : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n => Real.exp (-(y n) / 2)) atTop (𝓝 l)) :
    Tendsto y atTop atTop ∨ ∃ l', Tendsto y atTop (𝓝 l') := by
  have hl : 0 ≤ l := ge_of_tendsto' h fun n => (Real.exp_pos _).le
  rcases hl.eq_or_lt with h0 | h0
  · left
    subst h0
    have h1 := Real.tendsto_exp_comp_nhds_zero.1 h
    have h2 := (tendsto_neg_atBot_atTop.comp h1).atTop_mul_const (show (0 : ℝ) < 2 by norm_num)
    refine h2.congr fun n => ?_
    simp only [Function.comp]; ring
  · right
    refine ⟨-(2 * Real.log l), ?_⟩
    have h1 := (((Real.continuousAt_log h0.ne').tendsto.comp h).const_mul 2).neg
    refine h1.congr fun n => ?_
    simp only [Function.comp, Real.log_exp]; ring

lemma ae_off_faces : ∀ᵐ x : Fin (d + 1) → ℝ, x 0 ≠ 0 ∧ x 0 ≠ 1 := by
  refine ae_of_ae_fiber (S := {x | x 0 ≠ 0 ∧ x 0 ≠ 1}) ?_ fun y => ?_
  · have h : ∀ c : ℝ, MeasurableSet {x : Fin (d + 1) → ℝ | x 0 ≠ c} := fun c =>
      (measurable_pi_apply (X := fun _ : Fin (d + 1) => ℝ) 0) (measurableSet_singleton c).compl
    exact (h 0).inter (h 1)
  · filter_upwards [Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume (1 : ℝ)] with t h0 h1
      using ⟨h0, h1⟩

/-- Outside the closed slab the extension is locally constant. -/
lemma fderiv_ext_of_notMem (σ : (Fin (d + 1) → ℝ) → ℝ) {x : Fin (d + 1) → ℝ}
    (hx : x 0 < 0 ∨ 1 < x 0) : fderiv ℝ (ext σ) x = 0 := by
  have hc : Continuous fun y : Fin (d + 1) → ℝ => y 0 := continuous_apply 0
  rcases hx with hx | hx
  · have h : ext σ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_Iio.preimage hc).mem_nhds hx] with y hy
      exact ext_of_le σ (le_of_lt hy)
    rw [h.fderiv_eq]; simp
  · have h : ext σ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [((isOpen_Ioi (a := (1 : ℝ))).preimage hc).mem_nhds hx] with y hy
      exact ext_of_ge σ (le_of_lt hy)
    rw [h.fderiv_eq]; simp

lemma fderiv_ext_eq_pair (σ : (Fin (d + 1) → ℝ) → ℝ) {x : Fin (d + 1) → ℝ} (hx : x ∈ openSlab d)
    (v : Fin (d + 1) → ℝ) : fderiv ℝ (ext σ) x v = pair (grad σ x) (split v) := by
  rw [← grad_ext σ hx, ← fderivWithin_eq_pair, fderivWithin_of_mem_nhds
    (mem_of_superset (openSlab_mem_nhds hx) openSlab_subset)]

lemma continuous_split : Continuous (split : (Fin (d + 1) → ℝ) → _) := by
  unfold split
  exact (continuous_apply 0).prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply i.succ))

/-- **Limit of a sequence of isotone functions whose differentials converge almost everywhere.** The
functions converge almost everywhere to an isotone periodic function `u`, and `du - p` is causal,
where `p` is the limit of the differentials: the singular part of the limit is non-negative. -/
theorem exists_limit {a : ℕ → (Fin (d + 1) → ℝ) → ℝ} (ha : ∀ n, IsIsotone (a n))
    (hap : ∀ n, Periodic (a n)) {p : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)}
    (hv : ∀ᵐ x ∂(volume.restrict (box d)), ∃ l, Tendsto (fun n => a n x) atTop (𝓝 l))
    (hp : ∀ᵐ x ∂(volume.restrict (box d)), Tendsto (fun n => grad (a n) x) atTop (𝓝 (p x))) :
    ∃ u : (Fin (d + 1) → ℝ) → ℝ, IsIsotone u ∧ Periodic u ∧
      ∀ᵐ x ∂(volume.restrict (box d)), Causal (grad u x - p x) := by
  let w : ℕ → (Fin (d + 1) → ℝ) → ℝ := fun n => ext (a n)
  have hw : ∀ n, IsGlobal (w n) := fun n => isGlobal_ext_of_isotone (ha n)
  let u : (Fin (d + 1) → ℝ) → ℝ := fun x => liminf (fun n => w n x) atTop
  have hbd1 : ∀ x, IsBoundedUnder (· ≥ ·) atTop fun n => w n x := fun x =>
    isBoundedUnder_of ⟨0, fun n => ((hw n).mem_Icc x).1⟩
  have hbd2 : ∀ x, IsBoundedUnder (· ≤ ·) atTop fun n => w n x := fun x =>
    isBoundedUnder_of ⟨1, fun n => ((hw n).mem_Icc x).2⟩
  have hu : IsGlobal u := by
    refine ⟨fun x => ⟨?_, ?_⟩, fun x y hxy => ?_⟩
    · exact le_liminf_of_le (hbd2 x).isCoboundedUnder_ge
        (Eventually.of_forall fun n => ((hw n).mem_Icc x).1)
    · exact liminf_le_of_le (hbd1 x) fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans ((hw n).mem_Icc x).2
    · exact liminf_le_liminf (Eventually.of_forall fun n => (hw n).isotone x y hxy) (hbd1 x)
        (hbd2 y).isCoboundedUnder_ge
  have hup : PeriodicSpace u := fun x k => by
    simp only [u]; congr 1; ext n; exact periodicSpace_ext (hap n) x k
  -- convergence on the whole space
  have hv' : ∀ᵐ x, x ∈ openSlab d → ∃ l, Tendsto (fun n => a n x) atTop (𝓝 l) := by
    refine ae_slab_of_box hv fun x hx k h => ?_
    obtain ⟨l, hl⟩ := h
    exact ⟨l, hl.congr fun n => hap n x (openSlab_subset hx) k⟩
  have hp' : ∀ᵐ x, x ∈ openSlab d → ∃ l, Tendsto (fun n => grad (a n) x) atTop (𝓝 l) := by
    refine ae_slab_of_box (hp.mono fun x hx => ⟨_, hx⟩) fun x hx k h => ?_
    obtain ⟨l, hl⟩ := h
    exact ⟨l, hl.congr fun n => grad_periodic (hap n) (openSlab_subset hx) k⟩
  have hwu : ∀ᵐ x, Tendsto (fun n => w n x) atTop (𝓝 (u x)) := by
    filter_upwards [hv', ae_off_faces] with x hx hf
    have : ∃ l, Tendsto (fun n => w n x) atTop (𝓝 l) := by
      rcases hf.1.lt_or_gt with h0 | h0
      · exact ⟨0, tendsto_const_nhds.congr fun n => (ext_of_le _ h0.le).symm⟩
      rcases hf.2.lt_or_gt with h1 | h1
      · obtain ⟨l, hl⟩ := hx ⟨h0, h1⟩
        exact ⟨l, hl.congr fun n => (ext_of_mem _ ⟨h0, h1⟩).symm⟩
      · exact ⟨1, tendsto_const_nhds.congr fun n => (ext_of_ge _ h1.le).symm⟩
    obtain ⟨l, hl⟩ := this
    simp only [u]; rwa [hl.liminf_eq]
  have hder : ∀ v, Causal (split v) → ∀ᵐ x, x ∈ openSlab d →
      ∀ l, Tendsto (fun n => grad (a n) x) atTop (𝓝 l) → pair l (split v) ≤
        pair (grad u x) (split v) := by
    intro v hvc
    have hcp : Continuous fun l : ℝ × EuclideanSpace ℝ (Fin d) => pair l (split v) := by
      unfold pair; fun_prop
    have h1 : ∀ᵐ x, Tendsto (fun n => fderiv ℝ (w n) x v) atTop
        (𝓝 (limUnder atTop fun n => fderiv ℝ (w n) x v)) := by
      filter_upwards [hp', ae_off_faces] with x hx hf
      refine tendsto_nhds_limUnder ?_
      rcases hf.1.lt_or_gt with h0 | h0
      · exact ⟨0, tendsto_const_nhds.congr fun n => by simp [w, fderiv_ext_of_notMem _ (Or.inl h0)]⟩
      rcases hf.2.lt_or_gt with h1 | h1
      · obtain ⟨l, hl⟩ := hx ⟨h0, h1⟩
        exact ⟨_, ((hcp.tendsto l).comp hl).congr fun n => (fderiv_ext_eq_pair _ ⟨h0, h1⟩ v).symm⟩
      · exact ⟨0, tendsto_const_nhds.congr fun n => by simp [w, fderiv_ext_of_notMem _ (Or.inr h1)]⟩
    filter_upwards [le_fderiv_of_tendsto hw hu hwu hvc h1, h1] with x h2 h3 hx l hl
    have h4 : Tendsto (fun n => fderiv ℝ (w n) x v) atTop (𝓝 (pair l (split v))) :=
      ((hcp.tendsto l).comp hl).congr fun n => (fderiv_ext_eq_pair _ hx v).symm
    rw [tendsto_nhds_unique h3 h4] at h2
    rwa [← fderivWithin_eq_pair, fderivWithin_of_mem_nhds
      (mem_of_superset (openSlab_mem_nhds hx) openSlab_subset)]
  refine ⟨u, hu.isIsotone, hup.periodic, ?_⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense
    {v : Fin (d + 1) → ℝ | Causal (split v)}
  have hall : ∀ᵐ x, ∀ v ∈ D, x ∈ openSlab d →
      ∀ l, Tendsto (fun n => grad (a n) x) atTop (𝓝 l) → pair l (split v.1) ≤
        pair (grad u x) (split v.1) := (ae_ball_iff hDc).2 fun v _ => hder v.1 v.2
  filter_upwards [ae_box (hall.mono fun x hx _ => hx), hp] with x hx hpx
  refine causal_of_pair_nonneg fun Y hY => ?_
  have hsub : ∀ Z, pair (grad u x - p x) Z = pair (grad u x) Z - pair (p x) Z := fun Z => by
    simp only [pair, Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring
  have hcl : IsClosed {v : {v : Fin (d + 1) → ℝ | Causal (split v)} |
      pair (p x) (split v.1) ≤ pair (grad u x) (split v.1)} := by
    have : ∀ l : ℝ × EuclideanSpace ℝ (Fin d), Continuous
        fun v : {v : Fin (d + 1) → ℝ | Causal (split v)} => pair l (split v.1) := fun l => by
      have h1 : Continuous fun v : {v : Fin (d + 1) → ℝ | Causal (split v)} => split v.1 :=
        continuous_split.comp continuous_subtype_val
      unfold pair
      exact (continuous_const.mul (continuous_fst.comp h1)).add
        (continuous_const.inner (continuous_snd.comp h1))
    exact isClosed_le (this _) (this _)
  have h2 := hcl.closure_subset_iff.2 (fun v hvD => hx.2 v hvD hx.1 _ hpx)
    (hDd ⟨unsplit Y, by simpa [split_unsplit] using hY⟩)
  simp only [mem_ofPred_eq, split_unsplit] at h2
  rw [hsub]; linarith

/-- Components of an isotone function and of its differential, all non-negative. -/
noncomputable def comps (σ : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) :
    Option (Option (Fin d)) → ℝ
  | none => σ x
  | some none => (grad σ x).1
  | some (some i) => (grad σ x).1 + (grad σ x).2 i

lemma integral_affine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) {a b : ℝ} :
    ∫ x, (a * f x - b - 1 - g x) ∂μ = a * (∫ x, f x ∂μ) - b - 1 - ∫ x, g x ∂μ := by
  have h1 := hf.const_mul a
  have h2 : Integrable (fun x => a * f x - b) μ := h1.sub (integrable_const _)
  have h3 : Integrable (fun x => a * f x - b - 1) μ := h2.sub (integrable_const _)
  rw [integral_sub h3 hg, integral_sub h2 (integrable_const _), integral_sub h1 (integrable_const _),
    integral_const_mul]
  simp

lemma abs_comp_le (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |y i| ≤ ‖y‖ := by
  simpa using PiLp.norm_apply_le y i

section
variable {ρ : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
include hb

/-- **A maximizing sequence whose differentials converge almost everywhere.** -/
theorem exists_maximizing : ∃ (S : ℝ) (a : ℕ → (Fin (d + 1) → ℝ) → ℝ)
    (p : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)),
    (∀ σ, Adm ρ σ → val ρ σ ≤ S) ∧ (∀ n, Adm ρ (a n)) ∧ (∀ n : ℕ, S - 1 / ((n : ℝ) + 1) ≤ val ρ (a n)) ∧
    (∀ᵐ x ∂(mass ρ), ∃ l, Tendsto (fun n => a n x) atTop (𝓝 l)) ∧
    ∀ᵐ x ∂(mass ρ), Tendsto (fun n => grad (a n) x) atTop (𝓝 (p x)) := by
  have := hb.isProbabilityMeasure
  let R : Set ℝ := {r | ∃ σ, Adm ρ σ ∧ val ρ σ = r}
  have hRn : R.Nonempty := ⟨_, _, (adm_time hb).1, rfl⟩
  have hRb : BddAbove R := ⟨M, by rintro _ ⟨σ, h, rfl⟩; exact val_le hb h⟩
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
      obtain ⟨h1, h2, h3⟩ := adm_mid hb hσ.1 hτ.1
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
    have hm : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (grad (a n) x).1) (mass ρ) := fun n =>
      (continuous_fst.comp_aestronglyMeasurable (aesm_grad' ρ (a n))).aemeasurable.ennreal_ofReal
    have h1 : ∫⁻ x, liminf (fun n => ENNReal.ofReal (grad (a n) x).1) atTop ∂(mass ρ) ≤
        ENNReal.ofReal M := by
      refine (lintegral_liminf_le' hm).trans ?_
      calc _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal M) atTop :=
            liminf_le_liminf (Eventually.of_forall fun n =>
              lintegral_slope_mass hb (hA n).isotone (hA n).periodic)
        _ = _ := by simp
    filter_upwards [ae_lt_top' (AEMeasurable.liminf hm)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)] with x hx ht
    exact hx.ne (ENNReal.tendsto_ofReal_atTop.comp ht).liminf_eq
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
theorem limit_entropy {S : ℝ} {a : ℕ → (Fin (d + 1) → ℝ) → ℝ}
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
  -- Fatou for the slopes
  have hs : Integrable (fun x => (p x).1) (mass ρ) := by
    refine ⟨continuous_fst.comp_aestronglyMeasurable hpm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hcp.mono fun x hx => hx.fst_nonneg)]
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := M))
    calc _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (grad (a n) x).1) atTop ∂(mass ρ) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hp] with x hx
          exact (ENNReal.tendsto_ofReal ((continuous_fst.tendsto _).comp hx)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (grad (a n) x).1 ∂(mass ρ)) atTop :=
          lintegral_liminf_le' fun n => (continuous_fst.comp_aestronglyMeasurable
            (aesm_grad' ρ (a n))).aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal M) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n =>
            lintegral_slope_mass hb (hA n).isotone (hA n).periodic)
      _ = _ := by simp
  -- Fatou for the defects
  let G : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun ε z =>
    ε * z.1 - Real.log ε - 1 - 1 / 2 * Real.log (q z)
  have hG0 : ∀ {ε : ℝ}, 0 < ε → ∀ {z}, Timelike z → 0 ≤ G ε z := fun hε z hz => by
    have := half_log_q_le hz hε; simp only [G]; linarith
  have hGi : ∀ ε n, Integrable (fun x => G ε (grad (a n) x)) (mass ρ) := fun ε n =>
    ((((integrable_slope hb (hA n).isotone (hA n).periodic).const_mul ε).sub
      (integrable_const _)).sub (integrable_const _)).sub (hA n).integrable
  have hGv : ∀ {ε : ℝ}, 0 < ε → ∀ n, ∫ x, G ε (grad (a n) x) ∂(mass ρ) ≤
      ε * M - Real.log ε - 1 - S + 1 / ((n : ℝ) + 1) := fun {ε} hε n => by
    have h1 := (integrable_slope hb (hA n).isotone (hA n).periodic).const_mul ε
    simp only [G]
    rw [integral_affine (integrable_slope hb (hA n).isotone (hA n).periodic) (hA n).integrable]
    have h2 := mul_le_mul_of_nonneg_left (integral_slope_le hb (hA n).isotone (hA n).periodic) hε.le
    have h3 := hval n
    unfold val at h3
    linarith
  have hfat : ∀ {ε : ℝ}, 0 < ε → ∫⁻ x, liminf (fun n => ENNReal.ofReal (G ε (grad (a n) x))) atTop
      ∂(mass ρ) ≤ ENNReal.ofReal (ε * M - Real.log ε - 1 - S) := fun {ε} hε => by
    calc _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (G ε (grad (a n) x)) ∂(mass ρ)) atTop :=
          lintegral_liminf_le' fun n => (hGi ε n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n : ℕ => ENNReal.ofReal
            (ε * M - Real.log ε - 1 - S + 1 / ((n : ℝ) + 1))) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hGi ε n)
            ((hA n).timelike.mono fun x hx => hG0 hε hx)]
          exact ENNReal.ofReal_le_ofReal (hGv hε n)
      _ = _ := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add
            (ε * M - Real.log ε - 1 - S)
          rw [add_zero] at this
          exact (ENNReal.tendsto_ofReal this).liminf_eq
  have hqc : ∀ x, Tendsto (fun n => grad (a n) x) atTop (𝓝 (p x)) →
      Tendsto (fun n => q (grad (a n) x)) atTop (𝓝 (q (p x))) := fun x hx =>
    (continuous_q.tendsto _).comp hx
  have hpT : ∀ᵐ x ∂(mass ρ), Timelike (p x) := by
    have hm : AEMeasurable (fun x => liminf (fun n => ENNReal.ofReal (G 1 (grad (a n) x))) atTop)
        (mass ρ) := AEMeasurable.liminf fun n =>
          (hGi 1 n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    filter_upwards [ae_lt_top' hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfat one_pos)), hp,
      hcp, hT] with x h1 h2 h3 h4
    refine h3.timelike_iff.2 (h3.q_nonneg.lt_of_ne fun h0 => ?_)
    have h5 : Tendsto (fun n => G 1 (grad (a n) x)) atTop atTop := by
      have h6 : Tendsto (fun n => Real.log (q (grad (a n) x))) atTop atBot := by
        refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · rw [h0]; exact hqc x h2
        · exact Eventually.of_forall fun n => (h4 n).q_pos
      have h7 : Tendsto (fun n => -(1 / 2 * Real.log (q (grad (a n) x)))) atTop atTop :=
        tendsto_neg_atBot_atTop.comp (h6.const_mul_atBot (by norm_num))
      have h8 : Tendsto (fun n => 1 * (grad (a n) x).1 - Real.log 1 - 1) atTop
          (𝓝 (1 * (p x).1 - Real.log 1 - 1)) :=
        (((((continuous_fst.tendsto _).comp h2).const_mul 1).sub_const _).sub_const _)
      exact (h8.add_atTop h7).congr fun n => by simp only [G]; ring
    exact h1.ne (ENNReal.tendsto_ofReal_atTop.comp h5).liminf_eq
  have hGp : ∀ {ε : ℝ}, 0 < ε → ∫⁻ x, ENNReal.ofReal (G ε (p x)) ∂(mass ρ) ≤
      ENNReal.ofReal (ε * M - Real.log ε - 1 - S) := fun {ε} hε => by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hfat hε)
    filter_upwards [hp, hpT] with x h1 h2
    refine (ENNReal.tendsto_ofReal ?_).liminf_eq.symm
    exact ((((((continuous_fst.tendsto _).comp h1).const_mul ε).sub_const _).sub_const _)).sub
      (((Real.continuousAt_log h2.q_pos.ne').tendsto.comp (hqc x h1)).const_mul _)
  have hLm : AEStronglyMeasurable (fun x => 1 / 2 * Real.log (q (p x))) (mass ρ) :=
    (aem_logq hpm).aestronglyMeasurable
  have hsi : ∀ ε : ℝ, Integrable (fun x => ε * (p x).1 - Real.log ε - 1) (mass ρ) := fun ε =>
    ((hs.const_mul ε).sub (integrable_const _)).sub (integrable_const _)
  have hGp0 : ∀ {ε : ℝ}, 0 < ε → 0 ≤ᵐ[mass ρ] fun x => G ε (p x) := fun hε =>
    hpT.mono fun x hx => hG0 hε hx
  have hGpi : ∀ {ε : ℝ}, 0 < ε → Integrable (fun x => G ε (p x)) (mass ρ) := fun {ε} hε => by
    refine ⟨(hsi ε).aestronglyMeasurable.sub hLm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hGp0 hε)]
    exact (hGp hε).trans_lt ENNReal.ofReal_lt_top
  have hLi : Integrable (fun x => 1 / 2 * Real.log (q (p x))) (mass ρ) :=
    ((hsi 1).sub (hGpi one_pos)).congr (ae_of_all _ fun x => by simp only [G, Pi.sub_apply]; ring)
  refine ⟨hpT, hLi, ?_⟩
  -- let `ε` tend to zero
  have key : ∀ {ε : ℝ}, 0 < ε → S - ε * M ≤ ∫ x, 1 / 2 * Real.log (q (p x)) ∂(mass ρ) := by
    intro ε hε
    have hnn : 0 ≤ ε * M - Real.log ε - 1 - S := by
      have h2 : ∀ n : ℕ, 0 ≤ ε * M - Real.log ε - 1 - S + 1 / ((n : ℝ) + 1) := fun n =>
        (integral_nonneg_of_ae ((hA n).timelike.mono fun x hx => hG0 hε hx)).trans (hGv hε n)
      have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add
            (ε * M - Real.log ε - 1 - S)
      have h4 := ge_of_tendsto' h3 h2
      linarith
    have h1 : ∫ x, G ε (p x) ∂(mass ρ) ≤ ε * M - Real.log ε - 1 - S := by
      rw [integral_eq_lintegral_of_nonneg_ae (hGp0 hε) (hGpi hε).aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hGp hε)).trans_eq (ENNReal.toReal_ofReal hnn)
    simp only [G] at h1
    rw [integral_affine hs hLi] at h1
    have h2 : 0 ≤ ∫ x, (p x).1 ∂(mass ρ) :=
      integral_nonneg_of_ae (hcp.mono fun x hx => hx.fst_nonneg)
    have h3 := mul_nonneg hε.le h2
    linarith
  have h1 : Tendsto (fun ε : ℝ => S - ε * M) (𝓝[>] 0) (𝓝 S) := by
    have : Tendsto (fun ε : ℝ => S - ε * M) (𝓝 0) (𝓝 (S - 0 * M)) :=
      (Continuous.tendsto (by fun_prop) 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun ε hε => key hε)

/-- **Existence of a maximizer** (Theorem 2.9, first part, on the flat slab): for a density between
two positive bounds, the entropy has a maximum among all isotone periodic functions. -/
theorem exists_isMaximizer : ∃ u, IsMaximizer ρ u := by
  obtain ⟨S, a, p, hS, hA, hval, hv, hp⟩ := exists_maximizing hb
  obtain ⟨h1, h2, h3⟩ := limit_entropy hb hA hval hp
  obtain ⟨u, hu, hup, hc⟩ := exists_limit (fun n => (hA n).isotone) (fun n => (hA n).periodic)
    (hb.ae_of_mass hv) (hb.ae_of_mass hp)
  have hm : ∀ᵐ x ∂(mass ρ), Timelike (grad u x) ∧
      1 / 2 * Real.log (q (p x)) ≤ 1 / 2 * Real.log (q (grad u x)) := by
    filter_upwards [h1, mass_ae hc] with x hx hx' using half_log_q_mono hx hx'
  have hi : Integrable (fun x => 1 / 2 * Real.log (q (grad u x))) (mass ρ) := by
    refine (h2.norm.add (integrable_slope hb hu hup)).mono'
      (aem_logq (aesm_grad' ρ u)).aestronglyMeasurable ?_
    filter_upwards [hm] with x hx
    have h4 := half_log_q_le hx.1 one_pos
    simp only [Real.log_one, one_mul] at h4
    have h5 := hx.1.fst_pos
    have h6 := neg_abs_le (1 / 2 * Real.log (q (p x)))
    have h7 := abs_nonneg (1 / 2 * Real.log (q (p x)))
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> linarith [hx.2]
  have hAu : Adm ρ u := ⟨hu, hup, hm.mono fun x hx => hx.1, hi⟩
  have hSu : S ≤ val ρ u := h3.trans (integral_mono_ae h2 hi (hm.mono fun x hx => hx.2))
  refine ⟨u, hu, hup, fun σ hσ hσ' => ?_⟩
  by_cases hbot : entropy (mass ρ) (grad σ) = ⊥
  · rw [hbot]; exact bot_le
  · obtain ⟨h4, h5⟩ := of_entropy_ne_bot (aesm_grad' ρ σ) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (lintegral_F_pos_le hb hσ hσ')) hbot
    have hAσ : Adm ρ σ := ⟨hσ, hσ', h4, h5⟩
    rw [hAσ.entropy_eq, hAu.entropy_eq, EReal.coe_le_coe_iff]
    exact (hS σ hAσ).trans hSu

/-- **Uniqueness of the maximizer** (Theorem 2.9, second part, on the flat slab): two maximizers are
equal almost everywhere, and so are their differentials. -/
theorem IsMaximizer.unique {u v : (Fin (d + 1) → ℝ) → ℝ} (hu : IsMaximizer ρ u)
    (hv : IsMaximizer ρ v) : v =ᵐ[volume.restrict (box d)] u ∧
      grad v =ᵐ[volume.restrict (box d)] grad u := by
  have := hb.isProbabilityMeasure
  have hcu := isCritical_of_maximizer hb hu
  have hcv := isCritical_of_maximizer hb hv
  have hg : grad v =ᵐ[volume.restrict (box d)] grad u := hb.ae_of_mass
    ((calibration (aesm_grad' ρ u) (aesm_grad' ρ v) (hu.timelike hb).1 (hu.timelike hb).2
      (causal_grad_ae hv.isotone) (hcu.firstVar_le v hv.isotone hv.periodic)).2.1
      (le_antisymm (hu.entropy_le v hv.isotone hv.periodic) (hv.entropy_le u hu.isotone hu.periodic)))
  refine ⟨?_, hg⟩
  have hg' : ∀ᵐ x, x ∈ openSlab d → grad v x = grad u x :=
    ae_slab_of_box hg fun x hx k h => by
      rwa [grad_periodic hv.periodic (openSlab_subset hx),
        grad_periodic hu.periodic (openSlab_subset hx)] at h
  have hfib : ∀ᵐ y : Fin d → ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, v (pt t y) = u (pt t y) := by
    filter_upwards [fiber_formula_ae hb hcu, fiber_formula_ae hb hcv, ae_fiber_of_ae hg']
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

/-- **Two density bounds give a Sobolev maximizer** (Theorem 8.2, flat slab `[0, 1] × ℝ ^ d / ℤ ^ d`,
every `d`), complete statement. Let `ρ` be a measurable density of integral one with
`0 < m ≤ ρ ≤ M` almost everywhere. The entropy has a maximizer `u` among all isotone periodic
functions with values in `[0, 1]`; it is unique up to a negligible set; it is differentiable almost
everywhere with timelike differential; it belongs to `W^{1, 1 + e}` for `0 < e ≤ 1 / (3 √(M / m))`,
with a bound that depends on `e` only; its pointwise differential is its weak differential; it is
absolutely continuous on almost every vertical line, with traces `0` and `1`. No other hypothesis is
made. -/
theorem two_bounds_sobolev_maximizer : ∃ u : (Fin (d + 1) → ℝ) → ℝ, IsMaximizer ρ u ∧
    (∀ v, IsMaximizer ρ v → v =ᵐ[volume.restrict (box d)] u) ∧
    (∀ᵐ x ∂(volume.restrict (box d)), DifferentiableAt ℝ u x ∧ ‖(grad u x).2‖ < (grad u x).1) ∧
    (∀ e : ℝ, 0 < e → e ≤ 1 / (3 * √(M / m)) →
      IntegrableOn (fun x => (grad u x).1 ^ (1 + e)) (box d) ∧
      ∫ x in box d, (grad u x).1 ^ (1 + e) ≤ 11 * 100 ^ e) ∧
    HasWeakGrad u ∧ IsAbsContOnLines u := by
  obtain ⟨u, hu⟩ := exists_isMaximizer hb
  have h0 : 0 < 1 / (3 * √(M / m)) := by
    have : 0 < M / m := div_pos (hb.pos.trans_le hb.le) hb.pos
    positivity
  obtain ⟨h1, -, -, h2, h3⟩ := sobolev_maximizer hb hu h0 le_rfl
  exact ⟨u, hu, fun v hv => (hu.unique hb hv).1, h1, fun e he0 he =>
    ⟨(sobolev_maximizer hb hu he0 he).2.1, (sobolev_maximizer hb hu he0 he).2.2.1⟩, h2, h3⟩

end

end EntropicTime.Sobolev
