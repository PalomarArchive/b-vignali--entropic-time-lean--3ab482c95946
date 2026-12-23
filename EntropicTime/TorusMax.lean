module

public import Mathlib
public import EntropicTime.TorusBasic

/-!
# Products with a flat torus: the entropic time

Let `μ` be a finite measure on the slab `[0, 1] × ℝ ^ d` and let `u` maximize the entropy `∫ F(dσ) dμ` among
the isotone functions of a class `C`. Then `u ∘ base` maximizes the entropy of the product of `μ` by the flat
torus of volume one, among all the isotone functions whose slices are in `C`, and it is the only maximizer if
`u` is. The proof uses neither currents nor trajectories: for an isotone `σ` on the product, every slice is a
competitor for `u`, and `F(dσ) ≤ F(d(slice))`, since the derivatives along the torus only decrease `q`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.Torus
open EntropicTime.Sobolev EntropicTime.Complement

variable {d k : ℕ}

/-- Comparison of two differences in `[-∞, ∞]`. -/
lemma sub_le_sub_iff {P N a b : ℝ≥0∞} (hN : N ≠ ⊤) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    ((P : EReal) - (N : EReal) ≤ (a : EReal) - (b : EReal) ↔ P + b ≤ a + N) ∧
      ((P : EReal) - (N : EReal) = (a : EReal) - (b : EReal) ↔ P + b = a + N) := by
  lift N to NNReal using hN
  lift a to NNReal using ha
  lift b to NNReal using hb
  induction P using ENNReal.recTopCoe with
  | top =>
    have h1 : ((⊤ : ℝ≥0∞) : EReal) - ((N : ℝ≥0∞) : EReal) = ⊤ := by
      show (⊤ : EReal) - (((N : ℝ) : ℝ) : EReal) = ⊤
      exact EReal.top_sub_coe _
    have h2 : ((a : ℝ≥0∞) : EReal) - ((b : ℝ≥0∞) : EReal) = (((a : ℝ) - b : ℝ) : EReal) := by
      rw [EReal.coe_sub]; rfl
    rw [h1, h2, top_add]
    constructor
    · simp only [top_le_iff, EReal.coe_ne_top, false_iff]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩
    · constructor
      · intro h; exact absurd h.symm (EReal.coe_ne_top _)
      · intro h; exact absurd h.symm (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩)
  | coe P =>
    have h1 : ∀ x y : NNReal, ((x : ℝ≥0∞) : EReal) - ((y : ℝ≥0∞) : EReal) = (((x : ℝ) - y : ℝ) : EReal) :=
      fun x y => by rw [EReal.coe_sub]; rfl
    rw [h1, h1, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff, ← ENNReal.coe_add, ← ENNReal.coe_add,
      ENNReal.coe_le_coe, ENNReal.coe_inj, ← NNReal.coe_le_coe, ← NNReal.coe_inj]
    push_cast
    constructor <;> constructor <;> intro h <;> linarith

/-- The average of the slice inequalities, and its case of equality. -/
lemma average_aux {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {P N : Ω → ℝ≥0∞}
    {P₀ N₀ a b : ℝ≥0∞} (mN : AEMeasurable N ν) (ha : a ≠ ⊤) (hN : N₀ ≠ ⊤) (hP : P₀ ≤ ∫⁻ y, P y ∂ν)
    (hN' : ∫⁻ y, N y ∂ν ≤ N₀) (hle : ∀ᵐ y ∂ν, P y + b ≤ a + N y) :
    P₀ + b ≤ a + N₀ ∧ (P₀ + b = a + N₀ → ∀ᵐ y ∂ν, P y + b = a + N y) := by
  have i1 : ∫⁻ y, (P y + b) ∂ν = ∫⁻ y, P y ∂ν + b := by
    rw [lintegral_add_right _ measurable_const]; simp
  have i2 : ∫⁻ y, (a + N y) ∂ν = a + ∫⁻ y, N y ∂ν := by
    rw [lintegral_add_left measurable_const]; simp
  have hmid := lintegral_mono_ae hle
  rw [i1, i2] at hmid
  have s1 : P₀ + b ≤ ∫⁻ y, P y ∂ν + b := by gcongr
  have s2 : a + ∫⁻ y, N y ∂ν ≤ a + N₀ := by gcongr
  refine ⟨s1.trans (hmid.trans s2), fun h1 => ?_⟩
  refine ae_eq_of_ae_le_of_lintegral_le hle ?_ (mN.const_add a) ?_
  · rw [i1]; exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hN⟩) (hmid.trans s2)
  · rw [i1, i2]; exact s2.trans (h1.symm.le.trans s1)

section
variable {μ : Measure (Fin (d + 1) → ℝ)} [SFinite μ] (hμ : μ ≪ volume.restrict (openSlab d))
include hμ

/-- The entropy of a lift is the entropy of the function. -/
lemma entropy_lift (u : (Fin (d + 1) → ℝ) → ℝ) :
    entropy (prodT k μ) (grad fun z => u (base z)) = entropy μ (grad u) := by
  have h1 : ∀ᵐ z ∂(prodT k μ), F (grad (fun z => u (base z)) z) = F (grad u (base z)) := by
    filter_upwards [(prodT_ac (k := k) hμ).ae_le (ae_restrict_mem measurableSet_openSlab)] with z hz
    rw [grad_lift u (openSlab_subset hz), F_incl]
  have hm := aem_F (aesm_grad_ac hμ u)
  have hp := measurePreserving_base (k := k) μ
  have h2 : ∀ f : (Fin (d + 1) → ℝ) → ℝ≥0∞, AEMeasurable f μ →
      ∫⁻ z, f (base z) ∂(prodT k μ) = ∫⁻ x, f x ∂μ := fun f hf => by
    rw [← hp.map_eq] at hf
    rw [← lintegral_map' hf hp.measurable.aemeasurable, hp.map_eq]
  rw [entropy, entropy, eintegral, eintegral, ← h2 _ hm.ereal_toENNReal, ← h2 (fun x => (-F (grad u x)).toENNReal) hm.neg.ereal_toENNReal,
    lintegral_congr_ae (h1.mono fun z hz => congrArg EReal.toENNReal hz),
    lintegral_congr_ae (h1.mono fun z hz => congrArg (fun a => (-a).toENNReal) hz)]

/-- For almost every `y`, the differential of the slice at `y` is the restriction of the differential. -/
lemma ae_grad_slice {σ : (Fin (d + k + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) : ∀ᵐ y ∂(cube k),
    grad (fun x => σ (join x y)) =ᵐ[μ] fun x => proj (grad σ (join x y)) := by
  refine ae_prodT (P := fun z => grad (fun x => σ (join x (fib z))) (base z) = proj (grad σ z)) ?_ |>.mono
    fun y hy => hy.mono fun x hx => by simpa using hx
  filter_upwards [(prodT_ac (k := k) hμ).ae_le (ae_restrict_mem measurableSet_openSlab),
    (prodT_ac (k := k) hμ).ae_le (ae_restrict_of_ae (ae_differentiableAt_of_isotone hσ))] with z hz hd
  have h := (hd hz).differentiableWithinAt (s := slab (d + k))
  have := grad_slice (x := base z) (y := fib z) (mem_slab.2 (openSlab_subset hz)) (by rwa [join_base_fib])
  rwa [join_base_fib] at this

set_option maxHeartbeats 400000 in
/-- **The slice inequality.** If every slice of the isotone function `σ` has an entropy at most `E = a - b`,
then so does `σ` on the product; in case of equality almost every slice has the entropy `E`. -/
theorem entropy_le_of_slices {u : (Fin (d + 1) → ℝ) → ℝ} (hE : ∃ E : ℝ, entropy μ (grad u) = (E : EReal))
    {σ : (Fin (d + k + 1) → ℝ) → ℝ} (hσ : IsIsotone σ)
    (h : ∀ y, entropy μ (grad fun x => σ (join x y)) ≤ entropy μ (grad u)) :
    entropy (prodT k μ) (grad σ) ≤ entropy μ (grad u) ∧
      (entropy (prodT k μ) (grad σ) = entropy μ (grad u) →
        ∀ᵐ y ∂(cube k), entropy μ (grad fun x => σ (join x y)) = entropy μ (grad u)) := by
  obtain ⟨E, hE⟩ := hE
  have hmσ : AEMeasurable (fun z => F (grad σ z)) (prodT k μ) := aem_F (aesm_grad_ac (prodT_ac hμ) σ)
  have hmp : AEMeasurable (fun z => F (proj (grad σ z))) (prodT k μ) :=
    aem_F (continuous_proj.comp_aestronglyMeasurable (aesm_grad_ac (prodT_ac hμ) σ))
  -- the entropy of `u` is a difference of two finite numbers
  set a := ∫⁻ x, (F (grad u x)).toENNReal ∂μ with ha
  set b := ∫⁻ x, (-F (grad u x)).toENNReal ∂μ with hb
  have hab : entropy μ (grad u) = (a : EReal) - (b : EReal) := rfl
  have hbt : b ≠ ⊤ := fun hc => by rw [hab, hc] at hE; simp at hE
  have hat : a ≠ ⊤ := fun hc => by
    rw [hab, hc, ← ENNReal.coe_toNNReal hbt] at hE
    exact EReal.coe_ne_top E (hE.symm.trans (EReal.top_sub_coe _))
  set P := ∫⁻ z, (F (grad σ z)).toENNReal ∂(prodT k μ) with hP
  set N := ∫⁻ z, (-F (grad σ z)).toENNReal ∂(prodT k μ) with hN
  have hPN : entropy (prodT k μ) (grad σ) = (P : EReal) - (N : EReal) := rfl
  by_cases hNt : N = ⊤
  · have : entropy (prodT k μ) (grad σ) = ⊥ := by rw [hPN, hNt]; simp
    rw [this, hE]
    exact ⟨bot_le, fun hc => absurd hc.symm (EReal.coe_ne_bot _)⟩
  let P' : (Fin k → ℝ) → ℝ≥0∞ := fun y => ∫⁻ x, (F (proj (grad σ (join x y)))).toENNReal ∂μ
  let N' : (Fin k → ℝ) → ℝ≥0∞ := fun y => ∫⁻ x, (-F (proj (grad σ (join x y)))).toENNReal ∂μ
  have hP' : ∫⁻ z, (F (proj (grad σ z))).toENNReal ∂(prodT k μ) = ∫⁻ y, P' y ∂(cube k) :=
    lintegral_prodT hmp.ereal_toENNReal
  have hN' : ∫⁻ z, (-F (proj (grad σ z))).toENNReal ∂(prodT k μ) = ∫⁻ y, N' y ∂(cube k) :=
    lintegral_prodT hmp.neg.ereal_toENNReal
  have hPle : P ≤ ∫⁻ y, P' y ∂(cube k) := by
    rw [← hP']; exact lintegral_mono fun z => EReal.toENNReal_le_toENNReal (F_le_F_proj _)
  have hNle : ∫⁻ y, N' y ∂(cube k) ≤ N := by
    rw [← hN']; exact lintegral_mono fun z =>
      EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (F_le_F_proj _))
  have hent : ∀ᵐ y ∂(cube k), entropy μ (grad fun x => σ (join x y)) = (P' y : EReal) - (N' y : EReal) := by
    filter_upwards [ae_grad_slice hμ hσ] with y hy
    rw [entropy_congr hy]; rfl
  have hswap : ∀ {f : (Fin (d + k + 1) → ℝ) → ℝ≥0∞}, AEMeasurable f (prodT k μ) →
      AEMeasurable (fun y => ∫⁻ x, f (join x y) ∂μ) (cube k) := fun {f} hf => by
    have h1 : AEMeasurable (fun p : (Fin (d + 1) → ℝ) × (Fin k → ℝ) => f (join p.1 p.2)) (μ.prod (cube k)) :=
      hf.comp_measurable measurable_join
    exact h1.prod_swap.lintegral_prod_right'
  have mP' : AEMeasurable P' (cube k) := hswap hmp.ereal_toENNReal
  have mN' : AEMeasurable N' (cube k) := hswap hmp.neg.ereal_toENNReal
  have hNae : ∀ᵐ y ∂(cube k), N' y < ⊤ := ae_lt_top' mN' (ne_top_of_le_ne_top hNt hNle)
  have hle : ∀ᵐ y ∂(cube k), P' y + b ≤ a + N' y := by
    filter_upwards [hent, hNae] with y h1 h2
    have h3 := h y
    rw [h1, hab] at h3
    exact (sub_le_sub_iff h2.ne hat hbt).1.1 h3
  obtain ⟨e1, e2⟩ := average_aux mN' hat hNt hPle hNle hle
  rw [hPN, hab]
  refine ⟨(sub_le_sub_iff hNt hat hbt).1.2 e1, fun heq => ?_⟩
  filter_upwards [hent, hNae, e2 ((sub_le_sub_iff hNt hat hbt).2.1 heq)] with y h5 h6 h7
  rw [h5]
  exact (sub_le_sub_iff h6.ne hat hbt).2.2 h7

end

/-! ### From almost every slice to every slice -/

/-- A set of full measure in the unit cube is dense in the closed cube. -/
lemma exists_near {G : (Fin k → ℝ) → Prop} (hG : ∀ᵐ y ∂(cube k), G y) {y : Fin k → ℝ}
    (hy : y ∈ Icc (0 : Fin k → ℝ) 1) {r : ℝ} (hr : 0 < r) : ∃ y', G y' ∧ ‖y - y'‖ ≤ r := by
  set O : Set (Fin k → ℝ) := Set.pi univ fun _ => Ioo (0 : ℝ) 1 with hO
  have hOo : IsOpen O := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hOs : O ⊆ Icc 0 1 := fun z hz => ⟨fun i => (hz i (mem_univ i)).1.le, fun i => (hz i (mem_univ i)).2.le⟩
  have hyc : y ∈ closure O := by
    rw [hO, closure_pi_set]
    intro i _
    rw [closure_Ioo zero_ne_one]
    exact ⟨hy.1 i, hy.2 i⟩
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hyc _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hpos : 0 < volume (Metric.ball y r ∩ O) :=
    (Metric.isOpen_ball.inter hOo).measure_pos volume ⟨w, hw1, hw2⟩
  have hG' := (ae_restrict_iff' measurableSet_Icc).1 hG
  obtain ⟨y', hy1, hy2⟩ : ∃ y' ∈ Metric.ball y r ∩ O, y' ∈ Icc (0 : Fin k → ℝ) 1 → G y' := by
    by_contra hc
    push Not at hc
    refine hpos.ne' (measure_mono_null (fun z hz => ?_) hG')
    have := hc z hz
    simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp]
    exact this
  refine ⟨y', hy2 (hOs hy1.2), ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact (Metric.mem_ball.1 hy1.1).le

/-- `S` is stable by small translations in time, inside the slab. -/
def TimeOpen (S : Set (Fin (d + 1) → ℝ)) : Prop :=
  ∀ x ∈ S, (x 0 < 1 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + ε • e₀ d ∈ S) ∧
    (0 < x 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), x - ε • e₀ d ∈ S)

/-- If almost every slice of the isotone function `σ` is equal to `u` on `S`, then every slice is. -/
theorem slices_eq {S : Set (Fin (d + 1) → ℝ)} (hS : S ⊆ slab d) (hSt : TimeOpen S)
    {u : (Fin (d + 1) → ℝ) → ℝ} (huc : ContinuousOn u S) (h0 : ∀ x, x 0 = 0 → u x = 0)
    (h1 : ∀ x, x 0 = 1 → u x = 1) {σ : (Fin (d + k + 1) → ℝ) → ℝ} (hσ : IsIsotone σ)
    (h : ∀ᵐ y ∂(cube k), ∀ x ∈ S, σ (join x y) = u x) {x : Fin (d + 1) → ℝ} (hx : x ∈ S) {y : Fin k → ℝ}
    (hy : y ∈ Icc (0 : Fin k → ℝ) 1) : σ (join x y) = u x := by
  have hxs := hS hx
  have hzs : (join x y : Fin (d + k + 1) → ℝ) ∈ slab (d + k) := join_mem_slab.2 hxs
  have hj : ∀ (ε : ℝ) (y' : Fin k → ℝ), (join (x + ε • e₀ d) y' : Fin (d + k + 1) → ℝ) =
      join x y' + ε • e₀ (d + k) := fun ε y' => by
    have he : (e₀ (d + k) : Fin (d + k + 1) → ℝ) = join (e₀ d) 0 := by
      rw [ext_iff_base_fib, base_join, fib_join]
      constructor
      · ext i; refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · have : Fin.castLE (by omega) i.succ ≠ (0 : Fin (d + k + 1)) := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [base, e₀, Pi.single_apply, this]
      · ext j
        have : (⟨d + 1 + j, by omega⟩ : Fin (d + k + 1)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [fib, e₀, Pi.single_apply, this]
    rw [he, ← join_smul, ← join_add]; simp
  have hj' : ∀ (ε : ℝ) (y' : Fin k → ℝ), (join (x - ε • e₀ d) y' : Fin (d + k + 1) → ℝ) =
      join x y' - ε • e₀ (d + k) := fun ε y' => by
    have := hj (-ε) y'
    rwa [neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have hD : (0 : ℝ) < (d + k : ℕ) + 1 := by positivity
  have hball : ∀ ε : ℝ, 0 < ε → ∃ y', (∀ x ∈ S, σ (join x y') = u x) ∧
      CausalLE (join x y : Fin (d + k + 1) → ℝ) (join (x + ε • e₀ d) y') ∧
      CausalLE (join (x - ε • e₀ d) y') (join x y : Fin (d + k + 1) → ℝ) := fun ε hε => by
    obtain ⟨y', hy1, hy2⟩ := exists_near h hy (div_pos hε hD)
    have h3 : ‖(join x y - join x y' : Fin (d + k + 1) → ℝ)‖ ≤ ε / ((d + k : ℕ) + 1) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      by_cases hi : (i : ℕ) < d + 1
      · simp only [Pi.sub_apply, join, hi, dite_true, sub_self, norm_zero]; positivity
      · simp only [Pi.sub_apply, join, hi, dite_false]
        exact (norm_le_pi_norm (y - y') _).trans hy2
    obtain ⟨h4, h5⟩ := causalLE_ball h3
    rw [mul_div_cancel₀ _ hD.ne'] at h4 h5
    exact ⟨y', hy1, by rwa [hj], by rwa [hj']⟩
  have hcont : ∀ s : ℝ, Tendsto (fun ε : ℝ => x + (s * ε) • e₀ d) (𝓝[>] 0) (𝓝 x) := fun s => by
    have : Continuous fun ε : ℝ => x + (s * ε) • e₀ d := by fun_prop
    have h3 := this.tendsto 0
    simp only [mul_zero, zero_smul, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine le_antisymm ?_ ?_
  · rcases hxs.2.eq_or_lt with ht | ht
    · rw [h1 x ht]; exact (hσ.mem_Icc _ hzs).2
    · have h3 := (hSt x hx).1 ht
      have h4 : Tendsto (fun ε : ℝ => u (x + ε • e₀ d)) (𝓝[>] 0) (𝓝 (u x)) := by
        refine (huc x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, h3⟩)
        simpa using hcont 1
      refine ge_of_tendsto h4 ?_
      filter_upwards [h3, self_mem_nhdsWithin] with ε h5 h6
      obtain ⟨y', h7, h8, -⟩ := hball ε h6
      rw [← h7 _ h5]
      exact hσ.isotone _ hzs _ (join_mem_slab.2 (hS h5)) h8
  · rcases hxs.1.eq_or_lt with ht | ht
    · rw [h0 x ht.symm]; exact (hσ.mem_Icc _ hzs).1
    · have h3 := (hSt x hx).2 ht
      have h4 : Tendsto (fun ε : ℝ => u (x - ε • e₀ d)) (𝓝[>] 0) (𝓝 (u x)) := by
        refine (huc x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, h3⟩)
        simpa [sub_eq_add_neg] using hcont (-1)
      refine le_of_tendsto h4 ?_
      filter_upwards [h3, self_mem_nhdsWithin] with ε h5 h6
      obtain ⟨y', h7, -, h8⟩ := hball ε h6
      rw [← h7 _ h5]
      exact hσ.isotone _ (join_mem_slab.2 (hS h5)) _ hzs h8

/-- **The entropic time of a product by a flat torus** (the statement used in the article for all the products
by `𝕋 ^ (D - 2)`). Let `μ` be a measure on the slab `[0, 1] × ℝ ^ d`, absolutely continuous, and let `u` be an
isotone function of finite entropy, continuous on `S`, equal to `0` and `1` on the faces. Assume that `u`
maximizes the entropy among the isotone functions of the class `C` (for instance the periodic ones, or all of
them) and that the maximizers in this class are the functions equal to `u` on `S`. Then `u ∘ base` maximizes the
entropy for the product of `μ` by the torus `ℝ ^ k / ℤ ^ k`, among **all** the isotone functions `σ` whose slices
are in `C`; and the maximizers are the functions equal to `u ∘ base` over `S`.

No current and no trajectory is involved, so that the statement applies to every maximizer, whatever the way the
maximality has been proved (calibration by trajectories `IsFoliated`, by a current `IsCurrent`, or other). -/
theorem maximal_lift {μ : Measure (Fin (d + 1) → ℝ)} [SFinite μ] (hμ : μ ≪ volume.restrict (openSlab d))
    {C : ((Fin (d + 1) → ℝ) → ℝ) → Prop} {S : Set (Fin (d + 1) → ℝ)} {u : (Fin (d + 1) → ℝ) → ℝ}
    (hE : ∃ E : ℝ, entropy μ (grad u) = (E : EReal))
    (hmax : ∀ σ, IsIsotone σ → C σ → entropy μ (grad σ) ≤ entropy μ (grad u) ∧
      (entropy μ (grad σ) = entropy μ (grad u) ↔ ∀ x ∈ S, σ x = u x))
    (hS : S ⊆ slab d) (hSt : TimeOpen S) (hSμ : ∀ᵐ x ∂μ, S ∈ 𝓝 x) (huc : ContinuousOn u S)
    (h0 : ∀ x, x 0 = 0 → u x = 0) (h1 : ∀ x, x 0 = 1 → u x = 1)
    {σ : (Fin (d + k + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) (hσC : ∀ y, C fun x => σ (join x y)) :
    entropy (prodT k μ) (grad σ) ≤ entropy (prodT k μ) (grad fun z => u (base z)) ∧
      (entropy (prodT k μ) (grad σ) = entropy (prodT k μ) (grad fun z => u (base z)) ↔
        ∀ z ∈ setT k S, σ z = u (base z)) := by
  have hs := fun y => hmax _ (IsIsotone.slice hσ y) (hσC y)
  obtain ⟨c1, c2⟩ := entropy_le_of_slices hμ hE hσ fun y => (hs y).1
  refine ⟨by rwa [entropy_lift hμ], fun h => ?_, fun h => ?_⟩
  · rw [entropy_lift hμ] at h
    rintro z ⟨hz1, hz2⟩
    have := slices_eq hS hSt huc h0 h1 hσ ((c2 h).mono fun y hy => (hs y).2.1 hy) hz1 hz2
    rwa [join_base_fib] at this
  · refine entropy_congr ?_
    have hO : ∀ᵐ y ∂(cube k), Icc (0 : Fin k → ℝ) 1 ∈ 𝓝 y := by
      have h2 : (Set.pi univ fun i => Ioo ((0 : Fin k → ℝ) i) ((1 : Fin k → ℝ) i)) =ᵐ[volume]
        Icc (0 : Fin k → ℝ) 1 := Measure.univ_pi_Ioo_ae_eq_Icc
      refine (ae_restrict_iff' measurableSet_Icc).2 (h2.mem_iff.mono fun y hy hy' => ?_)
      refine mem_of_superset ((isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).mem_nhds (hy.2 hy')) ?_
      exact fun z hz => ⟨fun i => (hz i (mem_univ i)).1.le, fun i => (hz i (mem_univ i)).2.le⟩
    have hO' : ∀ᵐ z ∂(prodT k μ), Icc (0 : Fin k → ℝ) 1 ∈ 𝓝 (fib z) := by
      rw [prodT, measurableEmbedding_join.ae_map_iff]
      simp only [fib_join]
      exact Measure.quasiMeasurePreserving_snd.ae hO
    filter_upwards [ae_prodT_base hSμ, hO',
      (prodT_ac (k := k) hμ).ae_le (ae_restrict_mem measurableSet_openSlab)] with z h2 h3 h4
    refine grad_congr h4 (Filter.EventuallyEq.fderiv_eq ?_)
    filter_upwards [continuous_base.continuousAt h2, continuous_fib.continuousAt h3] with w h5 h6
    exact h w ⟨h5, h6⟩

end EntropicTime.Torus
