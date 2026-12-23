module

public import Mathlib
public import EntropicTime.TorusMax
public import EntropicTime.Moments

/-!
# Products with a flat torus: weak differentials, divergent integrals, moments

The other properties of the examples are lifted to the product: weak differential, integrals that are infinite
near a point, integrals over the fundamental domain, exponential moments, and the maximality for the density
`ρ ∘ base` on the slab `[0, 1] × ℝ ^ (d + k) / ℤ ^ (d + k)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.Torus
open EntropicTime.Sobolev EntropicTime.Complement EntropicTime.Moments

variable {d k : ℕ}

/-! ### The fundamental domain -/

lemma measurePreserving_base_box :
    MeasurePreserving (base : (Fin (d + k + 1) → ℝ) → _) (volume.restrict (box (d + k)))
      (volume.restrict (box d)) := by
  rw [← setT_box, volume_setT]; exact measurePreserving_base _

/-- The integral of a lift over the fundamental domain. -/
lemma integral_lift_box {f : (Fin (d + 1) → ℝ) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (box d))) :
    ∫ z in box (d + k), f (base z) = ∫ x in box d, f x := by
  have h := measurePreserving_base_box (d := d) (k := k)
  rw [← h.map_eq] at hf
  rw [← integral_map h.measurable.aemeasurable hf, h.map_eq]

lemma integrableOn_lift_box {f : (Fin (d + 1) → ℝ) → ℝ} (hf : IntegrableOn f (box d)) :
    IntegrableOn (fun z : Fin (d + k + 1) → ℝ => f (base z)) (box (d + k)) :=
  (measurePreserving_base_box.integrable_comp hf.1).2 hf

lemma memLp_lift_box {f : (Fin (d + 1) → ℝ) → ℝ} {p : ℝ≥0∞} (hf : MemLp f p (volume.restrict (box d))) :
    MemLp (fun z : Fin (d + k + 1) → ℝ => f (base z)) p (volume.restrict (box (d + k))) :=
  hf.comp_measurePreserving measurePreserving_base_box

lemma ae_lift_box {P : (Fin (d + 1) → ℝ) → Prop} (h : ∀ᵐ x ∂(volume.restrict (box d)), P x) :
    ∀ᵐ z ∂(volume.restrict (box (d + k)) : Measure (Fin (d + k + 1) → ℝ)), P (base z) :=
  measurePreserving_base_box.quasiMeasurePreserving.ae h

lemma lintegral_lift_box {f : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (box d))) :
    ∫⁻ z in box (d + k), f (base z) = ∫⁻ x in box d, f x := by
  have h := measurePreserving_base_box (d := d) (k := k)
  rw [← h.map_eq] at hf
  rw [← lintegral_map' hf h.measurable.aemeasurable, h.map_eq]

lemma expMoment_lift {f : (Fin (d + 1) → ℝ) → ℝ} {α s M : ℝ} (hf : ExpMoment (volume.restrict (box d)) f α s M) :
    ExpMoment (volume.restrict (box (d + k))) (fun z : Fin (d + k + 1) → ℝ => f (base z)) α s M := by
  rcases hf with ⟨h0, h⟩ | ⟨h0, h1, h2⟩
  · exact Or.inl ⟨h0, ae_lift_box h⟩
  · refine Or.inr ⟨h0, integrableOn_lift_box (f := fun x => Real.exp (α * f x ^ (1 / s))) h1, ?_⟩
    rwa [integral_lift_box (f := fun x => Real.exp (α * f x ^ (1 / s))) h1.1]

lemma hasBounds_lift {ρ : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (h : HasBounds ρ m M) :
    HasBounds (fun z : Fin (d + k + 1) → ℝ => ρ (base z)) m M :=
  ⟨h.pos, h.aemeasurable.comp_quasiMeasurePreserving measurePreserving_base_box.quasiMeasurePreserving,
    ae_lift_box h.bounds, by rw [integral_lift_box h.aemeasurable.aestronglyMeasurable, h.integral_eq_one]⟩

lemma normGrad_lift (u : (Fin (d + 1) → ℝ) → ℝ) {z : Fin (d + k + 1) → ℝ} (hz : z ∈ slab (d + k)) :
    normGrad (fun z => u (base z)) z = normGrad u (base z) := by
  rw [normGrad, normGrad, grad_lift u hz, norm_incl_snd, incl_fst]

lemma norm_grad_lift (u : (Fin (d + 1) → ℝ) → ℝ) {z : Fin (d + k + 1) → ℝ} (hz : z ∈ slab (d + k)) :
    ‖grad (fun z => u (base z)) z‖ = ‖grad u (base z)‖ := by rw [grad_lift u hz, norm_incl]

/-! ### Integrals that are infinite near a point -/

/-- If the integral of `f` is infinite near `base z`, the integral of `f ∘ base` is infinite near `z`. -/
lemma lintegral_eq_top_lift {f : (Fin (d + 1) → ℝ) → ℝ≥0∞} {h : (Fin (d + k + 1) → ℝ) → ℝ≥0∞}
    (hh : ∀ z ∈ openSlab (d + k), h z = f (base z)) {z : Fin (d + k + 1) → ℝ} (hz : z ∈ openSlab (d + k))
    (H : ∀ V ∈ 𝓝 (base z), ∫⁻ x in V, f x = ⊤) {U : Set (Fin (d + k + 1) → ℝ)} (hU : U ∈ 𝓝 z) :
    ∫⁻ z in U, h z = ⊤ := by
  have h1 : U ∩ openSlab (d + k) ∈ 𝓝 (join (base z) (fib z)) := by
    rw [join_base_fib]; exact inter_mem hU (isOpen_openSlab.mem_nhds hz)
  have h2 := (continuous_join (d := d) (k := k)).continuousAt (x := (base z, fib z)) h1
  obtain ⟨V, W, hVo, hzV, hWo, hzW, hVW⟩ := mem_nhds_prod_iff'.1 h2
  have hW : volume W ≠ 0 := (hWo.measure_pos volume ⟨_, hzW⟩).ne'
  obtain ⟨g, hg, hgf, hgV⟩ := exists_measurable_le_lintegral_eq (volume.restrict V) f
  rw [H V (hVo.mem_nhds hzV)] at hgV
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = (∫⁻ x in V, g x) * volume W := by rw [← hgV, ENNReal.top_mul hW]
    _ = ∫⁻ p in V ×ˢ W, g p.1 ∂(volume.prod volume) := by
        rw [← Measure.prod_restrict]
        have := lintegral_prod_mul (μ := volume.restrict V) (ν := volume.restrict W) (f := g)
          (g := fun _ => 1) hg.aemeasurable aemeasurable_const
        simpa using this.symm
    _ ≤ ∫⁻ p in V ×ˢ W, h (join p.1 p.2) ∂(volume.prod volume) := by
        refine setLIntegral_mono' (hVo.prod hWo).measurableSet fun p hp => ?_
        rw [hh _ (hVW hp).2, base_join]; exact hgf _
    _ ≤ ∫⁻ p in (fun p => join p.1 p.2) ⁻¹' U, h (join p.1 p.2) ∂(volume.prod volume) :=
        lintegral_mono_set fun p hp => (hVW hp).1
    _ = ∫⁻ z in U, h z := by
        rw [← measurePreserving_join.map_eq, measurableEmbedding_join.restrict_map,
          measurableEmbedding_join.lintegral_map]

/-! ### The weak differential -/

lemma isClosedEmbedding_slice (y : Fin k → ℝ) :
    IsClosedEmbedding fun x : Fin (d + 1) → ℝ => (join x y : Fin (d + k + 1) → ℝ) :=
  Function.LeftInverse.isClosedEmbedding (f := base) (fun x => base_join x y) continuous_base
    (contDiff_slice y (n := 0)).continuous

lemma isClosedEmbedding_slice' (x : Fin (d + 1) → ℝ) :
    IsClosedEmbedding fun y : Fin k → ℝ => (join x y : Fin (d + k + 1) → ℝ) :=
  Function.LeftInverse.isClosedEmbedding (f := fib) (fun y => fib_join x y) continuous_fib
    (continuous_join.comp (continuous_const.prodMk continuous_id))

/-- A weak differential is locally integrable in the open slab. -/
lemma locallyIntegrableOn_grad {u : (Fin (d + 1) → ℝ) → ℝ} (h : HasWeakGrad u) (v : Fin (d + 1) → ℝ) :
    LocallyIntegrableOn (fun x => pair (grad u x) (split v)) (openSlab d) := by
  intro x hx
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_openSlab x hx
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have h1 := (h b b.contDiff b.hasCompactSupport (by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by show r / 2 < r; linarith)).trans hrs) v).1
  refine ⟨Metric.closedBall x (r / 4), mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x (by positivity)), ?_⟩
  refine (h1.integrableOn (s := Metric.closedBall x (r / 4))).congr_fun (fun y hy => ?_)
    Metric.isClosed_closedBall.measurableSet
  simp only [b.one_of_mem_closedBall hy, mul_one]

/-- The integral of a derivative of a function with compact support is zero. -/
lemma integral_fderiv_zero {ψ : (Fin k → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (w : Fin k → ℝ) : ∫ y, fderiv ℝ ψ y w = 0 := by
  have hc' : HasCompactSupport fun y => fderiv ℝ ψ y w := hc.fderiv_apply (𝕜 := ℝ) w
  have hcon : Continuous fun y => fderiv ℝ ψ y w := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Fin k → ℝ)))
    (f := fun _ => (1 : ℝ)) (g := ψ) (v := w) (by simp)
    (by simpa using hcon.integrable_of_hasCompactSupport hc')
    (by simpa using hψ.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => by fun_prop) (fun y _ => hψ.differentiable one_ne_zero y)
  simpa using this

/-- **The weak differential of a lift.** -/
theorem hasWeakGrad_lift {u : (Fin (d + 1) → ℝ) → ℝ} (huc : Continuous u) (h : HasWeakGrad u) :
    HasWeakGrad fun z : Fin (d + k + 1) → ℝ => u (base z) := by
  intro φ hφ hc hs v
  set g : (Fin (d + 1) → ℝ) → ℝ := fun x => pair (grad u x) (split (base v)) with hg
  have hsupp : ∀ z, φ z ≠ 0 → z ∈ openSlab (d + k) := fun z hz => hs (subset_tsupport φ hz)
  have e1 : ∀ z, pair (grad (fun z => u (base z)) z) (split v) * φ z = g (base z) * φ z := fun z => by
    by_cases hz : φ z = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [grad_lift u (openSlab_subset (hsupp z hz)), pair_incl_left, ← split_base]
  simp only [e1]
  -- the slices of `φ`
  have hφs : ∀ y, ContDiff ℝ 1 fun x : Fin (d + 1) → ℝ => φ (join x y) := fun y => hφ.comp (contDiff_slice y)
  have hcs : ∀ y, HasCompactSupport fun x : Fin (d + 1) → ℝ => φ (join x y) := fun y =>
    hc.comp_isClosedEmbedding (isClosedEmbedding_slice y)
  have hts : ∀ y, tsupport (fun x : Fin (d + 1) → ℝ => φ (join x y)) ⊆ openSlab d := fun y x hx => by
    have := hs (tsupport_comp_subset_preimage φ (contDiff_slice y (n := 0)).continuous hx)
    exact join_mem_openSlab.1 this
  -- integrability of `g φ`
  set K := base '' tsupport φ
  have hK : IsCompact K := hc.isCompact.image continuous_base
  have hKs : K ⊆ openSlab d := by rintro _ ⟨z, hz, rfl⟩; exact mem_openSlab.2 (hs hz)
  set K₂ := fib '' tsupport φ
  have hK₂ : IsCompact K₂ := hc.isCompact.image continuous_fib
  have hgK : IntegrableOn g K := (locallyIntegrableOn_grad h (base v)).integrableOn_compact_subset hKs hK
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hprod : Integrable (fun p : (Fin (d + 1) → ℝ) × (Fin k → ℝ) => g p.1 * φ (join p.1 p.2))
      (volume.prod volume) := by
    have e2 : (fun p : (Fin (d + 1) → ℝ) × (Fin k → ℝ) => g p.1 * φ (join p.1 p.2)) =
        fun p => K.indicator g p.1 * φ (join p.1 p.2) := by
      ext p
      by_cases hp : p.1 ∈ K
      · rw [indicator_of_mem hp]
      · have : φ (join p.1 p.2) = 0 := by
          by_contra hne
          exact hp ⟨_, subset_tsupport φ hne, base_join _ _⟩
        rw [this, mul_zero, mul_zero]
    rw [e2]
    have i1 : Integrable (K.indicator g) := (integrable_indicator_iff hK.measurableSet).2 hgK
    have i2 : Integrable (K₂.indicator fun _ => C) :=
      (integrable_indicator_iff hK₂.measurableSet).2 (integrableOn_const hK₂.measure_lt_top.ne)
    refine (i1.norm.mul_prod i2).mono' (i1.1.comp_fst.mul
      (hφ.continuous.comp continuous_join).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hp : p.2 ∈ K₂
    · rw [indicator_of_mem hp]; exact hC _
    · have : φ (join p.1 p.2) = 0 := by
        by_contra hne
        exact hp ⟨_, subset_tsupport φ hne, fib_join _ _⟩
      rw [this, norm_zero, indicator_of_notMem hp]
  have hint : Integrable fun z : Fin (d + k + 1) → ℝ => g (base z) * φ z := by
    rw [← measurePreserving_join.map_eq, measurableEmbedding_join.integrable_map_iff]
    simpa [Function.comp_def] using hprod
  refine ⟨hint, ?_⟩
  -- the derivative along the base and along the torus
  have hcf : ∀ w, Continuous fun z => u (base z) * fderiv ℝ φ z w := fun w =>
    (huc.comp continuous_base).mul ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hif : ∀ w, Integrable fun z => u (base z) * fderiv ℝ φ z w := fun w =>
    (hcf w).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) w).mul_left
  have hif' : ∀ w, Integrable (fun p : (Fin (d + 1) → ℝ) × (Fin k → ℝ) =>
      u p.1 * fderiv ℝ φ (join p.1 p.2) w) (volume.prod volume) := fun w => by
    have := hif w
    rw [← measurePreserving_join.map_eq, measurableEmbedding_join.integrable_map_iff] at this
    simpa [Function.comp_def] using this
  have hz : ∀ f : (Fin (d + k + 1) → ℝ) → ℝ,
      ∫ z, f z = ∫ p : (Fin (d + 1) → ℝ) × (Fin k → ℝ), f (join p.1 p.2) ∂(volume.prod volume) := fun f => by
    rw [← measurePreserving_join.map_eq, measurableEmbedding_join.integral_map]
  have hv : v = join (base v) 0 + join 0 (fib v) := by rw [← join_add]; simp
  have e3 : ∀ z, u (base z) * fderiv ℝ φ z v =
      u (base z) * fderiv ℝ φ z (join (base v) 0) + u (base z) * fderiv ℝ φ z (join 0 (fib v)) := fun z => by
    rw [← mul_add, ← map_add, ← hv]
  simp only [e3]
  rw [integral_add (hif _) (hif _), hz, hz, hz]
  simp only [base_join]
  have t2 : ∫ p : (Fin (d + 1) → ℝ) × (Fin k → ℝ), u p.1 * fderiv ℝ φ (join p.1 p.2) (join 0 (fib v))
      ∂(volume.prod volume) = 0 := by
    rw [integral_prod _ (hif' _)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    have e4 : ∀ y, fderiv ℝ φ (join x y) (join 0 (fib v)) = fderiv ℝ (fun y => φ (join x y)) y (fib v) := by
      intro y
      have h1 : HasFDerivAt (fun y : Fin k → ℝ => (join x y : Fin (d + k + 1) → ℝ))
          (joinL.comp (ContinuousLinearMap.inr ℝ (Fin (d + 1) → ℝ) (Fin k → ℝ))) y :=
        joinL.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
      have h2 : HasFDerivAt (fun y => φ (join x y)) _ y :=
        (hφ.differentiable one_ne_zero (join x y)).hasFDerivAt.comp y h1
      rw [h2.fderiv]; simp
    simp only [e4, Pi.zero_apply]
    rw [integral_const_mul, integral_fderiv_zero, mul_zero]
    · exact hφ.comp ((joinL : ((Fin (d + 1) → ℝ) × (Fin k → ℝ)) →L[ℝ] (Fin (d + k + 1) → ℝ)).contDiff.comp
        (contDiff_const.prodMk contDiff_id))
    · exact hc.comp_isClosedEmbedding (isClosedEmbedding_slice' x)
  rw [t2, add_zero, integral_prod_symm _ (hif' _), integral_prod_symm _ hprod, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e5 : ∀ x, fderiv ℝ φ (join x y) (join (base v) 0) = fderiv ℝ (fun x => φ (join x y)) x (base v) := by
    intro x
    have h2 : HasFDerivAt (fun x => φ (join x y)) _ x :=
      (hφ.differentiable one_ne_zero (join x y)).hasFDerivAt.comp x (hasFDerivAt_slice x y)
    rw [h2.fderiv]; simp
  simp only [e5]
  exact (h _ (hφs y) (hcs y) (hts y) (base v)).2

/-! ### Maximality on the slab with toric sections -/

lemma timeOpen_box : TimeOpen (box d) := by
  have hc : ∀ (x : Fin (d + 1) → ℝ) (ε : ℝ) (i : Fin (d + 1)), i ≠ 0 → (ε • e₀ d) i = 0 := fun x ε i hi => by
    simp [e₀, Pi.single_apply, hi]
  intro x hx
  constructor
  · intro h
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with ε hε
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> by_cases hi : i = 0
    · subst hi; have := hx.1 0; simp at this ⊢; linarith [hε.1]
    · rw [Pi.add_apply, hc x ε i hi, add_zero]; exact hx.1 i
    · subst hi; simp; linarith [hε.2]
    · rw [Pi.add_apply, hc x ε i hi, add_zero]; exact hx.2 i
  · intro h
    filter_upwards [Ioo_mem_nhdsGT h] with ε hε
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> by_cases hi : i = 0
    · subst hi; simp; linarith [hε.2]
    · rw [Pi.sub_apply, hc x ε i hi, sub_zero]; exact hx.1 i
    · subst hi; have := hx.2 0; simp at this ⊢; linarith [hε.1]
    · rw [Pi.sub_apply, hc x ε i hi, sub_zero]; exact hx.2 i

lemma ae_box_mem_nhds : ∀ᵐ x ∂(volume.restrict (box d)), box d ∈ 𝓝 x := by
  have h2 : (Set.pi univ fun i => Ioo ((0 : Fin (d + 1) → ℝ) i) ((1 : Fin (d + 1) → ℝ) i)) =ᵐ[volume]
    box d := Measure.univ_pi_Ioo_ae_eq_Icc
  refine (ae_restrict_iff' measurableSet_box).2 (h2.mem_iff.mono fun y hy hy' => ?_)
  refine mem_of_superset ((isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).mem_nhds (hy.2 hy')) ?_
  exact fun z hz => ⟨fun i => (hz i (mem_univ i)).1.le, fun i => (hz i (mem_univ i)).2.le⟩

instance (ρ : (Fin (d + 1) → ℝ) → ℝ) : SFinite (mass ρ) := by unfold mass; infer_instance

/-- **The entropic time of the density `ρ ∘ base`**, when `u` maximizes the entropy for `ρ` among all the
isotone functions and is the only maximizer on the fundamental domain: the same is true of `u ∘ base` on the
slab `[0, 1] × ℝ ^ (d + k) / ℤ ^ (d + k)`. -/
theorem maximal_lift_box {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρ : AEMeasurable ρ (volume.restrict (box d)))
    (hbot : entropy (mass ρ) (grad u) ≠ ⊥) (htop : entropy (mass ρ) (grad u) ≠ ⊤)
    (hmax : ∀ σ, IsIsotone σ → entropy (mass ρ) (grad σ) ≤ entropy (mass ρ) (grad u) ∧
      (entropy (mass ρ) (grad σ) = entropy (mass ρ) (grad u) ↔ EqOn σ u (box d)))
    (huc : ContinuousOn u (box d)) (h0 : ∀ x, x 0 = 0 → u x = 0) (h1 : ∀ x, x 0 = 1 → u x = 1)
    {σ : (Fin (d + k + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) :
    entropy (mass fun z => ρ (base z)) (grad σ) ≤
        entropy (mass fun z : Fin (d + k + 1) → ℝ => ρ (base z)) (grad fun z => u (base z)) ∧
      (entropy (mass fun z => ρ (base z)) (grad σ) =
          entropy (mass fun z : Fin (d + k + 1) → ℝ => ρ (base z)) (grad fun z => u (base z)) ↔
        EqOn σ (fun z => u (base z)) (box (d + k))) := by
  have h := maximal_lift (k := k) (μ := mass ρ) (C := fun _ => True) (S := box d) (Complement.mass_ac ρ)
    ⟨_, (EReal.coe_toReal htop hbot).symm⟩ (fun σ hσ _ => hmax σ hσ) box_subset_slab timeOpen_box
    (mass_ae ae_box_mem_nhds) huc h0 h1 hσ fun _ => trivial
  rw [mass_lift hρ, ← setT_box]
  exact h

/-- **The product of a maximizer is a maximizer**, for every density between two positive bounds and in
every dimension. The maximizer of the product is unique by `Sobolev.IsMaximizer.unique`, so the entropic time
of `ρ ∘ base` is `u ∘ base`: this is `isMaximizer_lift_unique`. -/
theorem isMaximizer_lift {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hu : IsMaximizer ρ u) :
    IsMaximizer (fun z : Fin (d + k + 1) → ℝ => ρ (base z)) fun z => u (base z) := by
  have := hb.isProbabilityMeasure
  have hE := entropy_eq_integral (hu.timelike hb).1 (hu.timelike hb).2
  refine ⟨IsIsotone.lift hu.isotone, Periodic.lift hu.periodic, fun σ hσ hσp => ?_⟩
  rw [mass_lift hb.aemeasurable, entropy_lift (Complement.mass_ac ρ)]
  exact (entropy_le_of_slices (Complement.mass_ac ρ) ⟨_, hE⟩ hσ fun y =>
    hu.entropy_le _ (IsIsotone.slice hσ y) (Periodic.slice hσp y)).1

theorem isMaximizer_lift_unique {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hu : IsMaximizer ρ u) {v : (Fin (d + k + 1) → ℝ) → ℝ}
    (hv : IsMaximizer (fun z : Fin (d + k + 1) → ℝ => ρ (base z)) v) :
    v =ᵐ[volume.restrict (box (d + k))] fun z => u (base z) :=
  (IsMaximizer.unique (hasBounds_lift hb) (isMaximizer_lift hb hu) hv).1

end EntropicTime.Torus
