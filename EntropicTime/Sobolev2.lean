module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.Sobolev

/-!
# The shift competitor and the variation inequality (Lemma 8.5)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Sobolev

variable {d : ℕ}

/-- `u` is isotone, periodic, with timelike differential almost everywhere, and it satisfies the
first variation inequality `∫ dσ(A(du)) ρ dx ≤ 1` ((8.3)) for *all* isotone periodic `σ`. -/
structure IsCritical (ρ u : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  isotone : IsIsotone u
  periodic : Periodic u
  timelike : ∀ᵐ x ∂(volume.restrict (box d)), Timelike (grad u x)
  firstVar_le : ∀ σ, IsIsotone σ → Periodic σ → firstVar (mass ρ) (grad u) (grad σ) ≤ 1

lemma ae_box {P : (Fin (d + 1) → ℝ) → Prop} (h : ∀ᵐ x, x ∈ openSlab d → P x) :
    ∀ᵐ x ∂(volume.restrict (box d)), x ∈ openSlab d ∧ P x := by
  filter_upwards [ae_box_interior, ae_restrict_of_ae h] with x h1 h2
  exact ⟨h1.2, h2 h1.2⟩

instance : IsFiniteMeasure (volume.restrict (box d)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_box.measure_lt_top⟩

lemma volume_box : volume (box d) = 1 := by
  rw [box, Real.volume_Icc_pi]; simp

lemma HasBounds.le {ρ : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (h : HasBounds ρ m M) : m ≤ M := by
  have : (ae (volume.restrict (box d))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, volume_box]; exact one_ne_zero
  obtain ⟨x, hx⟩ := h.bounds.exists
  exact hx.1.trans hx.2

lemma lintegral_mass {ρ : (Fin (d + 1) → ℝ) → ℝ} (hρ : AEMeasurable ρ (volume.restrict (box d)))
    (f : (Fin (d + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ x, f x ∂(mass ρ) = ∫⁻ x in box d, ENNReal.ofReal (ρ x) * f x :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hρ.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f

lemma HasBounds.lintegral {ρ : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (h : HasBounds ρ m M) :
    ∫⁻ x in box d, ENNReal.ofReal (ρ x) = 1 := by
  have hi : Integrable ρ (volume.restrict (box d)) := by
    by_contra hc
    have := h.integral_eq_one
    rw [integral_undef hc] at this
    exact zero_ne_one this
  rw [← ofReal_integral_eq_lintegral_ofReal hi (h.bounds.mono fun x hx => h.pos.le.trans hx.1),
    h.integral_eq_one, ENNReal.ofReal_one]

lemma mass_ae {ρ : (Fin (d + 1) → ℝ) → ℝ} {P : (Fin (d + 1) → ℝ) → Prop}
    (h : ∀ᵐ x ∂(volume.restrict (box d)), P x) : ∀ᵐ x ∂(mass ρ), P x := (mass_ac ρ).ae_le h

/-- The representative `reg u` satisfies the same hypotheses. -/
lemma IsCritical.reg {ρ u : (Fin (d + 1) → ℝ) → ℝ} (h : IsCritical ρ u) :
    IsCritical ρ (reg u) := by
  have h1 := ae_box (ae_reg h.isotone)
  refine ⟨(isGlobal_reg h.isotone).isIsotone, (periodicSpace_reg h.periodic).periodic, ?_,
    fun σ hσ hσ' => ?_⟩
  · filter_upwards [h1, h.timelike] with x h2 h3
    rwa [h2.2.2.2.2]
  · refine le_trans (le_of_eq ?_) (h.firstVar_le σ hσ hσ')
    refine lintegral_congr_ae (mass_ae ?_)
    filter_upwards [h1] with x h2
    rw [h2.2.2.2.2]

/-! ### The shift competitor -/

/-- The competitor `V = sup_{0 ≤ r ≤ 1} (s(t + r t, x) - l r)`: each point may read the value of `s`
later on its vertical line, at the price `l` per unit of the shift parameter. The weight is
`ζ(t) = t`. -/
noncomputable def comp (s : (Fin (d + 1) → ℝ) → ℝ) (l : ℝ) (x : Fin (d + 1) → ℝ) : ℝ :=
  ⨆ r : Icc (0 : ℝ) 1, (s (x + ((r : ℝ) * x 0) • e₀ d) - l * r)

/-- The set `E_l` of the points of the open slab where the shift pays. -/
def setE (s : (Fin (d + 1) → ℝ) → ℝ) (l : ℝ) : Set (Fin (d + 1) → ℝ) :=
  {x | x ∈ openSlab d ∧ ∃ r ∈ Ioc (0 : ℝ) 1, l * r < s (x + (r * x 0) • e₀ d) - s x}

section comp
variable {s : (Fin (d + 1) → ℝ) → ℝ} (hs : IsGlobal s) {l : ℝ} (hl : 0 < l)
include hs hl

lemma bdd_comp (x : Fin (d + 1) → ℝ) :
    BddAbove (range fun r : Icc (0 : ℝ) 1 => s (x + ((r : ℝ) * x 0) • e₀ d) - l * r) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨r, rfl⟩
  have := (hs.mem_Icc (x + ((r : ℝ) * x 0) • e₀ d)).2
  have := mul_nonneg hl.le r.2.1
  dsimp only; linarith

lemma le_comp' (x : Fin (d + 1) → ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    s (x + (r * x 0) • e₀ d) - l * r ≤ comp s l x :=
  le_ciSup (bdd_comp hs hl x) ⟨r, hr⟩

lemma le_comp (x : Fin (d + 1) → ℝ) : s x ≤ comp s l x := by
  simpa using le_comp' hs hl x (r := 0) (by simp)

lemma isGlobal_comp : IsGlobal (comp s l) := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  refine ⟨fun x => ⟨(hs.mem_Icc x).1.trans (le_comp hs hl x), ciSup_le fun r => ?_⟩,
    fun x y h => ciSup_le fun r => ?_⟩
  · have := (hs.mem_Icc (x + ((r : ℝ) * x 0) • e₀ d)).2
    have := mul_nonneg hl.le r.2.1
    linarith
  · refine le_trans ?_ (le_comp' hs hl y r.2)
    have := hs.isotone _ _ (add_shift h (mul_le_mul_of_nonneg_left (time_le h) r.2.1))
    linarith

omit hs hl in
lemma periodicSpace_comp (hp : PeriodicSpace s) : PeriodicSpace (comp s l) := fun x k => by
  unfold comp
  congr 1; ext r
  have : (x + shift k) 0 = x 0 := by simp
  rw [this, add_right_comm, hp]

omit hs hl in
lemma comp_eq_of_notMem {x : Fin (d + 1) → ℝ} (h : ∀ r ∈ Ioc (0 : ℝ) 1,
    s (x + (r * x 0) • e₀ d) - s x ≤ l * r) : comp s l x ≤ s x := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  refine ciSup_le fun r => ?_
  rcases r.2.1.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have := h r ⟨h0, r.2.2⟩; linarith

/-- On `E_l`, moving up by `h` saves at least `h / (t + h)` of the shift parameter. -/
lemma comp_growth {x : Fin (d + 1) → ℝ} (hx : x ∈ setE s l) (hc : ContinuousAt s x) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), comp s l x + l * (h / (x 0 + h)) ≤ comp s l (x + h • e₀ d) := by
  obtain ⟨⟨ht0, ht1⟩, r₀, hr₀, hlt⟩ := hx
  set t := x 0
  have hgt : s x < comp s l x := by
    have := le_comp' hs hl x ⟨hr₀.1.le, hr₀.2⟩; linarith
  set c := (comp s l x - s x) / 2 with hc'
  have hc0 : 0 < c := by simp only [c]; linarith
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), s (x + (r * t) • e₀ d) < s x + c := by
    have hcc : ContinuousAt (fun r : ℝ => x + (r * t) • e₀ d) 0 := by fun_prop
    have h2 : ContinuousAt s (x + ((0 : ℝ) * t) • e₀ d) := by simpa using hc
    have h3 := (ContinuousAt.comp (f := fun r : ℝ => x + (r * t) • e₀ d) h2 hcc).tendsto
    simp only [Function.comp_def, zero_smul, add_zero, zero_mul] at h3
    exact h3.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
  have hδt : 0 < δ * t := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδt] with h hh
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  rw [← le_sub_iff_add_le]
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨⟨r, hr⟩, hra⟩ := exists_lt_of_lt_ciSup (max_lt ha (show comp s l x - c < comp s l x by linarith))
  have hra1 := (le_max_left _ _).trans_lt hra
  have hra2 := (le_max_right _ _).trans_lt hra
  dsimp only at hra1 hra2
  have hrδ : δ ≤ r := by
    by_contra hcon
    have := hball (y := r) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith)
    have := mul_nonneg hl.le hr.1
    linarith
  have hrt : h < r * t := hh.2.trans_le (by gcongr)
  have hh0 : 0 < h := hh.1
  have hth : 0 < t + h := by linarith
  have h5 := le_comp' hs hl (x + h • e₀ d) (r := (r * t - h) / (t + h))
    ⟨div_nonneg (by linarith) hth.le, (div_le_one hth).2 (by nlinarith [hr.2])⟩
  have h6 : (x + h • e₀ d) 0 = t + h := by simp [t]
  rw [h6, div_mul_cancel₀ _ hth.ne', add_assoc, ← add_smul, add_sub_cancel] at h5
  have h7 : l * ((r * t - h) / (t + h)) + l * (h / (t + h)) ≤ l * r := by
    rw [← mul_add, ← add_div, sub_add_cancel]
    refine mul_le_mul_of_nonneg_left ?_ hl.le
    rw [div_le_iff₀ hth]; nlinarith [hr.1]
  linarith

/-- Lemma 8.5(a): on `E_l` the vertical slope of the competitor is at least `l / ζ`. -/
lemma le_fderiv_comp {x : Fin (d + 1) → ℝ} (hx : x ∈ setE s l) (hc : ContinuousAt s x)
    (hd : DifferentiableAt ℝ (comp s l) x) : l / x 0 ≤ fderiv ℝ (comp s l) x (e₀ d) := by
  have ht0 : 0 < x 0 := hx.1.1
  have h1 : HasDerivAt (fun h : ℝ => x + h • e₀ d) (e₀ d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e₀ d)).const_add x
  have h2 : HasDerivAt (fun h : ℝ => comp s l (x + h • e₀ d)) (fderiv ℝ (comp s l) x (e₀ d)) 0 := by
    have h3 : HasFDerivAt (comp s l) (fderiv ℝ (comp s l) x) (x + (0 : ℝ) • e₀ d) := by
      simpa using hd.hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) h1
  have h4 := (hasDerivAt_iff_tendsto_slope_zero.1 h2).mono_left
    (nhdsWithin_mono _ fun h (hh : h ∈ Ioi (0 : ℝ)) => ne_of_gt hh)
  have h5 : Tendsto (fun h : ℝ => l / (x 0 + h)) (𝓝[>] 0) (𝓝 (l / x 0)) := by
    have h6 : ContinuousAt (fun h : ℝ => x 0 + h) 0 := continuousAt_const.add continuousAt_id
    have h7 : x 0 + (0 : ℝ) ≠ 0 := by rw [add_zero]; exact ht0.ne'
    have : ContinuousAt (fun h : ℝ => l / (x 0 + h)) 0 :=
      ContinuousAt.div₀ continuousAt_const h6 h7
    have := this.tendsto
    simp only [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h5 h4 ?_
  filter_upwards [comp_growth hs hl hx hc, self_mem_nhdsWithin] with h hh hh0
  have hh0 : (0 : ℝ) < h := hh0
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [inv_mul_eq_div, le_div_iff₀ hh0]
  have : l / (x 0 + h) * h = l * (h / (x 0 + h)) := by ring
  rw [this]; linarith

end comp

/-! ### The variation inequality -/

/-- The cone inequality (8.2): `σ (A p) ≥ σ_t / (2 p_t)`. -/
lemma cone_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p σ : ℝ × V}
    (hp : Timelike p) (hσ : Causal σ) : σ.1 / (2 * p.1) ≤ pair σ (A p) := by
  rw [pair_A, le_div_iff₀ hp.q_pos]
  have h0 := hp.fst_pos
  have h1 := le_of_abs_le (abs_real_inner_le_norm p.2 σ.2)
  have hp' : ‖p.2‖ < p.1 := hp
  have hσ' : ‖σ.2‖ ≤ σ.1 := hσ
  have h2 := norm_nonneg p.2
  have h3 := norm_nonneg σ.2
  have h4 : ‖p.2‖ * ‖σ.2‖ ≤ ‖p.2‖ * σ.1 := by gcongr
  have h5 : σ.1 / (2 * p.1) * q p ≤ σ.1 * (p.1 - ‖p.2‖) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), q]
    have : 0 ≤ σ.1 * (p.1 - ‖p.2‖) := mul_nonneg (h3.trans hσ') (by linarith)
    nlinarith
  unfold mink; linarith

/-- The weighted slope `g = ζ ∂_t s = t ∂_t s`. -/
noncomputable def wslope (s : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) : ℝ :=
  x 0 * fderiv ℝ s x (e₀ d)

lemma measurable_wslope (s : (Fin (d + 1) → ℝ) → ℝ) : Measurable (wslope s) :=
  (measurable_pi_apply 0).mul (measurable_fderiv_apply_const ℝ s _)

/-- The function whose superlevel sets are the `E_l`: the supremum of the difference quotients. -/
noncomputable def quot (s : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) : ℝ≥0∞ :=
  ⨆ r : ℚ, (openSlab d ∩ {_x | 0 < (r : ℝ) ∧ (r : ℝ) ≤ 1}).indicator
    (fun x => ENNReal.ofReal ((s (x + ((r : ℝ) * x 0) • e₀ d) - s x) / r)) x

lemma measurable_quot {s : (Fin (d + 1) → ℝ) → ℝ} (hs : Measurable s) : Measurable (quot s) := by
  refine Measurable.iSup fun r => Measurable.indicator ?_
    (measurableSet_openSlab.inter (MeasurableSet.const _))
  refine Measurable.ennreal_ofReal (((hs.comp ?_).sub hs).div_const _)
  fun_prop

lemma superlevel_quot {s : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ∀ y : Fin d → ℝ, RisingSun.IsFiber 0 1 fun t => s (pt t y)) {l : ℝ} (hl : 0 < l) :
    Absorption.superlevel (quot s) l = setE s l := by
  ext x
  simp only [Absorption.superlevel, mem_ofPred_eq, quot, lt_iSup_iff, setE]
  constructor
  · rintro ⟨r, hr⟩
    by_cases hx : x ∈ openSlab d ∩ {_x | 0 < (r : ℝ) ∧ (r : ℝ) ≤ 1}
    · rw [indicator_of_mem hx, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le,
        lt_div_iff₀ hx.2.1] at hr
      exact ⟨hx.1, r, ⟨hx.2.1, hx.2.2⟩, hr⟩
    · rw [indicator_of_notMem hx] at hr; exact absurd hr (by simp)
  · rintro ⟨hx, r, hr, hlt⟩
    have key : ∃ r' : ℚ, (r' : ℝ) ∈ Ioc (0 : ℝ) 1 ∧
        l * r' < s (x + ((r' : ℝ) * x 0) • e₀ d) - s x := by
      rcases hr.2.eq_or_lt with h1 | h1
      · exact ⟨1, by simp, by rw [h1] at hlt; simpa using hlt⟩
      have ht : 0 < x 0 := hx.1
      set y : Fin d → ℝ := fun i => x i.succ
      have hxy : ∀ a : ℝ, x + a • e₀ d = pt (x 0 + a) y := fun a => by
        rw [← pt_add, pt_tail]
      have hrc : ContinuousWithinAt (fun r : ℝ => s (pt (x 0 + r * x 0) y)) (Ici r) r := by
        rcases lt_or_ge (x 0 + r * x 0) 1 with h2 | h2
        · have h3 := (hf y).rightCont _ ⟨by nlinarith [hr.1], h2⟩
          exact ContinuousWithinAt.comp (f := fun r : ℝ => x 0 + r * x 0) h3
            (by fun_prop) fun a ha => by
              have : r ≤ a := ha
              change x 0 + r * x 0 ≤ x 0 + a * x 0
              gcongr
        · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun a ha => ?_)
            ((hf y).eq_one _ h2)
          have : r ≤ a := ha
          exact (hf y).eq_one _ (h2.trans (by gcongr))
      have h4 : ∀ᶠ a in 𝓝[>] r, l * a < s (pt (x 0 + a * x 0) y) - s x := by
        have h5 : Tendsto (fun a : ℝ => s (pt (x 0 + a * x 0) y) - s x - l * a) (𝓝[>] r)
            (𝓝 (s (pt (x 0 + r * x 0) y) - s x - l * r)) :=
          ((hrc.mono Ioi_subset_Ici_self).tendsto.sub_const _).sub
            ((continuous_const.mul continuous_id).continuousWithinAt.tendsto)
        rw [hxy] at hlt
        filter_upwards [h5.eventually (lt_mem_nhds (show 0 < s (pt (x 0 + r * x 0) y) - s x - l * r
          by linarith))] with a ha
        linarith
      obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 h4)
      obtain ⟨r', h6, h7⟩ := exists_rat_btwn (lt_min h1 (show r < b from hb))
      refine ⟨r', ⟨hr.1.trans h6, (h7.trans_le (min_le_left _ _)).le⟩, ?_⟩
      rw [hxy]
      exact hb' ⟨h6, h7.trans_le (min_le_right _ _)⟩
    obtain ⟨r', hr', hlt'⟩ := key
    refine ⟨r', ?_⟩
    rw [indicator_of_mem (show x ∈ openSlab d ∩ {_x | 0 < (r' : ℝ) ∧ (r' : ℝ) ≤ 1} from
      ⟨hx, hr'.1, hr'.2⟩), ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le, lt_div_iff₀ hr'.1]
    exact hlt'

lemma measurableSet_setE {s : (Fin (d + 1) → ℝ) → ℝ} (hs : Measurable s)
    (hf : ∀ y : Fin d → ℝ, RisingSun.IsFiber 0 1 fun t => s (pt t y)) {l : ℝ} (hl : 0 < l) :
    MeasurableSet (setE s l) := by
  rw [← superlevel_quot hf hl]
  exact Absorption.measurableSet_superlevel (measurable_quot hs) l

/-- **The variation inequality** (8.5) (Lemma 8.5(b)): `∫_{E_l} (l / g - 2) ρ dx ≤ 0`. -/
theorem variation {ρ s : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hsm : Measurable s) (hg : IsGlobal s) (hp : PeriodicSpace s) (hcr : IsCritical ρ s)
    (hf : ∀ y : Fin d → ℝ, RisingSun.IsFiber 0 1 fun t => s (pt t y)) :
    Absorption.VariationInequality (volume.restrict (box d)) ρ (wslope s) (quot s) := by
  intro l hl
  rw [superlevel_quot hf hl]
  set E := setE s l
  have hE : MeasurableSet E := measurableSet_setE hsm hf hl
  set μ := volume.restrict (box d)
  have hV := isGlobal_comp hg hl
  have h1 := hcr.firstVar_le _ hV.isIsotone (periodicSpace_comp (l := l) hp).periodic
  rw [firstVar, lintegral_mass hb.aemeasurable, ← hb.lintegral] at h1
  have hρm := hb.aemeasurable.ennreal_ofReal
  -- pointwise bounds
  have h2 : ∀ᵐ x ∂μ, 0 < ρ x ∧ 0 < wslope s x ∧ x ∈ openSlab d ∧
      (x ∈ E → ENNReal.ofReal (ρ x * (l / wslope s x) / 2) ≤
        ENNReal.ofReal (ρ x) * ENNReal.ofReal (pair (grad (comp s l) x) (A (grad s x)))) ∧
      (x ∉ E → ENNReal.ofReal (ρ x) =
        ENNReal.ofReal (ρ x) * ENNReal.ofReal (pair (grad (comp s l) x) (A (grad s x)))) := by
    filter_upwards [hb.bounds, hcr.timelike, ae_box (hg.ae_differentiableAt.mono fun x h _ => h),
      ae_box (hV.ae_differentiableAt.mono fun x h _ => h)] with x hx1 hx2 hx3 hx4
    have hρ : 0 < ρ x := hb.pos.trans_le hx1.1
    have hxs := hx3.1
    have hf0 : 0 < fderiv ℝ s x (e₀ d) := by
      have := hx2.fst_pos; rwa [grad_eq s hxs] at this
    have hx0 : 0 < x 0 := hxs.1
    refine ⟨hρ, mul_pos hx0 hf0, hxs, fun hxE => ?_, fun hxE => ?_⟩
    · rw [← ENNReal.ofReal_mul hρ.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := cone_le hx2 (hV.isIsotone.causal_grad hxs)
      have h4 := le_fderiv_comp hg hl hxE hx3.2.continuousAt hx4.2
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h3) hρ.le
      rw [grad_eq s hxs, grad_eq _ hxs]
      dsimp only
      calc l / wslope s x / 2 = l / x 0 / (2 * fderiv ℝ s x (e₀ d)) := by
            unfold wslope; field_simp
        _ ≤ _ := by gcongr
    · have h3 : comp s l x = s x := le_antisymm (comp_eq_of_notMem fun r hr => by
        by_contra hcon; exact hxE ⟨hxs, r, hr, not_le.1 hcon⟩) (le_comp hg hl x)
      have h4 := fderiv_eq_of_le (le_comp hg hl) h3 hx3.2 hx4.2
      rw [grad_congr hxs h4, pair_A_self hx2]; simp
  -- cancellation outside `E`
  have h3 : ∫⁻ x in E, ENNReal.ofReal (ρ x * (l / wslope s x) / 2) ∂μ ≤
      ∫⁻ x in E, ENNReal.ofReal (ρ x) ∂μ := by
    have hfin : ∫⁻ x in Eᶜ, ENNReal.ofReal (ρ x) ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hb.lintegral]; exact ENNReal.one_ne_top)
        (setLIntegral_le_lintegral _ _)
    refine (ENNReal.add_le_add_iff_right hfin).1 ?_
    rw [lintegral_add_compl _ hE]
    refine le_trans ?_ h1
    rw [← lintegral_add_compl (μ := μ) (fun x => ENNReal.ofReal (ρ x) *
      ENNReal.ofReal (pair (grad (comp s l) x) (A (grad s x)))) hE]
    refine add_le_add (lintegral_mono_ae ?_) (lintegral_mono_ae ?_)
    · filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem hE] with x hx hxE using hx.2.2.2.1 hxE
    · filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem hE.compl] with x hx hxE
        using (hx.2.2.2.2 hxE).le
  -- Bochner integrals
  have hρi : Integrable ρ (μ.restrict E) := by
    refine Integrable.of_bound hb.aemeasurable.aestronglyMeasurable.restrict M ?_
    filter_upwards [ae_restrict_of_ae hb.bounds] with x hx
    rw [Real.norm_of_nonneg (hb.pos.le.trans hx.1)]; exact hx.2
  have hgi : Integrable (fun x => ρ x * (l / wslope s x) / 2) (μ.restrict E) := by
    refine ⟨((hb.aemeasurable.mul ((measurable_wslope s).const_div l).aemeasurable).div_const
      2).aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · refine h3.trans_lt (hρi.lintegral_lt_top)
    · filter_upwards [ae_restrict_of_ae h2] with x hx
      have := hx.1; have := hx.2.1; positivity
  have e : (fun x => (l / wslope s x - 2) * ρ x) =
      fun x => 2 * (ρ x * (l / wslope s x) / 2 - ρ x) := by ext x; ring
  have h4 : ∫ x in E, ρ x * (l / wslope s x) / 2 ∂μ ≤ ∫ x in E, ρ x ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae _ hgi.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae _ hρi.aestronglyMeasurable]
    · exact ENNReal.toReal_mono hρi.lintegral_lt_top.ne h3
    · filter_upwards [ae_restrict_of_ae h2] with x hx using hx.1.le
    · filter_upwards [ae_restrict_of_ae h2] with x hx
      have := hx.1; have := hx.2.1; simp only [Pi.zero_apply]; positivity
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, e]; exact (hgi.sub hρi).const_mul 2
  · rw [e, MeasureTheory.integral_const_mul, integral_sub hgi hρi]; linarith

end EntropicTime.Sobolev
