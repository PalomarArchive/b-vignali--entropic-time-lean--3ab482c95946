module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.Sobolev10

/-!
# The crossing inequality, without trajectories

Let `u` be critical for the entropy on the flat slab (for instance the maximizer) and let `Z` be a
past set. The article (Proposition 11.5, inequality `eq:thr1.2`) compares the masses of two regions
through the trajectories of the optimal current: an arc which visits the upper region has crossed the
lower one. Here the same inequality is obtained from the first variation alone, with one competitor:
`u` is lowered by a small tent function of `u` on `Z`, and is not changed outside. The new function is
isotone because `Z` is a past set. In words: the density of the levels of `u` in a past set is
non-increasing, and in a future set it is non-decreasing.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Sobolev

/-! ### The differential on a set where the function vanishes -/

/-- At almost every zero of `w` where `w` is differentiable, the differential vanishes. -/
lemma ae_fderiv_eq_zero_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (w : E → ℝ) : ∀ᵐ x ∂μ, w x = 0 → DifferentiableAt ℝ w x → fderiv ℝ w x = 0 := by
  rcases subsingleton_or_nontrivial E with h | h
  · exact ae_of_all _ fun x _ _ => Subsingleton.elim _ _
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  set C := {x | ContinuousAt w x} with hC
  have hCm : MeasurableSet C := (IsGδ.setOfPred_continuousAt w).measurableSet
  have hcont : ContinuousOn w C := fun x hx => hx.continuousWithinAt
  obtain ⟨F, hF, hFC⟩ := continuousOn_iff_isClosed.1 hcont {0} isClosed_singleton
  set S := (F ∩ C) ∩ {x | DifferentiableAt ℝ w x} with hS
  have hSm : MeasurableSet S := (hF.measurableSet.inter hCm).inter (measurableSet_of_differentiableAt ℝ w)
  have h0 : ∀ x ∈ S, w x = 0 := fun x hx => by
    have : x ∈ w ⁻¹' {0} ∩ C := by rw [hFC]; exact hx.1
    exact this.1
  have key := ApproximatesLinearOn.norm_fderiv_sub_le (A := (0 : E →L[ℝ] E)) (δ := 0) (μ := μ)
    (f := fun x => w x • e) (s := S)
    (fun x hx y hy => by simp [h0 x hx, h0 y hy]) hSm (fun x => (fderiv ℝ w x).smulRight e)
    (fun x hx => (hx.2.hasFDerivAt.smul_const e).hasFDerivWithinAt)
  rw [ae_restrict_iff' hSm] at key
  filter_upwards [key] with x hx h1 h2
  have hxS : x ∈ S := ⟨by rw [← hFC]; exact ⟨h1, h2.continuousAt⟩, h2⟩
  have h3 := hx hxS
  simp only [sub_zero, nonpos_iff_eq_zero, nnNorm_eq_zero] at h3
  ext v
  have h4 := congrArg (fun L : E →L[ℝ] E => L v) h3
  simpa [he] using h4

/-! ### The tent function -/

set_option linter.unusedSectionVars false

/-- The tent function with feet `l`, `r` and summit `1` at `c`. -/
noncomputable def tent (l c r y : ℝ) : ℝ := max 0 (min ((y - l) / (c - l)) ((r - y) / (r - c)))

section tent
variable {l c r : ℝ} (hlc : l < c) (hcr : c < r)
include hlc hcr

lemma tent_of_le {y : ℝ} (h : y ≤ l) : tent l c r y = 0 := by
  have : 0 < c - l := sub_pos.2 hlc
  exact max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) this.le))

lemma tent_of_ge {y : ℝ} (h : r ≤ y) : tent l c r y = 0 := by
  have : 0 < r - c := sub_pos.2 hcr
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) this.le))

lemma tent_left {y : ℝ} (h1 : l ≤ y) (h2 : y ≤ c) : tent l c r y = (y - l) / (c - l) := by
  have a1 : 0 < c - l := sub_pos.2 hlc
  have a2 : 0 < r - c := sub_pos.2 hcr
  have b1 : (y - l) / (c - l) ≤ 1 := (div_le_one a1).2 (by linarith)
  have b2 : 1 ≤ (r - y) / (r - c) := (one_le_div a2).2 (by linarith)
  rw [tent, min_eq_left (b1.trans b2), max_eq_right (div_nonneg (by linarith) a1.le)]

lemma tent_right {y : ℝ} (h1 : c ≤ y) (h2 : y ≤ r) : tent l c r y = (r - y) / (r - c) := by
  have a1 : 0 < c - l := sub_pos.2 hlc
  have a2 : 0 < r - c := sub_pos.2 hcr
  have b1 : 1 ≤ (y - l) / (c - l) := (one_le_div a1).2 (by linarith)
  have b2 : (r - y) / (r - c) ≤ 1 := (div_le_one a2).2 (by linarith)
  rw [tent, min_eq_right (b2.trans b1), max_eq_right (div_nonneg (by linarith) a2.le)]

lemma tent_nonneg (y : ℝ) : 0 ≤ tent l c r y := le_max_left _ _

/-- The tent function is Lipschitz: `ε |tent y' - tent y| ≤ y' - y` for `y ≤ y'`. -/
lemma tent_lip {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ c - l) (h2 : ε ≤ r - c) {y y' : ℝ} (h : y ≤ y') :
    |ε * tent l c r y' - ε * tent l c r y| ≤ y' - y := by
  have a1 : 0 < c - l := sub_pos.2 hlc
  have a2 : 0 < r - c := sub_pos.2 hcr
  have h3 : |tent l c r y' - tent l c r y| ≤
      max |(y' - l) / (c - l) - (y - l) / (c - l)| |(r - y') / (r - c) - (r - y) / (r - c)| := by
    unfold tent
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    exact max_le (le_max_of_le_left (abs_nonneg _)) (abs_min_sub_min_le_max _ _ _ _)
  have h4 : |(y' - l) / (c - l) - (y - l) / (c - l)| = (y' - y) / (c - l) := by
    rw [← sub_div, abs_of_nonneg (div_nonneg (by linarith) a1.le)]; congr 1; ring
  have h5 : |(r - y') / (r - c) - (r - y) / (r - c)| = (y' - y) / (r - c) := by
    rw [← sub_div, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) a2.le), ← neg_div]
    congr 1; ring
  rw [h4, h5] at h3
  rw [← mul_sub, abs_mul, abs_of_nonneg h0]
  refine (mul_le_mul_of_nonneg_left h3 h0).trans ?_
  have hy : 0 ≤ y' - y := sub_nonneg.2 h
  rw [mul_max_of_nonneg _ _ h0]
  refine max_le ?_ ?_
  · rw [← mul_div_assoc, div_le_iff₀ a1]; nlinarith
  · rw [← mul_div_assoc, div_le_iff₀ a2]; nlinarith

end tent

/-! ### The crossing inequality -/

variable {d : ℕ}

/-- `u` changed by a multiple of a tent function of `u` on the set `Z`. -/
noncomputable def tentMod (u : (Fin (d + 1) → ℝ) → ℝ) (Z : Set (Fin (d + 1) → ℝ)) (κ l c r : ℝ)
    (x : Fin (d + 1) → ℝ) : ℝ := by
  classical
  exact if x ∈ Z then u x + κ * tent l c r (u x) else u x

/-- The first variation for the competitor `tentMod`. -/
lemma tentMod_variation {ρ u : (Fin (d + 1) → ℝ) → ℝ} [IsProbabilityMeasure (mass ρ)]
    (hcr : IsCritical ρ u) {Z : Set (Fin (d + 1) → ℝ)} (hZm : MeasurableSet Z) {κ l c r : ℝ}
    (hlc : l < c) (hcr' : c < r) (hκ1 : |κ| ≤ c - l) (hκ2 : |κ| ≤ r - c)
    (hU : IsIsotone (tentMod u Z κ l c r)) (hUp : Periodic (tentMod u Z κ l c r)) :
    κ * ((mass ρ).real (Z ∩ {x | l ≤ u x ∧ u x ≤ c}) / (c - l) -
      (mass ρ).real (Z ∩ {x | c ≤ u x ∧ u x ≤ r}) / (r - c)) ≤ 0 := by
  classical
  have a1 : 0 < c - l := sub_pos.2 hlc
  have a2 : 0 < r - c := sub_pos.2 hcr'
  set SA := Z ∩ {x | l ≤ u x ∧ u x ≤ c} with hA
  set SB := Z ∩ {x | c ≤ u x ∧ u x ≤ r} with hB
  set U := tentMod u Z κ l c r with hUdef
  have hUin : ∀ x ∈ Z, U x = u x + κ * tent l c r (u x) := fun x hx => by simp [hUdef, tentMod, hx]
  have hUout : ∀ x ∉ Z, U x = u x := fun x hx => by simp [hUdef, tentMod, hx]
  -- measurability of the two regions
  have hum : AEMeasurable u (mass ρ) := by
    have h1 : AEMeasurable (ext u) (mass ρ) :=
      ((isGlobal_ext_of_isotone hcr.isotone).aemeasurable.mono_ac
        ((mass_ac ρ).trans Measure.absolutelyContinuous_restrict))
    refine h1.congr (mass_ae ?_)
    filter_upwards [ae_box_interior] with x hx
    exact ext_of_mem u hx.2
  have hAm : NullMeasurableSet SA (mass ρ) :=
    hZm.nullMeasurableSet.inter (hum.nullMeasurableSet_preimage measurableSet_Icc)
  have hBm : NullMeasurableSet SB (mass ρ) :=
    hZm.nullMeasurableSet.inter (hum.nullMeasurableSet_preimage measurableSet_Icc)
  let θ : (Fin (d + 1) → ℝ) → ℝ := fun x =>
    1 + (SA.indicator (fun _ => κ / (c - l)) x - SB.indicator (fun _ => κ / (r - c)) x)
  have hκa : |κ / (c - l)| ≤ 1 := by rw [abs_div, abs_of_pos a1]; exact (div_le_one a1).2 hκ1
  have hκb : |κ / (r - c)| ≤ 1 := by rw [abs_div, abs_of_pos a2]; exact (div_le_one a2).2 hκ2
  -- the differential of the competitor, on the pieces where it is an affine function of `u`
  have haff : ∀ α β : ℝ, ∀ᵐ x, x ∈ openSlab d → U x = α * u x + β →
      grad U x = α • grad u x := by
    intro α β
    filter_upwards [ae_fderiv_eq_zero_of_eq_zero volume (fun x => U x - (α * u x + β)),
      ae_differentiableAt_of_isotone hU, ae_differentiableAt_of_isotone hcr.isotone]
      with x h1 h2 h3 hx h4
    have d1 := h2 hx
    have d2 := h3 hx
    have h5 := h1 (sub_eq_zero.2 h4) (d1.sub ((d2.const_mul α).add_const β))
    have h6 : HasFDerivAt (fun x => U x - (α * u x + β)) (fderiv ℝ U x - α • fderiv ℝ u x) x :=
      d1.hasFDerivAt.sub ((d2.hasFDerivAt.const_mul α).add_const β)
    rw [h6.fderiv, sub_eq_zero] at h5
    rw [grad_eq U hx, grad_eq u hx, h5]
    ext <;> simp
  have hc : ∀ᵐ x, x ∈ openSlab d → u x = c → grad u x = 0 := by
    filter_upwards [ae_fderiv_eq_zero_of_eq_zero volume (fun x => u x - c),
      ae_differentiableAt_of_isotone hcr.isotone] with x h1 h2 hx h4
    have h5 := h1 (sub_eq_zero.2 h4) ((h2 hx).sub_const c)
    rw [fderiv_sub_const] at h5
    rw [grad_eq u hx, h5]
    ext <;> simp
  have hgrad : ∀ᵐ x ∂(mass ρ), pair (grad U x) (A (grad u x)) = θ x := by
    refine mass_ae ?_
    filter_upwards [ae_box_interior, hcr.timelike, ae_restrict_of_ae hc,
      ae_restrict_of_ae (haff 1 0), ae_restrict_of_ae (haff (1 + κ / (c - l)) (-(κ * l / (c - l)))),
      ae_restrict_of_ae (haff (1 - κ / (r - c)) (κ * r / (r - c)))]
      with x hx0 ht h1 h2 h3 h4
    have hx : x ∈ openSlab d := hx0.2
    have hne : u x ≠ c := fun h => by
      have := ht.fst_pos
      rw [h1 hx h] at this
      simp at this
    have hfin : ∀ α : ℝ, grad U x = α • grad u x → θ x = α →
        pair (grad U x) (A (grad u x)) = θ x := by
      intro α e1 e2
      rw [e1, pair_smul_left, pair_A_self ht, mul_one, e2]
    by_cases hZ : x ∈ Z
    · by_cases hxA : l ≤ u x ∧ u x ≤ c
      · refine hfin (1 + κ / (c - l)) (h3 hx ?_) ?_
        · rw [hUin x hZ, tent_left hlc hcr' hxA.1 hxA.2]; field_simp; ring
        · have b1 : x ∈ SA := ⟨hZ, hxA⟩
          have b2 : x ∉ SB := fun h => hne (le_antisymm hxA.2 h.2.1)
          simp only [θ, indicator_of_mem b1, indicator_of_notMem b2, sub_zero]
      · have b1 : x ∉ SA := fun h => hxA h.2
        by_cases hxB : c ≤ u x ∧ u x ≤ r
        · refine hfin (1 - κ / (r - c)) (h4 hx ?_) ?_
          · rw [hUin x hZ, tent_right hlc hcr' hxB.1 hxB.2]; field_simp; ring
          · have b2 : x ∈ SB := ⟨hZ, hxB⟩
            simp only [θ, indicator_of_notMem b1, indicator_of_mem b2]; ring
        · have b2 : x ∉ SB := fun h => hxB h.2
          have b3 : tent l c r (u x) = 0 := by
            rcases le_total (u x) l with h | h
            · exact tent_of_le hlc hcr' h
            · refine tent_of_ge hlc hcr' ?_
              by_contra h5
              rcases le_total (u x) c with h6 | h6
              · exact hxA ⟨h, h6⟩
              · exact hxB ⟨h6, (not_le.1 h5).le⟩
          refine hfin 1 (h2 hx ?_) ?_
          · rw [hUin x hZ, b3]; ring
          · simp only [θ, indicator_of_notMem b1, indicator_of_notMem b2, sub_zero, add_zero]
    · have b1 : x ∉ SA := fun h => hZ h.1
      have b2 : x ∉ SB := fun h => hZ h.1
      refine hfin 1 (h2 hx ?_) ?_
      · rw [hUout x hZ]; ring
      · simp only [θ, indicator_of_notMem b1, indicator_of_notMem b2, sub_zero, add_zero]
  have hθ0 : 0 ≤ᵐ[mass ρ] θ := by
    filter_upwards [hgrad, causal_grad_ae hU, mass_ae hcr.timelike] with x h1 h2 h3
    rw [Pi.zero_apply, ← h1]
    exact pair_nonneg h2 (timelike_A h3).causal
  have iA : Integrable (SA.indicator (fun _ => κ / (c - l))) (mass ρ) :=
    (integrable_const _).indicator₀ hAm
  have iB : Integrable (SB.indicator (fun _ => κ / (r - c))) (mass ρ) :=
    (integrable_const _).indicator₀ hBm
  have iθ : Integrable θ (mass ρ) := (integrable_const _).add (iA.sub iB)
  have h1 := hcr.firstVar_le U hU hUp
  have h2 : firstVar (mass ρ) (grad u) (grad U) = ENNReal.ofReal (∫ x, θ x ∂(mass ρ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal iθ hθ0]
    exact lintegral_congr_ae (hgrad.mono fun x hx => by simp only [hx])
  rw [h2, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1
  have h3 : ∫ x, θ x ∂(mass ρ) = 1 + ((mass ρ).real SA * (κ / (c - l)) -
      (mass ρ).real SB * (κ / (r - c))) := by
    simp only [θ]
    have e1 : ∫ x, (SA.indicator (fun _ => κ / (c - l)) x - SB.indicator (fun _ => κ / (r - c)) x)
        ∂(mass ρ) = (mass ρ).real SA * (κ / (c - l)) - (mass ρ).real SB * (κ / (r - c)) := by
      rw [integral_sub iA iB, integral_indicator₀ hAm, integral_indicator₀ hBm]
      simp
    have e2 := integral_add (μ := mass ρ) (integrable_const (1 : ℝ)) (iA.sub iB)
    simp only [Pi.sub_apply] at e2
    rw [e2, e1]
    simp
  rw [h3] at h1
  have e : κ * ((mass ρ).real SA / (c - l) - (mass ρ).real SB / (r - c)) =
      (mass ρ).real SA * (κ / (c - l)) - (mass ρ).real SB * (κ / (r - c)) := by ring
  rw [e]; linarith

/-- `tentMod` is periodic. -/
lemma tentMod_periodic {u : (Fin (d + 1) → ℝ) → ℝ} (hu : Periodic u) {Z : Set (Fin (d + 1) → ℝ)}
    (hZ : PerSet Z) (κ l c r : ℝ) : Periodic (tentMod u Z κ l c r) := by
  classical
  intro x hx k
  simp only [tentMod, hZ x k, hu x hx k]

/-- **Crossing inequality for a past set.** If `Z` is a past set, the mass of the levels `[c, r]` of
`u` in `Z`, per unit of level, is at most that of the levels `[l, c]`. -/
theorem crossing_past {ρ u : (Fin (d + 1) → ℝ) → ℝ} [IsProbabilityMeasure (mass ρ)]
    (hcr : IsCritical ρ u) {Z : Set (Fin (d + 1) → ℝ)} (hZm : MeasurableSet Z) (hZp : PerSet Z)
    (hZ : ∀ x y, CausalLE x y → y ∈ Z → x ∈ Z) {l c r : ℝ} (hl : 0 ≤ l) (hlc : l < c)
    (hcr' : c < r) :
    (mass ρ).real (Z ∩ {x | c ≤ u x ∧ u x ≤ r}) / (r - c) ≤
      (mass ρ).real (Z ∩ {x | l ≤ u x ∧ u x ≤ c}) / (c - l) := by
  classical
  have a1 : 0 < c - l := sub_pos.2 hlc
  have a2 : 0 < r - c := sub_pos.2 hcr'
  set ε := min (c - l) (r - c) with hε
  have hε0 : 0 < ε := lt_min a1 a2
  have e1 : ε ≤ c - l := min_le_left _ _
  have e2 : ε ≤ r - c := min_le_right _ _
  have hT : ∀ y, 0 ≤ y → 0 ≤ ε * tent l c r y ∧ ε * tent l c r y ≤ y := by
    intro y hy
    refine ⟨mul_nonneg hε0.le (tent_nonneg hlc hcr' y), ?_⟩
    have h0 : tent l c r 0 = 0 := tent_of_le hlc hcr' hl
    have := (abs_le.1 (tent_lip hlc hcr' hε0.le e1 e2 hy)).2
    rw [h0] at this; linarith
  have hU : IsIsotone (tentMod u Z (-ε) l c r) := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · have h1 := hcr.isotone.mem_Icc x hx
      have h2 := hT _ h1.1
      by_cases h : x ∈ Z
      · simp only [tentMod, h, ite_true]; constructor <;> linarith [h1.1, h1.2]
      · simpa only [tentMod, h, ite_false] using h1
    · have h1 := hcr.isotone.isotone x hx y hy hxy
      have h2 := hT _ (hcr.isotone.mem_Icc x hx).1
      have h3 := (abs_le.1 (tent_lip hlc hcr' hε0.le e1 e2 h1)).2
      by_cases hyZ : y ∈ Z
      · have hxZ := hZ x y hxy hyZ
        simp only [tentMod, hyZ, hxZ, ite_true]; linarith
      · by_cases hxZ : x ∈ Z
        · simp only [tentMod, hyZ, hxZ, ite_true, ite_false]; linarith
        · simpa only [tentMod, hyZ, hxZ, ite_false] using h1
  have h := tentMod_variation hcr hZm hlc hcr' (κ := -ε) (by rwa [abs_neg, abs_of_pos hε0])
    (by rwa [abs_neg, abs_of_pos hε0]) hU (tentMod_periodic hcr.periodic hZp _ _ _ _)
  nlinarith

/-- **Crossing inequality for a future set.** If `Z` is a future set, the mass of the levels `[l, c]`
of `u` in `Z`, per unit of level, is at most that of the levels `[c, r]`. -/
theorem crossing_future {ρ u : (Fin (d + 1) → ℝ) → ℝ} [IsProbabilityMeasure (mass ρ)]
    (hcr : IsCritical ρ u) {Z : Set (Fin (d + 1) → ℝ)} (hZm : MeasurableSet Z) (hZp : PerSet Z)
    (hZ : ∀ x y, CausalLE x y → x ∈ Z → y ∈ Z) {l c r : ℝ} (hr : r ≤ 1) (hlc : l < c)
    (hcr' : c < r) :
    (mass ρ).real (Z ∩ {x | l ≤ u x ∧ u x ≤ c}) / (c - l) ≤
      (mass ρ).real (Z ∩ {x | c ≤ u x ∧ u x ≤ r}) / (r - c) := by
  classical
  have a1 : 0 < c - l := sub_pos.2 hlc
  have a2 : 0 < r - c := sub_pos.2 hcr'
  set ε := min (c - l) (r - c) with hε
  have hε0 : 0 < ε := lt_min a1 a2
  have e1 : ε ≤ c - l := min_le_left _ _
  have e2 : ε ≤ r - c := min_le_right _ _
  have hT : ∀ y, y ≤ 1 → 0 ≤ ε * tent l c r y ∧ ε * tent l c r y ≤ 1 - y := by
    intro y hy
    refine ⟨mul_nonneg hε0.le (tent_nonneg hlc hcr' y), ?_⟩
    have h0 : tent l c r 1 = 0 := tent_of_ge hlc hcr' hr
    have := (abs_le.1 (tent_lip hlc hcr' hε0.le e1 e2 hy)).1
    rw [h0] at this; linarith
  have hU : IsIsotone (tentMod u Z ε l c r) := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · have h1 := hcr.isotone.mem_Icc x hx
      have h2 := hT _ h1.2
      by_cases h : x ∈ Z
      · simp only [tentMod, h, ite_true]; constructor <;> linarith [h1.1, h1.2]
      · simpa only [tentMod, h, ite_false] using h1
    · have h1 := hcr.isotone.isotone x hx y hy hxy
      have h2 := hT _ (hcr.isotone.mem_Icc y hy).2
      have h3 := (abs_le.1 (tent_lip hlc hcr' hε0.le e1 e2 h1)).1
      by_cases hxZ : x ∈ Z
      · have hyZ := hZ x y hxy hxZ
        simp only [tentMod, hyZ, hxZ, ite_true]; linarith
      · by_cases hyZ : y ∈ Z
        · simp only [tentMod, hyZ, hxZ, ite_true, ite_false]; linarith
        · simpa only [tentMod, hyZ, hxZ, ite_false] using h1
  have h := tentMod_variation hcr hZm hlc hcr' (κ := ε) (by rwa [abs_of_pos hε0])
    (by rwa [abs_of_pos hε0]) hU (tentMod_periodic hcr.periodic hZp _ _ _ _)
  nlinarith

end EntropicTime.Sobolev
