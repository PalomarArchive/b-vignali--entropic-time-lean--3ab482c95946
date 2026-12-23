module

public import Mathlib
public import EntropicTime.RanksPlusNull

/-!
# A jump of the entropic time spreads along a null segment (Proposition 11.5), on a flat slab: the proof
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace EntropicTime.Ranks

open EntropicTime EntropicTime.Sobolev

variable {d : ℕ}

lemma one_le_norm_shift {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ ‖sp (shift k)‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  have h1 : ‖sp (shift k) i‖ ≤ ‖sp (shift k)‖ := PiLp.norm_apply_le _ i
  refine le_trans ?_ h1
  have h2 : sp (shift k) i = (k i : ℝ) := rfl
  rw [h2, Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

lemma inj_of_near {S : Set (Fin (d + 1) → ℝ)} {P : Fin (d + 1) → ℝ}
    (h : ∀ z ∈ S, ‖sp z - sp P‖ < 1 / 2) : ∀ x ∈ S, ∀ k : Fin d → ℤ, x + shift k ∈ S → k = 0 := by
  intro x hx k hk
  by_contra hne
  have h1 := h _ hx
  have h2 := h _ hk
  rw [sp_add] at h2
  have h3 : ‖sp (shift k)‖ ≤ ‖sp x + sp (shift k) - sp P‖ + ‖sp x - sp P‖ := by
    have := norm_sub_le (sp x + sp (shift k) - sp P) (sp x - sp P)
    convert this using 2; abel
  linarith [one_le_norm_shift hne]

section step
variable {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M) (hcr : IsCritical ρ u)
include hb hcr

lemma mass_real_mono {A B : Set (Fin (d + 1) → ℝ)}
    (h : ∀ x ∈ openSlab d, x ∈ A → x ∈ B) : (mass ρ).real A ≤ (mass ρ).real B := by
  have := hb.isProbabilityMeasure
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  exact mass_ae (ae_box_interior.mono fun x hx => h x hx.2)

/-- The comparison of volumes under a point `q`. -/
lemma past_step {q : Fin (d + 1) → ℝ} {l c δ : ℝ} (hl : 0 ≤ l) (hlc : l < c) (hδ : 0 < δ)
    {SB SW : Set (Fin (d + 1) → ℝ)} (hBm : MeasurableSet SB) (hWm : MeasurableSet SW)
    (hBt : volume SB ≠ ⊤) (hWs : SW ⊆ slab d)
    (hinj : ∀ x ∈ SW, ∀ k : Fin d → ℤ, x + shift k ∈ SW → k = 0)
    (hW : ∀ z ∈ SW, CausalLE z q ∧ c ≤ u z ∧ u z ≤ c + δ)
    (hB : ∀ z ∈ openSlab d, CausalLE z q → l ≤ u z → z ∈ SB) :
    m * volume.real SW / δ ≤ M * volume.real SB / (c - l) := by
  have := hb.isProbabilityMeasure
  have hM : 0 < M := hb.pos.trans_le hb.le
  have key := crossing_past hcr (Z := per {x | CausalLE x q})
    (measurableSet_per (isClosed_past q).measurableSet) (perSet_per _)
    (by rintro x y hxy ⟨k, hk⟩; exact ⟨k, causalLE_trans ((causalLE_shift k).2 hxy) hk⟩)
    hl hlc (show c < c + δ by linarith)
  rw [add_sub_cancel_left] at key
  have h1 : m * volume.real SW ≤ (mass ρ).real (per SW) := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (le_mass_per hb hWm hWs hinj)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.pos.le] at h
  have h2 : (mass ρ).real (per SB) ≤ M * volume.real SB := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt) (mass_per_le hb hBm)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM.le] at h
  have h3 := mass_real_mono hb hcr (A := per SW)
    (B := per {x | CausalLE x q} ∩ {x | c ≤ u x ∧ u x ≤ c + δ}) (by
      rintro x hx ⟨k, hk⟩
      obtain ⟨a1, a2⟩ := hW _ hk
      rw [hcr.periodic x (openSlab_subset hx)] at a2
      exact ⟨⟨k, a1⟩, a2⟩)
  have h4 := mass_real_mono hb hcr (B := per SB)
    (A := per {x | CausalLE x q} ∩ {x | l ≤ u x ∧ u x ≤ c}) (by
      rintro x hx ⟨⟨k, hk⟩, h5, -⟩
      refine ⟨k, hB _ ?_ hk ?_⟩
      · have : (x + shift k) 0 = x 0 := by simp
        change (x + shift k) 0 ∈ Ioo (0 : ℝ) 1
        rw [this]; exact hx
      · rwa [hcr.periodic x (openSlab_subset hx)])
  calc m * volume.real SW / δ ≤ _ := by gcongr; exact h1.trans h3
    _ ≤ _ := key
    _ ≤ _ := by
        have : 0 < c - l := sub_pos.2 hlc
        gcongr; exact h4.trans h2

/-- The comparison of volumes above a point `q`. -/
lemma future_step {q : Fin (d + 1) → ℝ} {c r δ : ℝ} (hr : r ≤ 1) (hcr' : c < r) (hδ : 0 < δ)
    {SB SW : Set (Fin (d + 1) → ℝ)} (hBm : MeasurableSet SB) (hWm : MeasurableSet SW)
    (hBt : volume SB ≠ ⊤) (hWs : SW ⊆ slab d)
    (hinj : ∀ x ∈ SW, ∀ k : Fin d → ℤ, x + shift k ∈ SW → k = 0)
    (hW : ∀ z ∈ SW, CausalLE q z ∧ c - δ ≤ u z ∧ u z ≤ c)
    (hB : ∀ z ∈ openSlab d, CausalLE q z → u z ≤ r → z ∈ SB) :
    m * volume.real SW / δ ≤ M * volume.real SB / (r - c) := by
  have := hb.isProbabilityMeasure
  have hM : 0 < M := hb.pos.trans_le hb.le
  have key := crossing_future hcr (Z := per {x | CausalLE q x})
    (measurableSet_per (isClosed_future q).measurableSet) (perSet_per _)
    (by rintro x y hxy ⟨k, hk⟩; exact ⟨k, causalLE_trans hk ((causalLE_shift k).2 hxy)⟩)
    hr (show c - δ < c by linarith) hcr'
  rw [sub_sub_cancel] at key
  have h1 : m * volume.real SW ≤ (mass ρ).real (per SW) := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (le_mass_per hb hWm hWs hinj)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.pos.le] at h
  have h2 : (mass ρ).real (per SB) ≤ M * volume.real SB := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt) (mass_per_le hb hBm)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM.le] at h
  have h3 := mass_real_mono hb hcr (A := per SW)
    (B := per {x | CausalLE q x} ∩ {x | c - δ ≤ u x ∧ u x ≤ c}) (by
      rintro x hx ⟨k, hk⟩
      obtain ⟨a1, a2⟩ := hW _ hk
      rw [hcr.periodic x (openSlab_subset hx)] at a2
      exact ⟨⟨k, a1⟩, a2⟩)
  have h4 := mass_real_mono hb hcr (B := per SB)
    (A := per {x | CausalLE q x} ∩ {x | c ≤ u x ∧ u x ≤ r}) (by
      rintro x hx ⟨⟨k, hk⟩, -, h5⟩
      refine ⟨k, hB _ ?_ hk ?_⟩
      · have : (x + shift k) 0 = x 0 := by simp
        change (x + shift k) 0 ∈ Ioo (0 : ℝ) 1
        rw [this]; exact hx
      · rwa [hcr.periodic x (openSlab_subset hx)])
  calc m * volume.real SW / δ ≤ _ := by gcongr; exact h1.trans h3
    _ ≤ _ := key
    _ ≤ _ := by
        have : 0 < r - c := sub_pos.2 hcr'
        gcongr; exact h4.trans h2

end step

lemma vertex_norm_le {R h : ℝ} (hR : 0 < R) (hh : 0 < h) (hhR : h ≤ R) {e : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) : ‖vertex R h e‖ ≤ R / 8 := by
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · change ‖(R + h) / 16‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  · change ‖(R / 16) * e j‖ ≤ _
    have := PiLp.norm_apply_le e j
    rw [he] at this
    rw [norm_mul, Real.norm_eq_abs (R / 16), abs_of_pos (by linarith)]
    nlinarith [norm_nonneg (e j)]

lemma measurableSet_above {T : EuclideanSpace ℝ (Fin d) → ℝ} (hT : ∀ x y, T x - T y ≤ ‖x - y‖)
    (q : Fin (d + 1) → ℝ) : MeasurableSet (above T q) := by
  have hc : Continuous T := by
    refine (LipschitzWith.of_le_add (f := T) fun x y => ?_).continuous
    rw [dist_eq_norm]; linarith [hT x y]
  have h1 : IsClosed {z : Fin (d + 1) → ℝ | T (sp z) ≤ z 0} :=
    isClosed_le (hc.comp continuous_sp) (continuous_apply 0)
  exact (h1.inter (isClosed_past q)).measurableSet

lemma measurableSet_diamond (q : Fin (d + 1) → ℝ) : MeasurableSet (diamond q) :=
  (isOpen_chron_future 0).measurableSet.inter (isClosed_past q).measurableSet

lemma unsplit_self (x : Fin (d + 1) → ℝ) : unsplit (x 0, sp x) = x := by
  ext i; exact Fin.cases rfl (fun _ => rfl) i

/-- What the scale `R` gives near `P`: the graph of the level `a` of `w` contains the null segment of
length `R` around `P` in the direction `e`. -/
def HasSeg (w : (Fin (d + 1) → ℝ) → ℝ) (P : Fin (d + 1) → ℝ) (a R : ℝ)
    (e : EuclideanSpace ℝ (Fin d)) : Prop := ∀ r, |r| ≤ R → height w P a (r • e) = r

section main
variable {k : ℕ} {ρ u : (Fin (k + 1 + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
  (hcr : IsCritical ρ u) {P : Fin (k + 1 + 1) → ℝ} (hP : P ∈ openSlab (k + 1)) {a : ℝ}
  (h1 : liminf (ext u) (𝓝 P) < a) (h2 : a < limsup (ext u) (𝓝 P))
include hb hcr hP h1 h2

/-- At small scales the first alternative of Lemma 11.4 is impossible. -/
lemma not_good_past : ∃ R₀ > 0, ∀ R, R ≤ R₀ → ∀ h e, ¬ Thin.Good (height (ext u) P a) R h e := by
  have hw := isGlobal_ext_of_isotone hcr.isotone
  obtain ⟨C, hC, hvol⟩ := volume_thin k
  have hM : 0 < M := hb.pos.trans_le hb.le
  have hm := hb.pos
  set hi := limsup (ext u) (𝓝 P) with hhi
  have hlo : 0 ≤ liminf (ext u) (𝓝 P) := le_liminf_of_le (bddU hw P).isCoboundedUnder_ge
    (Eventually.of_forall fun x => (hw.mem_Icc x).1)
  set l := (a + hi) / 2 with hl
  have hg : 0 < hi - l := by linarith
  set δ := m * (hi - l) / (2 * M * C) with hδ
  have hδ0 : 0 < δ := by positivity
  have hev : ∀ᶠ y in 𝓝 P, ext u y < hi + δ ∧ y ∈ openSlab (k + 1) :=
    (eventually_lt_of_limsup_lt (show hi < hi + δ by linarith) (bddU hw P)).and
      (openSlab_mem_nhds hP)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min η 1, lt_min hη one_pos, fun R hRη h e g => ?_⟩
  have hh := g.h_pos
  have hR : 0 < R := hh.trans_le g.h_le
  set q₀ := vertex R h e with hq₀
  have hqn : ‖q₀‖ ≤ R / 8 := vertex_norm_le hR hh g.h_le g.norm_e
  obtain ⟨hq1, hq2⟩ := hball (y := P + q₀) (by
    rw [dist_eq_norm, add_sub_cancel_left]; linarith [min_le_left η 1])
  obtain ⟨v1, v2, v3⟩ := hvol _ _ _ _ g
  have hcau : ∀ z, CausalLE (z + -P) q₀ ↔ CausalLE z (P + q₀) := fun z => by
    unfold CausalLE; rw [show q₀ - (z + -P) = P + q₀ - z by abel]
  have htr : ∀ S : Set (Fin (k + 1 + 1) → ℝ), volume ((fun z => z + -P) ⁻¹' S) = volume S := fun S =>
    measure_preimage_add_right volume _ S
  have hchr : ∀ z, ChronLT 0 (z + -P) ↔ ChronLT P z := fun z => by
    unfold ChronLT; rw [sub_zero, sub_eq_add_neg]
  have hBt : volume (above (height (ext u) P a) q₀) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v3) v1
  have hWo : ∀ z, z + -P ∈ diamond q₀ → z ∈ openSlab (k + 1) := by
    rintro z ⟨a1, a2⟩
    have b1 := chronLT_def.1 ((hchr z).1 a1)
    have b2 := time_le ((hcau z).1 a2)
    exact ⟨by linarith [norm_nonneg (sp z - sp P), hP.1], by linarith [hq2.2]⟩
  have key := past_step hb hcr (q := P + q₀) (l := l) (c := hi) (δ := δ) (by linarith) (by linarith) hδ0
    (SB := (fun z => z + -P) ⁻¹' above (height (ext u) P a) q₀)
    (SW := (fun z => z + -P) ⁻¹' diamond q₀)
    ((measurable_add_const _) (measurableSet_above g.lip _))
    ((measurable_add_const _) (measurableSet_diamond _)) (by rwa [htr])
    (fun z hz => openSlab_subset (hWo z hz))
    (inj_of_near (P := P) (by
      rintro z ⟨a1, a2⟩
      have b1 := chronLT_def.1 ((hchr z).1 a1)
      have b2 := time_le ((hcau z).1 a2)
      have b3 : (P + q₀) 0 = P 0 + (R + h) / 16 := rfl
      have := g.h_le
      have := min_le_right η 1
      linarith))
    (by
      rintro z hz
      have hzo := hWo z hz
      rw [← ext_of_mem u hzo]
      exact ⟨(hcau z).1 hz.2, limsup_le_of_chron hw ((hchr z).1 hz.1),
        (hw.isotone _ _ ((hcau z).1 hz.2)).trans hq1.le⟩)
    (by
      intro z hzo hzq hlz
      refine ⟨?_, (hcau z).2 hzq⟩
      by_contra hc
      have h3 := le_of_lt_height hw h1.le h2 (not_le.1 hc)
      have h4 : P + unsplit ((z + -P) 0, sp (z + -P)) = z := by
        rw [unsplit_self]; abel
      simp only [h4, ext_of_mem u hzo] at h3
      linarith)
  rw [measureReal_def, measureReal_def, htr, htr] at key
  have v1' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v3) v1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at v1'
  have v2' := ENNReal.toReal_pos v2.ne' v3
  set VW := (volume (diamond q₀)).toReal
  set VB := (volume (above (height (ext u) P a) q₀)).toReal
  have e1 : m * VW / δ = 2 * (M * (C * VW) / (hi - l)) := by rw [hδ]; field_simp
  have e2 : M * VB / (hi - l) ≤ M * (C * VW) / (hi - l) := by gcongr
  have e3 : 0 < M * (C * VW) / (hi - l) := by positivity
  linarith

/-- At small scales the time-reversed alternative of Lemma 11.4 is impossible. -/
lemma not_good_future : ∃ R₀ > 0, ∀ R, R ≤ R₀ → ∀ h e,
    ¬ Thin.Good (fun x => -height (ext u) P a x) R h e := by
  have hw := isGlobal_ext_of_isotone hcr.isotone
  obtain ⟨C, hC, hvol⟩ := volume_thin k
  have hM : 0 < M := hb.pos.trans_le hb.le
  have hm := hb.pos
  set lo := liminf (ext u) (𝓝 P) with hlo
  have hhi : limsup (ext u) (𝓝 P) ≤ 1 := limsup_le_of_le (bddL hw P).isCoboundedUnder_le
    (Eventually.of_forall fun x => (hw.mem_Icc x).2)
  have hg : 0 < a - lo := by linarith
  set δ := m * (a - lo) / (2 * M * C) with hδ
  have hδ0 : 0 < δ := by positivity
  have hev : ∀ᶠ y in 𝓝 P, lo - δ < ext u y ∧ y ∈ openSlab (k + 1) :=
    (eventually_lt_of_lt_liminf (show lo - δ < lo by linarith) (bddL hw P)).and
      (openSlab_mem_nhds hP)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min η 1, lt_min hη one_pos, fun R hRη h e g₀ => ?_⟩
  -- the point reflection
  set T : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun x => -height (ext u) P a (-x) with hT
  have g : Thin.Good T R h (-e) :=
    { lip := fun x y => by
        have := g₀.lip (-x) (-y)
        rwa [show -x - -y = -(x - y) by abel, norm_neg] at this
      zero := by simpa [hT] using g₀.zero
      norm_e := by rw [norm_neg, g₀.norm_e]
      h_pos := g₀.h_pos
      h_le := g₀.h_le
      near := by simpa only [hT, smul_neg, neg_neg] using g₀.near
      far := fun x hx => g₀.far (-x) (by rwa [norm_neg]) }
  have hh := g.h_pos
  have hR : 0 < R := hh.trans_le g.h_le
  set q₀ := vertex R h (-e) with hq₀
  have hqn : ‖q₀‖ ≤ R / 8 := vertex_norm_le hR hh g.h_le g.norm_e
  obtain ⟨hq1, hq2⟩ := hball (y := P - q₀) (by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith [min_le_left η 1])
  obtain ⟨v1, v2, v3⟩ := hvol _ _ _ _ g
  have hcau : ∀ z, CausalLE (P - z) q₀ ↔ CausalLE (P - q₀) z := fun z => by
    unfold CausalLE; rw [show q₀ - (P - z) = z - (P - q₀) by abel]
  have htr : ∀ S : Set (Fin (k + 1 + 1) → ℝ), MeasurableSet S →
      volume ((fun z => P - z) ⁻¹' S) = volume S := fun S hS =>
    (Measure.measurePreserving_sub_left volume P).measure_preimage hS.nullMeasurableSet
  have hchr : ∀ z, ChronLT 0 (P - z) ↔ ChronLT z P := fun z => by
    unfold ChronLT; rw [sub_zero]
  have hBt : volume (above T q₀) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v3) v1
  have hWo : ∀ z, P - z ∈ diamond q₀ → z ∈ openSlab (k + 1) := by
    rintro z ⟨a1, a2⟩
    have b1 := chronLT_def.1 ((hchr z).1 a1)
    have b2 := time_le ((hcau z).1 a2)
    exact ⟨by linarith [hq2.1], by linarith [norm_nonneg (sp P - sp z), hP.2]⟩
  have key := future_step hb hcr (q := P - q₀) (c := lo) (r := a) (δ := δ) (by linarith) h1 hδ0
    (SB := (fun z => P - z) ⁻¹' above T q₀)
    (SW := (fun z => P - z) ⁻¹' diamond q₀)
    ((measurable_const_sub _) (measurableSet_above g.lip _))
    ((measurable_const_sub _) (measurableSet_diamond _))
    (by rwa [htr _ (measurableSet_above g.lip _)])
    (fun z hz => openSlab_subset (hWo z hz))
    (inj_of_near (P := P) (by
      rintro z ⟨a1, a2⟩
      have b1 := chronLT_def.1 ((hchr z).1 a1)
      have b2 := time_le ((hcau z).1 a2)
      have b3 : (P - q₀) 0 = P 0 - (R + h) / 16 := rfl
      have := g.h_le
      have := min_le_right η 1
      rw [norm_sub_rev]
      linarith))
    (by
      rintro z hz
      have hzo := hWo z hz
      rw [← ext_of_mem u hzo]
      exact ⟨(hcau z).1 hz.2, hq1.le.trans (hw.isotone _ _ ((hcau z).1 hz.2)),
        le_liminf_of_chron hw ((hchr z).1 hz.1)⟩)
    (by
      intro z hzo hzq hlz
      refine ⟨?_, (hcau z).2 hzq⟩
      by_contra hc
      have hc := not_le.1 hc
      have e1 : sp (P - z) = -sp (z + -P) := by rw [← sub_eq_add_neg, sp_sub, sp_sub]; abel
      have e2 : (P - z) 0 = -(z + -P) 0 := by
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring
      simp only [hT] at hc
      rw [e1, e2, neg_neg, neg_lt_neg_iff] at hc
      have h3 := lt_of_height_lt hw h1.le h2 hc
      have h4 : P + unsplit ((z + -P) 0, sp (z + -P)) = z := by
        rw [unsplit_self]; abel
      rw [h4, ext_of_mem u hzo] at h3
      linarith)
  rw [measureReal_def, measureReal_def, htr _ (measurableSet_above g.lip _),
    htr _ (measurableSet_diamond _)] at key
  have v1' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v3) v1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at v1'
  have v2' := ENNReal.toReal_pos v2.ne' v3
  set VW := (volume (diamond q₀)).toReal
  set VB := (volume (above T q₀)).toReal
  have e1 : m * VW / δ = 2 * (M * (C * VW) / (a - lo)) := by rw [hδ]; field_simp
  have e2 : M * VB / (a - lo) ≤ M * (C * VW) / (a - lo) := by gcongr
  have e3 : 0 < M * (C * VW) / (a - lo) := by positivity
  linarith

/-- The graph of every level in the gap contains a null segment centred at `P`. -/
lemma exists_hasSeg : ∃ R > 0, ∃ e, ‖e‖ = 1 ∧ HasSeg (ext u) P a R e := by
  have hw := isGlobal_ext_of_isotone hcr.isotone
  obtain ⟨R₁, hR₁, H₁⟩ := not_good_past hb hcr hP h1 h2
  obtain ⟨R₂, hR₂, H₂⟩ := not_good_future hb hcr hP h1 h2
  have hR : 0 < min R₁ R₂ := lt_min hR₁ hR₂
  refine ⟨min R₁ R₂, hR, ?_⟩
  rcases Thin.dichotomy (height_lip hw h1.le h2) (height_zero hw h1.le h2) hR with
    h | ⟨h, e, hg⟩ | ⟨h, e, hg⟩
  · exact h
  · exact absurd hg (H₁ _ (min_le_left _ _) h e)
  · exact absurd hg (H₂ _ (min_le_right _ _) h e)

end main

lemma height_mono {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) {P : Fin (d + 1) → ℝ} {a b : ℝ}
    (h1 : liminf w (𝓝 P) ≤ a) (hab : a ≤ b) (h2 : b < limsup w (𝓝 P))
    (x : EuclideanSpace ℝ (Fin d)) : height w P a x ≤ height w P b x :=
  csInf_le_csInf (height_bdd hw h1 (hab.trans_lt h2) x) (height_nonempty hw (h1.trans hab) h2 x)
    fun _ ht => lt_of_le_of_lt hab ht

lemma HasSeg.mono {w : (Fin (d + 1) → ℝ) → ℝ} {P : Fin (d + 1) → ℝ} {a R R' : ℝ}
    {e : EuclideanSpace ℝ (Fin d)} (h : HasSeg w P a R e) (hR : R' ≤ R) : HasSeg w P a R' e :=
  fun r hr => h r (hr.trans hR)

/-- The null segments of two levels in the gap have the same direction. -/
lemma HasSeg.direction {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) {P : Fin (d + 1) → ℝ} {a b R : ℝ}
    (h1 : liminf w (𝓝 P) ≤ a) (hab : a ≤ b) (h2 : b < limsup w (𝓝 P)) (hR : 0 < R)
    {e e' : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (hs : HasSeg w P a R e) (hs' : HasSeg w P b R e') : e = e' := by
  have h3 := height_mono hw h1 hab h2 (R • e)
  rw [hs R (by rw [abs_of_pos hR])] at h3
  have h4 := hs' (-R) (by rw [abs_neg, abs_of_pos hR])
  have h5 := height_lip hw (h1.trans hab) h2 (R • e) ((-R) • e')
  rw [h4, show R • e - (-R) • e' = R • (e + e') by module, norm_smul, Real.norm_eq_abs,
    abs_of_pos hR] at h5
  have h6 : 2 ≤ ‖e + e'‖ := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hR
    linarith
  have h7 : ‖e + e'‖ = ‖e‖ + ‖e'‖ :=
    le_antisymm (norm_add_le _ _) (by rw [he, he']; linarith)
  exact (sameRay_iff_of_norm_eq (by rw [he, he'])).1 (sameRay_iff_norm_add.2 h7)

lemma point_eq (P : Fin (d + 1) → ℝ) (r : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    P + r • nullVec e = P + unsplit (r, r • e) := by
  congr 1
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [nullVec, unsplit]

/-- On the null segment of the level `a`, the lower limit is at most `a` and the upper one at least
`a`. -/
lemma HasSeg.limits {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) {P : Fin (d + 1) → ℝ} {a R : ℝ}
    (h1 : liminf w (𝓝 P) ≤ a) (h2 : a < limsup w (𝓝 P)) {e : EuclideanSpace ℝ (Fin d)}
    (hs : HasSeg w P a R e) {r : ℝ} (hr : |r| ≤ R) :
    liminf w (𝓝 (P + r • nullVec e)) ≤ a ∧ a ≤ limsup w (𝓝 (P + r • nullVec e)) := by
  rw [point_eq]
  have hrec : ∀ z : Fin (d + 1) → ℝ, z = P + unsplit ((z - P) 0, sp (z - P)) := fun z => by
    rw [unsplit_self]; abel
  have hr' := hs r hr
  constructor
  · refine liminf_le_of_chron hw fun z hz => ?_
    rw [hrec z] at hz ⊢
    rw [chronLT_unsplit] at hz
    refine le_of_lt_height hw h1 h2 ?_
    have := height_lip hw h1 h2 (r • e) (sp (z - P))
    linarith
  · refine le_limsup_of_chron hw fun z hz => ?_
    rw [hrec z] at hz ⊢
    rw [chronLT_unsplit] at hz
    refine (lt_of_height_lt hw h1 h2 ?_).le
    have := height_lip hw h1 h2 (sp (z - P)) (r • e)
    linarith

/-- **A jump lives on a light ray** (Proposition 11.5), on the flat slab `[0, 1] × ℝ ^ d / ℤ ^ d` with
`d = k + 1 ≥ 1`, that is in every spacetime dimension `D = d + 1 ≥ 2`.

Let the density `ρ` satisfy `m ≤ ρ ≤ M` almost everywhere, with `0 < m`, and let `u` be a maximizer of
the entropy. If the upper limit of `u` at the interior point `P` is larger than its lower limit, there
is a null direction `(1, e)` such that, for all `a < b` strictly between the two limits, `u` jumps
across `(a, b)` at every point of an open null segment of direction `(1, e)` centred at `P`.

Comparison with the article. (i) The article treats a region of a globally hyperbolic spacetime, in
the setting (G); here the metric is flat, the sections are unit flat tori and the faces are `t = 0` and
`t = 1`. (ii) The envelopes `τ*_-`, `τ*^+` of the article are the lower and upper limits written here,
because `u` is isotone. (iii) The conclusion is slightly stronger: the article gives the segment for
some pair `a < b`; here one direction serves all pairs in the gap, the length depending on the pair.
(iv) The proof does not use the trajectories of the optimal current: the crossing inequality comes from
the first variation. -/
theorem jump_along_null_segment {k : ℕ} {ρ u : (Fin (k + 1 + 1) → ℝ) → ℝ} {m M : ℝ}
    (hb : HasBounds ρ m M) (hu : IsMaximizer ρ u) {P : Fin (k + 1 + 1) → ℝ}
    (hP : P ∈ openSlab (k + 1)) (hj : liminf u (𝓝 P) < limsup u (𝓝 P)) :
    ∃ e : EuclideanSpace ℝ (Fin (k + 1)), ‖e‖ = 1 ∧ ∀ a b, liminf u (𝓝 P) < a → a < b →
      b < limsup u (𝓝 P) → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ s ∈ Ioo (-ℓ) ℓ, P + s • nullVec e ∈ openSlab (k + 1) ∧
        liminf u (𝓝 (P + s • nullVec e)) < a ∧ b < limsup u (𝓝 (P + s • nullVec e)) := by
  have hcr := isCritical_of_maximizer hb hu
  have hw := isGlobal_ext_of_isotone hcr.isotone
  have heq : ∀ z ∈ openSlab (k + 1), liminf (ext u) (𝓝 z) = liminf u (𝓝 z) ∧
      limsup (ext u) (𝓝 z) = limsup u (𝓝 z) := fun z hz =>
    ⟨liminf_congr (ext_eventuallyEq u hz), limsup_congr (ext_eventuallyEq u hz)⟩
  rw [← (heq P hP).1, ← (heq P hP).2] at hj ⊢
  set lo := liminf (ext u) (𝓝 P)
  set hi := limsup (ext u) (𝓝 P)
  obtain ⟨R₀, hR₀, e, he, hs₀⟩ := exists_hasSeg hb hcr hP (a := (lo + hi) / 2) (by linarith) (by linarith)
  -- every level of the gap has a null segment in the direction `e`
  have hall : ∀ a, lo < a → a < hi → ∃ R > 0, HasSeg (ext u) P a R e := by
    intro a h1 h2
    obtain ⟨R, hR, e', he', hs⟩ := exists_hasSeg hb hcr hP h1 h2
    have hR' : 0 < min R R₀ := lt_min hR hR₀
    refine ⟨R, hR, ?_⟩
    rcases le_total a ((lo + hi) / 2) with h | h
    · rw [← HasSeg.direction hw h1.le h (by linarith) hR' he' he (hs.mono (min_le_left _ _))
        (hs₀.mono (min_le_right _ _))]
      exact hs
    · rw [HasSeg.direction hw (a := (lo + hi) / 2) (by linarith) h h2 hR' he he'
        (hs₀.mono (min_le_right _ _)) (hs.mono (min_le_left _ _))]
      exact hs
  refine ⟨e, he, fun a b h1 hab h2 => ?_⟩
  obtain ⟨R₁, hR₁, s₁⟩ := hall ((lo + a) / 2) (by linarith) (by linarith)
  obtain ⟨R₂, hR₂, s₂⟩ := hall ((b + hi) / 2) (by linarith) (by linarith)
  have hopen : ∀ᶠ s : ℝ in 𝓝 0, P + s • nullVec e ∈ openSlab (k + 1) := by
    have hc : Continuous fun s : ℝ => P + s • nullVec e := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by simpa using openSlab_mem_nhds hP)
  obtain ⟨R₃, hR₃, s₃⟩ := Metric.eventually_nhds_iff.1 hopen
  refine ⟨min R₃ (min R₁ R₂), lt_min hR₃ (lt_min hR₁ hR₂), fun s hs => ?_⟩
  have hs' : |s| < min R₃ (min R₁ R₂) := abs_lt.2 hs
  have hs3 : |s| < R₃ := hs'.trans_le (min_le_left _ _)
  have hs1 : |s| ≤ R₁ := (hs'.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hs2 : |s| ≤ R₂ := (hs'.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hz := s₃ (y := s) (by rwa [Real.dist_eq, sub_zero])
  refine ⟨hz, ?_, ?_⟩
  · rw [← (heq _ hz).1]
    have := (s₁.limits hw (by linarith) (by linarith) hs1).1
    linarith
  · rw [← (heq _ hz).2]
    have := (s₂.limits hw (by linarith) (by linarith) hs2).2
    linarith

end EntropicTime.Ranks
