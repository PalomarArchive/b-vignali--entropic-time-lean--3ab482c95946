module

public import Mathlib
public import EntropicTime.Jump7

/-!
# A jump without defect: uniqueness of the maximizer

The measure `ρ dt dx` on the cylinder, its representation by trajectories, and the uniqueness, at every
point off the null segment, of an isotone function whose differential is `du` almost everywhere.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff Pointwise

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump

variable {L c : ℝ}

/-- The measure `ρ dt dx` on the cylinder `[0, 1] × ℝ / L ℤ`, in the fundamental domain
`[0, 1] × [0, L)`. -/
noncomputable def massL (L : ℝ) (ρ : (Fin (1 + 1) → ℝ) → ℝ) : Measure (Fin (1 + 1) → ℝ) :=
  (volume.restrict (cell L)).withDensity fun x => ENNReal.ofReal (ρ x)

/-- The same measure in the cylinder cut along the null segment. -/
noncomputable def massCut (L : ℝ) (ρ : (Fin (1 + 1) → ℝ) → ℝ) : Measure (Fin (1 + 1) → ℝ) :=
  (volume.restrict (cutSlab L)).withDensity fun x => ENNReal.ofReal (ρ x)

lemma fderivWithin_periodicL {f : (Fin (1 + 1) → ℝ) → ℝ} (hf : PeriodicL L f)
    {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) (n : ℤ) :
    fderivWithin ℝ f (slab 1) (x + shiftL L n) = fderivWithin ℝ f (slab 1) x := by
  have h1 : shiftL L n +ᵥ slab 1 = slab 1 := by
    ext y
    rw [mem_vadd_set_iff_neg_vadd_mem]
    simp [slab]
  have h2 := fderivWithin_comp_add_right (𝕜 := ℝ) (f := f) (s := slab 1) (x := x) (shiftL L n)
  rw [h1] at h2
  rw [← h2]
  exact fderivWithin_congr (fun y hy => hf y hy n) (hf x hx n)

lemma grad_periodicL {f : (Fin (1 + 1) → ℝ) → ℝ} (hf : PeriodicL L f) : PeriodicL L (grad f) :=
  fun x hx n => by simp only [grad, fderivWithin_periodicL hf hx n]

/-- The entropy of a periodic field is the same in the two fundamental domains. -/
lemma entropy_massL (hL : 0 < L) {ρ : (Fin (1 + 1) → ℝ) → ℝ} (hρ : ∀ S, MeasurableSet S → S ⊆ slab 1 → AEMeasurable ρ (volume.restrict S))
    (hρp : PeriodicL L ρ) {p : (Fin (1 + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin 1)}
    (hp : PeriodicL L p) : entropy (massL L ρ) p = entropy (massCut L ρ) p := by
  have key : ∀ f : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞,
      ∫⁻ x, f (p x) ∂(massL L ρ) = ∫⁻ x, f (p x) ∂(massCut L ρ) := by
    intro f
    have m1 : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (volume.restrict (cell L)) :=
      (hρ _ measurableSet_cell fun x hx => hx.1).ennreal_ofReal
    have m2 : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (volume.restrict (cutSlab L)) :=
      (hρ _ isOpen_cutSlab.measurableSet fun x hx => Ioo_subset_Icc_self hx.1).ennreal_ofReal
    rw [massL, massCut, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ m1
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ m2
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine lintegral_cell hL fun x hx n => ?_
    have hxs : x ∈ slab 1 := Ioo_subset_Icc_self hx
    simp only [Pi.mul_apply, hρp x hxs n, hp x hxs n]
  rw [entropy, entropy, eintegral, eintegral, key fun v => (F v).toENNReal,
    key fun v => (-F v).toENNReal]

/-! ### Uniqueness -/

/-- A monotone function on `(0, 1)` with values in `[0, 1]` and derivative `1` almost everywhere is the
identity. -/
lemma eq_id_of_deriv_one {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo 0 1))
    (h01 : ∀ s ∈ Ioo (0 : ℝ) 1, f s ∈ Icc (0 : ℝ) 1)
    (hd : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), HasDerivAt f 1 s) :
    ∀ s ∈ Ioo (0 : ℝ) 1, f s = s := by
  have aux : ∀ p q α β : ℝ, 0 ≤ p → p < q → q ≤ 1 → (∀ s ∈ Ioo p q, f s ∈ Icc α β) →
      q - p ≤ β - α := by
    intro p q α β hp hpq hq hαβ
    have hsub : Ioo p q ⊆ Ioo 0 1 := Ioo_subset_Ioo hp hq
    set S := Ioo p q ∩ ({s | DifferentiableAt ℝ f s} ∩ {s | deriv f s = 1}) with hS
    have hSm : MeasurableSet S := measurableSet_Ioo.inter ((measurableSet_of_differentiableAt ℝ f).inter
      (measurable_deriv f (measurableSet_singleton 1)))
    have h1 : volume S = ENNReal.ofReal (q - p) := by
      rw [← Real.volume_Ioo]
      refine measure_congr ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hd] with s hs
      exact ⟨fun h => h.1, fun h => ⟨h, (hs (hsub h)).differentiableAt, (hs (hsub h)).deriv⟩⟩
    have h2 := lintegral_deriv_eq_volume_image_of_monotoneOn hSm
      (fun s hs => hs.2.1.hasDerivAt.hasDerivWithinAt)
      (hf.mono (inter_subset_left.trans hsub))
    have h3 : ∫⁻ s in S, ENNReal.ofReal (deriv f s) = volume S := by
      rw [setLIntegral_congr_fun hSm (g := fun _ => 1) fun s hs => by
        rw [show deriv f s = 1 from hs.2.2, ENNReal.ofReal_one]]
      simp
    have h4 : volume (f '' S) ≤ ENNReal.ofReal (β - α) := by
      rw [← Real.volume_Icc]
      exact measure_mono (by rintro _ ⟨s, hs, rfl⟩; exact hαβ s hs.1)
    rw [← h2, h3, h1] at h4
    by_contra hcon
    rcases le_or_gt 0 (β - α) with h5 | h5
    · exact hcon ((ENNReal.ofReal_le_ofReal_iff h5).1 h4)
    · rw [ENNReal.ofReal_of_nonpos h5.le] at h4
      have := ENNReal.ofReal_eq_zero.1 (le_antisymm h4 zero_le)
      linarith
  intro s hs
  have h1 := aux 0 s 0 (f s) le_rfl hs.1 hs.2.le fun r hr =>
    ⟨(h01 r ⟨hr.1, hr.2.trans hs.2⟩).1, hf ⟨hr.1, hr.2.trans hs.2⟩ hs hr.2.le⟩
  have h2 := aux s 1 (f s) 1 hs.1.le hs.2 le_rfl fun r hr =>
    ⟨hf hs ⟨hs.1.trans hr.1, hr.2⟩ hr.1.le, (h01 r ⟨hs.1.trans hr.1, hr.2⟩).2⟩
  linarith

section
variable {U Ut Ur g gr : ℝ × ℝ → ℝ} (hJ : JumpData L c U Ut Ur g gr) {a : ℝ → ℝ}
  (hw : IsWeight hJ.toStripData a) (e : ℝ)
include hJ hw

/-- The field `du`, set to zero on the faces, is measurable. -/
lemma foliated : IsFoliated (d := 1) (massCut L (rhoJ hJ.toStripData a e)) ((openSlab 1).indicator (grad (uJ L U)))
    (labels L a) (traj hJ.toStripData) :=
  isFoliated hJ.toStripData hw.cont hw.pos (fun _ hx => rhoJ_cut hJ hw e hx) fun x hx => by
    rw [indicator_of_mem (show x ∈ openSlab 1 from hx.1), grad_cut hJ hx]

lemma uJ_traj {y s : ℝ} (hy : y ∈ Ioo 0 L) (hs : s ∈ Ioo (0 : ℝ) 1) :
    traj hJ.toStripData (y, s) ∈ cutSlab L ∧ uJ L U (traj hJ.toStripData (y, s)) = s := by
  have ht := hJ.tim_mem hy hs
  have hm : traj hJ.toStripData (y, s) ∈ cutSlab L := by
    rw [traj_of_mem hJ.toStripData hy hs, vec_mem_cutSlab]
    exact ⟨ht, (hJ.mem_strip (Ioo_subset_Icc_self ht) hy).2⟩
  obtain ⟨h1, h2, h3⟩ := cutSlab_sub hm
  refine ⟨hm, ?_⟩
  rw [uJ_eq hJ h1 h2, h3, traj_of_mem hJ.toStripData hy hs, toS_vec]
  exact hJ.U_tim hy hs

/-- An isotone function with the same differential as `uJ` almost everywhere is equal to `uJ` on almost
every trajectory. -/
lemma eq_on_traj {σ : (Fin (1 + 1) → ℝ) → ℝ} (hσ : IsIsotone (d := 1) σ)
    (hg : grad σ =ᵐ[massCut L (rhoJ hJ.toStripData a e)] grad (uJ L U)) :
    ∀ᵐ y ∂(volume.restrict (Ioo 0 L)), ∀ s ∈ Ioo (0 : ℝ) 1, σ (traj hJ.toStripData (y, s)) = s := by
  have := isProbabilityMeasure_labels hJ hw
  have hf := foliated hJ hw e
  have h1 : ∀ᵐ w ∂((labels L a).prod (volume.restrict (Ioo (0 : ℝ) 1))),
      grad σ (traj hJ.toStripData w) = grad (uJ L U) (traj hJ.toStripData w) := by
    have h2 := hg
    rw [← hf.map_eq] at h2
    exact ae_of_ae_map hf.measurable.aemeasurable h2
  have h3 := Measure.ae_ae_of_ae_prod h1
  have h4 : ∀ᵐ y ∂(labels L a), ∀ s ∈ Ioo (0 : ℝ) 1, y ∈ Ioo 0 L → σ (traj hJ.toStripData (y, s)) = s := by
    filter_upwards [h3, hf.causal, hf.deriv] with y e1 e2 e3 s hs hy
    have hin : ∀ s ∈ Ioo (0 : ℝ) 1, traj hJ.toStripData (y, s) ∈ slab 1 := fun s hs =>
      (cutSlab_sub (uJ_traj hJ hw hy hs).1).1
    refine eq_id_of_deriv_one (f := fun s => σ (traj hJ.toStripData (y, s)))
      (fun s hs s' hs' hss => hσ.isotone _ (hin s hs) _ (hin s' hs') (e2 s hs s' hs' hss))
      (fun s hs => hσ.mem_Icc _ (hin s hs)) ?_ s hs
    filter_upwards [e1, e3, ae_restrict_mem measurableSet_Ioo] with r r1 r2 hr
    have hm := (uJ_traj hJ hw hy hr).1
    have hT : Timelike (grad (uJ L U) (traj hJ.toStripData (y, r))) := by
      rw [grad_cut hJ hm]
      exact timelike_cov (hJ.posT _ (toS_mem_strip hm)) (hJ.posU _ (toS_mem_strip hm))
    have hdiff : DifferentiableWithinAt ℝ σ (slab 1) (traj hJ.toStripData (y, r)) := by
      by_contra hcon
      have : grad σ (traj hJ.toStripData (y, r)) = 0 := by
        ext <;> simp [grad, fderivWithin_zero_of_not_differentiableWithinAt hcon]
      rw [← r1, this] at hT
      simp [Timelike] at hT
    have hx : traj hJ.toStripData (y, r) ∈ openSlab 1 := hm.1
    have := (hdiff.hasFDerivWithinAt.hasFDerivAt (slab_mem_nhds hx)).comp_hasDerivAt r r2
    rw [indicator_of_mem hx, fderivWithin_eq_pair, split_unsplit, r1, pair_A_self hT] at this
    exact this
  have ham : AEMeasurable (fun y => ENNReal.ofReal (a y)) (volume.restrict (Ioo 0 L)) :=
    (hw.cont.aemeasurable measurableSet_Ioo).ennreal_ofReal
  rw [labels, ae_withDensity_iff' ham] at h4
  filter_upwards [h4, ae_restrict_mem measurableSet_Ioo] with y hy hyL s hs
  exact hy (by simpa using hw.pos y hyL) s hs hyL

/-- Such a function is equal to `uJ` everywhere off the null segment. -/
lemma eq_of_grad_ae {σ : (Fin (1 + 1) → ℝ) → ℝ} (hσ : IsIsotone (d := 1) σ)
    (hg : grad σ =ᵐ[massCut L (rhoJ hJ.toStripData a e)] grad (uJ L U)) : ∀ x ∈ cutSlab L, σ x = uJ L U x := by
  have hae := eq_on_traj hJ hw e hσ hg
  -- the points where the two functions agree are dense
  have hdense : ∀ O : Set (Fin (1 + 1) → ℝ), IsOpen O → (O ∩ cutSlab L).Nonempty →
      ∃ y ∈ O ∩ cutSlab L, σ y = uJ L U y := by
    rintro O hO ⟨x, hxO, hx⟩
    have hz : toS x ∈ strip L := toS_mem_strip hx
    have hl := lab_mem hJ.toFlowData hz.1 hz.2
    set t := (toS x).1
    have ht : t ∈ Ioo (0 : ℝ) 1 := hx.1
    set y₀ := lab hJ.toFlowData (toS x).1 (toS x).2
    have hcy : ContinuousAt (fun y => vec (t, flow hJ.toFlowData t y)) y₀ :=
      continuous_vec.continuousAt.comp
        (continuousAt_const.prodMk (hasDerivAt_flow hJ.toFlowData hz.1 hl).continuousAt)
    have hv : vec (t, flow hJ.toFlowData t y₀) = x := by
      have : flow hJ.toFlowData t y₀ = (toS x).2 := flow_lab hJ.toFlowData hz.1 hz.2
      rw [this]; exact vec_toS x
    have hN : {y | vec (t, flow hJ.toFlowData t y) ∈ O} ∩ Ioo 0 L ∈ 𝓝 y₀ :=
      inter_mem (hcy.preimage_mem_nhds (by rw [hv]; exact hO.mem_nhds hxO)) (isOpen_Ioo.mem_nhds hl)
    have hae' := (ae_restrict_iff' measurableSet_Ioo).1 hae
    obtain ⟨y, hyN, hy⟩ : ∃ y ∈ {y | vec (t, flow hJ.toFlowData t y) ∈ O} ∩ Ioo 0 L,
        (y ∈ Ioo 0 L → ∀ s ∈ Ioo (0 : ℝ) 1, σ (traj hJ.toStripData (y, s)) = s) := by
      by_contra hcon
      push Not at hcon
      have h0 : volume ({y | vec (t, flow hJ.toFlowData t y) ∈ O} ∩ Ioo 0 L) = 0 := by
        refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hae')
        obtain ⟨h1, s, hs, h2⟩ := hcon y hy
        exact fun hall => h2 (hall h1 s hs)
      exact (Measure.measure_pos_of_mem_nhds volume hN).ne' h0
    have hyL := hyN.2
    have hs : U (t, flow hJ.toFlowData t y) ∈ Ioo (0 : ℝ) 1 := by
      rw [← hJ.height_image hyL]; exact ⟨t, ht, rfl⟩
    have he : traj hJ.toStripData (y, U (t, flow hJ.toFlowData t y)) = vec (t, flow hJ.toFlowData t y) := by
      rw [traj_of_mem hJ.toStripData hyL hs, hJ.tim_U hyL ht]
    obtain ⟨h1, h2⟩ := uJ_traj hJ hw hyL hs
    refine ⟨_, ⟨hyN.1, by rw [← he]; exact h1⟩, ?_⟩
    rw [← he, hy hyL _ hs, h2]
  -- `uJ` is continuous on the cut cylinder
  have hcu : ContinuousOn (uJ L U) (cutSlab L) := fun x hx =>
    ((contDiffWithinAt_uJ hJ (cutSlab_sub hx).1 (cutSlab_sub hx).2.1).continuousWithinAt).mono
      fun y hy => (cutSlab_sub hy).1
  intro x hx
  have hcs : ∀ e : ℝ, ContinuousAt (fun s : ℝ => x + s • (Pi.single 0 e : Fin (1 + 1) → ℝ)) 0 :=
    fun e => by fun_prop
  have hx0 : ∀ e : ℝ, x + (0 : ℝ) • (Pi.single 0 e : Fin (1 + 1) → ℝ) = x := fun e => by simp
  refine le_antisymm (le_of_forall_pos_lt_add fun η hη => ?_) (le_of_forall_pos_lt_add fun η hη => ?_)
  · have hO := hcu.isOpen_inter_preimage isOpen_cutSlab (isOpen_Iio (a := uJ L U x + η))
    have hO2 : IsOpen {y : Fin (1 + 1) → ℝ | y 1 - y 0 < x 1 - x 0 ∧ x 1 + x 0 < y 1 + y 0} :=
      (isOpen_Iio.preimage (f := fun y : Fin (1 + 1) → ℝ => y 1 - y 0) (by fun_prop)).inter
        (isOpen_Ioi.preimage (f := fun y : Fin (1 + 1) → ℝ => y 1 + y 0) (by fun_prop))
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • (Pi.single 0 1 : Fin (1 + 1) → ℝ) ∈
        cutSlab L ∩ uJ L U ⁻¹' Iio (uJ L U x + η) :=
      nhdsWithin_le_nhds ((hcs 1).preimage_mem_nhds (by
        rw [hx0]; exact hO.mem_nhds ⟨hx, by simp only [mem_preimage, mem_Iio]; linarith⟩))
    obtain ⟨s, hs, hs0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hs0 : 0 < s := hs0
    obtain ⟨y, hy, hye⟩ := hdense _ (hO.inter hO2) ⟨x + s • Pi.single 0 1, ⟨hs, by
      constructor <;> simp <;> linarith⟩, hs.1⟩
    have h1 := hσ.isotone x (cutSlab_sub hx).1 y (cutSlab_sub hy.2).1
      (causalLE_iff.2 ⟨hy.1.2.1.le, hy.1.2.2.le⟩)
    have h2 : uJ L U y < uJ L U x + η := hy.1.1.2
    linarith
  · have hO := hcu.isOpen_inter_preimage isOpen_cutSlab (isOpen_Ioi (a := uJ L U x - η))
    have hO2 : IsOpen {y : Fin (1 + 1) → ℝ | x 1 - x 0 < y 1 - y 0 ∧ y 1 + y 0 < x 1 + x 0} :=
      (isOpen_Ioi.preimage (f := fun y : Fin (1 + 1) → ℝ => y 1 - y 0) (by fun_prop)).inter
        (isOpen_Iio.preimage (f := fun y : Fin (1 + 1) → ℝ => y 1 + y 0) (by fun_prop))
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • (Pi.single 0 (-1) : Fin (1 + 1) → ℝ) ∈
        cutSlab L ∩ uJ L U ⁻¹' Ioi (uJ L U x - η) :=
      nhdsWithin_le_nhds ((hcs (-1)).preimage_mem_nhds (by
        rw [hx0]; exact hO.mem_nhds ⟨hx, by simp only [mem_preimage, mem_Ioi]; linarith⟩))
    obtain ⟨s, hs, hs0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hs0 : 0 < s := hs0
    obtain ⟨y, hy, hye⟩ := hdense _ (hO.inter hO2) ⟨x + s • Pi.single 0 (-1), ⟨hs, by
      constructor <;> simp <;> linarith⟩, hs.1⟩
    have h1 := hσ.isotone y (cutSlab_sub hy.2).1 x (cutSlab_sub hx).1
      (causalLE_iff.2 ⟨hy.1.2.1.le, hy.1.2.2.le⟩)
    have h2 : uJ L U x - η < uJ L U y := hy.1.1.2
    linarith

end

end EntropicTime.Jump
