module

public import Mathlib
public import EntropicTime.JumpLow6

/-!
# A jump with a density bounded below (Theorem 10.7), part 7: all the trajectories

The bounds of part 6 hold for all the trajectories: near the other side of the null segment by the point
reflection, and between them by compactness.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump.Low

section
variable {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))

/-- `q (du)` in the coordinates of the strip. -/
noncomputable def qd (L c : ℝ) (z : ℝ × ℝ) : ℝ := profT L c z * (profT L c z - 2 * profR L c z)

/-! ### The point reflection -/

include hL

omit hL in
lemma expo_symm (hL0 : L ≠ 0) (t r : ℝ) : expo L c (1 - t, L - r) = -expo L c (t, r) := by
  unfold expo kap; simp only; field_simp; ring

lemma amp_symm {t r : ℝ} (hz : (t, r) ∈ strip L) : amp L c (1 - t, L - r) = amp L c (t, r) := by
  have h1 := den_pos (c := c) hL hz
  have h2 := den_pos (c := c) hL (symm_mem hz)
  have hE := Real.exp_pos (expo L c (t, r))
  unfold amp numA at *
  simp only at *
  rw [fX_symm, fZ_symm, expo_symm (by linarith), Real.exp_neg] at *
  rw [div_eq_div_iff (pow_pos h2 2).ne' (pow_pos h1 2).ne']
  field_simp
  ring

lemma profT_symm {t r : ℝ} (hz : (t, r) ∈ strip L) : profT L c (1 - t, L - r) = profT L c (t, r) := by
  rw [profT, amp_symm hL hz, kT_symm, profT]
lemma profR_symm {t r : ℝ} (hz : (t, r) ∈ strip L) : profR L c (1 - t, L - r) = profR L c (t, r) := by
  rw [profR, amp_symm hL hz, kT_symm, kD_symm, profR]
lemma sp_symm {t r : ℝ} (hz : (t, r) ∈ strip L) :
    sp (profT L c) (profR L c) (1 - t, L - r) = sp (profT L c) (profR L c) (t, r) := by
  rw [sp, profT_symm hL hz, profR_symm hL hz, sp]
lemma qd_symm {t r : ℝ} (hz : (t, r) ∈ strip L) : qd L c (1 - t, L - r) = qd L c (t, r) := by
  rw [qd, profT_symm hL hz, profR_symm hL hz, qd]

include hc

lemma velR_symm {t r : ℝ} (hz : (t, r) ∈ strip L) : velR L c (1 - t, L - r) = -velR L c (t, r) := by
  have h1 := (hasDerivAt_vel hL hc (symm_mem hz)).scomp r ((hasDerivAt_id r).const_sub L)
  have h2 := h1.unique ((hasDerivAt_vel hL hc hz).congr_of_eventuallyEq
    (Eventually.of_forall fun x => by simp [vel_symm]))
  simp only [smul_eq_mul] at h2
  linarith

/-- The reflected trajectory. -/
def refl (L : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ := L - R (1 - t)

lemma refl_sol {R : ℝ → ℝ} (hR : IsSol L (vel L c) 0 1 R) : IsSol L (vel L c) 0 1 (refl L R) := by
  have := sol_symm hL hc hR
  rw [sub_self, sub_zero] at this
  exact this

lemma spr_refl {R : ℝ → ℝ} (hR : IsSol L (vel L c) 0 1 R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    spr L c (refl L R) (1 - t) - spr L c (refl L R) (1 / 2) = spr L c R t - spr L c R (1 / 2) := by
  have hR' := refl_sol hL hc hR
  -- the two functions of `t` have the same derivative
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t => spr L c (refl L R) (1 - t) - spr L c R t) 0 (Icc 0 1) t := by
    intro t ht
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := (hasDeriv_spr hL hc hR' ht').scomp t (h := fun t => 1 - t)
      ((hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).const_sub 1)
      (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    refine (h1.sub (hasDeriv_spr hL hc hR ht)).congr_deriv ?_
    have e : velR L c (1 - t, refl L R (1 - t)) = -velR L c (t, R t) := by
      unfold refl; rw [sub_sub_cancel]; exact velR_symm hL hc (sol_strip hR ht)
    rw [e]; simp
  have h2 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun s _ => by simp) (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) ht
  rw [zero_mul, norm_le_zero_iff] at h2
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e] at h2
  linarith

lemma rat_refl {R : ℝ → ℝ} (hR : IsSol L (vel L c) 0 1 R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rat L c (refl L R) (1 - t) = rat L c R t := by
  have e1 : sp (profT L c) (profR L c) (1 - t, refl L R (1 - t)) = sp (profT L c) (profR L c) (t, R t) := by
    have e' : refl L R (1 - t) = L - R t := by unfold refl; rw [sub_sub_cancel]
    rw [e']; exact sp_symm hL (sol_strip hR ht)
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have e2 : sp (profT L c) (profR L c) (1 / 2, refl L R (1 / 2)) =
      sp (profT L c) (profR L c) (1 / 2, R (1 / 2)) := by
    have h1 := sp_symm (c := c) hL (sol_strip hR hh)
    have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have e' : refl L R (1 / 2) = L - R (1 / 2) := by unfold refl; rw [e]
    rw [e] at h1
    rw [e']; exact h1
  rw [rat, spr_refl hL hc hR ht, e1, e2, rat]

/-! ### The trajectories in a compact set -/

/-- The trajectories which are neither near one side nor near the other side of the null segment. -/
lemma middle : ∃ ε > 0, ∀ R, IsSol L (vel L c) 0 1 R → 1 / 20 ≤ R 0 → 1 / 20 ≤ refl L R 0 →
    ∀ t ∈ Icc (0 : ℝ) 1, R t ∈ Icc ε (L - ε) := by
  obtain ⟨ε, hε, H⟩ := barrier_low hL hc (δ := 1 / 20) (by norm_num)
  refine ⟨ε, hε, fun R hR h0 h1 t ht => ⟨H 0 t R le_rfl ht.1 ht.2 (hR.mono le_rfl ht.2) h0, ?_⟩⟩
  have := H 0 (1 - t) (refl L R) le_rfl (by linarith [ht.2]) (by linarith [ht.1])
    ((refl_sol hL hc hR).mono le_rfl (by linarith [ht.1])) h1
  unfold refl at this
  rw [sub_sub_cancel] at this
  linarith

lemma compact_sub {ε : ℝ} (hε : 0 < ε) : Icc (0 : ℝ) 1 ×ˢ Icc ε (L - ε) ⊆ strip L :=
  fun _ hz => ⟨hz.1, hε.trans_le hz.2.1, by linarith [hz.2.2]⟩

/-- A positive continuous function on the strip has positive bounds on a compact set. -/
lemma pos_bounds {ε : ℝ} (hε : 0 < ε) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (strip L))
    (hf0 : ∀ z ∈ strip L, 0 < f z) :
    ∃ k > 0, ∃ K > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc ε (L - ε), k ≤ f (t, r) ∧ f (t, r) ≤ K := by
  have hsub := compact_sub hL hc hε
  have hcp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc ε (L - ε)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := hcp.exists_bound_of_continuousOn (hf.mono hsub)
  obtain ⟨K', hK'⟩ := hcp.exists_bound_of_continuousOn
    ((hf.mono hsub).inv₀ fun z hz => (hf0 z (hsub hz)).ne')
  refine ⟨1 / (|K'| + 1), by positivity, |K| + 1, by positivity, fun t ht r hr => ?_⟩
  have h0 := hf0 _ (hsub (show (t, r) ∈ _ from ⟨ht, hr⟩))
  have h1 := hK (t, r) ⟨ht, hr⟩
  have h2 := hK' (t, r) ⟨ht, hr⟩
  simp only [Pi.inv_apply, Real.norm_eq_abs] at h1 h2
  rw [abs_of_pos h0] at h1
  rw [abs_of_pos (inv_pos.2 h0)] at h2
  constructor
  · rw [div_le_iff₀ (by positivity), ← div_le_iff₀' h0, one_div]
    linarith [le_abs_self K']
  · linarith [le_abs_self K]

/-- `rat` on the middle trajectories. -/
lemma rat_middle : ∃ k > 0, ∃ K > 0, ∀ R, IsSol L (vel L c) 0 1 R → 1 / 20 ≤ R 0 → 1 / 20 ≤ refl L R 0 →
    ∀ t ∈ Icc (0 : ℝ) 1, k ≤ rat L c R t ∧ rat L c R t ≤ K := by
  obtain ⟨ε, hε, H⟩ := middle hL hc
  have hs := stripData hL hc
  obtain ⟨k, hk, K, hK, HK⟩ := pos_bounds hL hc hε hs.cont_sp fun z hz => hs.sp_pos hz
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hs.cont_deriv.mono (compact_sub hL hc hε))
  refine ⟨Real.exp (-|B|) * (k / K), by positivity, Real.exp |B| * (K / k), by positivity,
    fun R hR h0 h1 t ht => ?_⟩
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hm := H R hR h0 h1
  obtain ⟨a1, a2⟩ := HK _ hh _ (hm _ hh)
  obtain ⟨b1, b2⟩ := HK t ht _ (hm t ht)
  have h3 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := |B|)
    (fun s hs => hasDeriv_spr hL hc hR hs)
    (fun s hs => (hB (s, R s) ⟨hs, hm s hs⟩).trans (le_abs_self B)) hh ht
  have h4 : ‖t - 1 / 2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
  have h5 : |spr L c R t - spr L c R (1 / 2)| ≤ |B| :=
    h3.trans (mul_le_of_le_one_right (abs_nonneg _) h4)
  rw [abs_le] at h5
  have hp : 0 < sp (profT L c) (profR L c) (t, R t) := hk.trans_le b1
  have hp' : 0 < sp (profT L c) (profR L c) (1 / 2, R (1 / 2)) := hk.trans_le a1
  unfold rat
  constructor
  · gcongr; exact h5.1
  · gcongr; exact h5.2

/-- **The density is bounded below**: `rat` is bounded on all the trajectories. -/
theorem rat_le_all : ∃ C > 0, ∀ R, IsSol L (vel L c) 0 1 R → ∀ t ∈ Icc (0 : ℝ) 1, rat L c R t ≤ C := by
  obtain ⟨C, hC, H⟩ := rat_le hL hc
  obtain ⟨k, hk, K, hK, HK⟩ := rat_middle hL hc
  refine ⟨max C K, by positivity, fun R hR t ht => ?_⟩
  rcases le_total (R 0) (1 / 20) with h0 | h0
  · exact (H R hR h0 t ht).trans (le_max_left _ _)
  rcases le_total (refl L R 0) (1 / 20) with h1 | h1
  · rw [← rat_refl hL hc hR ht]
    exact (H _ (refl_sol hL hc hR) h1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans
      (le_max_left _ _)
  · exact (HK R hR h0 h1 t ht).2.trans (le_max_right _ _)

/-- **The density is locally bounded** in the open slab. -/
theorem le_rat_all {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) : ∃ k > 0, ∀ R, IsSol L (vel L c) 0 1 R →
    ∀ t ∈ Icc δ (1 - δ), k ≤ rat L c R t := by
  obtain ⟨C, hC, H⟩ := le_rat hL hc hδ hδ2
  obtain ⟨k, hk, K, hK, HK⟩ := rat_middle hL hc
  refine ⟨min C k, by positivity, fun R hR t ht => ?_⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hδ.le.trans ht.1, by linarith [ht.2]⟩
  rcases le_total (R 0) (1 / 20) with h0 | h0
  · exact (min_le_left _ _).trans (H R hR h0 t ht)
  rcases le_total (refl L R 0) (1 / 20) with h1 | h1
  · rw [← rat_refl hL hc hR ht']
    exact (min_le_left _ _).trans
      (H _ (refl_sol hL hc hR) h1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  · exact (min_le_right _ _).trans (HK R hR h0 h1 t ht').1

/-- `log (q (du))` on all the trajectories. -/
theorem log_all : ∃ C > 0, ∀ R, IsSol L (vel L c) 0 1 R → ∀ t ∈ Icc (0 : ℝ) 1,
    |Real.log (qd L c (t, R t))| ≤
      C * (R (1 / 2) ^ (-(1 / 4) : ℝ) + (L - R (1 / 2)) ^ (-(1 / 4) : ℝ)) := by
  obtain ⟨C, hC, H⟩ := log_curve hL hc
  obtain ⟨ε, hε, Hε⟩ := middle hL hc
  have hs := stripData hL hc
  have hqc : ContinuousOn (qd L c) (strip L) :=
    hs.contT.mul (hs.contT.sub (continuousOn_const.mul hs.contR))
  have hq0 : ∀ z ∈ strip L, 0 < qd L c z := fun z hz => mul_pos (hs.posT z hz) (hs.posU z hz)
  have hL0 : 0 < L := by linarith
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((hqc.log fun z hz => (hq0 z hz).ne').mono (compact_sub hL hc hε))
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨C + |B| / L ^ (-(1 / 4) : ℝ), by positivity, fun R hR t ht => ?_⟩
  have r1 : 0 < R (1 / 2) := (hR _ hh).1.1
  have r2 : 0 < L - R (1 / 2) := sub_pos.2 (hR _ hh).1.2
  have p1 : 0 < R (1 / 2) ^ (-(1 / 4) : ℝ) := by positivity
  have p2 : 0 < (L - R (1 / 2)) ^ (-(1 / 4) : ℝ) := by positivity
  have p3 : 0 ≤ |B| / L ^ (-(1 / 4) : ℝ) := by positivity
  rcases le_total (R 0) (1 / 20) with h0 | h0
  · refine (H R hR h0 t ht).trans ?_
    gcongr <;> linarith
  rcases le_total (refl L R 0) (1 / 20) with h1 | h1
  · have h3 := H _ (refl_sol hL hc hR) h1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e1 : refl L R (1 - t) = L - R t := by unfold refl; rw [sub_sub_cancel]
    have e2 : refl L R (1 / 2) = L - R (1 / 2) := by unfold refl; norm_num
    have e3 := qd_symm (c := c) hL (sol_strip hR ht)
    rw [← e1] at e3
    unfold qd at e3 ⊢
    rw [e3, e2] at h3
    refine h3.trans ?_
    gcongr <;> linarith
  · have h3 := hB (t, R t) ⟨ht, Hε R hR h0 h1 t ht⟩
    rw [Real.norm_eq_abs] at h3
    have h4 : L ^ (-(1 / 4) : ℝ) ≤ R (1 / 2) ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos r1 (by linarith) (by norm_num)
    have h5 : |B| ≤ |B| / L ^ (-(1 / 4) : ℝ) * R (1 / 2) ^ (-(1 / 4) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; gcongr
    have h6 := le_abs_self B
    have h7 : 0 ≤ C * (R (1 / 2) ^ (-(1 / 4) : ℝ) + (L - R (1 / 2)) ^ (-(1 / 4) : ℝ)) := by positivity
    have h8 : 0 ≤ |B| / L ^ (-(1 / 4) : ℝ) * (L - R (1 / 2)) ^ (-(1 / 4) : ℝ) := by positivity
    rw [add_mul, mul_add (|B| / L ^ (-(1 / 4) : ℝ))]
    linarith

/-- The inverse of the speed at the time `1/2`. -/
theorem inv_sp : ∃ C > 0, ∀ r ∈ Ioo 0 L, (sp (profT L c) (profR L c) (1 / 2, r))⁻¹ ≤
    C * (r ^ (-(1 / 2) : ℝ) + (L - r) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨k₁, h1, k₂, h2, H⟩ := sp_bounds hL hc
  obtain ⟨k', hk', Hk'⟩ := kT_ge_future hL hc
  have hs := stripData hL hc
  have hL0 : 0 < L := by linarith
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨k, hk, K, hK, HK⟩ := pos_bounds hL hc (ε := 1 / 20) (by norm_num) hs.cont_sp
    fun z hz => hs.sp_pos hz
  have near : ∀ r ∈ Ioo 0 L, r ≤ 1 / 20 → (sp (profT L c) (profR L c) (1 / 2, r))⁻¹ ≤
      (k₁ * k')⁻¹ * r ^ (-(1 / 2) : ℝ) := by
    intro r hr hr1
    have hn : Near L (1 / 2) r := ⟨⟨hh, hr⟩, hr1⟩
    have h3 : k₁ * (k' * √r) ≤ sp (profT L c) (profR L c) (1 / 2, r) :=
      le_trans (by gcongr; exact Hk' hn le_rfl) (H hn).1
    have hr0 := Real.sqrt_pos.2 hr.1
    rw [Real.rpow_neg hr.1.le, ← Real.sqrt_eq_rpow, ← mul_inv, mul_assoc]
    exact inv_anti₀ (by positivity) h3
  refine ⟨(k₁ * k')⁻¹ + k⁻¹ / L ^ (-(1 / 2) : ℝ), by positivity, fun r hr => ?_⟩
  have r1 := hr.1
  have r2 := sub_pos.2 hr.2
  rcases le_total r (1 / 20) with h0 | h0
  · refine (near r hr h0).trans ?_
    gcongr
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_right (by positivity)
  rcases le_total (L - r) (1 / 20) with h1 | h1
  · have h3 := near (L - r) ⟨r2, by linarith⟩ h1
    have e := sp_symm (c := c) hL (t := 1 / 2) (r := r) ⟨hh, hr⟩
    have e' : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [e'] at e
    rw [e] at h3
    refine h3.trans ?_
    gcongr
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  · have h3 := (HK _ hh r ⟨h0, by linarith⟩).1
    have h4 : L ^ (-(1 / 2) : ℝ) ≤ r ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos r1 (by linarith) (by norm_num)
    calc _ ≤ k⁻¹ := inv_anti₀ hk h3
      _ ≤ k⁻¹ / L ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 2) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; gcongr
      _ ≤ _ := by
        gcongr
        · exact le_add_of_nonneg_left (by positivity)
        · exact le_add_of_nonneg_right (by positivity)

end

end EntropicTime.Jump.Low
