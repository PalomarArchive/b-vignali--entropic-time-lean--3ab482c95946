module

public import Mathlib
public import EntropicTime.ThresholdTraj

/-!
# Trajectories never reach the axis, and have a bounded Jacobian
-/

@[expose] public section

open Real Set Filter Topology SmoothFlow
open scoped ContDiff

namespace EntropicTime.Threshold
variable {k : ℕ}

namespace Prof
variable (P : Prof k) {γ : ℝ → Sp k} {T : ℝ} {L W Y : Sp k → ℝ} {B : ℝ}

/-- `α = v² / s` as a function on the space. -/
noncomputable def alx (x : Sp k) : ℝ := al (VV x) (ZZ x)

lemma alx_diff {x : Sp k} (hx : x ∈ Oo k) : DifferentiableAt ℝ (alx (k := k)) x := by
  have hs : 0 < ZZ x := hx
  exact (hasFDerivAt_tri (x := x) (f := fun _ v s => al v s) (hasFDerivAt_un'
    (u := UU x) (v := VV x) (s := ZZ x) (by
      have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p.2.1 ^ 2) (UU x, VV x, ZZ x) :=
        differentiableAt_snd.fst.fun_pow 2
      have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p.2.2) (UU x, VV x, ZZ x) :=
        differentiableAt_snd.snd
      have h3 := h1.fun_mul (h2.fun_inv hs.ne')
      simp only [← div_eq_mul_inv] at h3
      exact h3))).differentiableAt

lemma logZ_diff {x : Sp k} (hx : x ∈ Oo k) : DifferentiableAt ℝ (fun x : Sp k => log (ZZ x)) x := by
  have hs : 0 < ZZ x := hx
  exact (hasFDerivAt_ZZ x).differentiableAt.log hs.ne'

lemma alx_mono (hC : Ctrl P L W Y B) (h : Sol P.XX (Oo k) γ T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) (hv : ∀ t ∈ Icc a b, 0 < VV (γ t)) : alx (γ a) ≤ alx (γ b) := by
  have m : ∀ t ∈ Icc a b, γ t ∈ Oo k := fun t ht => h.mem t ⟨ha.trans ht.1, ht.2.trans hb⟩
  have := along_le (f := fun _ => (0 : ℝ)) (g := alx) h ha hab hb (fun t _ => by fun_prop)
    (fun t ht => alx_diff (m t ht)) (fun t ht => by
      have h1 := hC.al_mono _ (m t ht) (hv t ht)
      have h2 : fderiv ℝ (fun _ : Sp k => (0 : ℝ)) (γ t) (P.XX (γ t)) = 0 := by simp
      rw [h2]; exact h1)
  linarith

/-- Outside the cone, `ln s` varies slowly. -/
lemma log_outer (hC : Ctrl P L W Y B) (h : Sol P.XX (Oo k) γ T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) (hv : ∀ t ∈ Icc a b, 0 < VV (γ t)) (ho : P.Λ ≤ alx (γ a) ∨ a = b) :
    |log (ZZ (γ b)) - log (ZZ (γ a))| ≤ b - a := by
  rcases ho with ho | rfl
  swap
  · simp
  have m : ∀ t ∈ Icc a b, γ t ∈ Oo k := fun t ht => h.mem t ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hal : ∀ t ∈ Icc a b, P.Λ ≤ al (VV (γ t)) (ZZ (γ t)) := fun t ht =>
    ho.trans (P.alx_mono hC h ha ht.1 (ht.2.trans hb) fun s hs => hv s ⟨hs.1, hs.2.trans ht.2⟩)
  have h1 := along_const (C := 1) h ha hab hb (fun t ht => logZ_diff (m t ht)) fun t ht =>
    (abs_le.1 (hC.log_out _ (m t ht) (hv t ht) (hal t ht))).2
  have h2 := along_const (C := 1) h ha hab hb (fun t ht => (logZ_diff (m t ht)).fun_neg) fun t ht => by
    rw [along_neg]
    linarith [(abs_le.1 (hC.log_out _ (m t ht) (hv t ht) (hal t ht))).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Inside the cone, `ln s` is controlled by the potentials. -/
lemma log_inner (hC : Ctrl P L W Y B) (h : Sol P.XX (Oo k) γ T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) (hv : ∀ t ∈ Icc a b, 0 < VV (γ t)) (hG : ∀ t ∈ Icc a b, |P.G (γ t)| ≤ 1)
    (ho : alx (γ b) ≤ P.Λ ∨ a = b) :
    log (ZZ (γ b)) - log (ZZ (γ a)) ≤ Y (γ b) + 2 * B := by
  have hB := hC.pos
  have m : ∀ t ∈ Icc a b, γ t ∈ Oo k := fun t ht => h.mem t ⟨ha.trans ht.1, ht.2.trans hb⟩
  rcases ho with ho | rfl
  swap
  · have := hC.bY _ (m a ⟨le_rfl, le_rfl⟩) (hv a ⟨le_rfl, le_rfl⟩)
    simp; linarith
  have hal : ∀ t ∈ Icc a b, al (VV (γ t)) (ZZ (γ t)) ≤ P.Λ := fun t ht =>
    le_trans (P.alx_mono hC h (ha.trans ht.1) ht.2 hb fun s hs => hv s ⟨ht.1.trans hs.1, hs.2⟩) ho
  have h1 := along_le (g := fun x => Y x + W x) h ha hab hb (fun t ht => logZ_diff (m t ht))
    (fun t ht => (hC.dY _ (m t ht) (hv t ht)).fun_add (hC.dW _ (m t ht) (hv t ht))) fun t ht => by
      rw [fderiv_fun_add (hC.dY _ (m t ht) (hv t ht)) (hC.dW _ (m t ht) (hv t ht)), _root_.add_apply]
      exact (abs_le.1 (hC.log_in _ (m t ht) (hv t ht) (hal t ht))).2
  have ma : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have mb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have b1 := hC.bY _ (m a ma) (hv a ma)
  have b2 := abs_le.1 (hC.bW _ (m a ma) (hv a ma) (P.uv_of_G (hG a ma)))
  have b3 := abs_le.1 (hC.bW _ (m b mb) (hv b mb) (P.uv_of_G (hG b mb)))
  linarith [b2.1, b3.2]

lemma exists_split {φ : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b)) :
    ∃ τ ∈ Icc a b, (φ τ ≤ c ∨ a = τ) ∧ (c ≤ φ τ ∨ τ = b) := by
  by_cases h1 : φ b ≤ c
  · exact ⟨b, ⟨hab, le_rfl⟩, Or.inl h1, Or.inr rfl⟩
  by_cases h2 : c ≤ φ a
  · exact ⟨a, ⟨le_rfl, hab⟩, Or.inr rfl, Or.inl h2⟩
  push Not at h1 h2
  obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc hab hφ ⟨h2.le, h1.le⟩
  exact ⟨τ, hτ, Or.inl e.le, Or.inl e.ge⟩

lemma alx_cont (h : Sol P.XX (Oo k) γ T) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) :
    ContinuousOn (fun t => alx (γ t)) (Icc a b) := fun t ht =>
  (alx_diff (h.mem t ⟨ha.trans ht.1, ht.2.trans hb⟩)).continuousAt.comp_continuousWithinAt
    (h.cont.mono (Icc_subset_Icc ha hb) t ht)

/-- **The end point of a trajectory controls the distance of its origin to the axis.** -/
lemma back_control (hC : Ctrl P L W Y B) (h : Sol P.XX (Oo k) γ T) (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hv : ∀ t ∈ Icc 0 T, 0 < VV (γ t)) (hG : ∀ t ∈ Icc 0 T, |P.G (γ t)| ≤ 1) :
    log (ZZ (γ T)) - (1 + Yb (exp 1 * (VV (γ T) / ZZ (γ T))) + 2 * B) ≤ log (ZZ (γ 0)) := by
  obtain ⟨τ, hτ, h1, h2⟩ := exists_split (c := P.Λ) hT (P.alx_cont h le_rfl le_rfl)
  have a1 := P.log_outer hC h hτ.1 hτ.2 le_rfl (fun t ht => hv t ⟨hτ.1.trans ht.1, ht.2⟩) h2
  have a2 := P.log_inner hC h le_rfl hτ.1 hτ.2 (fun t ht => hv t ⟨ht.1, ht.2.trans hτ.2⟩)
    (fun t ht => hG t ⟨ht.1, ht.2.trans hτ.2⟩) h1
  have m1 := h.mem τ hτ; have m2 := h.mem T ⟨hT, le_rfl⟩
  have s1 : 0 < ZZ (γ τ) := m1
  have s2 : 0 < ZZ (γ T) := m2
  have v1 := hv τ hτ; have v2 := hv T ⟨hT, le_rfl⟩
  have a3 := hC.bY' _ m1 v1
  have a4 : VV (γ τ) ≤ VV (γ T) := by
    rcases hτ.2.eq_or_lt with e | e
    · rw [e]
    · exact (P.sol_V h hτ.1 e le_rfl).le
  have a5 : VV (γ τ) / ZZ (γ τ) ≤ exp 1 * (VV (γ T) / ZZ (γ T)) := by
    have : ZZ (γ T) ≤ exp 1 * ZZ (γ τ) := by
      rw [← Real.exp_log s2, ← Real.exp_log s1, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith [(abs_le.1 a1).2, hτ.1]
    rw [← mul_div_assoc, div_le_div_iff₀ s1 s2]
    calc _ ≤ VV (γ T) * (exp 1 * ZZ (γ τ)) := mul_le_mul a4 this s2.le v2.le
      _ = _ := by ring
  have a6 : Yb (VV (γ τ) / ZZ (γ τ)) ≤ Yb (exp 1 * (VV (γ T) / ZZ (γ T))) := by
    unfold Yb; gcongr
  linarith [(abs_le.1 a1).2, hτ.1]

lemma abs_G (h : Sol P.XX (Oo k) γ T) (h0 : -1 ≤ P.G (γ 0)) (h1 : P.G (γ 0) + 2 * T ≤ 1) :
    ∀ t ∈ Icc 0 T, |P.G (γ t)| ≤ 1 := fun t ht => by
  rw [P.sol_G h ht]
  exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- **Existence of the trajectories** as long as `|G| ≤ 1`. -/
theorem exists_traj {x : Sp k} (hx : x ∈ Oo k) {R : ℝ} (hR : 0 ≤ R) (h0 : -1 ≤ P.G x)
    (h1 : P.G x + 2 * R ≤ 1) : ∃ γ, γ 0 = x ∧ Sol P.XX (Oo k) γ R := by
  obtain ⟨L, W, Y, B, hC⟩ := P.exists_ctrl
  obtain ⟨M, hM⟩ := P.XX_bound
  refine exists_sol isOpen_Oo P.contDiffOn_XX hM hx hR fun T hT γ hγ0 hsol p hp => ?_
  have hR1 : R ≤ 1 := by linarith
  have hGa : ∀ T' < T, ∀ t ∈ Icc 0 T', |P.G (γ t)| ≤ 1 := fun T' hT' =>
    P.abs_G (hsol T' hT') (by rwa [hγ0]) (by rw [hγ0]; linarith [hT.2])
  -- it is enough to bound `s` from below
  suffices H : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[<] T, δ ≤ ZZ (γ t) by
    obtain ⟨δ, hδ, h⟩ := H
    have h2 : Tendsto (fun t => ZZ (γ t)) (𝓝[<] T) (𝓝 (ZZ p)) :=
      (contDiff_ZZ.continuous.tendsto p).comp hp
    exact lt_of_lt_of_le hδ (ge_of_tendsto h2 h)
  by_cases hcase : ∃ t₀ ∈ Ico 0 T, 0 < VV (γ t₀)
  · obtain ⟨t₀, ht₀, hv₀⟩ := hcase
    have hΛ := P.hΛ
    have hm := (hsol t₀ ht₀.2).mem t₀ ⟨ht₀.1, le_rfl⟩
    have hs₀ : 0 < ZZ (γ t₀) := hm
    refine ⟨min (VV (γ t₀) ^ 2 / P.Λ) (ZZ (γ t₀)) * exp (-1), by positivity, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
    have hs := hsol t ht.2
    have hvt : ∀ s ∈ Icc t₀ t, VV (γ t₀) ≤ VV (γ s) := fun s hs' => by
      rcases hs'.1.eq_or_lt with e | e
      · rw [e]
      · exact (P.sol_V hs ht₀.1 e hs'.2).le
    obtain ⟨τ, hτ, h1, h2⟩ := exists_split (c := P.Λ) ht.1.le (P.alx_cont hs ht₀.1 le_rfl)
    have a1 := P.log_outer hC hs (ht₀.1.trans hτ.1) hτ.2 le_rfl
      (fun s hs' => hv₀.trans_le (hvt s ⟨hτ.1.trans hs'.1, hs'.2⟩)) h2
    have s1 : 0 < ZZ (γ τ) := hs.mem τ ⟨ht₀.1.trans hτ.1, hτ.2⟩
    have s2 : 0 < ZZ (γ t) := hs.mem t ⟨ht₀.1.trans ht.1.le, le_rfl⟩
    have a2 : min (VV (γ t₀) ^ 2 / P.Λ) (ZZ (γ t₀)) ≤ ZZ (γ τ) := by
      rcases h1 with h1 | h1
      · refine (min_le_left _ _).trans ?_
        unfold alx al at h1
        rw [div_le_iff₀ s1] at h1
        rw [div_le_iff₀ (by linarith)]
        have := pow_le_pow_left₀ hv₀.le (hvt τ hτ) 2
        linarith
      · rw [← h1]; exact min_le_right _ _
    have a3 : ZZ (γ τ) * exp (-1) ≤ ZZ (γ t) := by
      rw [← Real.exp_log s2, ← Real.exp_log s1, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith [(abs_le.1 a1).1, hτ.1, ht₀.1, ht.2, hT.2]
    exact (mul_le_mul_of_nonneg_right a2 (exp_pos _).le).trans a3
  · push Not at hcase
    have hs₀ : 0 < ZZ x := hx
    refine ⟨exp (log (ZZ x) - (1 + Yb (exp 1 * (VV (refl x) / ZZ (refl x))) + 2 * B)), exp_pos _, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hT.1] with t ht
    have hs := hsol t ht.2
    have hneg : ∀ s ∈ Icc 0 t, VV (γ s) < 0 := fun s hs' => by
      obtain ⟨t', h1, h2⟩ := exists_between ht.2
      exact (P.sol_V (hsol t' h2) hs'.1 (hs'.2.trans_lt h1) le_rfl).trans_le
        (hcase t' ⟨(ht.1.trans h1).le, h2⟩)
    have hr := P.sol_reverse hs ht.1.le
    have h3 := P.back_control hC hr ht.1.le (by linarith [ht.2, hT.2])
      (fun s hs' => by
        rw [VV_refl]; linarith [hneg (t - s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩])
      (fun s hs' => by
        rw [P.G_refl, abs_neg]
        exact hGa t ht.2 (t - s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩)
    simp only [sub_self, sub_zero, hγ0, ZZ_refl] at h3
    have s2 : 0 < ZZ (γ t) := hs.mem t ⟨ht.1.le, le_rfl⟩
    rw [← Real.exp_log s2]
    refine Real.exp_le_exp.2 ?_
    rwa [ZZ_refl]

/-- **Existence of the trajectories with given end point.** -/
theorem exists_traj_back {x : Sp k} (hx : x ∈ Oo k) {R : ℝ} (hR : 0 ≤ R) (h0 : P.G x ≤ 1)
    (h1 : -1 ≤ P.G x - 2 * R) : ∃ γ, γ R = x ∧ Sol P.XX (Oo k) γ R := by
  obtain ⟨γ, hγ, h⟩ := P.exists_traj (refl_mem hx) hR (by rw [P.G_refl]; linarith)
    (by rw [P.G_refl]; linarith)
  exact ⟨_, by simp [hγ, refl_refl], P.sol_reverse h hR⟩

/-! ### The Jacobian -/

lemma div_refl {x : Sp k} (hx : x ∈ Oo k) : divergence P.XX (refl x) = -divergence P.XX x := by
  have h1 := ((P.contDiffAt_XX (refl_mem hx)).differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_refl x)
  have h2 := ((lrefl (k := k)).hasFDerivAt.comp x
    ((P.contDiffAt_XX hx).differentiableAt (by simp)).hasFDerivAt).fun_neg
  have h3 : P.XX ∘ refl =ᶠ[𝓝 x] fun x => -(lrefl ∘ P.XX) x := by
    filter_upwards [isOpen_Oo.mem_nhds hx] with z hz using P.XX_refl hz
  have h4 := (h2.congr_of_eventuallyEq h3).unique h1
  unfold divergence
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg (fun L => L (lrefl (Pi.single i 1)) i) h4
  simp only [ContinuousLinearMap.comp_apply, lrefl_lrefl] at this
  rw [← this]
  simp only [lrefl_single]
  simp [← mul_assoc, sg_sq]

lemma div_cont (h : Sol P.XX (Oo k) γ T) : ContinuousOn (fun t => divergence P.XX (γ t)) (Icc 0 T) := by
  have h1 : ContinuousOn (divergence P.XX) (Oo k) := by
    unfold divergence
    refine continuousOn_finsetSum _ fun i _ => ?_
    have h2 := P.contDiffOn_XX.continuousOn_fderiv_of_isOpen isOpen_Oo le_rfl
    exact (continuous_apply i).comp_continuousOn (h2.clm_apply continuousOn_const)
  exact h1.comp h.cont h.mem

open MeasureTheory intervalIntegral in
/-- In the half space `v > 0`, the integral of the divergence is bounded. -/
lemma int_pos (hC : Ctrl P L W Y B) (h : Sol P.XX (Oo k) γ T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) (hv : ∀ t ∈ Icc a b, 0 < VV (γ t)) (hG : ∀ t ∈ Icc a b, |P.G (γ t)| ≤ 1) :
    |∫ t in a..b, divergence P.XX (γ t)| ≤ 4 * B := by
  have m : ∀ t ∈ Icc a b, γ t ∈ Oo k := fun t ht => h.mem t ⟨ha.trans ht.1, ht.2.trans hb⟩
  have ma : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have mb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hc : ContinuousOn γ (Icc a b) := h.cont.mono (Icc_subset_Icc ha hb)
  have hdc := (P.div_cont h).mono (Icc_subset_Icc ha hb)
  have hii : IntervalIntegrable (fun t => divergence P.XX (γ t)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le hab]
  have hJ : ContinuousOn (fun t => ∫ s in a..t, divergence P.XX (γ s)) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b)
      (μ := volume) (f := fun t => divergence P.XX (γ t)) (by
        rw [uIcc_of_le hab]; exact hdc.integrableOn_Icc)
    rwa [uIcc_of_le hab] at this
  have hJd : ∀ t ∈ Ico a b, HasDerivWithinAt (fun t => ∫ s in a..t, divergence P.XX (γ s))
      (divergence P.XX (γ t)) (Ici t) t := by
    intro t ht
    have h1 : ContinuousWithinAt (fun t => divergence P.XX (γ t)) (Ici t) t :=
      (hdc t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Ico_mem_nhdsGE ht.2) fun s hs => ⟨ht.1.trans hs.1, hs.2.le⟩)
    refine integral_hasDerivWithinAt_right (hii.mono_set ?_) ?_ (s := Ici t) (t := Ioi t) ?_
    · rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2.le
    · refine (hdc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono ?_
      exact nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT ht.2) fun s hs =>
        ⟨ht.1.trans hs.1.le, hs.2.le⟩)
    · exact h1.mono Ioi_subset_Ici_self
  have key : ∀ {f : Sp k → ℝ}, (∀ t ∈ Icc a b, DifferentiableAt ℝ f (γ t)) →
      ContinuousOn (fun t => f (γ t) - f (γ a)) (Icc a b) ∧ ∀ t ∈ Ico a b,
        HasDerivWithinAt (fun t => f (γ t) - f (γ a)) (fderiv ℝ f (γ t) (P.XX (γ t))) (Ici t) t := by
    intro f hf
    refine ⟨fun t ht => ((hf t ht).continuousAt.comp_continuousWithinAt (hc t ht)).sub
      continuousWithinAt_const, fun t ht => ?_⟩
    exact ((hf t (Ico_subset_Icc_self ht)).hasFDerivAt.comp_hasDerivWithinAt t
      (h.deriv t ⟨ha.trans ht.1, ht.2.trans_le hb⟩)).sub_const _
  have dL : ∀ t ∈ Icc a b, DifferentiableAt ℝ L (γ t) := fun t ht => hC.dL _ (m t ht) (hv t ht)
  have dW : ∀ t ∈ Icc a b, DifferentiableAt ℝ W (γ t) := fun t ht => hC.dW _ (m t ht) (hv t ht)
  have h1 := image_le_of_deriv_right_le_deriv_boundary hJ hJd (by simp)
    ((key dW).1.sub (key dL).1) (fun t ht => ((key dW).2 t ht).sub ((key dL).2 t ht)) (fun t ht => by
      have := (abs_le.1 (hC.div _ (m t (Ico_subset_Icc_self ht)) (hv t (Ico_subset_Icc_self ht)))).2
      linarith) mb
  have h2 := image_le_of_deriv_right_le_deriv_boundary ((key dW).1.neg.sub (key dL).1)
    (fun t ht => ((key dW).2 t ht).neg.sub ((key dL).2 t ht)) (by simp) hJ hJd (fun t ht => by
      have := (abs_le.1 (hC.div _ (m t (Ico_subset_Icc_self ht)) (hv t (Ico_subset_Icc_self ht)))).1
      linarith) mb
  have c1 := abs_le.1 (hC.bL _ (m a ma) (hv a ma))
  have c2 := abs_le.1 (hC.bL _ (m b mb) (hv b mb))
  have c3 := abs_le.1 (hC.bW _ (m a ma) (hv a ma) (P.uv_of_G (hG a ma)))
  have c4 := abs_le.1 (hC.bW _ (m b mb) (hv b mb) (P.uv_of_G (hG b mb)))
  simp only [Pi.sub_apply, Pi.neg_apply] at h1 h2
  exact abs_le.2 ⟨by linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2],
    by linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2]⟩

end Prof
end EntropicTime.Threshold
