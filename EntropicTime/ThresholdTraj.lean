module

public import Mathlib
public import EntropicTime.ThresholdBounds

/-!
# The trajectories: existence and the bound of the Jacobian
-/

@[expose] public section

open Real Set Filter Topology SmoothFlow
open scoped ContDiff

namespace EntropicTime.Threshold
variable {k : ℕ}

/-! ### Solutions of autonomous equations -/
section general
variable {X : Sp k → Sp k} {O : Set (Sp k)} {γ : ℝ → Sp k} {T : ℝ}

/-- A solution is differentiable from the left too. -/
lemma sol_left (hO : IsOpen O) (hX : ContDiffOn ℝ 1 X O) (h : Sol X O γ T) (hT : 0 ≤ T) :
    ∀ t ∈ Ioc 0 T, HasDerivWithinAt γ (X (γ t)) (Iic t) t := by
  obtain ⟨Φ, -, -, h1, ⟨ε, hε, h2⟩, -⟩ := local_flow hO hX h hT
  intro t ht
  have h3 := (h2 t ⟨ht.1.le, by linarith [ht.2]⟩).2
  rw [h1 t ⟨ht.1.le, ht.2⟩] at h3
  have h4 : HasDerivWithinAt (fun t => Φ t (γ 0)) (X (γ t)) (Iic t) t := h3.hasDerivWithinAt
  refine h4.congr_of_eventuallyEq ?_ (h1 t ⟨ht.1.le, ht.2⟩).symm
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)] with s hs hs'
  exact (h1 s ⟨le_of_lt hs', le_trans hs ht.2⟩).symm

lemma sol_shift (h : Sol X O γ T) {a : ℝ} (ha : 0 ≤ a) : Sol X O (fun t => γ (a + t)) (T - a) := by
  refine ⟨?_, fun t ht => h.mem _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
  · exact h.cont.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have h1 := h.deriv (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : HasDerivWithinAt (fun t => a + t) 1 (Ici t) t :=
      ((hasDerivAt_id t).const_add a).hasDerivWithinAt
    have := h1.scomp t h2 (fun s hs => by simpa using hs)
    exact this.congr_deriv (one_smul ℝ _)

/-- Comparison along a trajectory. -/
lemma along_le (h : Sol X O γ T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) {f g : Sp k → ℝ}
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f (γ t)) (hg : ∀ t ∈ Icc a b, DifferentiableAt ℝ g (γ t))
    (hle : ∀ t ∈ Icc a b, fderiv ℝ f (γ t) (X (γ t)) ≤ fderiv ℝ g (γ t) (X (γ t))) :
    f (γ b) - f (γ a) ≤ g (γ b) - g (γ a) := by
  have hc : ContinuousOn γ (Icc a b) := h.cont.mono (Icc_subset_Icc ha hb)
  have key : ∀ {f : Sp k → ℝ}, (∀ t ∈ Icc a b, DifferentiableAt ℝ f (γ t)) →
      ContinuousOn (fun t => f (γ t) - f (γ a)) (Icc a b) ∧ ∀ t ∈ Ico a b,
        HasDerivWithinAt (fun t => f (γ t) - f (γ a)) (fderiv ℝ f (γ t) (X (γ t))) (Ici t) t := by
    intro f hf
    refine ⟨fun t ht => ((hf t ht).continuousAt.comp_continuousWithinAt (hc t ht)).sub
      continuousWithinAt_const, fun t ht => ?_⟩
    exact ((hf t (Ico_subset_Icc_self ht)).hasFDerivAt.comp_hasDerivWithinAt t
      (h.deriv t ⟨ha.trans ht.1, ht.2.trans_le hb⟩)).sub_const _
  exact image_le_of_deriv_right_le_deriv_boundary (key hf).1 (key hf).2 (by simp) (key hg).1 (key hg).2
    (fun t ht => hle t (Ico_subset_Icc_self ht)) ⟨hab, le_rfl⟩

lemma along_const (h : Sol X O γ T) {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) {f : Sp k → ℝ}
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f (γ t))
    (hle : ∀ t ∈ Icc a b, fderiv ℝ f (γ t) (X (γ t)) ≤ C) :
    f (γ b) - f (γ a) ≤ C * (b - a) := by
  have hc : ContinuousOn γ (Icc a b) := h.cont.mono (Icc_subset_Icc ha hb)
  refine image_le_of_deriv_right_le_deriv_boundary (f := fun t => f (γ t) - f (γ a))
    (f' := fun t => fderiv ℝ f (γ t) (X (γ t))) (B := fun t => C * (t - a)) (B' := fun _ => C)
    (fun t ht => ((hf t ht).continuousAt.comp_continuousWithinAt (hc t ht)).sub
      continuousWithinAt_const) (fun t ht => ?_) (by simp) (by fun_prop) (fun t ht => ?_)
    (fun t ht => hle t (Ico_subset_Icc_self ht)) ⟨hab, le_rfl⟩
  · exact ((hf t (Ico_subset_Icc_self ht)).hasFDerivAt.comp_hasDerivWithinAt t
      (h.deriv t ⟨ha.trans ht.1, ht.2.trans_le hb⟩)).sub_const _
  · exact ((((hasDerivAt_id t).sub_const a).const_mul C).congr_deriv (by simp)).hasDerivWithinAt

lemma along_neg {f : Sp k → ℝ} {x w : Sp k} : fderiv ℝ (fun x => -f x) x w = -fderiv ℝ f x w := by
  rw [fderiv_fun_neg]; rfl

end general

namespace Prof
variable (P : Prof k) {γ : ℝ → Sp k} {T : ℝ}

lemma contDiffOn_XX : ContDiffOn ℝ 1 P.XX (Oo k) := fun _ hx =>
  ((P.contDiffAt_XX hx).of_le (by simp)).contDiffWithinAt

/-- The reversed and reflected trajectory is a trajectory. -/
lemma sol_reverse (h : Sol P.XX (Oo k) γ T) (hT : 0 ≤ T) :
    Sol P.XX (Oo k) (fun t => refl (γ (T - t))) T := by
  refine ⟨?_, fun t ht => refl_mem (h.mem _ ⟨by linarith [ht.2], by linarith [ht.1]⟩), fun t ht => ?_⟩
  · exact continuous_refl.comp_continuousOn (h.cont.comp (by fun_prop)
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  · have h1 := sol_left isOpen_Oo P.contDiffOn_XX h hT (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h2 : HasDerivWithinAt (fun t => T - t) (-1) (Ici t) t :=
      ((hasDerivAt_id t).const_sub T).hasDerivWithinAt
    have h3 := h1.scomp t h2 (fun s hs => by have : t ≤ s := hs; simp; linarith)
    have h4 := (hasFDerivAt_refl (γ (T - t))).comp_hasDerivWithinAt t h3
    refine h4.congr_deriv ?_
    rw [P.XX_refl (h.mem _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)]
    simp

/-- `G` grows with rate `2`. -/
lemma sol_G (h : Sol P.XX (Oo k) γ T) {t : ℝ} (ht : t ∈ Icc 0 T) : P.G (γ t) = P.G (γ 0) + 2 * t := by
  have hd : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ P.G (γ s) := fun s hs =>
    (P.contDiffAt_G (h.mem s ⟨hs.1, hs.2.trans ht.2⟩)).differentiableAt (by simp)
  have h1 := along_const (C := 2) h le_rfl ht.1 ht.2 hd fun s hs =>
    (P.dG_XX (h.mem s ⟨hs.1, hs.2.trans ht.2⟩)).le
  have h2 := along_const (C := -2) h le_rfl ht.1 ht.2 (fun s hs => (hd s hs).fun_neg) fun s hs => by
    rw [along_neg, P.dG_XX (h.mem s ⟨hs.1, hs.2.trans ht.2⟩)]
  linarith

lemma sol_V (h : Sol P.XX (Oo k) γ T) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    VV (γ a) < VV (γ b) := by
  have hd : ∀ s ∈ Icc 0 T, HasFDerivAt VV (cov 0 1 0 (γ s)) (γ s) := fun s _ => hasFDerivAt_VV _
  have hmono : StrictMonoOn (fun t => VV (γ t)) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) (contDiff_VV.continuous.comp_continuousOn
      (h.cont.mono (Icc_subset_Icc ha hb))) fun t ht => ?_
    rw [interior_Icc] at ht
    have m : t ∈ Ioo 0 T := ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
    have h1 := h.deriv t ⟨m.1.le, m.2⟩
    have h2 := sol_left isOpen_Oo P.contDiffOn_XX h (m.1.trans m.2).le t ⟨m.1, m.2.le⟩
    have h3 : HasDerivAt γ (P.XX (γ t)) t := by
      have := h2.union h1
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    have h4 := (hasFDerivAt_VV (γ t)).comp_hasDerivAt t h3
    have h5 : deriv (fun t => VV (γ t)) t = _ := h4.deriv
    rw [h5, ← (hasFDerivAt_VV (γ t)).fderiv]
    exact dVV_pos P (h.mem t ⟨m.1.le, m.2.le⟩)
  exact hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

/-! ### The exterior of the perturbation -/

/-- The exterior of the perturbation. -/
def Ext (k : ℕ) : Set (Sp k) := {x | 1 / 8 < |UU x| ∨ 1 / 8 < |VV x| ∨ 1 / 8 < ZZ x}

lemma isOpen_Ext : IsOpen (Ext k) := by
  have h : Ext k = {x | 1 / 8 < |UU x|} ∪ ({x | 1 / 8 < |VV x|} ∪ {x | 1 / 8 < ZZ x}) := by
    ext x; simp [Ext]
  rw [h]
  exact (isOpen_lt continuous_const contDiff_UU.continuous.abs).union
    ((isOpen_lt continuous_const contDiff_VV.continuous.abs).union
      (isOpen_lt continuous_const contDiff_ZZ.continuous))

lemma fp_ext {u v s : ℝ} (h : 1 / 8 < |u| ∨ 1 / 8 < |v| ∨ 1 / 8 < s) : P.fp u v s = u + v := by
  have hA : P.A 0 0 0 u v s = 0 := by
    rcases h with h | h | h
    · exact P.A_zero_u h.le
    · exact P.A_zero_v h.le
    · exact P.A_zero_s (h.le.trans (le_abs_self s))
  have hy : P.y u v s = 0 := by simp [y, hA]
  have h2 := (P.hβ_zero 0 (by simp)).1
  simp [fp, hA, hy, eh, e0, h2]

lemma G_ext {x : Sp k} (h : x ∈ Ext k) : P.G x = UU x + VV x := by
  have h' : 1 / 8 < |UU x| ∨ 1 / 8 < |VV x| ∨ 1 / 8 < ZZ x := h
  unfold G
  split_ifs with h1 h2
  · exact P.fp_ext h'
  · rw [P.fp_ext (by rwa [abs_neg, abs_neg])]; ring
  · rfl

lemma XX_ext {x : Sp k} (h : x ∈ Ext k) : P.XX x = Pi.single 0 1 := by
  have h1 : HasFDerivAt P.G (cov 1 1 0 x) x := by
    have h2 := (hasFDerivAt_UU x).fun_add (hasFDerivAt_VV x)
    refine HasFDerivAt.congr_of_eventuallyEq (h2.congr_fderiv ?_) ?_
    · ext w; simp [cov_apply]
    · filter_upwards [isOpen_Ext.mem_nhds h] with z hz using P.G_ext hz
  rw [P.XX_eq h1]
  funext i
  unfold vec
  by_cases hi : i = 0
  · subst hi; norm_num
  · simp [hi]

/-- On the slab `|G| ≤ 1` the function `u + v = 2 t - 1` has values in `[-1, 1]`. -/
lemma uv_of_G {x : Sp k} (h : |P.G x| ≤ 1) : |UU x + VV x| ≤ 1 := by
  by_cases hx : x ∈ Ext k
  · rwa [P.G_ext hx] at h
  · unfold Ext at hx
    simp only [mem_ofPred_eq, not_or, not_lt] at hx
    refine (abs_add_le _ _).trans (by linarith [hx.1, hx.2.1])

end Prof
end EntropicTime.Threshold
