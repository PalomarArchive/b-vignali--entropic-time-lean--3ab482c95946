module

public import Mathlib
public import EntropicTime.WeakFail7

/-!
# Densities foliated by trajectories that meet at `P` and `Q`: the general construction

`Half` collects what is needed of the half-cell `K` below the front (in the null coordinates `(p, b)` of
`WeakFail.lean`): a function `M`, trajectories, and their density. The symmetries of the cylinder then give a
density `ρ` and a function `u` on the slab, such that `ρ dt dx` is foliated by the trajectories of `A (du)`,
which jump from `P` to `Q` for the labels in `(1/3, 2/3)`. So `u` is the unique maximizer of the entropy and
`div (ρ A(du)) = (1/3) (δ_Q - δ_P)`. The proofs are those of `WeakFail4` to `WeakFail7`, without the bounds
that are special to the first example.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.WeakFail

/-- What is needed of one trajectory at one time: `low` is differentiable at the point, with derivative
`Lp dp + Lb db`, and the null coordinates of the trajectory satisfy the characteristic equation. -/
def CharAtG (low : ℝ × ℝ → ℝ) (traj : ℝ → ℝ → ℝ × ℝ) (B : ℝ) (ω s : ℝ) : Prop :=
  ∃ Lp Lb p' b' : ℝ, HasFDerivAt low (Lp • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Lb • ContinuousLinearMap.snd ℝ ℝ ℝ) (traj ω s) ∧
    HasDerivAt (fun r => (traj ω r).1) p' s ∧ HasDerivAt (fun r => (traj ω r).2) b' s ∧
    p' * Lp = 1 / 2 ∧ b' * Lb = 1 / 2 ∧ Lp < 0 ∧ 0 < Lb ∧
    Real.exp (-B) * (1 - 2 * s) ^ 2 ≤ -Lp * Lb ∧ -Lp * Lb ≤ Real.exp B * ((1 - 2 * s) ^ 2)⁻¹ ∧
    low (traj ω s) = s

/-- The data of an example in the half-cell below the front. -/
structure Half where
  /-- `1 - 2 u` below the front, `0` above -/
  M : ℝ → ℝ → ℝ
  M_nonneg : ∀ p b, 0 ≤ M p b
  M_le_one : ∀ p b, M p b ≤ 1
  M_of_nonpos : ∀ {p : ℝ}, p ≤ 0 → ∀ b, M p b = 0
  continuous_M : Continuous fun z : ℝ × ℝ => M z.1 z.2
  M_mono_left : ∀ b, Monotone fun p => M p b
  M_anti_right : ∀ p, Antitone fun b => M p b
  M_face : ∀ {p b : ℝ}, p - b = 4 → 0 ≤ p + b → p + b ≤ 8 → M p b = 1
  /-- the trajectories, with the label first -/
  traj : ℝ → ℝ → ℝ × ℝ
  /-- their density in the coordinates `(p, b)` -/
  dens : ℝ × ℝ → ℝ
  measurable_dens : Measurable dens
  dens_nonneg : ∀ z, 0 ≤ dens z
  dens_pos : ∀ {z}, z ∈ K → 0 < dens z
  lintegral_traj : ∀ F : ℝ × ℝ → ℝ≥0∞,
    ∫⁻ w in S, F (traj w.1 w.2) = ∫⁻ z in K, ENNReal.ofReal (dens z) * F z
  traj_mem_K : ∀ {ω s : ℝ}, (ω, s) ∈ S → traj ω s ∈ K
  continuous_traj : ∀ ω, Continuous (traj ω)
  measurable_traj : Measurable fun w : ℝ × ℝ => traj w.1 w.2
  traj_half : ∀ {ω : ℝ}, traj ω (1 / 2) = if ω ≤ 2 / 3 then (0, 0) else (0, 8)
  traj_zero : ∀ {ω : ℝ}, 0 < ω → ω < 1 → (traj ω 0).1 - (traj ω 0).2 = 4
  traj_mono : ∀ (ω : ℝ) {s s' : ℝ}, s ≤ s' → s' ≤ 1 / 2 → (traj ω s').1 ≤ (traj ω s).1 ∧
    (traj ω s).2 ≤ (traj ω s').2
  /-- the times when a trajectory changes sector -/
  bad₀ : ℝ → Set ℝ
  countable_bad₀ : ∀ ω, (bad₀ ω).Countable
  /-- a constant -/
  B : ℝ
  traj_ode : ∀ {ω s : ℝ}, ω ∈ Ioo (0 : ℝ) 1 → ω ≠ 2 / 3 → s ∈ Ioo (0 : ℝ) (1 / 2) → s ∉ bad₀ ω →
    CharAtG (fun z => (1 - M z.1 z.2) / 2) traj B ω s

namespace Half

/-- The entropic time below the front. -/
noncomputable def low (A₀ : Half) (z : ℝ × ℝ) : ℝ := (1 - A₀.M z.1 z.2) / 2

/-- The entropic time of the example. -/
noncomputable def u (A₀ : Half) (z : Fin 2 → ℝ) : ℝ :=
  (1 - A₀.M (nullP z) (nullB z) + A₀.M (-nullP z) (8 - nullB z)) / 2

lemma u_isIsotone (A₀ : Half) : IsIsotone (d := 1) A₀.u := by
  refine ⟨fun z _ => ?_, fun z _ z' _ h => ?_⟩
  · have h1 := A₀.M_nonneg (nullP z) (nullB z)
    have h2 := A₀.M_le_one (nullP z) (nullB z)
    have h3 := A₀.M_nonneg (-nullP z) (8 - nullB z)
    have h4 := A₀.M_le_one (-nullP z) (8 - nullB z)
    constructor <;> unfold u <;> linarith
  · rw [causalLE_iff] at h
    have h1 := abs_le.1 (dist0_lip (z' 1) (z 1))
    have h2 : nullP z' ≤ nullP z := by unfold nullP; linarith [h1.2]
    have h3 : nullB z ≤ nullB z' := by unfold nullB; linarith [h1.1]
    have h4 := (A₀.M_mono_left (nullB z') h2).trans (A₀.M_anti_right (nullP z) h3)
    have h5 := (A₀.M_mono_left (8 - nullB z) (neg_le_neg h2)).trans
      (A₀.M_anti_right (-nullP z') (sub_le_sub_left h3 8))
    simp only at h4 h5
    unfold u; linarith

lemma continuous_dist0 : Continuous dist0 :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [Real.dist_eq] using dist0_lip x y).continuous

lemma continuous_u (A₀ : Half) : Continuous A₀.u := by
  have h1 := continuous_dist0
  have h2 : Continuous nullP := by unfold nullP; fun_prop
  have h3 : Continuous nullB := by unfold nullB; fun_prop
  exact ((continuous_const.sub (A₀.continuous_M.comp (h2.prodMk h3))).add
    (A₀.continuous_M.comp (h2.neg.prodMk (continuous_const.sub h3)))).div_const 2

lemma u_periodic (A₀ : Half) : Periodic (d := 1) A₀.u := by
  intro z _ k
  obtain ⟨h0, h1⟩ := dist0_shift z k
  simp only [u, nullP, nullB, h0, h1]

lemma u_bottom (A₀ : Half) {z : Fin 2 → ℝ} (h : z 0 = 0) : A₀.u z = 0 := by
  have h1 := dist0_nonneg (z 1)
  have h2 := dist0_le (z 1)
  rw [u, A₀.M_face (by unfold nullP nullB; linarith) (by unfold nullP nullB; linarith)
    (by unfold nullP nullB; linarith), A₀.M_of_nonpos (by unfold nullP; linarith)]
  norm_num

lemma u_top (A₀ : Half) {z : Fin 2 → ℝ} (h : z 0 = 1) : A₀.u z = 1 := by
  have h1 := dist0_nonneg (z 1)
  have h2 := dist0_le (z 1)
  rw [u, A₀.M_of_nonpos (by unfold nullP; linarith),
    A₀.M_face (by unfold nullP nullB; linarith) (by unfold nullP nullB; linarith)
    (by unfold nullP nullB; linarith)]
  norm_num

lemma traj_bounds (A₀ : Half) {ω s : ℝ} (h : s ≤ 1 / 2) : 0 ≤ (A₀.traj ω s).1 ∧
    (A₀.traj ω s).2 ≤ 8 ∧ (ω ≤ 2 / 3 → (A₀.traj ω s).2 ≤ 0) := by
  have h1 := A₀.traj_mono ω h le_rfl
  rw [A₀.traj_half] at h1
  split_ifs at h1 with h2
  · exact ⟨h1.1, h1.2.trans (by norm_num), fun _ => h1.2⟩
  · exact ⟨h1.1, h1.2, fun h3 => absurd h3 h2⟩

/-- The exceptional times of a trajectory: the changes of sector and the passage of the front. -/
noncomputable def bad (A₀ : Half) (ω : ℝ) : Set ℝ :=
  {1 / 2} ∪ (A₀.bad₀ ω ∪ (fun s => 1 - s) '' A₀.bad₀ (1 - ω))

lemma countable_bad (A₀ : Half) (ω : ℝ) : (A₀.bad ω).Countable :=
  (countable_singleton _).union ((A₀.countable_bad₀ _).union ((A₀.countable_bad₀ _).image _))

/-! ## The density -/

/-- `dens`, extended by `0` outside the half-cell. -/
noncomputable def densK (A₀ : Half) : ℝ × ℝ → ℝ := K.indicator A₀.dens

lemma measurable_densK (A₀ : Half) : Measurable A₀.densK := A₀.measurable_dens.indicator measurableSet_K
lemma densK_nonneg (A₀ : Half) (w : ℝ × ℝ) : 0 ≤ A₀.densK w := indicator_nonneg (fun w _ => A₀.dens_nonneg w) w
/-- The density of the example: `64 dens` below the front, extended by the symmetries. -/
noncomputable def ρ (A₀ : Half) (z : Fin 2 → ℝ) : ℝ :=
  64 * (A₀.densK (nullP z, nullB z) + A₀.densK (-nullP z, 8 - nullB z))

lemma measurable_ρ (A₀ : Half) : Measurable A₀.ρ := by
  have h1 := measurable_dist0
  have h2 : Measurable nullP := by unfold nullP; fun_prop
  have h3 : Measurable nullB := by unfold nullB; fun_prop
  exact ((A₀.measurable_densK.comp (h2.prodMk h3)).add
    (A₀.measurable_densK.comp (h2.neg.prodMk (measurable_const.sub h3)))).const_mul 64

lemma ρ_nonneg (A₀ : Half) (z : Fin 2 → ℝ) : 0 ≤ A₀.ρ z :=
  mul_nonneg (by norm_num) (add_nonneg (A₀.densK_nonneg _) (A₀.densK_nonneg _))

lemma ρ_periodic (A₀ : Half) : Periodic (d := 1) A₀.ρ := by
  intro z _ k
  obtain ⟨h0, h1⟩ := dist0_shift z k
  simp only [ρ, nullP, nullB, h0, h1]

lemma ρ_pos (A₀ : Half) {z : Fin 2 → ℝ} (h0 : z 0 ∈ Ioo (0 : ℝ) 1) (h1 : 0 < dist0 (z 1))
    (h2 : dist0 (z 1) < 1 / 2) (h3 : nullP z ≠ 0) : 0 < A₀.ρ z := by
  obtain ⟨h4, h5⟩ := h0
  have hk : ∀ w ∈ K, 0 < A₀.densK w := fun w hw => by
    rw [densK, indicator_of_mem hw]; exact A₀.dens_pos hw
  have a1 := A₀.densK_nonneg (nullP z, nullB z)
  have a2 := A₀.densK_nonneg (-nullP z, 8 - nullB z)
  rcases lt_or_gt_of_ne h3 with h | h
  · have := hk (-nullP z, 8 - nullB z) ⟨by simp only; linarith,
      by simp only [nullP, nullB]; linarith, by simp only [nullP, nullB]; linarith,
      by simp only [nullP, nullB]; linarith⟩
    unfold ρ; linarith
  · have := hk (nullP z, nullB z) ⟨h,
      by simp only [nullP, nullB]; linarith, by simp only [nullP, nullB]; linarith,
      by simp only [nullP, nullB]; linarith⟩
    unfold ρ; linarith

/-- In the box, `ρ` is the sum of the contributions of the four cells. -/
lemma indicator_ρ (A₀ : Half) (z : Fin 2 → ℝ) : (box 1).indicator A₀.ρ z =
    64 * ((A₀.densK ((cell false false).toNull z) + A₀.densK ((cell true false).toNull z)) +
      (A₀.densK ((cell false true).toNull z) + A₀.densK ((cell true true).toNull z))) := by
  have hbox : z ∈ box 1 ↔ (0 ≤ z 0 ∧ z 0 ≤ 1) ∧ (0 ≤ z 1 ∧ z 1 ≤ 1) := by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1 0, h2 0⟩, h1 1, h2 1⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨Fin.forall_fin_two.2 ⟨h1, h3⟩, Fin.forall_fin_two.2 ⟨h2, h4⟩⟩
  have hz : ∀ w : ℝ × ℝ, (w ∈ K → False) → A₀.densK w = 0 := fun w h => indicator_of_notMem h _
  have e1 : (cell false false).toNull z = (2 - 8 * z 0 + 8 * z 1, -2 + 8 * z 0 + 8 * z 1) := by
    simp [Cell.toNull, cell]
  have e2 : (cell true false).toNull z = (-2 + 8 * z 0 - 8 * z 1, 10 - 8 * z 0 - 8 * z 1) := by
    simp only [Cell.toNull, cell]; ext <;> simp only <;> ring
  have e3 : (cell false true).toNull z = (10 - 8 * z 0 - 8 * z 1, 6 + 8 * z 0 - 8 * z 1) := by
    simp only [Cell.toNull, cell]; ext <;> simp only <;> ring
  have e4 : (cell true true).toNull z = (-10 + 8 * z 0 + 8 * z 1, 2 - 8 * z 0 + 8 * z 1) := by
    simp only [Cell.toNull, cell]; ext <;> simp only <;> ring
  rw [e1, e2, e3, e4]
  by_cases hb : z ∈ box 1
  · rw [indicator_of_mem hb]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hbox.1 hb
    rcases le_total (z 1) (1 / 2) with h | h
    · rw [hz (10 - 8 * z 0 - 8 * z 1, _) (by rintro ⟨_, _, h', _⟩; simp only at h'; linarith),
        hz (-10 + 8 * z 0 + 8 * z 1, _) (by rintro ⟨_, h', _, _⟩; simp only at h'; linarith),
        ρ, nullP, nullB, dist0_of_le_half h3 h]
      ring_nf
    · rw [hz (2 - 8 * z 0 + 8 * z 1, _) (by rintro ⟨_, _, h', _⟩; simp only at h'; linarith),
        hz (-2 + 8 * z 0 - 8 * z 1, _) (by rintro ⟨_, h', _, _⟩; simp only at h'; linarith),
        ρ, nullP, nullB, dist0_of_half_le h h4]
      ring_nf
  · rw [indicator_of_notMem hb]
    rw [hz (2 - 8 * z 0 + 8 * z 1, _), hz (-2 + 8 * z 0 - 8 * z 1, _),
      hz (10 - 8 * z 0 - 8 * z 1, _), hz (-10 + 8 * z 0 + 8 * z 1, _)]
    · ring
    all_goals
      rintro ⟨h1, h2, h3, h4⟩
      simp only at h1 h2 h3 h4
      exact hb (hbox.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)


lemma u_lower (A₀ : Half) {z : Fin 2 → ℝ} (h : 0 ≤ nullP z) : A₀.u z = A₀.low (nullP z, nullB z) := by
  rw [u, A₀.M_of_nonpos (show -nullP z ≤ 0 by linarith), low, add_zero]
lemma u_upper (A₀ : Half) {z : Fin 2 → ℝ} (h : nullP z ≤ 0) : A₀.u z = 1 - A₀.low (-nullP z, 8 - nullB z) := by
  rw [u, A₀.M_of_nonpos h, low]; ring

/-- In the image of the half-cell by a symmetry, `u` is given by `low`. -/
lemma u_cell (A₀ : Half) (j h : Bool) {z : Fin 2 → ℝ} (hz : (cell j h).toNull z ∈ K) :
    z 0 ∈ Ioo (0 : ℝ) 1 ∧
      A₀.u z = (cell j h).c₀ + (cell j h).κ * A₀.low ((cell j h).toNull z) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  cases j <;> cases h
  · rw [toNull_ff] at *
    simp only at h1 h2 h3 h4
    have hd : dist0 (z 1) = z 1 := dist0_of_le_half (by linarith) (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [A₀.u_lower (by unfold nullP; linarith), nullP, nullB, hd]
    simp only [cell, zero_add, one_mul]
    congr 2; ring
  · rw [toNull_ft] at *
    simp only at h1 h2 h3 h4
    have hd : dist0 (z 1) = 1 - z 1 := dist0_of_half_le (by linarith) (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [A₀.u_lower (by unfold nullP; linarith), nullP, nullB, hd]
    simp only [cell, zero_add, one_mul]
    congr 2 <;> ring
  · rw [toNull_tf] at *
    simp only at h1 h2 h3 h4
    have hd : dist0 (z 1) = z 1 := dist0_of_le_half (by linarith) (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [A₀.u_upper (by unfold nullP; linarith), nullP, nullB, hd]
    simp only [cell, neg_one_mul, ← sub_eq_add_neg]
    congr 3 <;> ring
  · rw [toNull_tt] at *
    simp only at h1 h2 h3 h4
    have hd : dist0 (z 1) = 1 - z 1 := dist0_of_half_le (by linarith) (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [A₀.u_upper (by unfold nullP; linarith), nullP, nullB, hd]
    simp only [cell, neg_one_mul, ← sub_eq_add_neg]
    congr 3 <;> ring

/-- The differential of `u` in a cell. -/
lemma grad_u_cell (A₀ : Half) (j h : Bool) {z : Fin 2 → ℝ} {Lp Lb : ℝ} (hz : (cell j h).toNull z ∈ K)
    (hL : HasFDerivAt A₀.low (Lp • ContinuousLinearMap.fst ℝ ℝ ℝ + Lb • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((cell j h).toNull z)) :
    grad (d := 1) A₀.u z = (8 * (Lb - Lp),
      WithLp.toLp 2 fun _ => 8 * ((cell j h).κ * (cell j h).e) * (Lp + Lb)) := by
  have hz0 := (A₀.u_cell j h hz).1
  have hev : A₀.u =ᶠ[𝓝 z] fun z => (cell j h).c₀ + (cell j h).κ * A₀.low ((cell j h).toNull z) :=
    mem_of_superset ((isOpen_K.preimage (cell j h).continuous_toNull).mem_nhds hz)
      fun w hw => (A₀.u_cell j h hw).2
  generalize cell j h = C at *
  have p0 : HasFDerivAt (fun z : Fin 2 → ℝ => z 0) (ContinuousLinearMap.proj (R := ℝ) 0) z :=
    hasFDerivAt_apply (𝕜 := ℝ) 0 z
  have p1 : HasFDerivAt (fun z : Fin 2 → ℝ => z 1) (ContinuousLinearMap.proj (R := ℝ) 1) z :=
    hasFDerivAt_apply (𝕜 := ℝ) 1 z
  have a := ((p0.const_mul C.κ).const_add C.c₀).const_mul 8
  have b := ((p1.const_mul C.e).const_add C.e₀).const_mul 8
  have hN := (((a.const_sub 2).add b)).prodMk ((a.const_add (-2)).add b)
  have hu := (((hL.comp z hN).const_mul C.κ).const_add C.c₀).congr_of_eventuallyEq hev
  have hk := C.κ_sq
  unfold grad
  rw [fderivWithin_of_mem_nhds (slab_mem_nhds (d := 1) hz0), hu.fderiv]
  refine Prod.ext ?_ ?_
  · simp
    linear_combination (8 * (Lb - Lp)) * hk
  · simp only
    congr 1
    funext i
    have hi : i.succ = (1 : Fin 2) := by fin_cases i; rfl
    rw [hi]
    simp
    ring

/-- The curves of the foliation in one cell. -/
noncomputable def arc (A₀ : Half) (j h : Bool) (ω s : ℝ) : Fin 2 → ℝ :=
  (cell j h).pt (A₀.traj ((cell j h).c₀ + (cell j h).κ * ω) ((cell j h).c₀ + (cell j h).κ * s))

lemma arc_false (A₀ : Half) (h : Bool) (ω s : ℝ) : A₀.arc false h ω s = (cell false h).pt (A₀.traj ω s) := by
  cases h <;> simp [arc, cell]
lemma arc_true (A₀ : Half) (h : Bool) (ω s : ℝ) :
    A₀.arc true h ω s = (cell true h).pt (A₀.traj (1 - ω) (1 - s)) := by
  cases h <;> simp [arc, cell, sub_eq_add_neg]

/-- What is needed of a curve of the foliation at almost every time. -/
lemma arc_ode (A₀ : Half) (j h : Bool) {ω s : ℝ}
    (hS : ((cell j h).c₀ + (cell j h).κ * ω, (cell j h).c₀ + (cell j h).κ * s) ∈ S)
    (hc : CharAtG A₀.low A₀.traj A₀.B ((cell j h).c₀ + (cell j h).κ * ω) ((cell j h).c₀ + (cell j h).κ * s)) :
    HasDerivAt (fun s => A₀.arc j h ω s) (unsplit (A (grad (d := 1) A₀.u (A₀.arc j h ω s)))) s ∧
      Timelike (grad (d := 1) A₀.u (A₀.arc j h ω s)) ∧ A₀.u (A₀.arc j h ω s) = s ∧
      256 * (Real.exp (-A₀.B) * (1 - 2 * ((cell j h).c₀ + (cell j h).κ * s)) ^ 2) ≤
        q (grad (d := 1) A₀.u (A₀.arc j h ω s)) ∧
      q (grad (d := 1) A₀.u (A₀.arc j h ω s)) ≤ 256 * (Real.exp A₀.B * ((1 - 2 * ((cell j h).c₀ + (cell j h).κ * s)) ^ 2)⁻¹) := by
  obtain ⟨Lp, Lb, p', b', hL, hp, hb, e1, e2, l1, l2, q1, q2, hlow⟩ := hc
  have hK := A₀.traj_mem_K hS
  have hK' : (cell j h).toNull (A₀.arc j h ω s) ∈ K := by rw [arc, Cell.toNull_pt]; exact hK
  have hg := A₀.grad_u_cell j h hK' (by rw [arc, Cell.toNull_pt]; exact hL)
  have hu := (A₀.u_cell j h hK').2
  have hcc : (cell j h).c₀ + (cell j h).κ * (cell j h).c₀ = 0 := by
    cases j <;> cases h <;> simp [cell]
  rw [arc, Cell.toNull_pt, hlow, ← arc] at hu
  have hκe : (cell j h).κ * (cell j h).e = 1 ∨ (cell j h).κ * (cell j h).e = -1 := by
    rcases (cell j h).hκ with h1 | h1 <;> rcases (cell j h).he with h2 | h2 <;> rw [h1, h2] <;>
      norm_num
  obtain ⟨t1, t2, t3⟩ := A_grad_u hκe l1 l2 hg
  refine ⟨?_, t1, ?_, by rw [t2]; linarith, by rw [t2]; linarith⟩
  · rw [t3]
    unfold arc
    generalize cell j h = C at *
    have hk := C.κ_sq
    have hs : HasDerivAt (fun s : ℝ => C.c₀ + C.κ * s) C.κ s := by
      simpa using ((hasDerivAt_id s).const_mul C.κ).const_add C.c₀
    have hp2 : HasDerivAt (fun s => (A₀.traj (C.c₀ + C.κ * ω) (C.c₀ + C.κ * s)).1) (p' * C.κ) s :=
      HasDerivAt.comp (h₂ := fun r => (A₀.traj (C.c₀ + C.κ * ω) r).1) s hp hs
    have hb2 : HasDerivAt (fun s => (A₀.traj (C.c₀ + C.κ * ω) (C.c₀ + C.κ * s)).2) (b' * C.κ) s :=
      HasDerivAt.comp (h₂ := fun r => (A₀.traj (C.c₀ + C.κ * ω) r).2) s hb hs
    have ep : p' = 1 / 2 * (1 / Lp) := by field_simp [l1.ne]; linarith
    have eb : b' = 1 / 2 * (1 / Lb) := by field_simp [l2.ne']; linarith
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have := ((((hp2.const_sub 4).add hb2).div_const 16).sub_const C.c₀).const_mul C.κ
      refine (this.congr_deriv ?_)
      rw [ep, eb]
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      linear_combination ((1 / Lb - 1 / Lp) / 32) * hk
    · have := (((hp2.add hb2).div_const 16).sub_const C.e₀).const_mul C.e
      refine (this.congr_deriv ?_)
      rw [ep, eb]
      simp only [Fin.mk_one, Matrix.cons_val_one]
      simp only [Matrix.cons_val_fin_one]
      ring
  · rw [hu]
    linear_combination hcc + s * (cell j h).κ_sq

/-! ## The foliation -/

/-- The trajectories: `Γ ((ω, h), s)`, with the label `ω ∈ (0, 1)`, the half `h` of the circle and the time
`s ∈ (0, 1)`, which is the value of `u`. -/
noncomputable def Γ (A₀ : Half) (z : (ℝ × Bool) × ℝ) : Fin 2 → ℝ :=
  if z.2 ≤ 1 / 2 then A₀.arc false z.1.2 z.1.1 z.2 else A₀.arc true z.1.2 z.1.1 z.2

lemma measurable_arc (A₀ : Half) (j h : Bool) : Measurable fun w : ℝ × ℝ => A₀.arc j h w.1 w.2 :=
  (cell j h).continuous_pt.measurable.comp (A₀.measurable_traj.comp (f := fun w : ℝ × ℝ =>
    ((cell j h).c₀ + (cell j h).κ * w.1, (cell j h).c₀ + (cell j h).κ * w.2)) (by fun_prop))

lemma measurable_arc' (A₀ : Half) (j : Bool) : Measurable fun z : (ℝ × Bool) × ℝ => A₀.arc j z.1.2 z.1.1 z.2 := by
  have : (fun z : (ℝ × Bool) × ℝ => A₀.arc j z.1.2 z.1.1 z.2) =
      fun z => if z.1.2 = true then A₀.arc j true z.1.1 z.2 else A₀.arc j false z.1.1 z.2 := by
    funext z
    rcases h : z.1.2 <;> simp
  rw [this]
  refine Measurable.ite ((measurableSet_singleton true).preimage (measurable_snd.comp measurable_fst))
    ((A₀.measurable_arc j true).comp (f := fun z : (ℝ × Bool) × ℝ => (z.1.1, z.2)) (by fun_prop))
    ((A₀.measurable_arc j false).comp (f := fun z : (ℝ × Bool) × ℝ => (z.1.1, z.2)) (by fun_prop))

lemma measurable_Γ (A₀ : Half) : Measurable A₀.Γ :=
  Measurable.ite (measurableSet_le measurable_snd measurable_const) (A₀.measurable_arc' false)
    (A₀.measurable_arc' true)

/-- The image of the measure `dω ds` by the curves of one cell. -/
lemma lintegral_cell (A₀ : Half) (j h : Bool) {F : (Fin 2 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w in S, F ((cell j h).pt (A₀.traj w.1 w.2)) =
      128 * ∫⁻ z, ENNReal.ofReal (A₀.densK ((cell j h).toNull z)) * F z := by
  have hm : Measurable fun w => ENNReal.ofReal (A₀.densK w) * F ((cell j h).pt w) :=
    A₀.measurable_densK.ennreal_ofReal.mul (hF.comp (cell j h).continuous_pt.measurable)
  rw [A₀.lintegral_traj (fun w => F ((cell j h).pt w)), ← lintegral_indicator measurableSet_K]
  have : K.indicator (fun w => ENNReal.ofReal (A₀.dens w) * F ((cell j h).pt w)) =
      fun w => ENNReal.ofReal (A₀.densK w) * F ((cell j h).pt w) := by
    funext w
    by_cases hw : w ∈ K
    · rw [indicator_of_mem hw, densK, indicator_of_mem hw]
    · rw [indicator_of_notMem hw, densK, indicator_of_notMem hw]; simp
  rw [this, (cell j h).lintegral_toNull hm]
  simp only [Cell.pt_toNull]

/-- **The foliation carries the product measure to `ρ dt dx`.** -/
lemma map_Γ (A₀ : Half) : Measure.map A₀.Γ (α.prod (volume.restrict (Ioo (0 : ℝ) 1))) = mass (d := 1) A₀.ρ := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFΓ : Measurable fun z => F (A₀.Γ z) := hF.comp A₀.measurable_Γ
  rw [lintegral_map hF A₀.measurable_Γ, lintegral_prod _ hFΓ.aemeasurable]
  have hin : Measurable fun w : ℝ × Bool => ∫⁻ s in Ioo (0 : ℝ) 1, F (A₀.Γ (w, s)) :=
    hFΓ.lintegral_prod_right'
  rw [α, lintegral_prod _ hin.aemeasurable]
  -- the two halves of the time
  have hsplit : ∀ (h : Bool) (ω : ℝ), ∫⁻ s in Ioo (0 : ℝ) 1, F (A₀.Γ ((ω, h), s)) =
      (∫⁻ s in Ioo (0 : ℝ) (1 / 2), F ((cell false h).pt (A₀.traj ω s))) +
        ∫⁻ s in Ioo (0 : ℝ) (1 / 2), F ((cell true h).pt (A₀.traj (1 - ω) s)) := by
    intro h ω
    have h1 : Ioo (0 : ℝ) 1 = Ioc 0 (1 / 2) ∪ Ioo (1 / 2) 1 :=
      (Ioc_union_Ioo_eq_Ioo (by norm_num) (by norm_num)).symm
    rw [h1, lintegral_union measurableSet_Ioo (by
      rw [Set.disjoint_left]; rintro x ⟨_, h2⟩ ⟨h3, _⟩; linarith)]
    congr 1
    · rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      simp only [Γ, ite_eq_left hs.2.le, A₀.arc_false]
    · rw [← setLIntegral_reflect (fun s => F ((cell true h).pt (A₀.traj (1 - ω) s)))]
      norm_num only
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      simp only [Γ, ite_eq_right (not_le.2 (show 1 / 2 < s by linarith [hs.1])), A₀.arc_true]
  have hhalf : ∀ h : Bool, ∫⁻ ω in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo (0 : ℝ) 1, F (A₀.Γ ((ω, h), s)) =
      128 * ∫⁻ z, ENNReal.ofReal (A₀.densK ((cell false h).toNull z)
        + A₀.densK ((cell true h).toNull z)) * F z := by
    intro h
    have hm : ∀ j, Measurable fun w : ℝ × ℝ => F ((cell j h).pt (A₀.traj w.1 w.2)) := fun j =>
      hF.comp ((cell j h).continuous_pt.measurable.comp A₀.measurable_traj)
    have hm1 : Measurable fun ω : ℝ => ∫⁻ s in Ioo (0 : ℝ) (1 / 2), F ((cell false h).pt (A₀.traj ω s)) :=
      (hm false).lintegral_prod_right'
    have hr := setLIntegral_reflect (fun ω => ∫⁻ s in Ioo (0 : ℝ) (1 / 2),
      F ((cell true h).pt (A₀.traj ω s))) 0 1
    norm_num only at hr
    simp_rw [hsplit h]
    rw [lintegral_add_left hm1, hr, ← lintegral_S (hm false), ← lintegral_S (hm true),
      A₀.lintegral_cell false h hF, A₀.lintegral_cell true h hF, ← mul_add, ← lintegral_add_left]
    · congr 2; funext z
      rw [ENNReal.ofReal_add (A₀.densK_nonneg _) (A₀.densK_nonneg _), add_mul]
    · exact ((A₀.measurable_densK.comp (cell false h).continuous_toNull.measurable).ennreal_ofReal).mul hF
  have hsum : ∀ ω : ℝ, ∫⁻ h : Bool, (∫⁻ s in Ioo (0 : ℝ) 1, F (A₀.Γ ((ω, h), s)))
      ∂((1 / 2 : ℝ≥0∞) • (Measure.count : Measure Bool)) =
      (1 / 2 : ℝ≥0∞) * ((∫⁻ s in Ioo (0 : ℝ) 1, F (A₀.Γ ((ω, false), s))) +
        ∫⁻ s in Ioo (0 : ℝ) 1, F (A₀.Γ ((ω, true), s))) := by
    intro ω
    rw [lintegral_smul_measure, lintegral_count, tsum_fintype, Fintype.sum_bool, smul_eq_mul, add_comm]
  simp_rw [hsum]
  have hmh : ∀ h : Bool, Measurable fun ω : ℝ => ∫⁻ s in Ioo (0 : ℝ) 1, F (A₀.Γ ((ω, h), s)) := fun h =>
    hin.comp (f := fun ω : ℝ => (ω, h)) (by fun_prop)
  have hm2 : Measurable fun ω : ℝ => (∫⁻ s in Ioo (0 : ℝ) 1, F (A₀.Γ ((ω, false), s))) +
      ∫⁻ s in Ioo (0 : ℝ) 1, F (A₀.Γ ((ω, true), s)) := (hmh false).add (hmh true)
  rw [lintegral_const_mul _ hm2, lintegral_add_left (hmh false), hhalf, hhalf,
    mass, lintegral_withDensity_eq_lintegral_mul _ A₀.measurable_ρ.ennreal_ofReal hF,
    ← lintegral_indicator measurableSet_box]
  have hd : ∀ j h, Measurable fun z => A₀.densK ((cell j h).toNull z) := fun j h =>
    A₀.measurable_densK.comp (cell j h).continuous_toNull.measurable
  have hd2 : ∀ h, Measurable fun z => ENNReal.ofReal (A₀.densK ((cell false h).toNull z) +
      A₀.densK ((cell true h).toNull z)) * F z := fun h =>
    ((hd false h).add (hd true h)).ennreal_ofReal.mul hF
  have hd3 : Measurable fun z => ENNReal.ofReal (A₀.densK ((cell false false).toNull z) +
      A₀.densK ((cell true false).toNull z)) * F z + ENNReal.ofReal (A₀.densK ((cell false true).toNull z) +
      A₀.densK ((cell true true).toNull z)) * F z := (hd2 false).add (hd2 true)
  rw [← mul_add, ← mul_assoc, ← lintegral_add_left (hd2 false), ← lintegral_const_mul _ hd3]
  · refine lintegral_congr fun z => ?_
    have hi := A₀.indicator_ρ z
    have hc : (1 / 2 : ℝ≥0∞) * 128 = ENNReal.ofReal 64 := by
      rw [show (64 : ℝ) = 1 / 2 * 128 by norm_num, ENNReal.ofReal_mul (by norm_num)]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    have h1 : (box 1).indicator ((fun x => ENNReal.ofReal (A₀.ρ x)) * F) z =
        ENNReal.ofReal ((box 1).indicator A₀.ρ z) * F z := by
      by_cases hz : z ∈ box 1
      · rw [indicator_of_mem hz, indicator_of_mem hz]; rfl
      · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
    have n := fun j h => A₀.densK_nonneg ((cell j h).toNull z)
    rw [h1, hi, hc, ENNReal.ofReal_mul (by norm_num), ← add_mul, ← ENNReal.ofReal_add
      (add_nonneg (n _ _) (n _ _)) (add_nonneg (n _ _) (n _ _)), mul_assoc]


/-! ## `ρ` is foliated by the trajectories of `A (du)` -/

lemma arc_face (A₀ : Half) (h : Bool) {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) :
    A₀.arc false h ω 0 0 = 0 ∧ A₀.arc true h ω 1 0 = 1 := by
  have h1 := A₀.traj_zero hω.1 hω.2
  have h2 := A₀.traj_zero (ω := 1 - ω) (by linarith [hω.2]) (by linarith [hω.1])
  rw [A₀.arc_false, A₀.arc_true, sub_self]
  constructor <;> cases h <;> simp [Cell.pt, cell] <;> linarith

lemma pt_half (A₀ : Half) (j h : Bool) (ω : ℝ) :
    (cell j h).pt (A₀.traj ω (1 / 2)) 0 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := pt_values
  rw [A₀.traj_half]
  split_ifs <;> cases j <;> cases h <;> simp only [h1, h2, h3, h4, h5, h6, h7, h8] <;>
    simp <;> norm_num

lemma pt_interior (A₀ : Half) (j h : Bool) {ω s : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    (cell j h).pt (A₀.traj ω s) 0 ∈ Ioo (0 : ℝ) 1 := by
  rcases hs'.eq_or_lt with h1 | h1
  · rw [h1]; exact A₀.pt_half j h ω
  · refine (A₀.u_cell j h (z := (cell j h).pt (A₀.traj ω s)) ?_).1
    rw [Cell.toNull_pt]; exact A₀.traj_mem_K ⟨hω, hs, h1⟩

lemma Γ_interior (A₀ : Half) {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (h : Bool) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    A₀.Γ ((ω, h), s) 0 ∈ Ioo (0 : ℝ) 1 := by
  unfold Γ
  split_ifs with h1
  · simp only [A₀.arc_false]; exact A₀.pt_interior false h hω hs.1 h1
  · simp only [A₀.arc_true]
    exact A₀.pt_interior true h (one_sub_mem hω) (by linarith [hs.2]) (by linarith [not_le.1 h1])

lemma Γ_causal (A₀ : Half) (ω : ℝ) (h : Bool) {s s' : ℝ} (hs : s ≤ s') :
    CausalLE (d := 1) (A₀.Γ ((ω, h), s)) (A₀.Γ ((ω, h), s')) := by
  rw [causalLE_iff]
  unfold Γ
  simp only
  split_ifs with h1 h2 h2
  · obtain ⟨m1, m2⟩ := A₀.traj_mono ω hs h1
    simp only [A₀.arc_false]
    cases h <;> simp [Cell.pt, cell] <;> rw [abs_le] <;> constructor <;> linarith
  · linarith
  · -- across the front
    obtain ⟨b1, b2, b3⟩ := A₀.traj_bounds (ω := ω) h2
    obtain ⟨c1, c2, c3⟩ := A₀.traj_bounds (ω := 1 - ω) (s := 1 - s') (by linarith [not_le.1 h1])
    have hsum : (A₀.traj ω s).2 + (A₀.traj (1 - ω) (1 - s')).2 ≤ 8 := by
      rcases le_total ω (2 / 3) with h3 | h3
      · linarith [b3 h3]
      · linarith [c3 (by linarith)]
    simp only [A₀.arc_false, A₀.arc_true]
    cases h <;> simp [Cell.pt, cell] <;> rw [abs_le] <;> constructor <;> linarith
  · obtain ⟨m1, m2⟩ := A₀.traj_mono (1 - ω) (show 1 - s' ≤ 1 - s by linarith)
      (by linarith [not_le.1 h1])
    simp only [A₀.arc_true]
    cases h <;> simp [Cell.pt, cell] <;> rw [abs_le] <;> constructor <;> linarith

/-- The properties of the foliation at almost every time. -/
lemma Γ_ode (A₀ : Half) {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (h1 : ω ≠ 1 / 3) (h2 : ω ≠ 2 / 3) (h : Bool) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hb : s ∉ A₀.bad ω) :
    HasDerivAt (fun s => A₀.Γ ((ω, h), s)) (unsplit (A (grad (d := 1) A₀.u (A₀.Γ ((ω, h), s))))) s ∧
      Timelike (grad (d := 1) A₀.u (A₀.Γ ((ω, h), s))) ∧ A₀.u (A₀.Γ ((ω, h), s)) = s ∧
      256 * (Real.exp (-A₀.B) * (1 - 2 * s) ^ 2) ≤ q (grad (d := 1) A₀.u (A₀.Γ ((ω, h), s))) ∧
      q (grad (d := 1) A₀.u (A₀.Γ ((ω, h), s))) ≤ 256 * (Real.exp A₀.B * ((1 - 2 * s) ^ 2)⁻¹) := by
  have b1 : s ≠ 1 / 2 := fun h => hb (Or.inl h)
  have b2 : s ∉ A₀.bad₀ ω := fun h => hb (Or.inr (Or.inl h))
  have b3 : 1 - s ∉ A₀.bad₀ (1 - ω) := fun h => hb (Or.inr (Or.inr ⟨1 - s, h, by ring⟩))
  rcases lt_or_gt_of_ne b1 with h3 | h3
  · have e : (fun s => A₀.Γ ((ω, h), s)) =ᶠ[𝓝 s] fun s => A₀.arc false h ω s := by
      filter_upwards [Iio_mem_nhds h3] with r hr
      simp only [Γ, ite_eq_left (show r ≤ 1 / 2 from le_of_lt hr)]
    have e' : A₀.Γ ((ω, h), s) = A₀.arc false h ω s := e.eq_of_nhds
    have c1 : (cell false h).c₀ = 0 := by cases h <;> rfl
    have c2 : (cell false h).κ = 1 := by cases h <;> rfl
    have key := A₀.arc_ode false h (ω := ω) (s := s) (by rw [c1, c2]; simpa using ⟨hω, hs.1, h3⟩)
      (by
        rw [c1, c2, zero_add, one_mul, zero_add, one_mul]
        exact A₀.traj_ode hω h2 ⟨hs.1, h3⟩ b2)
    rw [c1, c2, zero_add, one_mul] at key
    rw [e']
    exact ⟨key.1.congr_of_eventuallyEq e, key.2⟩
  · have e : (fun s => A₀.Γ ((ω, h), s)) =ᶠ[𝓝 s] fun s => A₀.arc true h ω s := by
      filter_upwards [Ioi_mem_nhds h3] with r hr
      simp only [Γ, ite_eq_right (not_le.2 (show 1 / 2 < r from hr))]
    have e' : A₀.Γ ((ω, h), s) = A₀.arc true h ω s := e.eq_of_nhds
    have c1 : (cell true h).c₀ = 1 := by cases h <;> rfl
    have c2 : (cell true h).κ = -1 := by cases h <;> rfl
    have h5 : 1 - s ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hs.2], by linarith⟩
    have key := A₀.arc_ode true h (ω := ω) (s := s) (by
        rw [c1, c2, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]
        exact ⟨one_sub_mem hω, h5⟩)
      (by
        rw [c1, c2, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]
        exact A₀.traj_ode (one_sub_mem hω) (fun h6 => h1 (by linarith)) h5 b3)
    rw [c1, c2, show (1 - 2 * (1 + -1 * s)) ^ 2 = (1 - 2 * s) ^ 2 by ring] at key
    rw [e']
    exact ⟨key.1.congr_of_eventuallyEq e, key.2⟩

lemma ae_time (A₀ : Half) {ω : ℝ} {P : ℝ → Prop} (h : ∀ s ∈ Ioo (0 : ℝ) 1, s ∉ A₀.bad ω → P s) :
    ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), P s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae ((A₀.countable_bad ω).ae_notMem volume)] with s h1 h2 using h s h1 h2

/-- The differential of `u`, set to `0` on the faces. -/
noncomputable def du (A₀ : Half) : (Fin 2 → ℝ) → ℝ × EuclideanSpace ℝ (Fin 1) :=
  (openSlab 1).indicator (grad (d := 1) A₀.u)

lemma measurable_du (A₀ : Half) : Measurable A₀.du := measurable_grad_indicator (d := 1) A₀.u

lemma du_Γ (A₀ : Half) {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (h : Bool) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    A₀.du (A₀.Γ ((ω, h), s)) = grad (d := 1) A₀.u (A₀.Γ ((ω, h), s)) :=
  indicator_of_mem (show A₀.Γ ((ω, h), s) ∈ openSlab 1 from A₀.Γ_interior hω h hs) _

/-- **The mass `ρ dt dx` is foliated by trajectories of `A (du)`**, with jumps from `P` to `Q`. -/
theorem isFoliated (A₀ : Half) : IsFoliated (d := 1) (mass (d := 1) A₀.ρ) A₀.du α A₀.Γ where
  measurable := A₀.measurable_Γ
  map_eq := A₀.map_Γ
  interior := ae_α fun ω hω _ _ b s hs => A₀.Γ_interior hω b hs
  causal := ae_α fun ω _ _ _ b s _ s' _ h => A₀.Γ_causal ω b h
  deriv := ae_α fun ω hω h1 h2 b => A₀.ae_time fun s hs hb => by
    rw [A₀.du_Γ hω b hs]; exact (A₀.Γ_ode hω h1 h2 b hs hb).1

instance (A₀ : Half) : IsProbabilityMeasure (mass (d := 1) A₀.ρ) := A₀.isFoliated.isProbabilityMeasure

lemma du_ae (A₀ : Half) : A₀.du =ᵐ[mass (d := 1) A₀.ρ] grad (d := 1) A₀.u := by
  filter_upwards [A₀.isFoliated.ae_interior] with x hx using indicator_of_mem hx _

lemma ae_mass_of (A₀ : Half) {P : (Fin 2 → ℝ) → Prop} (hP : MeasurableSet {x | P x})
    (h : ∀ ω ∈ Ioo (0 : ℝ) 1, ω ≠ 1 / 3 → ω ≠ 2 / 3 → ∀ b, ∀ s ∈ Ioo (0 : ℝ) 1, s ∉ A₀.bad ω →
      P (A₀.Γ ((ω, b), s))) : ∀ᵐ x ∂(mass (d := 1) A₀.ρ), P x := by
  rw [← A₀.map_Γ, ae_map_iff A₀.measurable_Γ.aemeasurable hP]
  refine (Measure.ae_prod_iff_ae_ae (A₀.measurable_Γ hP)).2 ?_
  exact ae_α fun ω hω h1 h2 b => A₀.ae_time fun s hs hb => h ω hω h1 h2 b s hs hb

lemma timelike_du (A₀ : Half) : ∀ᵐ x ∂(mass (d := 1) A₀.ρ), Timelike (A₀.du x) := by
  refine A₀.ae_mass_of (measurableSet_lt A₀.measurable_du.snd.norm A₀.measurable_du.fst)
    fun ω hω h1 h2 b s hs hb => ?_
  rw [A₀.du_Γ hω b hs]; exact (A₀.Γ_ode hω h1 h2 b hs hb).2.1

lemma integrable_log_q (A₀ : Half) : Integrable (fun x => 1 / 2 * Real.log (q (A₀.du x))) (mass (d := 1) A₀.ρ) := by
  have hm : Measurable fun x => 1 / 2 * Real.log (q (A₀.du x)) :=
    (Real.measurable_log.comp (continuous_q.measurable.comp A₀.measurable_du)).const_mul _
  rw [← A₀.map_Γ, integrable_map_measure hm.aestronglyMeasurable A₀.measurable_Γ.aemeasurable]
  have h1 : Integrable (fun z : (ℝ × Bool) × ℝ => (200 + |A₀.B|) + |Real.log (1 - 2 * z.2)|)
      (α.prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    (integrable_const _).add ((integrable_log_time.comp_snd α).abs)
  refine h1.mono' (hm.comp A₀.measurable_Γ).aestronglyMeasurable ?_
  have hmeas : Measurable fun z : (ℝ × Bool) × ℝ => (200 + |A₀.B|) + |Real.log (1 - 2 * z.2)| :=
    measurable_const.add (continuous_abs.measurable.comp (Real.measurable_log.comp (by fun_prop)))
  refine (Measure.ae_prod_iff_ae_ae
    (measurableSet_le (hm.comp A₀.measurable_Γ).norm hmeas)).2 ?_
  refine ae_α fun ω hω h1 h2 b => A₀.ae_time (ω := ω) fun s hs hb => ?_
  obtain ⟨_, _, _, q1, q2⟩ := A₀.Γ_ode hω h1 h2 b hs hb
  simp only [Function.comp, A₀.du_Γ hω b hs, Real.norm_eq_abs]
  generalize q (grad (d := 1) A₀.u (A₀.Γ ((ω, b), s))) = Q at *
  have hs2 : 1 - 2 * s ≠ 0 := fun h => hb (Or.inl (show s = 1 / 2 by linarith))
  have hpos : 0 < 256 * (Real.exp (-A₀.B) * (1 - 2 * s) ^ 2) := by positivity
  have hQ := hpos.trans_le q1
  have l1 := Real.log_le_log hpos q1
  have l2 := Real.log_le_log hQ q2
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow] at l1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_inv, Real.log_pow] at l2
  have l3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 256 by norm_num)
  have l4 := Real.log_nonneg (show (1 : ℝ) ≤ 256 by norm_num)
  have l5 := neg_abs_le (Real.log (1 - 2 * s))
  have l6 := abs_nonneg (Real.log (1 - 2 * s))
  push_cast at l1 l2
  have l8 := le_abs_self A₀.B
  have l9 := neg_abs_le A₀.B
  have l7 := le_abs_self (Real.log (1 - 2 * s))
  rw [abs_le]; constructor <;> linarith

/-! ## Uniqueness of the maximizer -/

lemma ρ_pos_ae (A₀ : Half) : ∀ᵐ x : Fin 2 → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 → 0 < A₀.ρ x := by
  have hc : ∀ c : ℝ, {x : ℝ | dist0 x = c}.Countable := by
    intro c
    refine ((countable_range fun n : ℤ => (n : ℝ) + c).union
      (countable_range fun n : ℤ => (n : ℝ) - c)).mono fun x hx => ?_
    have hx : |x - round x| = c := hx
    rcases abs_choice (x - round x) with h | h
    · exact Or.inl ⟨round x, by simp only; linarith⟩
    · exact Or.inr ⟨round x, by simp only; linarith⟩
  have h1 : ∀ᵐ z : ℝ × ℝ, dist0 z.2 ≠ 0 ∧ dist0 z.2 ≠ 1 / 2 ∧ dist0 z.2 ≠ z.1 - 1 / 4 := by
    have hm := measurable_dist0
    have hm' : MeasurableSet {z : ℝ × ℝ | dist0 z.2 ≠ 0 ∧ dist0 z.2 ≠ 1 / 2 ∧
        dist0 z.2 ≠ z.1 - 1 / 4} := by
      simp only [ofPred_and]
      repeat' apply MeasurableSet.inter
      all_goals exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae hm').2 (Eventually.of_forall fun t => ?_)
    filter_upwards [(hc 0).ae_notMem volume, (hc (1 / 2)).ae_notMem volume,
      (hc (t - 1 / 4)).ae_notMem volume] with x a b c using ⟨a, b, c⟩
  have h2 := (volume_preserving_finTwoArrow ℝ).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with x hx h0
  obtain ⟨a, b, c⟩ := hx
  have a : dist0 (x 1) ≠ 0 := a
  have b : dist0 (x 1) ≠ 1 / 2 := b
  have c : dist0 (x 1) ≠ x 0 - 1 / 4 := c
  exact A₀.ρ_pos h0 (lt_of_le_of_ne (dist0_nonneg _) (Ne.symm a)) (lt_of_le_of_ne (dist0_le _) b)
    fun h => c (by unfold nullP at h; linarith)

/-- An isotone function whose differential is `du` almost everywhere is equal to `u` on the box. -/
lemma eqOn_of_grad (A₀ : Half) {σ : (Fin 2 → ℝ) → ℝ} (hσ : IsIsotone (d := 1) σ)
    (h : grad (d := 1) σ =ᵐ[mass (d := 1) A₀.ρ] A₀.du) : EqOn σ A₀.u (box 1) := by
  -- `σ = u` along almost every trajectory
  have h1 : ∀ᵐ w ∂α, ∀ s ∈ Ioo (0 : ℝ) 1, σ (A₀.Γ (w, s)) = s := by
    have h2 := ae_of_ae_map A₀.measurable_Γ.aemeasurable (by rw [A₀.map_Γ]; exact h)
    have h3 := Measure.ae_ae_of_ae_prod h2
    have h4 : ∀ᵐ w ∂α, w.1 ∈ Ioo (0 : ℝ) 1 ∧ w.1 ≠ 1 / 3 ∧ w.1 ≠ 2 / 3 :=
      ae_α fun ω a b c _ => ⟨a, b, c⟩
    filter_upwards [h3, h4] with w hw hw' s hs
    obtain ⟨ω, b⟩ := w
    obtain ⟨hω, n1, n2⟩ := hw'
    have hin : ∀ s ∈ Ioo (0 : ℝ) 1, A₀.Γ ((ω, b), s) ∈ slab 1 := fun s hs =>
      ⟨(A₀.Γ_interior hω b hs).1.le, (A₀.Γ_interior hω b hs).2.le⟩
    refine eq_id_of_deriv (f := fun s => σ (A₀.Γ ((ω, b), s)))
      (fun s hs s' hs' hss => hσ.isotone _ (hin s hs) _ (hin s' hs') (A₀.Γ_causal ω b hss))
      (fun s hs => hσ.mem_Icc _ (hin s hs)) ?_ hs
    have h5 : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), s ∈ Ioo (0 : ℝ) 1 ∧ s ∉ A₀.bad ω :=
      A₀.ae_time fun s a b => ⟨a, b⟩
    filter_upwards [hw, h5] with s hs1 hs2
    obtain ⟨o1, o2, _⟩ := A₀.Γ_ode hω n1 n2 b hs2.1 hs2.2
    have hs3 : grad (d := 1) σ (A₀.Γ ((ω, b), s)) = grad (d := 1) A₀.u (A₀.Γ ((ω, b), s)) := by
      rw [← A₀.du_Γ hω b hs2.1]; exact hs1
    have hdiff : DifferentiableWithinAt ℝ σ (slab 1) (A₀.Γ ((ω, b), s)) := by
      by_contra hd
      have h0 : grad (d := 1) σ (A₀.Γ ((ω, b), s)) = 0 := by
        ext <;> simp [grad, fderivWithin_zero_of_not_differentiableWithinAt hd]
      rw [← hs3, h0] at o2
      simp [Timelike] at o2
    have h6 := (hdiff.hasFDerivWithinAt.hasFDerivAt
      (slab_mem_nhds (d := 1) (A₀.Γ_interior hω b hs2.1))).comp_hasDerivAt s o1
    rw [fderivWithin_eq_pair (d := 1), split_unsplit, hs3, pair_A_self o2] at h6
    exact h6.deriv
  -- hence on a dense subset of the box
  have hdense : ∀ V : Set (Fin 2 → ℝ), IsOpen V → V.Nonempty → V ⊆ box 1 → (∀ x ∈ V, x 0 ∈ Ioo (0 : ℝ) 1) →
      ∃ y ∈ V, σ y = A₀.u y := by
    intro V hV hne hsub hint
    by_contra hcon
    push Not at hcon
    have h2 : mass (d := 1) A₀.ρ V = 0 := by
      rw [← A₀.map_Γ, Measure.map_apply A₀.measurable_Γ hV.measurableSet, Measure.measure_prod_null
        (A₀.measurable_Γ hV.measurableSet)]
      have h4 : ∀ᵐ w ∂α, w.1 ∈ Ioo (0 : ℝ) 1 ∧ w.1 ≠ 1 / 3 ∧ w.1 ≠ 2 / 3 :=
        ae_α fun ω a b c _ => ⟨a, b, c⟩
      filter_upwards [h1, h4] with w hw hw'
      have h5 : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), A₀.Γ (w, s) ∉ V := by
        refine A₀.ae_time (ω := w.1) fun s hs hb hV' => hcon _ hV' ?_
        rw [hw s hs]
        exact (A₀.Γ_ode hw'.1 hw'.2.1 hw'.2.2 w.2 hs hb).2.2.1.symm
      exact measure_eq_zero_iff_ae_notMem.2 h5
    have h3 : volume V = 0 := by
      rw [mass, withDensity_apply _ hV.measurableSet, Measure.restrict_restrict hV.measurableSet,
        inter_eq_left.2 hsub, lintegral_eq_zero_iff A₀.measurable_ρ.ennreal_ofReal] at h2
      have h4 := (ae_restrict_iff' hV.measurableSet).1 h2
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h4, A₀.ρ_pos_ae] with x hx hx' hxV
      have h5 := hx hxV
      have h6 := hx' (hint x hxV)
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h5
      linarith
    exact hV.measure_ne_zero volume hne h3
  -- and everywhere by monotonicity and continuity of `u`
  intro x hx
  have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := ⟨hx.1 0, hx.2 0⟩
  have hx1 : x 1 ∈ Icc (0 : ℝ) 1 := ⟨hx.1 1, hx.2 1⟩
  have hxs : x ∈ slab 1 := hx0
  have hbox : ∀ y : Fin 2 → ℝ, y 0 ∈ Icc (0 : ℝ) 1 → y 1 ∈ Icc (0 : ℝ) 1 → y ∈ box 1 := fun y h h' =>
    ⟨Fin.forall_fin_two.2 ⟨h.1, h'.1⟩, Fin.forall_fin_two.2 ⟨h.2, h'.2⟩⟩
  -- a point of the open box, close to `x 1`
  have hnear : ∀ r > 0, ∃ c ∈ Ioo (0 : ℝ) 1, |c - x 1| < r := by
    intro r hr
    rcases le_total (x 1) (1 / 2) with h' | h'
    · refine ⟨x 1 + min (r / 2) (1 / 4), ⟨by linarith [hx1.1, lt_min (half_pos hr) (by norm_num : (0 : ℝ) < 1 / 4)],
        by linarith [min_le_right (r / 2) (1 / 4 : ℝ)]⟩, ?_⟩
      rw [add_sub_cancel_left, abs_of_pos (lt_min (half_pos hr) (by norm_num))]
      linarith [min_le_left (r / 2) (1 / 4 : ℝ)]
    · refine ⟨x 1 - min (r / 2) (1 / 4), ⟨by linarith [min_le_right (r / 2) (1 / 4 : ℝ)],
        by linarith [hx1.2, lt_min (half_pos hr) (by norm_num : (0 : ℝ) < 1 / 4)]⟩, ?_⟩
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (lt_min (half_pos hr) (by norm_num))]
      linarith [min_le_left (r / 2) (1 / 4 : ℝ)]
  have hdist : ∀ y : Fin 2 → ℝ, ∀ r > 0, |y 0 - x 0| < r → |y 1 - x 1| < r → dist y x < r :=
    fun y r hr h h' => (dist_pi_lt_iff hr).2 (Fin.forall_fin_two.2 ⟨h, h'⟩)
  have opn : ∀ (r e : ℝ), IsOpen {y : Fin 2 → ℝ | y 0 ∈ Ioo (0 : ℝ) 1 ∧ y 1 ∈ Ioo (0 : ℝ) 1 ∧
      |y 0 - x 0| < r ∧ |y 1 - x 1| < e * (y 0 - x 0)} := by
    intro r e
    simp only [mem_Ioo, ofPred_and]
    repeat' apply IsOpen.inter
    all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
  refine le_antisymm ?_ ?_
  · rcases hx0.2.eq_or_lt with h1' | h1'
    · rw [A₀.u_top h1']; exact (hσ.mem_Icc x hxs).2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 A₀.continuous_u x ε hε
    set r := min δ (1 - x 0) with hr
    have hr0 : 0 < r := lt_min hδ (by linarith)
    obtain ⟨c, hc, hc'⟩ := hnear (r / 2) (by positivity)
    obtain ⟨y, ⟨y0, y1, y2, y3⟩, hy⟩ := hdense _ (opn r 1)
      ⟨![x 0 + r / 2, c], ⟨by simp; linarith [hx0.1], by simp; linarith [min_le_right δ (1 - x 0)]⟩,
        by simpa using hc, by simp; rw [abs_of_pos (half_pos hr0)]; linarith, by simpa using hc'⟩
      (fun y hy => hbox y (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hy.2.1)) (fun y hy => hy.1)
    rw [one_mul] at y3
    have hyx : 0 < y 0 - x 0 := (abs_nonneg _).trans_lt y3
    have h2 := hσ.isotone x hxs y (Ioo_subset_Icc_self y0) (causalLE_iff.2 y3.le)
    have h3 := hdist y r hr0 y2 (y3.trans (by rwa [abs_of_pos hyx] at y2))
    have h5 := min_le_left δ (1 - x 0)
    have h4 := (abs_lt.1 (hcont y (h3.trans_le h5))).2
    rw [hy] at h2
    linarith
  · rcases hx0.1.eq_or_lt with h1' | h1'
    · rw [A₀.u_bottom h1'.symm]; exact (hσ.mem_Icc x hxs).1
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 A₀.continuous_u x ε hε
    set r := min δ (x 0) with hr
    have hr0 : 0 < r := lt_min hδ (by linarith)
    obtain ⟨c, hc, hc'⟩ := hnear (r / 2) (by positivity)
    obtain ⟨y, ⟨y0, y1, y2, y3⟩, hy⟩ := hdense _ (opn r (-1))
      ⟨![x 0 - r / 2, c], ⟨by simp; linarith [hx0.1, min_le_right δ (x 0)], by simp; linarith [hx0.2]⟩,
        by simpa using hc, by simp; rw [abs_of_pos (half_pos hr0)]; linarith, by simpa using hc'⟩
      (fun y hy => hbox y (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hy.2.1)) (fun y hy => hy.1)
    rw [neg_one_mul, neg_sub] at y3
    have hyx : 0 < x 0 - y 0 := (abs_nonneg _).trans_lt y3
    have h2 := hσ.isotone y (Ioo_subset_Icc_self y0) x hxs (causalLE_iff.2 (by
      rw [abs_sub_comm]; exact y3.le))
    have h3 := hdist y r hr0 y2 (y3.trans (by rwa [abs_sub_comm, abs_of_pos hyx] at y2))
    have h5 := min_le_left δ (x 0)
    have h4 := (abs_lt.1 (hcont y (h3.trans_le h5))).1
    rw [hy] at h2
    linarith


/-- The first component of `A (du)` is integrable: apply the first variation inequality to the time
coordinate. -/
lemma integrable_A_fst (A₀ : Half) : Integrable (fun x => (A (A₀.du x)).1) (mass (d := 1) A₀.ρ) := by
  have hσ : IsIsotone (d := 1) fun x : Fin 2 → ℝ => x 0 := by
    refine ⟨fun x hx => hx, fun x _ y _ h => ?_⟩
    have := (abs_nonneg _).trans (causalLE_iff.1 h)
    exact sub_nonneg.1 this
  have h1 := A₀.isFoliated.firstVar_le_one A₀.measurable_du hσ
  have hm : Measurable fun x => (A (A₀.du x)).1 := by
    have : (fun x => (A (A₀.du x)).1) = fun x => (q (A₀.du x))⁻¹ * (A₀.du x).1 := rfl
    rw [this]
    exact (continuous_q.measurable.comp A₀.measurable_du).inv.mul A₀.measurable_du.fst
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt ?_ (h1.trans_lt ENNReal.one_lt_top)
  refine lintegral_mono_ae ?_
  filter_upwards [A₀.timelike_du, A₀.isFoliated.ae_interior] with x hx hx'
  refine ENNReal.ofReal_le_ofReal ?_
  have hg : grad (d := 1) (fun x : Fin 2 → ℝ => x 0) x = (1, 0) := by
    have h2 : HasFDerivAt (fun x : Fin 2 → ℝ => x 0) (ContinuousLinearMap.proj (R := ℝ) 0) x :=
      hasFDerivAt_apply (𝕜 := ℝ) 0 x
    unfold grad
    rw [fderivWithin_of_mem_nhds (slab_mem_nhds (d := 1) hx'), h2.fderiv]
    ext i
    · simp
    · have hi : i.succ = (1 : Fin 2) := by fin_cases i; rfl
      simp only [hi]; simp
  rw [hg, pair]
  have := (timelike_A hx).fst_pos
  simp [abs_of_pos this]

/-- The derivative of a test function along `A (du)`. -/
noncomputable def D (A₀ : Half) (φ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  pair ((openSlab 1).indicator (grad (d := 1) φ) x) (A (A₀.du x))

lemma measurable_A_du (A₀ : Half) : Measurable fun x => A (A₀.du x) := by
  have h1 : Measurable (A : ℝ × EuclideanSpace ℝ (Fin 1) → _) := by
    have h2 : Continuous (sharp : ℝ × EuclideanSpace ℝ (Fin 1) → _) := by unfold sharp; fun_prop
    exact continuous_q.measurable.inv.smul h2.measurable
  exact h1.comp A₀.measurable_du

lemma measurable_D (A₀ : Half) (φ : (Fin 2 → ℝ) → ℝ) : Measurable (A₀.D φ) := by
  have h1 : Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin 1)) × (ℝ × EuclideanSpace ℝ (Fin 1)) =>
      pair z.1 z.2 := by unfold pair; fun_prop
  have h2 := h1.measurable.comp ((measurable_grad_indicator (d := 1) φ).prodMk A₀.measurable_A_du)
  have h3 : A₀.D φ = (fun z : (ℝ × EuclideanSpace ℝ (Fin 1)) × (ℝ × EuclideanSpace ℝ (Fin 1)) =>
      pair z.1 z.2) ∘ fun x => ((openSlab 1).indicator (grad (d := 1) φ) x, A (A₀.du x)) := by
    funext x; simp only [D, Function.comp]
  rw [h3]; exact h2

lemma integrable_D (A₀ : Half) {φ : (Fin 2 → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab 1)) :
    Integrable (A₀.D φ) (mass (d := 1) A₀.ρ) := by
  obtain ⟨B, hB⟩ := (isCompact_box (d := 1)).exists_bound_of_continuousOn
    ((continuousOn_grad hφ).mono box_subset_slab)
  refine (A₀.integrable_A_fst.const_mul (2 * B)).mono' (A₀.measurable_D φ).aestronglyMeasurable ?_
  have hbox : ∀ᵐ x ∂(mass (d := 1) A₀.ρ), x ∈ box 1 := (mass_ac A₀.ρ).ae_le
    (ae_restrict_mem measurableSet_box)
  filter_upwards [A₀.timelike_du, A₀.isFoliated.ae_interior, hbox] with x hx hx' hxb
  have h1 := hB x hxb
  have h2 := (timelike_A hx).causal
  have h3 := (timelike_A hx).fst_pos
  have a1 := (norm_fst_le (grad (d := 1) φ x)).trans h1
  have a2 := (norm_snd_le (grad (d := 1) φ x)).trans h1
  have hB0 := (norm_nonneg _).trans h1
  rw [D, indicator_of_mem hx', pair, Real.norm_eq_abs]
  have a3 := abs_real_inner_le_norm (grad (d := 1) φ x).2 (A (A₀.du x)).2
  have a4 : ‖(grad (d := 1) φ x).2‖ * ‖(A (A₀.du x)).2‖ ≤ B * (A (A₀.du x)).1 :=
    mul_le_mul a2 h2 (norm_nonneg _) hB0
  have a5 : |(grad (d := 1) φ x).1 * (A (A₀.du x)).1| ≤ B * (A (A₀.du x)).1 := by
    rw [abs_mul, abs_of_pos h3]
    exact mul_le_mul_of_nonneg_right a1 h3.le
  refine (abs_add_le _ _).trans ?_
  linarith

lemma continuous_arc (A₀ : Half) (j h : Bool) (ω : ℝ) : Continuous (A₀.arc j h ω) := by
  unfold arc
  exact (cell j h).continuous_pt.comp ((A₀.continuous_traj _).comp (by fun_prop))

/-- **The balance along one trajectory**: the derivative of the test function has the integral
`φ E - φ F`, where `E` and `F` are the points where the trajectory reaches and leaves the front. -/
lemma integral_D_curve (A₀ : Half) {φ : (Fin 2 → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab 1))
    (hφ0 : ∀ x : Fin 2 → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1)
    (n1 : ω ≠ 1 / 3) (n2 : ω ≠ 2 / 3) (h : Bool)
    (hi : IntegrableOn (fun s => A₀.D φ (A₀.Γ ((ω, h), s))) (Ioo (0 : ℝ) 1)) :
    ∫ s in Ioo (0 : ℝ) 1, A₀.D φ (A₀.Γ ((ω, h), s)) =
      φ (A₀.arc false h ω (1 / 2)) - φ (A₀.arc true h ω (1 / 2)) := by
  have hii : IntervalIntegrable (fun s => A₀.D φ (A₀.Γ ((ω, h), s))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]; exact hi
  have hi1 : IntervalIntegrable (fun s => A₀.D φ (A₀.Γ ((ω, h), s))) volume 0 (1 / 2) :=
    hii.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl (by norm_num))
  have hi2 : IntervalIntegrable (fun s => A₀.D φ (A₀.Γ ((ω, h), s))) volume (1 / 2) 1 :=
    hii.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  have hder : ∀ s ∈ Ioo (0 : ℝ) 1, s ∉ A₀.bad ω →
      HasDerivAt (fun s => φ (A₀.Γ ((ω, h), s))) (A₀.D φ (A₀.Γ ((ω, h), s))) s := by
    intro s hs hb
    have hin := A₀.Γ_interior hω h hs
    have h1 := (hφ.differentiableOn one_ne_zero _ (Ioo_subset_Icc_self hin)).hasFDerivWithinAt.hasFDerivAt
      (slab_mem_nhds (d := 1) hin)
    have h2 := h1.comp_hasDerivAt s (A₀.Γ_ode hω n1 n2 h hs hb).1
    rw [fderivWithin_eq_pair (d := 1), split_unsplit] at h2
    rw [D, indicator_of_mem (show A₀.Γ ((ω, h), s) ∈ openSlab 1 from hin), A₀.du_Γ hω h hs]
    exact h2
  have e1 : ∫ s in (0 : ℝ)..(1 / 2), A₀.D φ (A₀.Γ ((ω, h), s)) = φ (A₀.arc false h ω (1 / 2)) := by
    have key := integral_eq_of_hasDerivAt_off_countable_of_le (fun s => φ (A₀.arc false h ω s))
      (fun s => A₀.D φ (A₀.Γ ((ω, h), s))) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (A₀.countable_bad ω)
      (hφ.continuousOn.comp (A₀.continuous_arc false h ω).continuousOn fun s hs => ?_)
      (fun s hs => ?_) hi1
    · rw [key, hφ0 _ (Or.inl (A₀.arc_face h hω).1), sub_zero]
    · rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0]; exact ⟨(A₀.arc_face h hω).1.ge, (A₀.arc_face h hω).1.le.trans zero_le_one⟩
      · rw [A₀.arc_false]; exact Ioo_subset_Icc_self (A₀.pt_interior false h hω h0 hs.2)
    · refine (hder s ⟨hs.1.1, by linarith [hs.1.2]⟩ hs.2).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs.1.2] with r hr
      simp only [Γ, ite_eq_left (show r ≤ 1 / 2 from le_of_lt hr)]
  have e2 : ∫ s in (1 / 2 : ℝ)..1, A₀.D φ (A₀.Γ ((ω, h), s)) = - φ (A₀.arc true h ω (1 / 2)) := by
    have key := integral_eq_of_hasDerivAt_off_countable_of_le (fun s => φ (A₀.arc true h ω s))
      (fun s => A₀.D φ (A₀.Γ ((ω, h), s))) (show (1 / 2 : ℝ) ≤ 1 by norm_num) (A₀.countable_bad ω)
      (hφ.continuousOn.comp (A₀.continuous_arc true h ω).continuousOn fun s hs => ?_)
      (fun s hs => ?_) hi2
    · rw [key, hφ0 _ (Or.inr (A₀.arc_face h hω).2), zero_sub]
    · rcases hs.2.eq_or_lt with h0 | h0
      · rw [h0]; exact ⟨zero_le_one.trans (A₀.arc_face h hω).2.ge, (A₀.arc_face h hω).2.le⟩
      · rw [A₀.arc_true]
        exact Ioo_subset_Icc_self (A₀.pt_interior true h (one_sub_mem hω) (by linarith)
          (by linarith [hs.1]))
    · refine (hder s ⟨by linarith [hs.1.1], hs.1.2⟩ hs.2).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs.1.1] with r hr
      simp only [Γ, ite_eq_right (not_le.2 (show 1 / 2 < r from hr))]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, e1, e2]
  ring

/-- The trajectories with label in `[1/3, 2/3]` reach the front at `P` and leave it at `Q`; the others cross
it at one point. -/
lemma jump (A₀ : Half) {φ : (Fin 2 → ℝ) → ℝ} (hφp : Periodic (d := 1) φ) (ω : ℝ) (h : Bool) :
    φ (A₀.arc false h ω (1 / 2)) - φ (A₀.arc true h ω (1 / 2)) =
      (Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => φ P - φ Q) ω := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := pt_values
  have hP : φ ![1 / 4, 1] = φ P := by
    have hs : ![1 / 4, 0] + shift (d := 1) (fun _ => 1) = (![1 / 4, 1] : Fin 2 → ℝ) := by
      funext i; fin_cases i
      · simp [shift]
      · change (0 : ℝ) + ((1 : ℤ) : ℝ) = 1; norm_num
    rw [← hs]
    exact hφp ![1 / 4, 0] ⟨by simp, by simp; norm_num⟩ _
  have hP0 : φ ![1 / 4, 0] = φ P := rfl
  have hQ : φ ![3 / 4, 1 / 2] = φ Q := rfl
  rw [A₀.arc_false, A₀.arc_true, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, A₀.traj_half, A₀.traj_half]
  by_cases c1 : ω ≤ 2 / 3 <;> by_cases c2 : 1 - ω ≤ 2 / 3
  · rw [indicator_of_mem (show ω ∈ Icc (1 / 3 : ℝ) (2 / 3) from ⟨by linarith, c1⟩)]
    cases h <;> simp only [c1, c2, ite_true, h1, h3, h5, h7, hP, hP0, hQ]
  · rw [indicator_of_notMem (show ω ∉ Icc (1 / 3 : ℝ) (2 / 3) from fun h => c2 (by linarith [h.1]))]
    cases h <;> simp only [c1, c2, ite_true, ite_false, h1, h3, h6, h8, hP, hP0, sub_self]
  · rw [indicator_of_notMem (show ω ∉ Icc (1 / 3 : ℝ) (2 / 3) from fun h => c1 h.2)]
    cases h <;> simp only [c1, c2, ite_true, ite_false, h2, h4, h5, h7, hQ, sub_self]
  · linarith

/-- **The defect.** For every periodic test function `φ` of class `C¹` that vanishes on the faces,
`∫ dφ (ρ A(du)) dt dx = (1/3) (φ P - φ Q)`. -/
theorem defect (A₀ : Half) {φ : (Fin 2 → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab 1)) (hφp : Periodic (d := 1) φ)
    (hφ0 : ∀ x : Fin 2 → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) :
    IntegrableOn (fun x => fderivWithin ℝ φ (slab 1) x (current (d := 1) A₀.ρ A₀.u x)) (box 1) ∧
    ∫ x in box 1, fderivWithin ℝ φ (slab 1) x (current (d := 1) A₀.ρ A₀.u x) = 1 / 3 * (φ P - φ Q) := by
  have hD := A₀.integrable_D hφ
  have hae : (fun x => fderivWithin ℝ φ (slab 1) x (current (d := 1) A₀.ρ A₀.u x)) =ᵐ[volume.restrict (box 1)]
      fun x => (ENNReal.ofReal (A₀.ρ x)).toReal • A₀.D φ x := by
    filter_upwards [ae_box_interior (d := 1)] with x hx
    have hx' : x ∈ openSlab 1 := hx.2
    rw [fderivWithin_current (d := 1), ENNReal.toReal_ofReal (A₀.ρ_nonneg x), smul_eq_mul, D, du,
      indicator_of_mem hx', indicator_of_mem hx']
  have hρm := A₀.measurable_ρ.ennreal_ofReal
  have hfin : ∀ᵐ x ∂(volume.restrict (box 1)), ENNReal.ofReal (A₀.ρ x) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · refine Integrable.congr ?_ hae.symm
    exact (integrable_withDensity_iff_integrable_smul' hρm hfin).1 hD
  rw [integral_congr_ae hae, ← integral_withDensity_eq_integral_toReal_smul hρm hfin]
  change ∫ x, A₀.D φ x ∂(mass (d := 1) A₀.ρ) = _
  rw [← A₀.map_Γ] at hD ⊢
  have hDm := (A₀.measurable_D φ).aestronglyMeasurable (μ := Measure.map A₀.Γ
    (α.prod (volume.restrict (Ioo (0 : ℝ) 1))))
  have hD2 : Integrable (fun z => A₀.D φ (A₀.Γ z)) (α.prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    (integrable_map_measure hDm A₀.measurable_Γ.aemeasurable).1 hD
  rw [integral_map A₀.measurable_Γ.aemeasurable hDm, integral_prod _ hD2]
  have hin : ∀ᵐ w ∂α, ∫ s in Ioo (0 : ℝ) 1, A₀.D φ (A₀.Γ (w, s)) =
      (Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => φ P - φ Q) w.1 := by
    have h4 : ∀ᵐ w ∂α, w.1 ∈ Ioo (0 : ℝ) 1 ∧ w.1 ≠ 1 / 3 ∧ w.1 ≠ 2 / 3 :=
      ae_α fun ω a b c _ => ⟨a, b, c⟩
    filter_upwards [hD2.prod_right_ae, h4] with w hw hw'
    rw [← A₀.jump hφp w.1 w.2]
    exact A₀.integral_D_curve hφ hφ0 hw'.1 hw'.2.1 hw'.2.2 w.2 hw
  rw [integral_congr_ae hin, α, integral_fun_fst (fun ω : ℝ =>
    (Icc (1 / 3 : ℝ) (2 / 3)).indicator (fun _ => φ P - φ Q) ω)]
  rw [probReal_univ, one_smul, setIntegral_indicator measurableSet_Icc,
    show Ioo (0 : ℝ) 1 ∩ Icc (1 / 3) (2 / 3) = Icc (1 / 3) (2 / 3) from
      inter_eq_right.2 fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
  norm_num

/-- `ρ` has integral one. -/
lemma integral_ρ (A₀ : Half) : ∫ x in box 1, A₀.ρ x = 1 := by
  have h1 : mass (d := 1) A₀.ρ univ = 1 := measure_univ
  rw [mass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall A₀.ρ_nonneg)
    A₀.measurable_ρ.aestronglyMeasurable, h1, ENNReal.toReal_one]

/-- `u` is the unique maximizer of the entropy among all isotone functions. -/
theorem maximizer (A₀ : Half) {σ : (Fin 2 → ℝ) → ℝ} (hσ : IsIsotone (d := 1) σ) :
    entropy (mass (d := 1) A₀.ρ) (grad (d := 1) σ) ≤ entropy (mass (d := 1) A₀.ρ) (grad (d := 1) A₀.u) ∧
      (entropy (mass (d := 1) A₀.ρ) (grad (d := 1) σ) = entropy (mass (d := 1) A₀.ρ) (grad (d := 1) A₀.u) ↔
        EqOn σ A₀.u (box 1)) := by
  have h := A₀.isFoliated.calibration A₀.measurable_du A₀.timelike_du A₀.integrable_log_q hσ
  rw [entropy_congr A₀.du_ae.symm]
  refine ⟨h.1, fun h1 => A₀.eqOn_of_grad hσ (h.2.1 h1), fun h1 => h.2.2 ?_⟩
  refine Filter.EventuallyEq.trans ?_ A₀.du_ae.symm
  refine (mass_ac A₀.ρ).ae_le ?_
  have hint : ∀ᵐ x ∂(volume.restrict (box 1)), x ∈ interior (box 1) := by
    have h2 : (interior (box 1) : Set (Fin 2 → ℝ)) =ᵐ[volume] box 1 := by
      refine interior_ae_eq_of_null_frontier ?_
      exact (convex_Icc (0 : Fin 2 → ℝ) 1).addHaar_frontier volume
    filter_upwards [ae_restrict_mem measurableSet_box, ae_restrict_of_ae h2] with x hx hx'
    exact hx'.mpr hx
  filter_upwards [hint] with x hx
  have h3 : σ =ᶠ[𝓝 x] A₀.u := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy using h1 (interior_subset hy)
  have h4 : fderivWithin ℝ σ (slab 1) x = fderivWithin ℝ A₀.u (slab 1) x :=
    (h3.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h3.eq_of_nhds
  simp only [grad, h4]



end Half

end EntropicTime.WeakFail
