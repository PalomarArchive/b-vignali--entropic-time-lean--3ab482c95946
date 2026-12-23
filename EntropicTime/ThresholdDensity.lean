module

public import Mathlib
public import EntropicTime.ThresholdFinal
public import EntropicTime.FlowSmooth

/-!
# The density of the example, by an explicit formula, is smooth outside the axis

In `ThresholdMeas.lean` the density is a Radon-Nikodym derivative. Here it is given by the formula
`ρ = 1 / |det dΓ| ∘ Γ⁻¹`, where `Γ` is the map of the trajectories (`Prof.Ga'`). By the smooth dependence of
the flow on the initial point (`FlowSmooth.lean`), `ρ` is `C^∞` outside the axis and its translates. Near
the two faces the density does not depend on the time, hence `ρ` extends smoothly across the faces.
-/

@[expose] public section

open Real Set Filter Topology SmoothFlow MeasureTheory
open scoped ContDiff ENNReal

namespace EntropicTime.Threshold
variable {k : ℕ}

lemma isClosed_Cyl : IsClosed (Prof.Cyl k) :=
  (isClosed_le (f := fun x : Sp k => |x 1 - 1 / 2|) (by fun_prop) continuous_const).inter
    (isClosed_le contDiff_ZZ.continuous continuous_const)

lemma contDiff_ti (t : ℝ) : ContDiff ℝ ∞ (Prof.ti (k := k) t) := by
  have e : Prof.ti (k := k) t = fun z => z + (t - z 0) • (Pi.single 0 1 : Sp k) :=
    funext fun z => Prof.ti_eq t z
  rw [e]; fun_prop

lemma contDiff_det {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContDiff ℝ ∞ fun M : (ι → ℝ) →L[ℝ] (ι → ℝ) => M.det := by
  simp only [det_eq_matrix, Matrix.det_apply, Matrix.of_apply]
  refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun i _ => ?_)
  have h1 : ContDiff ℝ ∞ fun M : (ι → ℝ) →L[ℝ] (ι → ℝ) => M (Pi.single i 1) :=
    contDiff_id.clm_apply contDiff_const
  exact contDiff_pi.1 h1 _

lemma ext_time {x : Sp k} (h : x 0 < 3 / 8 ∨ 5 / 8 < x 0) : x ∈ Prof.Ext k := by
  by_contra hx
  unfold Prof.Ext at hx
  simp only [mem_ofPred_eq, not_or, not_lt] at hx
  have h1 := abs_le.1 hx.1; have h2 := abs_le.1 hx.2.1
  have h3 := Prof.uv_eq x
  rcases h with h | h <;> linarith

lemma sol_tail {X : Sp k → Sp k} {O : Set (Sp k)} {γ : ℝ → Sp k} {T a s : ℝ} (h : Sol X O γ T)
    (ha : 0 ≤ a) (hs : a + s ≤ T) : Sol X O (fun r => γ (a + r)) s := by
  refine ⟨h.cont.comp (by fun_prop) fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩,
    fun r hr => h.mem _ ⟨by linarith [hr.1], by linarith [hr.2]⟩, fun r hr => ?_⟩
  have h1 := h.deriv (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h2 : HasDerivWithinAt (fun r : ℝ => a + r) 1 (Ici r) r := (hasDerivWithinAt_id r _).const_add a
  have h3 := HasDerivWithinAt.scomp (h := fun r : ℝ => a + r) r h1 h2 fun z hz => by
    show a + r ≤ a + z
    have : r ≤ z := hz
    linarith
  rwa [one_smul] at h3

namespace Prof
variable (P : Prof k)

lemma ext_of_G {x : Sp k} (h : 1 / 2 < |P.G x|) : x ∈ Ext k := by
  by_contra hx
  unfold Ext at hx
  simp only [mem_ofPred_eq, not_or, not_lt] at hx
  have h1 := abs_le.1 hx.1; have h2 := abs_le.1 hx.2.1
  have h3 := abs_le.1 (P.G_close x)
  exact absurd h (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))

/-- A vertical segment outside the perturbation is a trajectory. -/
lemma sol_vert {x : Sp k} (hx : x ∈ Oo k) {a T : ℝ} (h : ∀ s ∈ Ico 0 T, ti (a + s) x ∈ Ext k) :
    Sol P.XX (Oo k) (fun s => ti (a + s) x) T := by
  have e : (fun s => ti (a + s) x) = fun s => x + (a + s - x 0) • (Pi.single 0 1 : Sp k) :=
    funext fun s => ti_eq _ x
  refine ⟨by rw [e]; fun_prop, fun s _ => ti_mem.2 hx, fun s hs => ?_⟩
  rw [P.XX_ext (h s hs), e]
  have := ((((hasDerivAt_id s).const_add a).sub_const (x 0)).smul_const (Pi.single 0 1 : Sp k)).const_add x
  exact (this.congr_deriv (one_smul ℝ _)).hasDerivWithinAt

lemma tj_low {x : Sp k} (hx : x ∈ Oo k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 5)) : P.tj x s = ti s x := by
  have h := P.sol_vert hx (a := 0) (T := s) fun r hr => ext_time (Or.inl (show ti (0 + r) x 0 < 3 / 8 by
    rw [ti_zero]; linarith [hr.2, hs.2]))
  have := P.tj_unique hx (t := s) ⟨hs.1, by linarith [hs.2]⟩ h (by simp)
  simpa using this.symm

lemma tj_high {x : Sp k} (hx : x ∈ Oo k) {s : ℝ} (hs : s ∈ Icc (4 / 5 : ℝ) 1) :
    P.tj x s = ti s (P.tj x (4 / 5)) := by
  have h45 : (4 / 5 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := P.tj x (4 / 5) with hp
  have hG : P.G p = 3 / 5 := by rw [hp, P.tj_G hx h45]; norm_num
  have hE : p ∈ Ext k := P.ext_of_G (by rw [hG, abs_of_pos (by norm_num)]; norm_num)
  have hp0 : p 0 = 4 / 5 := by
    rw [P.G_ext hE, uv_eq] at hG; linarith
  have h1 := sol_tail (P.tj_spec hx).2 (a := 4 / 5) (s := s - 4 / 5) (by norm_num) (by linarith [hs.2])
  have h2 := P.sol_vert (P.tj_mem hx h45) (a := 4 / 5) (T := s - 4 / 5) fun r hr =>
    ext_time (Or.inr (by rw [ti_zero]; linarith [hr.1]))
  have h3 := Sol.unique isOpen_Oo P.contDiffOn_XX h1 h2 (by
    show P.tj x (4 / 5 + 0) = ti (4 / 5 + 0) (P.tj x (4 / 5))
    rw [add_zero, ← hp]
    have := ti_self p; rw [hp0] at this; exact this.symm) (x := s - 4 / 5) ⟨by linarith [hs.1], le_rfl⟩
  simpa using h3

/-! ### Smoothness of the map -/

/-- **The map of the trajectories is smooth.** -/
theorem contDiffAt_Ga' {x : Sp k} (hx : x ∈ Oo k) (h0 : x 0 ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ P.Ga' x := by
  obtain ⟨e0, hs⟩ := P.tj_spec hx
  obtain ⟨Φ, a1, a2, -⟩ := local_flow isOpen_Oo P.contDiffOn_XX hs zero_le_one
  rw [e0] at a2
  have hsol : ∀ z : Sp k, (∀ t ∈ Icc (0 : ℝ) 1, Φ t z ∈ Oo k ∧
      HasDerivAt (fun t => Φ t z) (P.XX (Φ t z)) t) → Sol P.XX (Oo k) (fun t => Φ t z) 1 := fun z hz =>
    ⟨fun t ht => (hz t ht).2.continuousAt.continuousWithinAt, fun t ht => (hz t ht).1,
      fun t ht => (hz t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt⟩
  have h1 := flow_joint_contDiffAt isOpen_Oo
    (fun z hz => (P.contDiffAt_XX hz).contDiffWithinAt) h0 (F := Φ)
    (a2.mono fun z hz => ⟨a1 z, hsol z hz⟩)
  have h2 : ContDiffAt ℝ ∞ (fun z : Sp k => (z 0, ti 0 z)) x := by
    have h3 : ContDiff ℝ ∞ fun z : Sp k => z 0 := by fun_prop
    exact h3.contDiffAt.prodMk (contDiff_ti 0).contDiffAt
  refine (h1.comp x h2).congr_of_eventuallyEq ?_
  have c1 : ∀ᶠ z : Sp k in 𝓝 x, z 0 ∈ Ioo (0 : ℝ) 1 :=
    ((continuous_apply 0).tendsto x).eventually (isOpen_Ioo.mem_nhds h0)
  have c2 := ((contDiff_ti (k := k) 0).continuous.tendsto x).eventually a2
  filter_upwards [c1, c2, isOpen_Oo.mem_nhds hx] with z hz1 hz2 hz3
  have hz1' := Ioo_subset_Icc_self hz1
  exact (P.tj_unique hz3 hz1' ((hsol _ hz2).mono hz1'.2) (a1 _)).symm

/-- The Jacobian of the map. -/
noncomputable def jac (x : Sp k) : ℝ := |(fderiv ℝ P.Ga' x).det|

lemma jac_bounds : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Dm k, C⁻¹ ≤ P.jac x ∧ P.jac x ≤ C := by
  obtain ⟨C, hC, h⟩ := P.Ga'_deriv
  refine ⟨C, hC, fun x hx => ?_⟩
  obtain ⟨M, hM, h1, h2⟩ := h x hx
  unfold jac; rw [hM.fderiv]; exact ⟨h1, h2⟩

lemma jac_pos {x : Sp k} (hx : x ∈ Dm k) : 0 < P.jac x := by
  obtain ⟨C, hC, h⟩ := P.jac_bounds
  exact (inv_pos.2 hC).trans_le (h x hx).1

lemma contDiffAt_jac {x : Sp k} (hx : x ∈ Dm k) : ContDiffAt ℝ ∞ P.jac x := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ P.Ga') x := (P.contDiffAt_Ga' hx.1 hx.2.1).fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun x => (fderiv ℝ P.Ga' x).det) x := (contDiff_det (ι := Fin (k + 1 + 1))).contDiffAt.comp x h1
  exact h2.abs (abs_pos.1 (P.jac_pos hx))

/-! ### The inverse map -/

open Classical in
/-- The inverse of the map of the trajectories. -/
noncomputable def iv (y : Sp k) : Sp k := if h : y ∈ Dm k then (P.Ga'_surj h).choose else y

lemma iv_spec {y : Sp k} (h : y ∈ Dm k) : P.iv y ∈ Dm k ∧ P.Ga' (P.iv y) = y := by
  unfold iv; rw [dite_eq_left h]; exact (P.Ga'_surj h).choose_spec

lemma iv_eq {x : Sp k} (h : x ∈ Dm k) : P.iv (P.Ga' x) = x :=
  P.Ga'_inj (P.iv_spec (P.Ga'_mem h)).1 h (P.iv_spec (P.Ga'_mem h)).2

lemma Ga'_vert {x : Sp k} (hx : x ∈ Oo k) (h0 : x 0 ∈ Icc (0 : ℝ) 1) (hc : x ∉ Cyl k) : P.Ga' x = x := by
  unfold Ga'; rw [P.tj_vert hx hc h0, ti_self]

/-- A neighbourhood of a point of the cylinder is in the domain. -/
lemma Dm_nhds {x : Sp k} (hx : x ∈ Dm k) (hc : x ∈ Cyl k) : Dm k ∈ 𝓝 x := by
  have h1 : ∀ᶠ z : Sp k in 𝓝 x, z 0 ∈ Ioo (0 : ℝ) 1 :=
    ((continuous_apply 0).tendsto x).eventually (isOpen_Ioo.mem_nhds hx.2.1)
  have h2 : ∀ᶠ z : Sp k in 𝓝 x, ∀ i : Fin (k + 1), z i.succ ∈ Ioo (1 / 8 : ℝ) (7 / 8) :=
    eventually_all.2 fun i => ((continuous_apply i.succ).tendsto x).eventually
      (isOpen_Ioo.mem_nhds (cyl_coord hc i))
  filter_upwards [h1, h2, isOpen_Oo.mem_nhds hx.1] with z z1 z2 z3
  exact ⟨z3, z1, fun i => ⟨by linarith [(z2 i).1], by linarith [(z2 i).2]⟩⟩

lemma iv_cyl {y : Sp k} (hy : y ∈ Dm k) (hc : y ∈ Cyl k) : P.iv y ∈ Cyl k := by
  by_contra h
  obtain ⟨h1, h2⟩ := P.iv_spec hy
  rw [P.Ga'_vert h1.1 (Ioo_subset_Icc_self h1.2.1) h] at h2
  rw [h2] at h
  exact h hc

lemma contDiffAt_iv {y : Sp k} (hy : y ∈ Dm k) (hc : y ∈ Cyl k) : ContDiffAt ℝ ∞ P.iv y := by
  obtain ⟨h1, h2⟩ := P.iv_spec hy
  have hs := P.contDiffAt_Ga' h1.1 h1.2.1
  have hdet : (fderiv ℝ P.Ga' (P.iv y)).det ≠ 0 := abs_pos.1 (P.jac_pos h1)
  set L := (fderiv ℝ P.Ga' (P.iv y)).toContinuousLinearEquivOfDetNeZero hdet with hL
  have hd : HasFDerivAt P.Ga' (L : Sp k →L[ℝ] Sp k) (P.iv y) := by
    rw [hL, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  have h3 := hs.to_localInverse hd (by simp)
  have hst := hs.hasStrictFDerivAt hd (by simp)
  have h4 := hst.eventually_right_inverse
  have h5 := hst.localInverse_tendsto
  have h6 : hst.localInverse P.Ga' L (P.iv y) (P.Ga' (P.iv y)) = P.iv y := hst.localInverse_apply_image
  rw [h2] at h3 h4 h5
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [h4, h5.eventually (Dm_nhds h1 (P.iv_cyl hy hc))] with z z1 z2
  have := P.iv_eq z2
  rw [z1] at this
  exact this

/-! ### The density on the fundamental domain -/

/-- The density `1 / |det dΓ| ∘ Γ⁻¹`. -/
noncomputable def h₀ (y : Sp k) : ℝ := (P.jac (P.iv y))⁻¹

lemma contDiffAt_h₀ {y : Sp k} (hy : y ∈ Dm k) (hc : y ∈ Cyl k) : ContDiffAt ℝ ∞ P.h₀ y := by
  have h1 := (P.iv_spec hy).1
  exact ((P.contDiffAt_jac h1).comp y (P.contDiffAt_iv hy hc)).inv (P.jac_pos h1).ne'

lemma jac_one {x : Sp k} (h : P.Ga' =ᶠ[𝓝 x] id) : P.jac x = 1 := by
  unfold jac; rw [h.fderiv_eq, fderiv_id, ContinuousLinearMap.det]; simp

lemma ev_time {x : Sp k} {a b : ℝ} (h : x 0 ∈ Ioo a b) : ∀ᶠ z : Sp k in 𝓝 x, z 0 ∈ Ioo a b :=
  ((continuous_apply 0).tendsto x).eventually (isOpen_Ioo.mem_nhds h)

/-- The density is `1` outside the cylinder. -/
lemma h₀_out {y : Sp k} (hy : y ∈ Dm k) (hc : y ∉ Cyl k) : P.h₀ y = 1 := by
  have e : P.iv y = y := by
    have := P.iv_eq hy; rwa [P.Ga'_vert hy.1 (Ioo_subset_Icc_self hy.2.1) hc] at this
  unfold h₀; rw [e, P.jac_one, inv_one]
  filter_upwards [ev_time hy.2.1, isOpen_Oo.mem_nhds hy.1, isClosed_Cyl.isOpen_compl.mem_nhds hc]
    with z z1 z2 z3 using P.Ga'_vert z2 (Ioo_subset_Icc_self z1) z3

/-- The density is `1` near the lower face. -/
lemma h₀_low {y : Sp k} (hy : y ∈ Dm k) (h : y 0 < 1 / 5) : P.h₀ y = 1 := by
  have key : ∀ z ∈ Oo k, z 0 ∈ Ioo (0 : ℝ) (1 / 5) → P.Ga' z = z := fun z hz h0 => by
    unfold Ga'; rw [P.tj_low hz (Ioo_subset_Icc_self h0), ti_self]
  have hy' : y 0 ∈ Ioo (0 : ℝ) (1 / 5) := ⟨hy.2.1.1, h⟩
  have e : P.iv y = y := by have := P.iv_eq hy; rwa [key y hy.1 hy'] at this
  unfold h₀; rw [e, P.jac_one, inv_one]
  filter_upwards [ev_time hy', isOpen_Oo.mem_nhds hy.1] with z z1 z2 using key z z2 z1

lemma ti_Dm {y : Sp k} (hy : y ∈ Oo k) (hl : ∀ i : Fin (k + 1), y i.succ ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : ti s y ∈ Dm k :=
  ⟨ti_mem.2 hy, by rwa [ti_zero], fun i => by rw [ti_succ]; exact hl i⟩

/-- The density does not depend on the time near the upper face. -/
lemma h₀_high {y : Sp k} (hy : y ∈ Dm k) (h : 4 / 5 < y 0) {s : ℝ} (hs : s ∈ Ioo (4 / 5 : ℝ) 1) :
    P.h₀ (ti s y) = P.h₀ y := by
  obtain ⟨h1, h2⟩ := P.iv_spec hy
  set x := P.iv y with hx
  have hx0 : x 0 = y 0 := by
    have h3 := P.G_Ga' h1
    have hE : y ∈ Ext k := ext_time (Or.inr (by linarith))
    rw [h2, P.G_ext hE, uv_eq] at h3; linarith
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.le⟩
  have key : ∀ z ∈ Oo k, z 0 ∈ Ioo (4 / 5 : ℝ) 1 → ∀ r ∈ Ioo (4 / 5 : ℝ) 1,
      P.Ga' (ti r z) = ti r (P.Ga' z) := fun z hz h0 r hr => by
    unfold Ga'
    rw [ti_zero, P.tj_ti hz r ⟨by linarith [hr.1], hr.2.le⟩, P.tj_high hz (Ioo_subset_Icc_self hr),
      P.tj_high hz (Ioo_subset_Icc_self h0), ti_ti]
  have hx1 : x 0 ∈ Ioo (4 / 5 : ℝ) 1 := ⟨by rw [hx0]; exact h, h1.2.1.2⟩
  have hD : ti s x ∈ Dm k := ti_Dm h1.1 h1.2.2 ⟨by linarith [hs.1], hs.2⟩
  have e : P.iv (ti s y) = ti s x := by
    rw [← h2, ← key x h1.1 hx1 s hs]; exact P.iv_eq hD
  unfold h₀
  rw [e, ← hx]
  congr 1
  unfold jac
  congr 2
  set a : Sp k := (s - x 0) • (Pi.single 0 1 : Sp k) with ha
  have h3 : (fun z => P.Ga' (z + a)) =ᶠ[𝓝 x] fun z => P.Ga' z + a := by
    have c : ∀ᶠ z : Sp k in 𝓝 x, z 0 + (s - x 0) ∈ Ioo (4 / 5 : ℝ) 1 := by
      have h5 : Continuous fun z : Sp k => z 0 + (s - x 0) := by fun_prop
      exact (h5.tendsto x).eventually (isOpen_Ioo.mem_nhds (by simpa using hs))
    filter_upwards [c, ev_time hx1, isOpen_Oo.mem_nhds h1.1] with z z1 z2 z3
    have e1 : z + a = ti (z 0 + (s - x 0)) z := by
      rw [ti_eq, ha, add_sub_cancel_left]
    have e2 : P.Ga' z 0 = z 0 := by
      unfold Ga'; rw [P.tj_high z3 (Ioo_subset_Icc_self z2), ti_zero]
    rw [e1, key z z3 z2 _ z1, ti_eq, e2, ha, add_sub_cancel_left]
  have h4 : fderiv ℝ P.Ga' (x + a) = fderiv ℝ P.Ga' x := by
    have h5 := h3.fderiv_eq (𝕜 := ℝ)
    rwa [fderiv_comp_add_right, fderiv_add_const] at h5
  have e3 : ti s x = x + a := ti_eq s x
  rw [e3]; exact h4

/-! ### The periodic density -/

/-- The time, kept in `[1/10, 9/10]`. -/
noncomputable def cl (t : ℝ) : ℝ := max (1 / 10) (min (9 / 10) t)

lemma cl_mem (t : ℝ) : cl t ∈ Icc (1 / 10 : ℝ) (9 / 10) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
lemma cl_eq {t : ℝ} (h : t ∈ Icc (1 / 10 : ℝ) (9 / 10)) : cl t = t := by
  unfold cl; rw [min_eq_right h.2, max_eq_right h.1]
lemma cl_mem' (t : ℝ) : cl t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [(cl_mem t).1], by linarith [(cl_mem t).2]⟩

/-- `h₀`, extended to all times. -/
noncomputable def h₁ (y : Sp k) : ℝ := P.h₀ (ti (cl (y 0)) y)

lemma h₁_eq {y : Sp k} (hy : y ∈ Dm k) : P.h₁ y = P.h₀ y := by
  unfold h₁
  have hD := ti_Dm hy.1 hy.2.2 (cl_mem' (y 0))
  rcases lt_or_ge (y 0) (1 / 10) with h | h
  · rw [P.h₀_low hy (by linarith), P.h₀_low hD]
    rw [ti_zero]; unfold cl; rw [min_eq_right (by linarith), max_eq_left h.le]; norm_num
  rcases le_or_gt (y 0) (9 / 10) with h' | h'
  · rw [cl_eq ⟨h, h'⟩, ti_self]
  · refine P.h₀_high hy (by linarith) ?_
    unfold cl; rw [min_eq_left h'.le, max_eq_right (by norm_num)]; constructor <;> norm_num

lemma contDiffAt_h₁ {y : Sp k} (hy : y ∈ Oo k) (hc : y ∈ Cyl k) : ContDiffAt ℝ ∞ P.h₁ y := by
  have hl : ∀ᶠ z : Sp k in 𝓝 y, z ∈ Oo k ∧ ∀ i : Fin (k + 1), z i.succ ∈ Icc (0 : ℝ) 1 := by
    have h0 : ∀ᶠ z in 𝓝 y, z ∈ Oo k := isOpen_Oo.mem_nhds hy
    refine h0.and (eventually_all.2 fun i => ?_)
    filter_upwards [((continuous_apply i.succ).tendsto y).eventually
      (isOpen_Ioo.mem_nhds (cyl_coord hc i))] with z hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hD : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → ti s y ∈ Dm k := fun hs =>
    ti_Dm hl.self_of_nhds.1 hl.self_of_nhds.2 hs
  rcases lt_or_ge (y 0) (1 / 5) with h | h
  · refine contDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hl, ((continuous_apply 0).tendsto y).eventually (gt_mem_nhds h)] with z z1 z2
    refine P.h₀_low (ti_Dm z1.1 z1.2 (cl_mem' _)) ?_
    rw [ti_zero]; exact max_lt (by norm_num) ((min_le_right _ _).trans_lt z2)
  rcases le_or_gt (y 0) (4 / 5) with h' | h'
  · have hy' : y ∈ Dm k := ⟨hy, ⟨by linarith, by linarith⟩, hl.self_of_nhds.2⟩
    refine (P.contDiffAt_h₀ hy' hc).congr_of_eventuallyEq ?_
    filter_upwards [Dm_nhds hy' hc] with z hz using P.h₁_eq hz
  · have h9 : (9 / 10 : ℝ) ∈ Ioo (4 / 5 : ℝ) 1 := by constructor <;> norm_num
    have h1 := (P.contDiffAt_h₀ (y := ti (9 / 10) y) (hD (by constructor <;> norm_num))
      (cyl_ti.2 hc)).comp y (contDiff_ti (9 / 10)).contDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hl, ((continuous_apply 0).tendsto y).eventually (lt_mem_nhds h')] with z z1 z2
    have h2 := P.h₀_high (ti_Dm z1.1 z1.2 (cl_mem' (z 0))) (by
      rw [ti_zero]; exact lt_max_of_lt_right (lt_min (by norm_num) z2)) h9
    rw [ti_ti] at h2
    exact h2.symm

open Classical in
/-- **The density of the example**: periodic, given by the Jacobian of the trajectories, and equal to `1`
on the axis and its translates. -/
noncomputable def rh (x : Sp k) : ℝ := if fr x ∈ Oo k then P.h₁ (fr x) else 1

lemma fr_Icc (x : Sp k) (i : Fin (k + 1)) : fr x i.succ ∈ Icc (0 : ℝ) 1 := by
  rw [fr_succ]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- Near the fundamental domain, a point whose representative is in the cylinder is its representative. -/
lemma fr_cyl {x : Sp k} (h : ∀ i : Fin (k + 1), x i.succ ∈ Ioo (-(1 / 8) : ℝ) (9 / 8))
    (h2 : fr x ∈ Cyl k) : fr x = x := by
  refine fr_eq fun i => ?_
  have h3 := cyl_coord h2 i
  rw [fr_succ] at h3
  have h4 := h i
  have h5 := Int.fract_add_floor (x i.succ)
  have h6 : ⌊x i.succ⌋ = 0 := by
    have a1 : (⌊x i.succ⌋ : ℝ) < 1 := by linarith [h3.1, h4.2]
    have a2 : (-1 : ℝ) < ⌊x i.succ⌋ := by linarith [h3.2, h4.1]
    have b1 : ⌊x i.succ⌋ < 1 := by exact_mod_cast a1
    have b2 : -1 < ⌊x i.succ⌋ := by exact_mod_cast a2
    omega
  rw [h6] at h5
  simp only [Int.cast_zero, add_zero] at h5
  rw [← h5]; exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- The translation which brings `x` to its representative. -/
noncomputable def flr (x : Sp k) : Fin (k + 1) → ℤ := fun i => -⌊x i.succ⌋

lemma add_flr (x : Sp k) : x + shift (flr x) = fr x := by
  funext i
  refine Fin.cases (by simp [shift]) (fun i => ?_) i
  have h1 := Int.self_sub_floor (x i.succ)
  rw [fr_succ]; simp [shift, flr]; linarith

/-- The translates of the points near `x` are near the fundamental domain. -/
lemma ev_flr (x : Sp k) : ∀ᶠ z : Sp k in 𝓝 x, ∀ i : Fin (k + 1),
    (z + shift (flr x)) i.succ ∈ Ioo (-(1 / 8) : ℝ) (9 / 8) := by
  refine eventually_all.2 fun i => ?_
  have h1 : Continuous fun z : Sp k => (z + shift (flr x)) i.succ := by fun_prop
  refine (h1.tendsto x).eventually (isOpen_Ioo.mem_nhds ?_)
  rw [add_flr]
  exact ⟨by linarith [(fr_Icc x i).1], by linarith [(fr_Icc x i).2]⟩

/-- **The density is smooth outside the axis and its translates**, also at the faces and across them. -/
theorem contDiffAt_rh {x : Sp k} (hx : fr x ∈ Oo k) : ContDiffAt ℝ ∞ P.rh x := by
  have hc : Continuous fun z : Sp k => z + shift (flr x) := by fun_prop
  by_cases h : fr x ∈ Cyl k
  · have h1 : ContDiffAt ℝ ∞ (fun z : Sp k => P.h₁ (z + shift (flr x))) x := by
      have h2 := P.contDiffAt_h₁ hx h
      rw [← add_flr x] at h2
      have h3 : ContDiff ℝ ∞ fun z : Sp k => z + shift (flr x) := contDiff_id.add contDiff_const
      exact ContDiffAt.comp (g := P.h₁) x h2 h3.contDiffAt
    refine h1.congr_of_eventuallyEq ?_
    have c1 : ∀ᶠ z : Sp k in 𝓝 x, ∀ i : Fin (k + 1), (z + shift (flr x)) i.succ ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
      refine eventually_all.2 fun i => ?_
      refine (((continuous_apply i.succ).comp hc).tendsto x).eventually (isOpen_Ioo.mem_nhds ?_)
      show (x + shift (flr x)) i.succ ∈ _
      rw [add_flr]; exact cyl_coord h i
    have c2 : ∀ᶠ z : Sp k in 𝓝 x, z + shift (flr x) ∈ Oo k :=
      (hc.tendsto x).eventually (isOpen_Oo.mem_nhds (by rw [add_flr]; exact hx))
    filter_upwards [c1, c2] with z z1 z2
    have e : fr z = z + shift (flr x) := by
      rw [← fr_add z (flr x)]
      exact fr_eq fun i => ⟨by linarith [(z1 i).1], by linarith [(z1 i).2]⟩
    unfold rh; rw [e]; simp [z2]
  · refine contDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
    have c1 : ∀ᶠ z : Sp k in 𝓝 x, z + shift (flr x) ∉ Cyl k :=
      (hc.tendsto x).eventually (isClosed_Cyl.isOpen_compl.mem_nhds (by rw [add_flr]; exact h))
    filter_upwards [c1, ev_flr x] with z z1 z2
    have hz : fr z ∉ Cyl k := fun h' => by
      rw [← fr_add z (flr x)] at h'
      have := fr_cyl z2 h'
      exact z1 (this ▸ h')
    unfold rh
    split_ifs with h'
    · exact P.h₀_out (ti_Dm h' (fr_Icc z) (cl_mem' _)) (mt cyl_ti.1 hz)
    · rfl

lemma Dm_nonempty (hk : 1 ≤ k) : (Dm k).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h1 := congrArg (fun m : Measure (Sp k) => m univ) (restrict_Dm hk)
  simp [h, volume_box] at h1

/-- The bounds on the fundamental domain. -/
lemma h₀_bounds (hk : 1 ≤ k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ Dm k, C⁻¹ ≤ P.h₀ y ∧ P.h₀ y ≤ C := by
  obtain ⟨C, hC, hb⟩ := P.jac_bounds
  refine ⟨C, ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := Dm_nonempty hk
    have h3 := (hb _ hx).1.trans (hb _ hx).2
    by_contra h4
    push Not at h4
    have := (one_lt_inv₀ hC).2 h4
    linarith
  · have h1 := (P.iv_spec hy).1
    obtain ⟨b1, b2⟩ := hb _ h1
    exact ⟨inv_anti₀ (P.jac_pos h1) b2, inv_le_of_inv_le₀ hC b1⟩

lemma measurable_rh : Measurable P.rh := by
  have hW : MeasurableSet {x : Sp k | fr x ∈ Oo k} := measurable_fr isOpen_Oo.measurableSet
  refine measurable_of_restrict_of_restrict_compl hW ?_ ?_
  · have : ContinuousOn P.rh {x : Sp k | fr x ∈ Oo k} := fun x hx =>
      (P.contDiffAt_rh hx).continuousAt.continuousWithinAt
    exact this.domRestrict.measurable
  · have : ({x : Sp k | fr x ∈ Oo k}ᶜ).domRestrict P.rh = fun _ => 1 := by
      funext x
      exact ite_eq_right (show fr (x : Sp k) ∉ Oo k from x.2)
    rw [this]; exact measurable_const

lemma rh_eq {y : Sp k} (hy : y ∈ Dm k) (h1 : ∀ i, y i ≠ 1) : P.rh y = P.h₀ y := by
  have hy2 : fr y = y := fr_eq fun i => ⟨(hy.2.2 i).1, lt_of_le_of_ne (hy.2.2 i).2 (h1 _)⟩
  unfold rh; rw [hy2, ite_eq_left hy.1, P.h₁_eq hy]

lemma lintegral_h₀ {S : Set (Sp k)} (hSm : MeasurableSet S) (hS : S ⊆ Dm k) :
    ∫⁻ y in P.Ga' '' S, ENNReal.ofReal (P.h₀ y) = volume S := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm
    (f' := fderiv ℝ P.Ga') (fun x hx => ((P.contDiffAt_Ga' (hS hx).1 (hS hx).2.1).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) (P.Ga'_inj.mono hS), ← setLIntegral_one]
  refine setLIntegral_congr_fun hSm fun x hx => ?_
  have hp := P.jac_pos (hS hx)
  have e : P.h₀ (P.Ga' x) = (P.jac x)⁻¹ := by unfold h₀; rw [P.iv_eq (hS hx)]
  show ENNReal.ofReal (P.jac x) * ENNReal.ofReal (P.h₀ (P.Ga' x)) = 1
  rw [e, ← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one]

/-- The density is the density of the measure carried by the trajectories. -/
theorem mass_rh (hk : 1 ≤ k) : mass (d := k + 1) P.rh = P.mu := by
  ext E hE
  have e1 : mass (d := k + 1) P.rh E = ∫⁻ y in E ∩ Dm k, ENNReal.ofReal (P.h₀ y) := by
    unfold mass
    rw [withDensity_apply _ hE, ← restrict_Dm hk, Measure.restrict_restrict hE]
    refine setLIntegral_congr_fun_ae (hE.inter measurableSet_Dm) ?_
    filter_upwards [ae_all_iff.2 fun i => ae_ne_coord (k := k) i 1] with y h1 hy
    rw [P.rh_eq hy.2 h1]
  set S := Dm k ∩ P.Gm ⁻¹' E with hS
  have hSm : MeasurableSet S := measurableSet_Dm.inter (P.measurable_Gm hE)
  have hmu : P.mu E = volume S := by
    unfold mu
    rw [Measure.map_apply P.measurable_Gm hE, Measure.restrict_apply (P.measurable_Gm hE), inter_comm]
  have him : P.Ga' '' S = E ∩ Dm k := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, P.Ga'_mem hx.1⟩
      have : P.Gm x ∈ E := hx.2
      rwa [P.Gm_eq hx.1] at this
    · rintro ⟨hy, hy'⟩
      obtain ⟨x, hx, e⟩ := P.Ga'_surj hy'
      exact ⟨x, ⟨hx, by show P.Gm x ∈ E; rwa [P.Gm_eq hx, e]⟩, e⟩
  rw [e1, hmu, ← him, P.lintegral_h₀ hSm inter_subset_left]

/-- **The properties of the density**: it is periodic, measurable, with two positive bounds; it is the density
of the measure carried by the trajectories. -/
theorem rh_spec (hk : 1 ≤ k) : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ Measurable P.rh ∧
    Periodic (d := k + 1) P.rh ∧ (∀ x, c ≤ P.rh x ∧ P.rh x ≤ C) ∧ mass (d := k + 1) P.rh = P.mu := by
  obtain ⟨C, hC1, hh⟩ := P.h₀_bounds hk
  have hC : 0 < C := by linarith
  have hCi : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC1
  refine ⟨C⁻¹, C, inv_pos.2 hC, hCi.trans hC1, P.measurable_rh, fun x _ n => ?_, fun x => ?_, P.mass_rh hk⟩
  · unfold rh; rw [fr_add]
  · unfold rh
    split_ifs with h
    · exact hh _ (ti_Dm h (fr_Icc x) (cl_mem' _))
    · exact ⟨hCi, hC1⟩

end Prof
end EntropicTime.Threshold
