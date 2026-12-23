module

public import Mathlib
public import EntropicTime.Assemble

/-!
# The entropic time on the cylinder

The pair `(s, y)` built in `Assemble.lean` on the unit square of the coordinates `(t, x)` is extended by
periodicity in `x` to the slab `[0, 1] × ℝ`. The function `s` is then continuous, periodic, isotone,
equal to `0` and `1` on the two faces; the measure of density `4 w` is foliated by the curves
`y = constant`, so `s` maximizes the entropy among all isotone functions, and it is the only maximizer.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace EntropicTime.Laminate

/-- The point of the slab with coordinates `(t, x)`. -/
def vec (p : Plane) : Fin (1 + 1) → ℝ := ![p.1, p.2]

/-- The coordinates `(t, x)` of a point of the slab. -/
def coord (x : Fin (1 + 1) → ℝ) : Plane := (x 0, x 1)

@[simp] lemma coord_vec (p : Plane) : coord (vec p) = p := rfl
@[simp] lemma vec_coord (x : Fin (1 + 1) → ℝ) : vec (coord x) = x := by
  ext i; fin_cases i <;> rfl
@[simp] lemma vec_zero (p : Plane) : vec p 0 = p.1 := rfl
@[simp] lemma vec_one (p : Plane) : vec p 1 = p.2 := rfl

@[fun_prop] lemma continuous_coord : Continuous coord := by unfold coord; fun_prop
@[fun_prop] lemma continuous_vec : Continuous vec := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- The coordinates in the fundamental domain. -/
noncomputable def wrap (x : Fin (1 + 1) → ℝ) : Plane := (x 0, Int.fract (x 1))

lemma measurable_wrap : Measurable wrap :=
  (measurable_pi_apply 0).prodMk (measurable_fract.comp (measurable_pi_apply 1))

lemma wrap_eq {x : Fin (1 + 1) → ℝ} (hx : x 1 ∈ Ico (0 : ℝ) 1) : wrap x = coord x := by
  rw [wrap, coord, Int.fract_eq_self.2 hx]

/-- The time function on the slab: the first component of the pair, extended by periodicity. -/
noncomputable def timeFn (h : ℕ → Plane → Plane) (x : Fin (1 + 1) → ℝ) : ℝ := (pair₀ h (nul (wrap x))).1

/-- The density on the slab. -/
noncomputable def density (I : Set ℝ) (h : ℕ → Plane → Plane) (x : Fin (1 + 1) → ℝ) : ℝ :=
  dens I h (wrap x)

lemma measurableSet_KSet {I : Set ℝ} (hI : MeasurableSet I) : MeasurableSet (KSet I) := by
  have : KSet I = su ⁻¹' Ioi 0 ∩ (sv ⁻¹' Ioi 0 ∩ (yu ⁻¹' Ioi 0 ∩ (yv ⁻¹' Iio 0 ∩
      (calib ⁻¹' {0} ∩ weight ⁻¹' I)))) := by ext; rfl
  rw [this]
  exact (continuous_su.measurable measurableSet_Ioi).inter
    ((continuous_sv.measurable measurableSet_Ioi).inter
    ((continuous_yu.measurable measurableSet_Ioi).inter
    ((continuous_yv.measurable measurableSet_Iio).inter
    ((continuous_calib.measurable (measurableSet_singleton 0)).inter
    (continuous_weight.measurable hI)))))

lemma measurable_dens {I : Set ℝ} (hI : MeasurableSet I) (h : ℕ → Plane → Plane) :
    Measurable (dens I h) := by
  have h1 : Measurable fun p => fderiv ℝ (pair₀ h) (nul p) :=
    (measurable_fderiv ℝ (pair₀ h)).comp nul.continuous.measurable
  exact Measurable.ite (h1 (measurableSet_KSet hI))
    ((continuous_weight.measurable.comp h1).const_mul 4) measurable_const

lemma measurable_density {I : Set ℝ} (hI : MeasurableSet I) (h : ℕ → Plane → Plane) :
    Measurable (density I h) := (measurable_dens hI h).comp measurable_wrap

lemma dens_mem {I : Set ℝ} (hq : 1 / 4 ∈ I) (h : ℕ → Plane → Plane) (p : Plane) :
    0 < dens I h p ∧ dens I h p / 4 ∈ I := by
  unfold dens
  split_ifs with hp
  · exact ⟨mul_pos four_pos (weight_pos hp), by
      rw [mul_div_cancel_left₀ _ four_ne_zero]; exact hp.2.2.2.2.2⟩
  · exact ⟨one_pos, hq⟩

lemma periodic_of_wrap (f : Plane → ℝ) : Periodic (d := 1) fun x => f (wrap x) := by
  intro x _ k
  have : wrap (x + shift k) = wrap x := by
    refine Prod.ext ?_ ?_
    · simp [wrap, shift]
    · have : (x + shift k) 1 = x 1 + (k 0 : ℝ) := rfl
      simp only [wrap, this, Int.fract_add_intCast]
  simp only [this]

/-- The differential `(s_t, s_x)`, as a covector of the slab. -/
noncomputable def covec (Z : Mat) : ℝ × EuclideanSpace ℝ (Fin 1) :=
  (su Z + sv Z, WithLp.toLp 2 fun _ => su Z - sv Z)

lemma norm_fin_one (a : ℝ) : ‖(WithLp.toLp 2 fun _ : Fin 1 => a : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

lemma q_covec (Z : Mat) : q (covec Z) = 4 * (su Z * sv Z) := by
  rw [q, covec, norm_fin_one, sq_abs]; ring

lemma timelike_covec {I : Set ℝ} {Z : Mat} (hZ : Z ∈ KSet I) : Timelike (covec Z) := by
  rw [Timelike, covec, norm_fin_one]
  exact abs_lt.2 ⟨by linarith [hZ.1], by linarith [hZ.2.1]⟩

lemma causalLE_iff {x y : Fin (1 + 1) → ℝ} : CausalLE x y ↔ |y 1 - x 1| ≤ y 0 - x 0 := by
  have : (split (y - x)).2 = WithLp.toLp 2 fun _ : Fin 1 => y 1 - x 1 := by
    ext i; fin_cases i; rfl
  rw [CausalLE, Causal, this, norm_fin_one]
  rfl

/-- The inverse of a calibrated matrix sends `∂_s` to `A(ds)`: the curves `y = constant` are the
trajectories (Lemma 8.14(i), (ii)). -/
lemma trajectory_eq {I : Set ℝ} {Z : Mat} (hZ : Z ∈ KSet I) {V : Plane}
    (hV : Z (nul V) = (1, 0)) : vec V = unsplit (A (covec Z)) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hZ
  unfold calib at h5
  have e : ∀ x : Plane, Z x = (su Z * x.1 + sv Z * x.2, yu Z * x.1 + yv Z * x.2) := fun x => by
    conv_lhs => rw [← mat_eta Z]
    rw [mat_apply]
  rw [e, nul_apply] at hV
  have a1 : su Z * (V.1 + V.2) + sv Z * (V.1 - V.2) = 1 := congrArg Prod.fst hV
  have a2 : yu Z * (V.1 + V.2) + yv Z * (V.1 - V.2) = 0 := congrArg Prod.snd hV
  -- `V₁ + V₂ = 1 / (2 s_u)` and `V₁ - V₂ = 1 / (2 s_v)`
  have b1 : 2 * su Z * (V.1 + V.2) = 1 := by
    have : yu Z * (2 * su Z * (V.1 + V.2) - 1) = 0 := by
      linear_combination yu Z * a1 + su Z * a2 - (V.1 - V.2) * h5
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h3.ne'
    · linarith
  have b2 : 2 * sv Z * (V.1 - V.2) = 1 := by linarith
  have c1 : V.1 = (su Z + sv Z) / (4 * (su Z * sv Z)) := by
    field_simp
    linear_combination sv Z * b1 + su Z * b2
  have c2 : V.2 = -(su Z - sv Z) / (4 * (su Z * sv Z)) := by
    field_simp
    linear_combination sv Z * b1 - su Z * b2
  have h6 : A (covec Z) = (V.1, WithLp.toLp 2 fun _ => V.2) := by
    refine Prod.ext ?_ ?_
    · rw [A, q_covec, c1]; simp [sharp, covec, div_eq_inv_mul]
    · ext i
      rw [A, q_covec, c2]; simp [sharp, covec, div_eq_inv_mul]; ring
  rw [h6]
  ext i; fin_cases i <;> rfl

/-- The coordinates as a linear map. -/
noncomputable def coordL : (Fin (1 + 1) → ℝ) →L[ℝ] Plane :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)

lemma coordL_apply (x : Fin (1 + 1) → ℝ) : coordL x = coord x := rfl

namespace Patches

variable {I : Set ℝ} {c : ℕ → Plane} {r : ℕ → ℝ} {z₀ : Plane} {C : ℕ → Set Mat}
  {h : ℕ → Plane → Plane} (H : Patches I c r z₀ C h)

include H

/-! ### Regularity and order -/

lemma timeFn_eq (x : Fin (1 + 1) → ℝ) : timeFn h x = (H.homeoT (wrap x)).1 := rfl

lemma timeFn_of_notMem {x : Fin (1 + 1) → ℝ} (hx : wrap x ∉ Sq) : timeFn h x = x 0 := by
  rw [H.timeFn_eq, H.homeoT_eq_self hx]; rfl

lemma continuous_timeFn : Continuous (timeFn h) := by
  have := ContinuousOn.comp_fract (β := Fin (1 + 1) → ℝ) (α := ℝ) (γ := ℝ) (s := fun x => x 1)
    (f := fun x a => (H.homeoT (x 0, a)).1) (by
      refine Continuous.continuousOn ?_
      exact continuous_fst.comp (H.homeoT.continuous.comp (by fun_prop))) (by fun_prop) (fun x => by
        rw [H.homeoT_eq_self (by simp), H.homeoT_eq_self (by simp)])
  exact this

lemma timeFn_mem {x : Fin (1 + 1) → ℝ} (hx : x 0 ∈ Icc (0 : ℝ) 1) : timeFn h x ∈ Icc (0 : ℝ) 1 := by
  by_cases h' : wrap x ∈ Sq
  · have := (H.homeoT_mem.2 h').1
    exact ⟨this.1.le, this.2.le⟩
  · rwa [H.timeFn_of_notMem h']

/-- The first component of the pair is isotone on the plane. -/
lemma mono_homeoT {p p' : Plane} (h1 : |p'.2 - p.2| ≤ p'.1 - p.1) :
    (H.homeoT p).1 ≤ (H.homeoT p').1 := by
  have h2 := abs_le.1 h1
  rw [homeoT_apply, homeoT_apply, nul_apply, nul_apply]
  calc _ ≤ (pair₀ h (p'.1 + p'.2, p.1 - p.2)).1 :=
        (H.twist.su _).monotone (show p.1 + p.2 ≤ p'.1 + p'.2 by linarith)
    _ ≤ _ := (H.twist.sv _).monotone (show p.1 - p.2 ≤ p'.1 - p'.2 by linarith)

/-- On a closed cell `[k, k + 1]` the periodic function is a translate. -/
lemma timeFn_cell {x : Fin (1 + 1) → ℝ} (k : ℤ) (hx : x 1 ∈ Icc (k : ℝ) (k + 1)) :
    timeFn h x = (H.homeoT (x 0, x 1 - k)).1 := by
  rcases hx.2.eq_or_lt with h1 | h1
  · have e : wrap x ∉ Sq := by
      have : wrap x = (x 0, 0) := by
        rw [wrap, h1]; simp
      rw [this]; simp
    rw [H.timeFn_of_notMem e, H.homeoT_eq_self (by rw [h1]; simp)]
  · have : ⌊x 1⌋ = k := Int.floor_eq_iff.2 ⟨hx.1, h1⟩
    rw [H.timeFn_eq, wrap, Int.fract, this]

/-- The time function is isotone on the whole slab. -/
lemma isotone_timeFn {x y : Fin (1 + 1) → ℝ} (hxy : |y 1 - x 1| ≤ y 0 - x 0) :
    timeFn h x ≤ timeFn h y := by
  -- a symmetric statement: from a cell to a later point of a cell on the right, or on the left
  have edge : ∀ (t : ℝ) (k : ℤ), (H.homeoT (t, (k : ℝ) - k)).1 = t ∧
      (H.homeoT (t, (k : ℝ) + 1 - k)).1 = t := fun t k => by
    rw [H.homeoT_eq_self (by simp), H.homeoT_eq_self (by simp)]; exact ⟨rfl, rfl⟩
  set k := ⌊x 1⌋
  set m := ⌊y 1⌋
  have hk : x 1 ∈ Icc (k : ℝ) (k + 1) := ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hm : y 1 ∈ Icc (m : ℝ) (m + 1) := ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hab := abs_le.1 hxy
  rw [H.timeFn_cell k hk, H.timeFn_cell m hm]
  rcases lt_trichotomy k m with hlt | heq | hlt
  · have hlt' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    -- cross the lines `x = k + 1` and `x = m`
    have s1 : (H.homeoT (x 0, x 1 - k)).1 ≤ x 0 + (k + 1 - x 1) := by
      rw [← (edge (x 0 + (k + 1 - x 1)) k).2]
      refine H.mono_homeoT ?_
      simp only
      rw [abs_of_nonneg (by linarith [hk.2])]; linarith
    have s2 : y 0 - (y 1 - m) ≤ (H.homeoT (y 0, y 1 - m)).1 := by
      conv_lhs => rw [← (edge (y 0 - (y 1 - m)) m).1]
      refine H.mono_homeoT ?_
      simp only
      rw [abs_of_nonneg (by linarith [hm.1])]; linarith
    linarith
  · rw [← heq]
    refine H.mono_homeoT ?_
    simpa using hxy
  · have hlt' : (m : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    have s1 : (H.homeoT (x 0, x 1 - k)).1 ≤ x 0 + (x 1 - k) := by
      rw [← (edge (x 0 + (x 1 - k)) k).1]
      refine H.mono_homeoT ?_
      simp only
      rw [abs_of_nonpos (by linarith [hk.1])]; linarith
    have s2 : y 0 - (m + 1 - y 1) ≤ (H.homeoT (y 0, y 1 - m)).1 := by
      conv_lhs => rw [← (edge (y 0 - (m + 1 - y 1)) m).2]
      refine H.mono_homeoT ?_
      simp only
      rw [abs_of_nonpos (by linarith [hm.2])]; linarith
    linarith

lemma isIsotone_timeFn : IsIsotone (d := 1) (timeFn h) :=
  ⟨fun _ hx => H.timeFn_mem hx, fun _ _ _ _ hxy => H.isotone_timeFn (causalLE_iff.1 hxy)⟩

lemma timeFn_face {x : Fin (1 + 1) → ℝ} (hx : x 0 = 0 ∨ x 0 = 1) : timeFn h x = x 0 := by
  refine H.timeFn_of_notMem fun h' => ?_
  have h1 : (0 : ℝ) < x 0 := h'.1.1
  have h2 : x 0 < 1 := h'.1.2
  rcases hx with hx | hx <;> linarith

/-! ### The differential -/

lemma hasFDerivAt_timeFn {x : Fin (1 + 1) → ℝ} (hx : x 1 ∈ Ioo (0 : ℝ) 1)
    (hg : coord x ∈ good I h) : HasFDerivAt (timeFn h) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (((fderiv ℝ (pair₀ h) (nul (coord x))).comp nul).comp coordL)) x := by
  have h1 : HasFDerivAt (fun x => (H.homeoT (coord x)).1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (((fderiv ℝ (pair₀ h) (nul (coord x))).comp nul).comp coordL)) x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x
      ((H.hasFDerivAt_homeoT hg).comp x coordL.hasFDerivAt)
  refine h1.congr_of_eventuallyEq ?_
  have : ∀ᶠ y : Fin (1 + 1) → ℝ in 𝓝 x, y 1 ∈ Ioo (0 : ℝ) 1 :=
    (continuous_apply 1).continuousAt.eventually (isOpen_Ioo.mem_nhds hx)
  filter_upwards [this] with y hy
  rw [H.timeFn_eq, wrap_eq ⟨hy.1.le, hy.2⟩]

lemma grad_timeFn {x : Fin (1 + 1) → ℝ} (h0 : x 0 ∈ Ioo (0 : ℝ) 1) (hx : x 1 ∈ Ioo (0 : ℝ) 1)
    (hg : coord x ∈ good I h) :
    grad (d := 1) (timeFn h) x = covec (fderiv ℝ (pair₀ h) (nul (coord x))) := by
  have h1 := H.hasFDerivAt_timeFn hx hg
  have h2 : fderivWithin ℝ (timeFn h) (slab 1) x = _ :=
    (fderivWithin_of_mem_nhds (slab_mem_nhds h0)).trans h1.fderiv
  set Z := fderiv ℝ (pair₀ h) (nul (coord x))
  have e0 : (Pi.single 0 1 : Fin (1 + 1) → ℝ) = vec (1, 0) := by ext i; fin_cases i <;> simp [vec]
  have e1 : (Pi.single (Fin.succ 0) 1 : Fin (1 + 1) → ℝ) = vec (0, 1) := by
    ext i; fin_cases i <;> simp [vec]
  have hz : ∀ x : Plane, (Z x).1 = su Z * x.1 + sv Z * x.2 := fun x => by
    conv_lhs => rw [← mat_eta Z]
    rw [mat_apply]
  refine Prod.ext ?_ ?_
  · simp only [grad, h2, ContinuousLinearMap.comp_apply, coordL_apply, e0, coord_vec, nul_apply,
      ContinuousLinearMap.coe_fst', hz, covec]
    ring
  · ext i
    fin_cases i
    simp only [grad, h2, ContinuousLinearMap.comp_apply, coordL_apply, coord_vec, nul_apply,
      ContinuousLinearMap.coe_fst', covec, Fin.zero_eta, e1, hz]
    ring

/-! ### The foliation by the curves `y = constant` -/

omit H in
lemma _root_.EntropicTime.Laminate.measurePreserving_coord :
    MeasurePreserving coord (volume : Measure (Fin (1 + 1) → ℝ)) (volume : Measure Plane) :=
  volume_preserving_finTwoArrow ℝ

omit H in
lemma _root_.EntropicTime.Laminate.measurePreserving_vec :
    MeasurePreserving vec (volume : Measure Plane) (volume : Measure (Fin (1 + 1) → ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).symm

omit H in
/-- The fundamental domain is the unit square, up to a null set. -/
lemma _root_.EntropicTime.Laminate.box_ae :
    (coord ⁻¹' Sq : Set (Fin (1 + 1) → ℝ)) =ᵐ[volume] box 1 := by
  have h1 : (box 1 : Set (Fin (1 + 1) → ℝ)) = coord ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext x
    simp only [box, mem_Icc, Pi.le_def, Fin.forall_fin_succ, coord, mem_preimage, mem_prod]
    simp only [IsEmpty.forall_iff, and_true, Pi.zero_apply, Pi.one_apply]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩
  have h2 : (Sq : Set Plane) =ᵐ[volume] (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set Plane) :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  rw [h1]
  exact measurePreserving_coord.quasiMeasurePreserving.preimage_ae_eq h2

omit H in
lemma _root_.EntropicTime.Laminate.ae_box {p : (Fin (1 + 1) → ℝ) → Prop}
    (hp : ∀ᵐ z : Plane, z ∈ Sq → p (vec z)) : ∀ᵐ x ∂(volume.restrict (box 1)), p x := by
  rw [← Measure.restrict_congr_set box_ae, ae_restrict_iff'
    ((measurableSet_Ioo.prod measurableSet_Ioo).preimage continuous_coord.measurable)]
  have := measurePreserving_coord.quasiMeasurePreserving.ae hp
  filter_upwards [this] with x hx hxS
  simpa using hx hxS

/-- The trajectories: `Γ(y, s)` is the point of the unit square where the pair is `(s, y)`. -/
noncomputable def curve (w : ℝ × ℝ) : Fin (1 + 1) → ℝ := vec (H.homeoT.symm (w.2, w.1))

lemma coord_curve (w : ℝ × ℝ) : coord (H.curve w) = H.homeoT.symm (w.2, w.1) := rfl

lemma continuous_curve : Continuous H.curve :=
  continuous_vec.comp (H.homeoT.symm.continuous.comp (by fun_prop))

lemma curve_mem {y s : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    coord (H.curve (y, s)) ∈ Sq := H.homeoT_symm_mem.2 ⟨hs, hy⟩

lemma timeFn_curve {y s : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    timeFn h (H.curve (y, s)) = s := by
  have h1 := (H.curve_mem hy hs).2
  rw [H.timeFn_eq, wrap_eq ⟨h1.1.le, h1.2⟩, coord_curve, Homeomorph.apply_symm_apply]

/-- **The measure of density `ρ` is foliated by the trajectories of `A(du)`**, `u = s`. -/
theorem isFoliated : IsFoliated (d := 1) (mass (density I h)) (grad (timeFn h))
    (volume.restrict (Ioo (0 : ℝ) 1)) H.curve := by
  have hSq : MeasurableSet Sq := measurableSet_Ioo.prod measurableSet_Ioo
  have hprod : (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) =
      (volume : Measure (ℝ × ℝ)).restrict Sq := by
    rw [Measure.prod_restrict]; rfl
  refine ⟨H.continuous_curve.measurable, ?_, ?_, ?_, ?_⟩
  · have e : H.curve = vec ∘ H.homeoT.symm ∘ Prod.swap := rfl
    rw [e, ← Measure.map_map continuous_vec.measurable (by fun_prop),
      ← Measure.map_map H.homeoT.symm.continuous.measurable measurable_swap, Measure.prod_swap,
      hprod, H.map_homeoT_symm, mass, ← Measure.restrict_congr_set box_ae]
    ext s hs
    have hvm : MeasurableSet (vec ⁻¹' s) := continuous_vec.measurable hs
    rw [Measure.map_apply continuous_vec.measurable hs, withDensity_apply _ hvm,
      withDensity_apply _ hs, Measure.restrict_restrict hvm, Measure.restrict_restrict hs]
    have h1 := measurePreserving_coord.setLIntegral_comp_preimage_emb
      ((MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding)
      (fun p => ENNReal.ofReal (dens I h p)) (vec ⁻¹' s ∩ Sq)
    rw [← h1]
    have h2 : coord ⁻¹' (vec ⁻¹' s ∩ Sq) = s ∩ coord ⁻¹' Sq := by
      ext x; simp
    rw [h2]
    refine setLIntegral_congr_fun (hs.inter (hSq.preimage continuous_coord.measurable))
      fun x hx => ?_
    have h3 : coord x ∈ Sq := hx.2
    simp only [density, wrap_eq ⟨h3.2.1.le, h3.2.2⟩]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy s hs
    exact (H.curve_mem hy hs).1
  · filter_upwards with y s _ s' _ hss
    rw [causalLE_iff]
    have h1 := H.twist.le_of_eq (p := nul (coord (H.curve (y, s))))
      (p' := nul (coord (H.curve (y, s')))) (by
        rw [← H.homeoT_apply, ← H.homeoT_apply, coord_curve, coord_curve]; simpa using hss) (by
        rw [← H.homeoT_apply, ← H.homeoT_apply, coord_curve, coord_curve]; simp)
    rw [nul_apply, nul_apply] at h1
    have h2 : (coord (H.curve (y, s))).1 + (coord (H.curve (y, s))).2 ≤
      (coord (H.curve (y, s'))).1 + (coord (H.curve (y, s'))).2 := h1.1
    have h3 : (coord (H.curve (y, s))).1 - (coord (H.curve (y, s))).2 ≤
      (coord (H.curve (y, s'))).1 - (coord (H.curve (y, s'))).2 := h1.2
    exact abs_le.2 ⟨by simp only [coord] at h2 h3; linarith, by simp only [coord] at h2 h3; linarith⟩
  · have h1 : ∀ᵐ w ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
        w ∈ Sq ∧ H.homeoT.symm (w.2, w.1) ∈ good I h := by
      rw [hprod]
      have h2 : ∀ᵐ w : ℝ × ℝ, H.homeoT.symm w.swap ∈ good I h :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae H.ae_symm_good
      filter_upwards [ae_restrict_mem hSq, ae_restrict_of_ae h2] with w hw hw2
      exact ⟨hw, hw2⟩
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with y hy
    filter_upwards [hy] with s hs
    obtain ⟨⟨hy1, hs1⟩, hg⟩ := hs
    simp only at hy1 hs1 hg
    have hp : coord (H.curve (y, s)) ∈ good I h := hg
    have hm := H.curve_mem hy1 hs1
    set Z := fderiv ℝ (pair₀ h) (nul (coord (H.curve (y, s)))) with hZ
    have hZK : Z ∈ KSet I := hp.2
    rw [H.grad_timeFn hm.1 hm.2 hp, ← hZ]
    have hdet : (Z.comp nul).det ≠ 0 := by
      rw [det_comp_nul hZK]; have := weight_pos hZK; positivity
    set E := (Z.comp nul).toContinuousLinearEquivOfDetNeZero hdet
    have hE : HasFDerivAt H.homeoT (E : Plane →L[ℝ] Plane) (H.homeoT.symm (s, y)) := by
      have : (E : Plane →L[ℝ] Plane) = Z.comp nul := by ext <;> rfl
      rw [this]; exact H.hasFDerivAt_homeoT hp
    have hinv := hE.of_local_left_inverse H.homeoT.symm.continuous.continuousAt
      (Eventually.of_forall fun w => H.homeoT.apply_symm_apply w)
    have hl : HasDerivAt (fun s : ℝ => ((s, y) : Plane)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have h3 := hinv.comp_hasDerivAt s hl
    have h4 : Z (nul (E.symm (1, 0))) = (1, 0) := E.apply_symm_apply (1, 0)
    rw [← trajectory_eq hZK h4]
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact h3.fst
    · exact h3.snd

/-! ### Integrability -/

lemma lintegral_time_deriv_le : ∫⁻ p in Sq, ENNReal.ofReal (su (fderiv ℝ (pair₀ h) (nul p)) +
    sv (fderiv ℝ (pair₀ h) (nul p))) ≤ 1 := by
  have hm : Measurable fun p => fderiv ℝ (pair₀ h) (nul p) :=
    (measurable_fderiv ℝ (pair₀ h)).comp nul.continuous.measurable
  have hm' : Measurable fun p => ENNReal.ofReal (su (fderiv ℝ (pair₀ h) (nul p)) +
      sv (fderiv ℝ (pair₀ h) (nul p))) :=
    ((continuous_su.measurable.comp hm).add (continuous_sv.measurable.comp hm)).ennreal_ofReal
  have hprod : (volume : Measure Plane).restrict Sq =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [Measure.prod_restrict]; rfl
  have hg : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ((t, x) : Plane) ∈ good I h := by
    have h1 : ∀ᵐ z ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
        z.swap ∈ good I h := by
      refine (Measure.measurePreserving_swap (μ := volume.restrict (Ioo (0 : ℝ) 1))
        (ν := volume.restrict (Ioo (0 : ℝ) 1))).quasiMeasurePreserving.ae ?_
      rw [← hprod]; exact ae_restrict_of_ae H.ae_good
    exact Measure.ae_ae_of_ae_prod h1
  rw [hprod, lintegral_prod_symm _ hm'.aemeasurable]
  calc _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, 1 := ?_
    _ = 1 := by simp
  refine lintegral_mono_ae ?_
  filter_upwards [hg, ae_restrict_mem measurableSet_Ioo] with x hx hx01
  refine le_trans (lintegral_mono_ae ?_) (lintegral_deriv_le_one (f := fun t => (H.homeoT (t, x)).1)
    (fun t _ t' _ htt => H.mono_homeoT (by simpa using htt)) fun t ht => ?_)
  · filter_upwards [hx] with t ht
    have h2 := (H.hasFDerivAt_homeoT ht).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    have h3 : HasDerivAt (fun t => (H.homeoT (t, x)).1) _ t := h2.fst
    rw [h3.deriv]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    conv_rhs => rw [← mat_eta (fderiv ℝ (pair₀ h) (nul (t, x)))]
    simp [nul_apply]
  · have := (H.homeoT_mem.2 (show ((t, x) : Plane) ∈ Sq from ⟨ht, hx01⟩)).1
    exact ⟨this.1.le, this.2.le⟩

lemma lintegral_space_deriv_le : ∫⁻ p in Sq, ENNReal.ofReal (yu (fderiv ℝ (pair₀ h) (nul p)) -
    yv (fderiv ℝ (pair₀ h) (nul p))) ≤ 1 := by
  have hm : Measurable fun p => fderiv ℝ (pair₀ h) (nul p) :=
    (measurable_fderiv ℝ (pair₀ h)).comp nul.continuous.measurable
  have hm' : Measurable fun p => ENNReal.ofReal (yu (fderiv ℝ (pair₀ h) (nul p)) -
      yv (fderiv ℝ (pair₀ h) (nul p))) :=
    ((continuous_yu.measurable.comp hm).sub (continuous_yv.measurable.comp hm)).ennreal_ofReal
  have hprod : (volume : Measure Plane).restrict Sq =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [Measure.prod_restrict]; rfl
  have hg : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ((t, x) : Plane) ∈ good I h := by
    refine Measure.ae_ae_of_ae_prod (p := fun z => z ∈ good I h) ?_
    rw [← hprod]; exact ae_restrict_of_ae H.ae_good
  rw [hprod, lintegral_prod _ hm'.aemeasurable]
  calc _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, 1 := ?_
    _ = 1 := by simp
  refine lintegral_mono_ae ?_
  filter_upwards [hg, ae_restrict_mem measurableSet_Ioo] with t ht ht01
  refine le_trans (lintegral_mono_ae ?_) (lintegral_deriv_le_one (f := fun x => (H.homeoT (t, x)).2)
    (fun x _ x' _ hxx => ?_) fun x hx => ?_)
  · filter_upwards [ht] with x hx
    have h2 := (H.hasFDerivAt_homeoT hx).comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
    have h3 : HasDerivAt (fun x => (H.homeoT (t, x)).2) _ x := h2.snd
    rw [h3.deriv]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    conv_rhs => rw [← mat_eta (fderiv ℝ (pair₀ h) (nul (t, x)))]
    simp [nul_apply, sub_eq_add_neg]
  · simp only [homeoT_apply, nul_apply]
    calc _ ≤ (pair₀ h (t + x', t - x)).2 := (H.twist.yu _).monotone (by simpa using hxx)
      _ ≤ _ := (H.twist.yv _).antitone (sub_le_sub_left hxx t)
  · have := (H.homeoT_mem.2 (show ((t, x) : Plane) ∈ Sq from ⟨ht01, hx⟩)).2
    exact ⟨this.1.le, this.2.le⟩

omit H in
/-- The pointwise bound of `ρ ln q(ds)` by `ρ |ln ρ|` and the derivatives. -/
lemma _root_.EntropicTime.Laminate.abs_log_le {J : Set ℝ} {Z : Mat} (hZ : Z ∈ KSet J) :
    |4 * weight Z * (1 / 2 * Real.log (4 * (su Z * sv Z)))| ≤
      |4 * weight Z * Real.log (4 * weight Z)| + (su Z + sv Z) + (yu Z - yv Z) := by
  have hw := weight_pos hZ
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hZ
  unfold calib at h5
  set a := su Z
  set b := sv Z
  set c := yu Z
  set d := -yv Z with hd
  have hd0 : 0 < d := by simp only [hd]; linarith
  have hyv : yv Z = -d := by simp [hd]
  set ρ := 4 * weight Z with hρ
  have hρ0 : 0 < ρ := by positivity
  have e1 : ρ = 4 * (a * d) := by rw [hρ, weight, hyv]; ring
  have e2 : ρ = 4 * (b * c) := by rw [e1]; rw [hyv] at h5; linarith
  have key : ∀ S : ℝ, 0 < S → ρ * Real.log S ≤ ρ * Real.log ρ + S - ρ := by
    intro S hS
    have := Real.log_le_sub_one_of_pos (div_pos hS hρ0)
    rw [Real.log_div hS.ne' hρ0.ne'] at this
    have h6 := mul_le_mul_of_nonneg_left this hρ0.le
    have h7 : ρ * (S / ρ - 1) = S - ρ := by field_simp
    rw [h7] at h6
    linarith
  have up : ∀ x y : ℝ, 0 < x → 0 < y → 1 / 2 * Real.log (4 * (x * y)) ≤ Real.log (x + y) := by
    intro x y hx hy
    have h6 : Real.log (4 * (x * y)) ≤ Real.log ((x + y) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (x - y)])
    rw [Real.log_pow] at h6
    push_cast at h6; linarith
  have hsum : Real.log (4 * (a * b)) + Real.log (4 * (c * d)) = 2 * Real.log ρ := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    have : 4 * (a * b) * (4 * (c * d)) = ρ ^ 2 := by
      calc _ = 4 * (a * d) * (4 * (b * c)) := by ring
        _ = ρ ^ 2 := by rw [← e1, ← e2]; ring
    rw [this, Real.log_pow]; norm_num
  have u1 := mul_le_mul_of_nonneg_left (up a b h1 h2) hρ0.le
  have u2 := mul_le_mul_of_nonneg_left (up c d h3 hd0) hρ0.le
  have k1 := key (a + b) (by positivity)
  have k2 := key (c + d) (by positivity)
  have l1 := le_abs_self (ρ * Real.log ρ)
  have l2 := abs_nonneg (ρ * Real.log ρ)
  have e3 : ρ * (1 / 2 * Real.log (4 * (a * b))) = ρ * Real.log ρ -
      ρ * (1 / 2 * Real.log (4 * (c * d))) := by linear_combination (ρ / 2) * hsum
  rw [show yu Z - yv Z = c + d by rw [hyv]; ring]
  have q1 : 0 < a + b := by positivity
  have q2 : 0 < c + d := by positivity
  refine abs_le.2 ⟨?_, by linarith⟩
  rw [e3]; linarith

/-- The logarithm of the length of the gradient is integrable as soon as `ρ ln ρ` is. -/
lemma integrable_log (hI : MeasurableSet I)
    (hlog : IntegrableOn (fun x => density I h x * Real.log (density I h x)) (box 1)) :
    Integrable (fun x => 1 / 2 * Real.log (q (grad (d := 1) (timeFn h) x)))
      (mass (density I h)) := by
  have hm : Measurable fun p => fderiv ℝ (pair₀ h) (nul p) :=
    (measurable_fderiv ℝ (pair₀ h)).comp nul.continuous.measurable
  have hae : ∀ᵐ x ∂(volume.restrict (box 1)), coord x ∈ Sq ∧ coord x ∈ good I h :=
    ae_box (H.ae_good.mono fun z hz hzS => ⟨by simpa using hzS, by simpa using hz⟩)
  have hint : ∀ f : Plane → ℝ, Measurable f → (∀ p ∈ good I h, 0 ≤ f p) →
      ∫⁻ p in Sq, ENNReal.ofReal (f p) ≤ 1 → IntegrableOn (fun x => f (coord x)) (box 1) := by
    intro f hf hf0 hle
    have h1 : IntegrableOn f Sq := by
      refine ⟨hf.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_of_ae H.ae_good).mono hf0)]
      exact hle.trans_lt ENNReal.one_lt_top
    have h2 := (measurePreserving_coord.integrableOn_comp_preimage
      ((MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding) (f := f) (s := Sq)).2 h1
    exact h2.congr_set_ae box_ae.symm
  have i1 := hint _ ((continuous_su.measurable.comp hm).add (continuous_sv.measurable.comp hm))
    (fun p hp => by have := hp.2; exact (add_pos this.1 this.2.1).le) H.lintegral_time_deriv_le
  have i2 := hint _ ((continuous_yu.measurable.comp hm).sub (continuous_yv.measurable.comp hm))
    (fun p hp => by have := hp.2; exact (by linarith [this.2.2.1, this.2.2.2.1] :
      0 ≤ yu (fderiv ℝ (pair₀ h) (nul p)) - yv (fderiv ℝ (pair₀ h) (nul p))))
    H.lintegral_space_deriv_le
  rw [mass, integrable_withDensity_iff_integrable_smul' (measurable_density hI h).ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine Integrable.mono' ((hlog.abs.add i1).add i2) ?_ ?_
  · have hgm : AEStronglyMeasurable (grad (d := 1) (timeFn h)) (volume.restrict (box 1)) := by
      refine ((measurable_grad_indicator (timeFn h)).aestronglyMeasurable).congr ?_
      filter_upwards [hae] with x hx
      exact indicator_of_mem (show x ∈ openSlab 1 from hx.1.1) _
    exact ((measurable_density hI h).ennreal_ofReal.ennreal_toReal.aestronglyMeasurable).smul
      (aem_logq hgm).aestronglyMeasurable
  · filter_upwards [hae] with x hx
    have hx1 : x 1 ∈ Ioo (0 : ℝ) 1 := hx.1.2
    have hZ : fderiv ℝ (pair₀ h) (nul (coord x)) ∈ KSet I := hx.2.2
    have h0 : 0 ≤ density I h x := (dens_mem H.quarter h _).1.le
    rw [H.grad_timeFn hx.1.1 hx1 hx.2, q_covec, ENNReal.toReal_ofReal h0,
      Real.norm_eq_abs, smul_eq_mul]
    have e : density I h x = 4 * weight (fderiv ℝ (pair₀ h) (nul (coord x))) := by
      rw [density, wrap_eq ⟨hx1.1.le, hx1.2⟩, dens, ite_eq_left hZ]
    have := abs_log_le hZ
    simp only [Pi.add_apply, e]
    exact this

end Patches

end EntropicTime.Laminate
