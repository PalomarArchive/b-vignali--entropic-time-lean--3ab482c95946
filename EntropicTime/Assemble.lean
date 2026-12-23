module

public import Mathlib
public import EntropicTime.LamReal
public import EntropicTime.Trajectories

/-!
# From local solutions to an entropic time on the slab

Infinitely many disjoint small squares that accumulate at one point are filled with perturbations of the
background pair `(s, y) = (t, x)`; the gradients of the perturbed pair lie in the calibrated quadric
`𝒦`. This file shows that the pair `(s, y)` is then a homeomorphism, whose inverse gives trajectories
that foliate the measure of density `4 w`; by `IsFoliated.calibration`, `s` maximizes the entropy among
*all* isotone functions (Lemma 8.15 of the article, for these pairs).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace EntropicTime.Laminate

/-! ### Lipschitz functions with a gradient in a cone -/

/-- An almost everywhere property holds almost everywhere on almost every line of given direction. -/
lemma ae_line {p : Plane → Prop} (h : ∀ᵐ x : Plane, p x) (e : Plane) :
    ∀ᵐ x : Plane, ∀ᵐ t : ℝ, p (x + t • e) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  set T : Set (Plane × ℝ) := {z | z.1 + z.2 • e ∈ N}
  have hT : MeasurableSet T := (by fun_prop : Measurable fun z : Plane × ℝ => z.1 + z.2 • e) hNm
  have h0 : ((volume : Measure Plane).prod (volume : Measure ℝ)) T = 0 := by
    rw [Measure.prod_apply_symm hT]
    refine (lintegral_congr fun t => ?_).trans lintegral_zero
    have : (fun x : Plane => (x, t)) ⁻¹' T = (fun x => x + t • e) ⁻¹' N := rfl
    rw [this, measure_preimage_add_right, hN0]
  filter_upwards [(Measure.measure_prod_null hT).1 h0] with x hx
  rw [ae_iff]
  exact measure_mono_null (fun t ht => hN ht) hx

/-- A Lipschitz function whose derivative in the direction `e` is at least `κ` almost everywhere grows
at least linearly along *every* line of direction `e`. -/
lemma growth_of_ae {f : Plane → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {e : Plane} {κ : ℝ}
    (h : ∀ᵐ x : Plane, DifferentiableAt ℝ f x ∧ κ ≤ fderiv ℝ f x e) (x : Plane) {t : ℝ} (ht : 0 ≤ t) :
    f x + κ * t ≤ f (x + t • e) := by
  have key : ∀ᵐ x : Plane, f x + κ * t ≤ f (x + t • e) := by
    filter_upwards [ae_line h e] with x hx
    set g : ℝ → ℝ := fun τ => f (x + τ • e)
    have hd : ∀ᵐ τ : ℝ, κ ≤ deriv g τ := by
      filter_upwards [hx] with τ hτ
      have h1 : HasDerivAt (fun τ : ℝ => x + τ • e) e τ := by
        simpa using ((hasDerivAt_id τ).smul_const e).const_add x
      have h2 : HasDerivAt g (fderiv ℝ f (x + τ • e) e) τ := hτ.1.hasFDerivAt.comp_hasDerivAt τ h1
      rw [h2.deriv]; exact hτ.2
    have hg : LipschitzWith (L * ‖e‖₊) g := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      refine (hf.dist_le_mul _ _).trans (le_of_eq ?_)
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm]; push_cast; ring
    have hac := (hg.lipschitzOnWith (s := uIcc 0 t)).absolutelyContinuousOnInterval
    have h2 : ∫ τ in (0 : ℝ)..t, κ ≤ ∫ τ in (0 : ℝ)..t, deriv g τ :=
      intervalIntegral.integral_mono_ae ht (by simp) hac.intervalIntegrable_deriv hd
    rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const] at h2
    simp only [g, zero_smul, add_zero, sub_zero, smul_eq_mul] at h2
    linarith
  have hcl : IsClosed {x : Plane | f x + κ * t ≤ f (x + t • e)} := by
    have := hf.continuous
    exact isClosed_le (by fun_prop) (by fun_prop)
  have hdense := Measure.dense_of_ae key
  have : x ∈ closure {x : Plane | f x + κ * t ≤ f (x + t • e)} := hdense x
  rwa [hcl.closure_eq] at this

/-- `φ = (s, y)` is strictly monotone in the sense of the quadric: `s` increases in `u` and in `v`, `y`
increases in `u` and decreases in `v`. -/
structure Twist (φ : Plane → Plane) : Prop where
  su : ∀ v, StrictMono fun u => (φ (u, v)).1
  sv : ∀ u, StrictMono fun v => (φ (u, v)).1
  yu : ∀ v, StrictMono fun u => (φ (u, v)).2
  yv : ∀ u, StrictAnti fun v => (φ (u, v)).2

lemma twist_of_ae {φ : Plane → Plane} {L : ℝ≥0} (hφ : LipschitzWith L φ) {C : Set Mat}
    (hC : IsCompact C) (hCK : C ⊆ KSet univ)
    (h : ∀ᵐ x : Plane, DifferentiableAt ℝ φ x ∧ fderiv ℝ φ x ∈ C) : Twist φ := by
  have hne : C.Nonempty := by
    obtain ⟨x, hx⟩ := h.exists
    exact ⟨_, hx.2⟩
  have hl1 : LipschitzWith L fun x => (φ x).1 := by
    have := LipschitzWith.prod_fst.comp hφ; rwa [one_mul] at this
  have hl2 : LipschitzWith L fun x => (φ x).2 := by
    have := LipschitzWith.prod_snd.comp hφ; rwa [one_mul] at this
  have key : ∀ g : Mat → ℝ, Continuous g → (∀ Z ∈ C, 0 < g Z) → ∃ κ > 0, ∀ Z ∈ C, κ ≤ g Z := by
    intro g hg hpos
    obtain ⟨Z, hZ, hmin⟩ := hC.exists_isMinOn hne hg.continuousOn
    exact ⟨g Z, hpos Z hZ, fun W hW => hmin hW⟩
  have d1 : ∀ {x : Plane}, DifferentiableAt ℝ φ x → ∀ e, DifferentiableAt ℝ (fun x => (φ x).1) x ∧
      fderiv ℝ (fun x => (φ x).1) x e = (fderiv ℝ φ x e).1 := by
    intro x hx e
    have := hx.hasFDerivAt.fst
    exact ⟨this.differentiableAt, by rw [this.fderiv]; rfl⟩
  have d2 : ∀ {x : Plane}, DifferentiableAt ℝ φ x → ∀ e, DifferentiableAt ℝ (fun x => (φ x).2) x ∧
      fderiv ℝ (fun x => (φ x).2) x e = (fderiv ℝ φ x e).2 := by
    intro x hx e
    have := hx.hasFDerivAt.snd
    exact ⟨this.differentiableAt, by rw [this.fderiv]; rfl⟩
  obtain ⟨κ₁, h1, k1⟩ := key su continuous_su fun Z hZ => (hCK hZ).1
  obtain ⟨κ₂, h2, k2⟩ := key sv continuous_sv fun Z hZ => (hCK hZ).2.1
  obtain ⟨κ₃, h3, k3⟩ := key yu continuous_yu fun Z hZ => (hCK hZ).2.2.1
  obtain ⟨κ₄, h4, k4⟩ := key (fun Z => -yv Z) continuous_yv.neg fun Z hZ => by
    have := (hCK hZ).2.2.2.1; linarith
  refine ⟨fun v u u' huu => ?_, fun u v v' hvv => ?_, fun v u u' huu => ?_, fun u v v' hvv => ?_⟩
  · have := growth_of_ae hl1 (e := (1, 0)) (κ := κ₁) (h.mono fun x hx =>
      ⟨(d1 hx.1 0).1, by rw [(d1 hx.1 _).2]; exact k1 _ hx.2⟩) (u, v) (sub_pos.2 huu).le
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
      add_sub_cancel] at this
    show (φ (u, v)).1 < (φ (u', v)).1
    linarith [mul_pos h1 (sub_pos.2 huu)]
  · have := growth_of_ae hl1 (e := (0, 1)) (κ := κ₂) (h.mono fun x hx =>
      ⟨(d1 hx.1 0).1, by rw [(d1 hx.1 _).2]; exact k2 _ hx.2⟩) (u, v) (sub_pos.2 hvv).le
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
      add_sub_cancel] at this
    show (φ (u, v)).1 < (φ (u, v')).1
    linarith [mul_pos h2 (sub_pos.2 hvv)]
  · have := growth_of_ae hl2 (e := (1, 0)) (κ := κ₃) (h.mono fun x hx =>
      ⟨(d2 hx.1 0).1, by rw [(d2 hx.1 _).2]; exact k3 _ hx.2⟩) (u, v) (sub_pos.2 huu).le
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
      add_sub_cancel] at this
    show (φ (u, v)).2 < (φ (u', v)).2
    linarith [mul_pos h3 (sub_pos.2 huu)]
  · have := growth_of_ae (f := fun x => -(φ x).2) (L := L) hl2.neg (e := (0, 1)) (κ := κ₄)
      (h.mono fun x hx => by
        have := (d2 hx.1 (0, 1))
        refine ⟨this.1.neg, ?_⟩
        rw [fderiv_fun_neg, neg_apply, this.2]; exact k4 _ hx.2) (u, v)
      (sub_pos.2 hvv).le
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
      add_sub_cancel] at this
    show (φ (u, v')).2 < (φ (u, v)).2
    linarith [mul_pos h4 (sub_pos.2 hvv)]

/-- If `(s, y)(p) = (σ, η)`, `(s, y)(p') = (σ', η)` and `σ ≤ σ'`, then `p ≤ p'` for the causal order. -/
lemma Twist.le_of_eq {φ : Plane → Plane} (hφ : Twist φ) {p p' : Plane} (h1 : (φ p).1 ≤ (φ p').1)
    (h2 : (φ p).2 = (φ p').2) : p ≤ p' := by
  obtain ⟨u, v⟩ := p
  obtain ⟨u', v'⟩ := p'
  have a1 := (hφ.su v).lt_iff_lt (a := u') (b := u)
  have a2 := (hφ.sv u').lt_iff_lt (a := v') (b := v)
  have a3 := (hφ.sv u').le_iff_le (a := v') (b := v)
  have b1 := (hφ.yu v).lt_iff_lt (a := u') (b := u)
  have b1' := (hφ.yu v).le_iff_le (a := u) (b := u')
  have b2 := (hφ.yv u').le_iff_ge (a := v') (b := v)
  have b3 := (hφ.yv u').lt_iff_gt (a := v) (b := v')
  have a1' := (hφ.su v).le_iff_le (a := u') (b := u)
  constructor
  · by_contra h
    push Not at h
    have h : u' < u := h
    rcases le_total v v' with hv | hv
    · linarith [b1.2 h, b2.2 hv]
    · linarith [a1.2 h, a3.2 hv]
  · by_contra h
    push Not at h
    have h : v' < v := h
    rcases le_total u u' with hu | hu
    · linarith [b1'.2 hu, b3.2 h]
    · linarith [a1'.2 hu, a2.2 h]

lemma Twist.injective {φ : Plane → Plane} (hφ : Twist φ) : Function.Injective φ := fun p p' h =>
  le_antisymm (hφ.le_of_eq (by rw [h]) (by rw [h])) (hφ.le_of_eq (by rw [h]) (by rw [h]))

/-- A continuous twist map at bounded distance from the background is onto. -/
lemma Twist.surjective {φ : Plane → Plane} (hφ : Twist φ) (hc : Continuous φ) {R : ℝ}
    (hR : ∀ x, |(φ x).1 - (x.1 + x.2) / 2| ≤ R ∧ |(φ x).2 - (x.1 - x.2) / 2| ≤ R) :
    Function.Surjective φ := by
  rintro ⟨s₀, y₀⟩
  have hR1 := fun x => abs_le.1 (hR x).1
  have hR2 := fun x => abs_le.1 (hR x).2
  have ex : ∀ u, ∃ v, (φ (u, v)).1 = s₀ := fun u =>
    mem_range_of_exists_le_of_exists_ge (by fun_prop)
      ⟨2 * (s₀ - R) - u, by have := (hR1 (u, 2 * (s₀ - R) - u)).2; simp only at this; linarith⟩
      ⟨2 * (s₀ + R) - u, by have := (hR1 (u, 2 * (s₀ + R) - u)).1; simp only at this; linarith⟩
  have ex' : ∀ v, ∃ u, (φ (u, v)).1 = s₀ := fun v =>
    mem_range_of_exists_le_of_exists_ge (by fun_prop)
      ⟨2 * (s₀ - R) - v, by have := (hR1 (2 * (s₀ - R) - v, v)).2; simp only at this; linarith⟩
      ⟨2 * (s₀ + R) - v, by have := (hR1 (2 * (s₀ + R) - v, v)).1; simp only at this; linarith⟩
  choose V hV using ex
  have hanti : StrictAnti V := by
    intro u u' huu
    by_contra h
    push Not at h
    have a : (φ (u, V u)).1 < (φ (u', V u)).1 := hφ.su _ huu
    have b : (φ (u', V u)).1 ≤ (φ (u', V u')).1 := (hφ.sv u').monotone h
    linarith [hV u, hV u']
  have hVc : Continuous V := by
    have h1 : Monotone fun u => -V u := fun a b hab => neg_le_neg (hanti.antitone hab)
    have h2 : Function.Surjective fun u => -V u := fun v => by
      obtain ⟨u, hu⟩ := ex' (-v)
      refine ⟨u, ?_⟩
      have : V u = -v := (hφ.sv u).injective ((hV u).trans hu.symm)
      simp [this]
    simpa using (h1.continuous_of_surjective h2).neg
  obtain ⟨u, hu⟩ : ∃ u, (φ (u, V u)).2 = y₀ := by
    refine mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨y₀ + s₀ - 2 * R, ?_⟩
      ⟨y₀ + s₀ + 2 * R, ?_⟩
    · have h1 := (hR1 (y₀ + s₀ - 2 * R, V (y₀ + s₀ - 2 * R))).2
      have h2 := (hR2 (y₀ + s₀ - 2 * R, V (y₀ + s₀ - 2 * R))).2
      rw [hV] at h1
      simp only at h1 h2
      linarith
    · have h1 := (hR1 (y₀ + s₀ + 2 * R, V (y₀ + s₀ + 2 * R))).1
      have h2 := (hR2 (y₀ + s₀ + 2 * R, V (y₀ + s₀ + 2 * R))).1
      rw [hV] at h1
      simp only at h1 h2
      linarith
  exact ⟨(u, V u), Prod.ext (hV u) hu⟩

/-- Lipschitz maps of the plane send null sets to null sets. -/
lemma volume_image_eq_zero {f : Plane → Plane} {L : ℝ≥0} (hf : LipschitzWith L f) {N : Set Plane}
    (hN : volume N = 0) : volume (f '' N) = 0 := by
  have h1 : (Measure.hausdorffMeasure (Module.finrank ℝ Plane) : Measure Plane) N = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ volume hN
  have h2 := hf.hausdorffMeasure_image_le (d := Module.finrank ℝ Plane) (by positivity) N
  rw [h1, mul_zero] at h2
  exact Measure.absolutelyContinuous_isAddHaarMeasure volume
    (Measure.hausdorffMeasure (Module.finrank ℝ Plane)) (le_antisymm h2 bot_le)

/-! ### The global pair -/

/-- The background: `(u, v) ↦ (s, y) = (t, x) = ((u + v) / 2, (u - v) / 2)`, of weight `1 / 4`. -/
noncomputable def bg : Mat := calMat (1 / 2) (1 / 2) 1

lemma bg_apply (x : Plane) : bg x = ((x.1 + x.2) / 2, (x.1 - x.2) / 2) := by
  simp only [bg, calMat, mat_apply]; ext <;> simp <;> ring

/-- The inverse of the background, `(t, x) ↦ (t + x, t - x)`: the null coordinates. -/
noncomputable def nul : Mat := mat 1 1 1 (-1)

lemma nul_apply (p : Plane) : nul p = (p.1 + p.2, p.1 - p.2) := by
  simp [nul, sub_eq_add_neg]

@[simp] lemma bg_nul (p : Plane) : bg (nul p) = p := by
  rw [nul_apply, bg_apply]; ext <;> simp

@[simp] lemma nul_bg (p : Plane) : nul (bg p) = p := by
  rw [nul_apply, bg_apply]; ext <;> simp <;> ring

/-- Perturbations `h j` of the background on disjoint squares `ball (c j) (r j)` of the plane of the null
coordinates, that accumulate at `z₀`, contained in the unit square of the coordinates `(t, x)`; the
gradients of the perturbed maps lie in the compact subsets `C j` of `𝒦_I`. -/
structure Patches (I : Set ℝ) (c : ℕ → Plane) (r : ℕ → ℝ) (z₀ : Plane) (C : ℕ → Set Mat)
    (h : ℕ → Plane → Plane) : Prop where
  pos : ∀ j, 0 < r j
  small : ∀ j, r j ≤ (1 / 2) ^ j
  disj : Pairwise (Function.onFun Disjoint fun j => closedBall (c j) (r j))
  acc : Tendsto c atTop (𝓝 z₀)
  inside : ∀ j, ∀ x ∈ closedBall (c j) (r j), bg x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  lip : ∀ j, ∃ L : ℝ≥0, LipschitzWith L (h j)
  zero : ∀ j, ∀ x ∉ ball (c j) (r j), h j x = 0
  cpt : ∀ j, IsCompact (C j)
  sub : ∀ j, C j ⊆ KSet I
  jac : ∀ j, ∀ᵐ x ∂(volume.restrict (ball (c j) (r j))),
    DifferentiableAt ℝ (h j) x ∧ bg + fderiv ℝ (h j) x ∈ C j
  quarter : 1 / 4 ∈ I

lemma bg_mem {I : Set ℝ} (h : 1 / 4 ∈ I) : bg ∈ KSet I :=
  calMat_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num at h ⊢; exact h)

/-- The perturbed pair `(s, y)`, as a function of the null coordinates. -/
noncomputable def pair₀ (h : ℕ → Plane → Plane) (x : Plane) : Plane := bg x + ∑' j, h j x

/-- The unit square of the coordinates `(t, x)`. -/
abbrev Sq : Set Plane := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

lemma det_nul : nul.det = -2 := by
  rw [nul, det_mat]; norm_num

/-- The set where the Jacobian exists and is calibrated. -/
def good (I : Set ℝ) (h : ℕ → Plane → Plane) : Set Plane := {p | DifferentiableAt ℝ (pair₀ h) (nul p) ∧ fderiv ℝ (pair₀ h) (nul p) ∈ KSet I}

lemma det_comp_nul {Z : Mat} {J : Set ℝ} (hZ : Z ∈ KSet J) :
    (Z.comp nul).det = 4 * weight Z := by
  have h1 : (Z.comp nul).det = Z.det * nul.det := by
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have h2 := hZ.2.2.2.2.1
  unfold calib at h2
  rw [h1, det_nul, det_eq, weight]
  linarith

/-- The density in the coordinates `(t, x)`. -/
noncomputable def dens (I : Set ℝ) (h : ℕ → Plane → Plane)
    (p : Plane) : ℝ :=
  open Classical in
  if fderiv ℝ (pair₀ h) (nul p) ∈ KSet I then 4 * weight (fderiv ℝ (pair₀ h) (nul p)) else 1

lemma area_homeo_aux {Θ : Plane ≃ₜ Plane} {S G : Set Plane} {f' : Plane → Mat} {δ : Plane → ℝ}
    (hS : MeasurableSet S) (hG : ∀ᵐ p : Plane, p ∈ G)
    (hd : ∀ p ∈ G, HasFDerivAt Θ (f' p) p) (hδ : ∀ p ∈ G, |(f' p).det| = δ p) :
    Measure.map Θ ((volume.restrict (S ∩ G)).withDensity fun p => ENNReal.ofReal (δ p)) =
      volume.restrict (Θ '' (S ∩ G)) := by
  have hae : (S ∩ G : Set Plane) =ᵐ[volume] S := by
    filter_upwards [hG] with p hp
    exact ⟨fun h => h.1, fun h => ⟨h, hp⟩⟩
  have hnull : NullMeasurableSet (S ∩ G) volume := hS.nullMeasurableSet.congr hae.symm
  rw [← map_withDensity_abs_det_fderiv_eq_addHaar volume hnull
    (f := Θ) (f' := f') (fun p hp => (hd p hp.2).hasFDerivWithinAt) Θ.injective.injOn]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hG] with p hp
  rw [hδ p hp]

lemma ae_eq_inter {S G : Set Plane} (hG : ∀ᵐ p : Plane, p ∈ G) :
    volume.restrict (S ∩ G) = volume.restrict S := by
  refine Measure.restrict_congr_set ?_
  filter_upwards [hG] with p hp
  exact ⟨fun h => h.1, fun h => ⟨h, hp⟩⟩

/-- The area formula for a homeomorphism of the plane that preserves a set `S`. -/
lemma area_homeo {Θ : Plane ≃ₜ Plane} {S G : Set Plane} {f' : Plane → Mat} {δ : Plane → ℝ}
    (hS : MeasurableSet S) (hG : ∀ᵐ p : Plane, p ∈ G) (hG' : ∀ᵐ w : Plane, Θ.symm w ∈ G)
    (hm : ∀ p, Θ p ∈ S ↔ p ∈ S) (hd : ∀ p ∈ G, HasFDerivAt Θ (f' p) p)
    (hδ : ∀ p ∈ G, |(f' p).det| = δ p) : Measure.map Θ.symm (volume.restrict S) =
      (volume.restrict S).withDensity fun p => ENNReal.ofReal (δ p) := by
  have h2 : (Θ '' (S ∩ G) : Set Plane) =ᵐ[volume] S := by
    filter_upwards [hG'] with w hw
    refine ⟨?_, fun h => ⟨Θ.symm w, ⟨(hm _).1 (by simpa using h), hw⟩, by simp⟩⟩
    rintro ⟨p, hp, rfl⟩
    exact (hm p).2 hp.1
  have h1 := area_homeo_aux hS hG hd hδ
  rw [Measure.restrict_congr_set h2, ae_eq_inter hG] at h1
  have h3 := congrArg (Measure.map Θ.symm) h1
  rw [Measure.map_map Θ.symm.continuous.measurable Θ.continuous.measurable, Θ.symm_comp_self] at h3
  exact h3.symm.trans Measure.map_id

namespace Patches

variable {I : Set ℝ} {c : ℕ → Plane} {r : ℕ → ℝ} {z₀ : Plane} {C : ℕ → Set Mat}
  {h : ℕ → Plane → Plane} (H : Patches I c r z₀ C h)

include H

lemma eq_zero_of_mem {i j : ℕ} (hij : i ≠ j) {x : Plane} (hx : x ∈ closedBall (c i) (r i)) :
    h j x = 0 :=
  H.zero j x fun hxj => disjoint_left.1 (H.disj hij) hx (ball_subset_closedBall hxj)

lemma pair_of_mem {j : ℕ} {x : Plane} (hx : x ∈ closedBall (c j) (r j)) :
    pair₀ h x = bg x + h j x := by
  rw [pair₀, tsum_eq_single j fun i hi => H.eq_zero_of_mem (Ne.symm hi) hx]

lemma pair_of_notMem {x : Plane} (hx : ∀ j, x ∉ ball (c j) (r j)) : pair₀ h x = bg x := by
  rw [pair₀]
  simp [fun j => H.zero j x (hx j)]

/-- A finite number of perturbations gives a twist map. -/
lemma twist_finset (F : Finset ℕ) : Twist fun x => bg x + ∑ j ∈ F, h j x := by
  choose L hL using H.lip
  have hl : LipschitzWith (‖bg‖₊ + ∑ j ∈ F, L j) fun x => bg x + ∑ j ∈ F, h j x := by
    refine bg.lipschitzWith.add ?_
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    push_cast
    rw [Finset.sum_mul]
    exact dist_sum_sum_le_of_le _ fun j _ => (hL j).dist_le_mul x y
  have hCF : IsCompact (insert bg (⋃ j ∈ F, C j)) :=
    (F.finite_toSet.isCompact_biUnion fun j _ => H.cpt j).insert _
  refine twist_of_ae hl hCF (insert_subset_iff.2 ⟨KSet_mono (subset_univ I) (bg_mem H.quarter),
    iUnion₂_subset fun j _ => (H.sub j).trans (KSet_mono (subset_univ I))⟩) ?_
  have h1 : ∀ j, ∀ᵐ x : Plane, x ∈ ball (c j) (r j) →
      DifferentiableAt ℝ (h j) x ∧ bg + fderiv ℝ (h j) x ∈ C j := fun j =>
    (ae_restrict_iff' measurableSet_ball).1 (H.jac j)
  have h2 : ∀ j, ∀ᵐ x : Plane, x ∉ sphere (c j) (r j) := fun j => by
    refine compl_mem_ae_iff.2 ?_
    exact Measure.addHaar_sphere_of_ne_zero volume (c j) (H.pos j).ne'
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with x hx1 hx2
  by_cases hx : ∃ j ∈ F, x ∈ ball (c j) (r j)
  · obtain ⟨j, hj, hxj⟩ := hx
    have hd : HasFDerivAt (fun x => bg x + ∑ j ∈ F, h j x) (bg + fderiv ℝ (h j) x) x := by
      refine bg.hasFDerivAt.add ((hx1 j hxj).1.hasFDerivAt.congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_ball.mem_nhds hxj] with y hy
      exact Finset.sum_eq_single j (fun i _ hi => H.eq_zero_of_mem (Ne.symm hi)
        (ball_subset_closedBall hy)) (fun h => absurd hj h)
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.fderiv]
    exact Or.inr (mem_iUnion₂.2 ⟨j, hj, (hx1 j hxj).2⟩)
  · push Not at hx
    have hd : HasFDerivAt (fun x => bg x + ∑ j ∈ F, h j x) bg x := by
      refine bg.hasFDerivAt.congr_of_eventuallyEq ?_
      have : ∀ᶠ y in 𝓝 x, ∀ j ∈ F, y ∉ closedBall (c j) (r j) := by
        refine (F.eventually_all).2 fun j hj => isClosed_closedBall.isOpen_compl.mem_nhds ?_
        intro h
        rcases (ball_union_sphere (x := c j) (ε := r j)).symm.subset h with h | h
        · exact hx j hj h
        · exact hx2 j h
      filter_upwards [this] with y hy
      rw [Finset.sum_eq_zero fun j hj => H.zero j y fun h => hy j hj (ball_subset_closedBall h),
        add_zero]
    exact ⟨hd.differentiableAt, by rw [hd.fderiv]; exact Or.inl rfl⟩

/-- Two points see only finitely many perturbations. -/
lemma exists_finset (p q : Plane) : ∃ F : Finset ℕ, pair₀ h p = bg p + ∑ j ∈ F, h j p ∧
    pair₀ h q = bg q + ∑ j ∈ F, h j q := by
  have one : ∀ p : Plane, ∃ i, ∀ j ≠ i, h j p = 0 := by
    intro p
    by_cases hp : ∃ i, p ∈ ball (c i) (r i)
    · obtain ⟨i, hi⟩ := hp
      exact ⟨i, fun j hj => H.eq_zero_of_mem (Ne.symm hj) (ball_subset_closedBall hi)⟩
    · push Not at hp
      exact ⟨0, fun j _ => H.zero j p (hp j)⟩
  obtain ⟨i, hi⟩ := one p
  obtain ⟨j, hj⟩ := one q
  refine ⟨{i, j}, ?_, ?_⟩
  · rw [pair₀, tsum_eq_sum (s := {i, j}) fun k hk => hi k fun e => hk (by simp [e])]
  · rw [pair₀, tsum_eq_sum (s := {i, j}) fun k hk => hj k fun e => hk (by simp [e])]

lemma twist : Twist (pair₀ h) := by
  refine ⟨fun v u u' huu => ?_, fun u v v' hvv => ?_, fun v u u' huu => ?_, fun u v v' hvv => ?_⟩
  · obtain ⟨F, h1, h2⟩ := H.exists_finset (u, v) (u', v)
    have := (H.twist_finset F).su v huu
    show (pair₀ h (u, v)).1 < (pair₀ h (u', v)).1
    rwa [h1, h2]
  · obtain ⟨F, h1, h2⟩ := H.exists_finset (u, v) (u, v')
    have := (H.twist_finset F).sv u hvv
    show (pair₀ h (u, v)).1 < (pair₀ h (u, v')).1
    rwa [h1, h2]
  · obtain ⟨F, h1, h2⟩ := H.exists_finset (u, v) (u', v)
    have := (H.twist_finset F).yu v huu
    show (pair₀ h (u, v)).2 < (pair₀ h (u', v)).2
    rwa [h1, h2]
  · obtain ⟨F, h1, h2⟩ := H.exists_finset (u, v) (u, v')
    have := (H.twist_finset F).yv u hvv
    show (pair₀ h (u, v')).2 < (pair₀ h (u, v)).2
    rwa [h1, h2]

/-- The perturbation is at most the size of the square. -/
lemma bound (j : ℕ) (x : Plane) : |(h j x).1| ≤ r j ∧ |(h j x).2| ≤ r j := by
  have hr := (H.pos j).le
  by_cases hx : x ∈ ball (c j) (r j)
  swap
  · rw [H.zero j x hx]; simpa using hr
  have hx' := ball_subset_closedBall hx
  obtain ⟨u, v⟩ := x
  have hb : |u - (c j).1| < r j ∧ |v - (c j).2| < r j := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hx
    simpa [Real.dist_eq] using hx
  have b1 := abs_lt.1 hb.1
  have T := H.twist_finset {j}
  simp only [Finset.sum_singleton] at T
  have e1 : h j ((c j).1 - r j, v) = 0 := H.zero j _ fun h => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at h
    simp [Real.dist_eq, abs_of_nonneg hr] at h
  have e2 : h j ((c j).1 + r j, v) = 0 := H.zero j _ fun h => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at h
    simp [Real.dist_eq, abs_of_nonneg hr] at h
  have m1 := (T.su v).monotone (show (c j).1 - r j ≤ u by linarith)
  have m2 := (T.su v).monotone (show u ≤ (c j).1 + r j by linarith)
  have m3 := (T.yu v).monotone (show (c j).1 - r j ≤ u by linarith)
  have m4 := (T.yu v).monotone (show u ≤ (c j).1 + r j by linarith)
  simp only [bg_apply, e1, e2, Prod.fst_add, Prod.snd_add, add_zero]
    at m1 m2 m3 m4
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

lemma norm_le (j : ℕ) (x : Plane) : ‖h j x‖ ≤ (1 / 2) ^ j :=
  (max_le (H.bound j x).1 (H.bound j x).2).trans (H.small j)

lemma continuous_pair : Continuous (pair₀ h) := by
  refine bg.continuous.add (continuous_tsum (fun j => ?_) summable_geometric_two H.norm_le)
  obtain ⟨L, hL⟩ := H.lip j
  exact hL.continuous

lemma pair_sub_le (x : Plane) : |(pair₀ h x).1 - (x.1 + x.2) / 2| ≤ 1 ∧
    |(pair₀ h x).2 - (x.1 - x.2) / 2| ≤ 1 := by
  by_cases hx : ∃ j, x ∈ ball (c j) (r j)
  · obtain ⟨j, hj⟩ := hx
    rw [H.pair_of_mem (ball_subset_closedBall hj), bg_apply]
    have h1 : r j ≤ 1 := (H.small j).trans (pow_le_one₀ (by norm_num) (by norm_num))
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    exact ⟨(H.bound j x).1.trans h1, (H.bound j x).2.trans h1⟩
  · push Not at hx
    rw [H.pair_of_notMem hx, bg_apply]; simp

lemma bijective : Function.Bijective (pair₀ h) :=
  ⟨H.twist.injective, H.twist.surjective H.continuous_pair H.pair_sub_le⟩

/-- The pair `(s, y)` as a homeomorphism of the plane. -/
noncomputable def homeo : Plane ≃ₜ Plane :=
  (Equiv.ofBijective _ H.bijective).toHomeomorphOfContinuousClosed H.continuous_pair (by
    have : IsProperMap (pair₀ h) := by
      refine isProperMap_iff_tendsto_cocompact.2 ⟨H.continuous_pair, ?_⟩
      have h1 : Tendsto (fun x : Plane => ‖pair₀ h x‖) (cocompact Plane) atTop := by
        refine tendsto_atTop_mono (f := fun x : Plane => ‖x‖ / 2 - 1) (fun x => ?_) ?_
        · obtain ⟨a, b⟩ := H.pair_sub_le x
          have a := abs_le.1 a
          have b := abs_le.1 b
          have h3 : |(pair₀ h x).1| ≤ ‖pair₀ h x‖ := norm_fst_le (pair₀ h x)
          have h4 : |(pair₀ h x).2| ≤ ‖pair₀ h x‖ := norm_snd_le (pair₀ h x)
          have h3 := abs_le.1 h3
          have h4 := abs_le.1 h4
          have h5 : ‖x‖ ≤ 2 * ‖pair₀ h x‖ + 2 := by
            rw [Prod.norm_def]
            refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs] <;> refine abs_le.2 ⟨?_, ?_⟩ <;>
              linarith
          linarith
        · exact tendsto_atTop_add_const_right _ _
            ((tendsto_norm_cocompact_atTop (E := Plane)).atTop_div_const (by norm_num))
      have h2 := tendsto_norm_atTop_iff_cobounded.1 h1
      rwa [cobounded_eq_cocompact] at h2
    exact this.isClosedMap)

lemma homeo_apply (x : Plane) : H.homeo x = pair₀ h x := rfl

/-- Away from `z₀` only finitely many squares are seen. -/
lemma exists_local {z : Plane} (hz : z ≠ z₀) :
    ∃ F : Finset ℕ, ∀ᶠ y in 𝓝 z, ∀ j ∉ F, y ∉ closedBall (c j) (r j) := by
  set δ := dist z z₀ / 3 with hδ
  have hδ0 : 0 < δ := by have := dist_pos.2 hz; positivity
  have h1 : ∀ᶠ j in atTop, dist (c j) z₀ < δ := H.acc (ball_mem_nhds z₀ hδ0)
  have h2 : ∀ᶠ j : ℕ in atTop, (1 / 2 : ℝ) ^ j < δ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds hδ0)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨Finset.range J, ?_⟩
  filter_upwards [ball_mem_nhds z hδ0] with y hy j hj hyj
  obtain ⟨a, b⟩ := hJ j (by simpa using hj)
  have h3 : dist y (c j) ≤ r j := hyj
  have h4 := H.small j
  have h5 : dist y z < δ := hy
  have := dist_triangle4 z y (c j) z₀
  rw [dist_comm z y] at this
  linarith

/-- `(s, y)` is locally Lipschitz away from `z₀`. -/
lemma locally_lipschitz {z : Plane} (hz : z ≠ z₀) :
    ∃ L : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith L (pair₀ h) U := by
  obtain ⟨F, hF⟩ := H.exists_local hz
  choose L hL using H.lip
  refine ⟨‖bg‖₊ + ∑ j ∈ F, L j, _, hF, ?_⟩
  have hl : LipschitzWith (‖bg‖₊ + ∑ j ∈ F, L j) fun x => bg x + ∑ j ∈ F, h j x := by
    refine bg.lipschitzWith.add ?_
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    push_cast
    rw [Finset.sum_mul]
    exact dist_sum_sum_le_of_le _ fun j _ => (hL j).dist_le_mul x y
  have e : ∀ y, (∀ j ∉ F, y ∉ closedBall (c j) (r j)) → pair₀ h y = bg y + ∑ j ∈ F, h j y :=
    fun y hy => by
      rw [pair₀, tsum_eq_sum (s := F) fun j hj => H.zero j y fun h =>
        hy j hj (ball_subset_closedBall h)]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [e x hx, e y hy]
  exact hl.dist_le_mul x y

/-- The Jacobian matrix of `(s, y)`, almost everywhere. -/
lemma ae_jac : ∀ᵐ z : Plane, (∃ j, z ∈ ball (c j) (r j) ∧ bg + fderiv ℝ (h j) z ∈ C j ∧
      HasFDerivAt (pair₀ h) (bg + fderiv ℝ (h j) z) z) ∨
    ((∀ j, z ∉ closedBall (c j) (r j)) ∧ HasFDerivAt (pair₀ h) bg z) := by
  have h1 : ∀ j, ∀ᵐ x : Plane, x ∈ ball (c j) (r j) →
      DifferentiableAt ℝ (h j) x ∧ bg + fderiv ℝ (h j) x ∈ C j := fun j =>
    (ae_restrict_iff' measurableSet_ball).1 (H.jac j)
  have h2 : ∀ j, ∀ᵐ x : Plane, x ∉ sphere (c j) (r j) := fun j =>
    compl_mem_ae_iff.2 (Measure.addHaar_sphere_of_ne_zero volume (c j) (H.pos j).ne')
  have h3 : ∀ᵐ x : Plane, x ≠ z₀ := by simp [ae_iff]
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2, h3] with x hx1 hx2 hx3
  by_cases hx : ∃ j, x ∈ ball (c j) (r j)
  · obtain ⟨j, hj⟩ := hx
    refine Or.inl ⟨j, hj, (hx1 j hj).2, ?_⟩
    have := bg.hasFDerivAt.add (hx1 j hj).1.hasFDerivAt
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hj] with y hy
    exact H.pair_of_mem (ball_subset_closedBall hy)
  · push Not at hx
    have hcl : ∀ j, x ∉ closedBall (c j) (r j) := fun j h => by
      rcases (ball_union_sphere (x := c j) (ε := r j)).symm.subset h with h | h
      · exact hx j h
      · exact hx2 j h
    refine Or.inr ⟨hcl, bg.hasFDerivAt.congr_of_eventuallyEq ?_⟩
    obtain ⟨F, hF⟩ := H.exists_local hx3
    have : ∀ᶠ y in 𝓝 x, ∀ j ∈ F, y ∉ closedBall (c j) (r j) :=
      (F.eventually_all).2 fun j _ => isClosed_closedBall.isOpen_compl.mem_nhds (hcl j)
    filter_upwards [hF, this] with y hy hy'
    refine H.pair_of_notMem fun j hj => ?_
    by_cases hjF : j ∈ F
    · exact hy' j hjF (ball_subset_closedBall hj)
    · exact hy j hjF (ball_subset_closedBall hj)

lemma ae_mem_KSet : ∀ᵐ z : Plane, DifferentiableAt ℝ (pair₀ h) z ∧ fderiv ℝ (pair₀ h) z ∈ KSet I := by
  filter_upwards [H.ae_jac] with z hz
  rcases hz with ⟨j, -, h1, h2⟩ | ⟨-, h2⟩
  · exact ⟨h2.differentiableAt, by rw [h2.fderiv]; exact H.sub j h1⟩
  · exact ⟨h2.differentiableAt, by rw [h2.fderiv]; exact bg_mem H.quarter⟩

/-- `(s, y)` sends null sets to null sets. -/
lemma volume_image {N : Set Plane} (hN : volume N = 0) : volume (pair₀ h '' N) = 0 := by
  have h1 : pair₀ h '' N ⊆ (⋃ j, (fun x => bg x + h j x) '' N) ∪ bg '' N := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxj : ∃ j, x ∈ ball (c j) (r j)
    · obtain ⟨j, hj⟩ := hxj
      exact Or.inl (mem_iUnion.2 ⟨j, x, hx, (H.pair_of_mem (ball_subset_closedBall hj)).symm⟩)
    · push Not at hxj
      exact Or.inr ⟨x, hx, (H.pair_of_notMem hxj).symm⟩
  refine measure_mono_null h1 (measure_union_null (measure_iUnion_null fun j => ?_) ?_)
  · obtain ⟨L, hL⟩ := H.lip j
    exact volume_image_eq_zero (bg.lipschitzWith.add hL) hN
  · exact volume_image_eq_zero bg.lipschitzWith hN

/-! ### The pair in the coordinates `(t, x)` -/

/-- `(s, y)` as a homeomorphism of the plane of the coordinates `(t, x)`. -/
noncomputable def homeoT : Plane ≃ₜ Plane where
  toFun p := pair₀ h (nul p)
  invFun w := bg (H.homeo.symm w)
  left_inv p := by
    change bg (H.homeo.symm (H.homeo (nul p))) = p
    simp
  right_inv w := by
    change H.homeo (nul (bg (H.homeo.symm w))) = w
    simp
  continuous_toFun := H.continuous_pair.comp nul.continuous
  continuous_invFun := bg.continuous.comp H.homeo.symm.continuous

lemma homeoT_apply (p : Plane) : H.homeoT p = pair₀ h (nul p) := rfl

lemma homeoT_eq_self {p : Plane} (hp : p ∉ Sq) : H.homeoT p = p := by
  rw [homeoT_apply, H.pair_of_notMem, bg_nul]
  intro j hj
  exact hp (by simpa using H.inside j _ (ball_subset_closedBall hj))

lemma homeoT_mem {p : Plane} : H.homeoT p ∈ Sq ↔ p ∈ Sq := by
  constructor
  · intro h
    by_contra h'
    rw [H.homeoT_eq_self h'] at h
    exact h' h
  · intro h
    by_contra h'
    have := H.homeoT_eq_self h'
    rw [H.homeoT.injective this] at h'
    exact h' h

lemma homeoT_symm_mem {w : Plane} : H.homeoT.symm w ∈ Sq ↔ w ∈ Sq := by
  rw [← H.homeoT_mem, Homeomorph.apply_symm_apply]

lemma ae_good : ∀ᵐ p : Plane, p ∈ good I h := by
  have hq : QuasiMeasurePreserving nul volume volume := by
    refine ⟨nul.continuous.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
    have hd : LinearMap.det (nul : Plane →ₗ[ℝ] Plane) = -2 := det_nul
    rw [Measure.map_apply nul.continuous.measurable hs,
      Measure.addHaar_preimage_continuousLinearMap _ (by rw [hd]; norm_num), h0, mul_zero]
  exact hq.ae H.ae_mem_KSet

lemma hasFDerivAt_homeoT {p : Plane} (hp : p ∈ good I h) :
    HasFDerivAt H.homeoT ((fderiv ℝ (pair₀ h) (nul p)).comp nul) p :=
  hp.1.hasFDerivAt.comp p nul.hasFDerivAt

lemma ae_symm_good : ∀ᵐ w : Plane, H.homeoT.symm w ∈ good I h := by
  have h0 : volume (nul '' (good I h)ᶜ) = 0 :=
    volume_image_eq_zero nul.lipschitzWith (ae_iff.1 H.ae_good)
  have h1 := H.volume_image h0
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) h1
  exact ⟨nul (H.homeoT.symm w), ⟨_, hw, rfl⟩, H.homeoT.apply_symm_apply w⟩

/-- **Change of variables**: the map `(s, y)` sends the measure of density `4 w` on the unit square to
the Lebesgue measure on the unit square. -/
lemma map_homeoT_symm : Measure.map H.homeoT.symm (volume.restrict Sq) =
    (volume.restrict Sq).withDensity fun p => ENNReal.ofReal (dens I h p) := by
  refine area_homeo (measurableSet_Ioo.prod measurableSet_Ioo) H.ae_good H.ae_symm_good
    (fun p => H.homeoT_mem) (fun p hp => H.hasFDerivAt_homeoT hp) fun p hp => ?_
  rw [det_comp_nul hp.2, dens, ite_eq_left hp.2, abs_of_pos]
  have := weight_pos hp.2
  positivity

end Patches

end EntropicTime.Laminate
