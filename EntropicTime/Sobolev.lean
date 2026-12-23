module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.Duality
public import EntropicTime.Trajectories
public import EntropicTime.RisingSun
public import EntropicTime.Absorption

/-!
# Isotone functions on a slab of Minkowski space: the tools for Theorem 8.2
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Sobolev

variable {d : ℕ}

/-! ### The time direction and the causal order -/

/-- The unit vector `∂_t`. -/
def e₀ (d : ℕ) : Fin (d + 1) → ℝ := Pi.single 0 1

@[simp] lemma e₀_zero : e₀ d 0 = 1 := by simp [e₀]
@[simp] lemma e₀_succ (i : Fin d) : e₀ d i.succ = 0 := by simp [e₀]

lemma causalLE_iff {x y : Fin (d + 1) → ℝ} :
    CausalLE x y ↔ ‖(WithLp.toLp 2 fun i : Fin d => (y - x) i.succ : EuclideanSpace ℝ (Fin d))‖ ≤
      y 0 - x 0 := Iff.rfl

lemma time_le {x y : Fin (d + 1) → ℝ} (h : CausalLE x y) : x 0 ≤ y 0 :=
  sub_nonneg.1 ((norm_nonneg _).trans (causalLE_iff.1 h))

lemma causalLE_add_e₀ (x : Fin (d + 1) → ℝ) {s : ℝ} (hs : 0 ≤ s) : CausalLE x (x + s • e₀ d) := by
  have : (WithLp.toLp 2 fun i : Fin d => (x + s • e₀ d - x) i.succ : EuclideanSpace ℝ (Fin d)) = 0 := by
    ext i; simp
  rw [causalLE_iff, this]; simpa using hs

/-- The order is preserved if the time shift of the upper point is at least that of the lower. -/
lemma add_shift {x y : Fin (d + 1) → ℝ} (h : CausalLE x y) {s s' : ℝ} (hs : s ≤ s') :
    CausalLE (x + s • e₀ d) (y + s' • e₀ d) := by
  have : (WithLp.toLp 2 fun i : Fin d => (y + s' • e₀ d - (x + s • e₀ d)) i.succ :
      EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 fun i : Fin d => (y - x) i.succ := by
    ext i; simp
  rw [causalLE_iff] at h ⊢
  rw [this]; simp only [Pi.add_apply, Pi.smul_apply, e₀_zero, smul_eq_mul, mul_one]; linarith

lemma norm_space_le (v : Fin (d + 1) → ℝ) :
    ‖(WithLp.toLp 2 fun i : Fin d => v i.succ : EuclideanSpace ℝ (Fin d))‖ ≤ d * ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i : Fin d, ‖v i.succ‖ ^ 2 ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := by
        gcongr with i; exact norm_le_pi_norm v _
    _ = d * ‖v‖ ^ 2 := by simp
    _ ≤ (d * ‖v‖) ^ 2 := by
        rw [mul_pow]
        gcongr
        exact_mod_cast Nat.le_self_pow two_ne_zero d

/-- A ball lies between two points of the vertical line of its centre. -/
lemma causalLE_ball {x y : Fin (d + 1) → ℝ} {r : ℝ} (h : ‖y - x‖ ≤ r) :
    CausalLE y (x + ((d + 1) * r) • e₀ d) ∧ CausalLE (x - ((d + 1) * r) • e₀ d) y := by
  have h0 : |y 0 - x 0| ≤ r := (norm_le_pi_norm (y - x) 0).trans h
  have h1 := norm_space_le (y - x)
  have h2 : (d : ℝ) * ‖y - x‖ ≤ d * r := by gcongr
  constructor
  · have e : (WithLp.toLp 2 fun i : Fin d => (x + ((d + 1) * r) • e₀ d - y) i.succ :
        EuclideanSpace ℝ (Fin d)) = -WithLp.toLp 2 fun i : Fin d => (y - x) i.succ := by
      ext i; simp
    rw [causalLE_iff, e, norm_neg]
    simp only [Pi.add_apply, Pi.smul_apply, e₀_zero, smul_eq_mul, mul_one]
    linarith [(abs_le.1 h0).2]
  · have e : (WithLp.toLp 2 fun i : Fin d => (y - (x - ((d + 1) * r) • e₀ d)) i.succ :
        EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 fun i : Fin d => (y - x) i.succ := by
      ext i; simp
    rw [causalLE_iff, e]
    have e1 : (x - ((d + 1) * r) • e₀ d) 0 = x 0 - (d + 1) * r := by simp
    rw [e1]
    linarith [(abs_le.1 h0).1]

/-! ### Fibers -/

@[simp] lemma pt_zero (t : ℝ) (y : Fin d → ℝ) : pt t y 0 = t := rfl
@[simp] lemma pt_succ (t : ℝ) (y : Fin d → ℝ) (i : Fin d) : pt t y i.succ = y i := rfl

lemma pt_add (t s : ℝ) (y : Fin d → ℝ) : pt t y + s • e₀ d = pt (t + s) y := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma pt_tail (x : Fin (d + 1) → ℝ) : pt (x 0) (fun i => x i.succ) = x := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma measurePreserving_pt :
    MeasurePreserving (fun z : ℝ × (Fin d → ℝ) => pt z.1 z.2) (volume.prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  convert h using 2
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [pt, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

lemma measurable_pt : Measurable fun z : ℝ × (Fin d → ℝ) => pt z.1 z.2 :=
  measurePreserving_pt.measurable

lemma continuous_pt (y : Fin d → ℝ) : Continuous fun t => pt t y :=
  continuous_pi fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp <;> fun_prop

lemma hasDerivAt_pt (t : ℝ) (y : Fin d → ℝ) : HasDerivAt (fun t => pt t y) (e₀ d) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hasDerivAt_id' t
  · simpa using hasDerivAt_const t (y j)

/-- Fubini, from the fibers to the space. -/
lemma ae_of_ae_fiber {S : Set (Fin (d + 1) → ℝ)} (hS : MeasurableSet S)
    (h : ∀ y : Fin d → ℝ, ∀ᵐ t : ℝ, pt t y ∈ S) : ∀ᵐ x : Fin (d + 1) → ℝ, x ∈ S := by
  rw [← measurePreserving_pt.map_eq, ae_map_iff (p := fun x => x ∈ S) measurable_pt.aemeasurable hS,
    ← Measure.prod_swap, ae_map_iff (p := fun z => pt z.1 z.2 ∈ S) measurable_swap.aemeasurable (measurable_pt hS)]
  exact (Measure.ae_prod_iff_ae_ae (p := fun z : (Fin d → ℝ) × ℝ => pt z.2 z.1 ∈ S)
    (measurable_swap (measurable_pt hS))).2 (ae_of_all _ h)

/-- Fubini, from the space to the fibers. -/
lemma ae_fiber_of_ae {P : (Fin (d + 1) → ℝ) → Prop} (h : ∀ᵐ x, P x) :
    ∀ᵐ y : Fin d → ℝ, ∀ᵐ t : ℝ, P (pt t y) := by
  rw [← measurePreserving_pt.map_eq] at h
  have h1 := ae_of_ae_map measurable_pt.aemeasurable h
  rw [← Measure.prod_swap] at h1
  have h2 := ae_of_ae_map measurable_swap.aemeasurable h1
  exact Measure.ae_ae_of_ae_prod h2

/-- Tonelli on the fundamental domain, by vertical fibers. -/
lemma lintegral_box {f : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in box d, f x = ∫⁻ y in Icc (0 : Fin d → ℝ) 1, ∫⁻ t in Icc (0 : ℝ) 1, f (pt t y) := by
  have hpre : (fun z : ℝ × (Fin d → ℝ) => pt z.1 z.2) ⁻¹' box d =
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : Fin d → ℝ) 1 := by
    ext z
    simp only [box, mem_preimage, mem_prod, mem_Icc, Pi.le_def, Fin.forall_fin_succ, pt_zero,
      pt_succ, Pi.zero_apply, Pi.one_apply]
    tauto
  rw [← measurePreserving_pt.setLIntegral_comp_preimage measurableSet_box hf, hpre,
    ← Measure.prod_restrict]
  exact lintegral_prod_symm' (fun z : ℝ × (Fin d → ℝ) => f (pt z.1 z.2)) (hf.comp measurable_pt)

/-! ### Isotone functions are differentiable almost everywhere -/

/-- An isotone function on the whole Minkowski space, with values in `[0, 1]`. -/
structure IsGlobal (w : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  mem_Icc : ∀ x, w x ∈ Icc (0 : ℝ) 1
  isotone : ∀ x y, CausalLE x y → w x ≤ w y

lemma IsGlobal.monotone_fiber {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) (y : Fin d → ℝ) :
    Monotone fun t => w (pt t y) := fun s t hst => by
  have := causalLE_add_e₀ (pt s y) (sub_nonneg.2 hst)
  rw [pt_add, add_sub_cancel] at this
  exact hw.isotone _ _ this

/-- The points where `w` satisfies a Lipschitz estimate with constant `n`, relative to all other
points. -/
def lipPts (w : (Fin (d + 1) → ℝ) → ℝ) (n : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {x | ∀ y, |w y - w x| ≤ n * ‖y - x‖}

lemma isClosed_lipPts (w : (Fin (d + 1) → ℝ) → ℝ) (n : ℕ) : IsClosed (lipPts w n) := by
  refine isClosed_of_closure_subset fun x hx y => ?_
  obtain ⟨z, hz, hzx⟩ := mem_closure_iff_seq_limit.1 hx
  have h1 : Tendsto (fun k => (n : ℝ) * ‖x - z k‖) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := x)).sub hzx).norm.const_mul (n : ℝ)
    simpa using this
  have h2 : Tendsto (fun k => w (z k)) atTop (𝓝 (w x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h1
    rw [norm_sub_rev]; exact hz k x
  have h3 : Tendsto (fun k => (n : ℝ) * ‖y - z k‖) atTop (𝓝 (n * ‖y - x‖)) :=
    ((tendsto_const_nhds (x := y)).sub hzx).norm.const_mul (n : ℝ)
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := w y)).sub h2).abs h3 fun k => hz k y

/-- On `lipPts w n` the function is differentiable almost everywhere: it is squeezed between two
Lipschitz functions which are equal to `w` there (Malý's proof of Stepanov's theorem). -/
lemma ae_differentiableAt_of_mem_lipPts {w : (Fin (d + 1) → ℝ) → ℝ}
    (hw : ∀ x, w x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ∀ᵐ x, x ∈ lipPts w n → DifferentiableAt ℝ w x := by
  let u : (Fin (d + 1) → ℝ) → ℝ := fun z => ⨅ y, (w y + n * ‖z - y‖)
  let v : (Fin (d + 1) → ℝ) → ℝ := fun z => ⨆ y, (w y - n * ‖z - y‖)
  have hbu : ∀ z, BddBelow (range fun y => w y + n * ‖z - y‖) := fun z =>
    ⟨0, by rintro _ ⟨y, rfl⟩; have := (hw y).1; positivity⟩
  have hbv : ∀ z, BddAbove (range fun y => w y - n * ‖z - y‖) := fun z =>
    ⟨1, by rintro _ ⟨y, rfl⟩; have := (hw y).2; have : 0 ≤ n * ‖z - y‖ := by positivity
           dsimp only; linarith⟩
  have hul : ∀ z, u z ≤ w z := fun z => by simpa using ciInf_le (hbu z) z
  have hvl : ∀ z, w z ≤ v z := fun z => by simpa using le_ciSup (hbv z) z
  have huL : LipschitzWith n u := LipschitzWith.of_le_add_mul _ fun z z' => by
    simp only [u, NNReal.coe_natCast]
    rw [ciInf_add (hbu z')]
    refine le_ciInf fun y => (ciInf_le (hbu z) y).trans ?_
    have : ‖z - y‖ ≤ dist z z' + ‖z' - y‖ := by
      rw [dist_eq_norm]; simpa using norm_add_le (z - z') (z' - y)
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith
  have hvL : LipschitzWith n v := LipschitzWith.of_le_add_mul _ fun z z' => by
    simp only [v, NNReal.coe_natCast]
    refine ciSup_le fun y => ?_
    have h1 := le_ciSup (hbv z') y
    have : ‖z' - y‖ ≤ dist z z' + ‖z - y‖ := by
      rw [dist_comm, dist_eq_norm]; simpa using norm_add_le (z' - z) (z - y)
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith
  filter_upwards [huL.ae_differentiableAt, hvL.ae_differentiableAt] with x hux hvx hx
  have eu : u x = w x := le_antisymm (hul x) (le_ciInf fun y => by
    have := (abs_le.1 (hx y)).1; rw [norm_sub_rev] at this; linarith)
  have ev : v x = w x := le_antisymm (ciSup_le fun y => by
    have := (abs_le.1 (hx y)).2; rw [norm_sub_rev] at this; linarith) (hvl x)
  have hmin : IsLocalMin (fun z => v z - u z) x := Eventually.of_forall fun z => by
    simp only [eu, ev, sub_self]; linarith [hul z, hvl z]
  have hd : fderiv ℝ v x = fderiv ℝ u x := by
    have := hmin.fderiv_eq_zero
    rw [fderiv_fun_sub hvx hux] at this
    exact sub_eq_zero.1 this
  refine HasFDerivAt.differentiableAt (f' := fderiv ℝ u x) ?_
  have h1 := hux.hasFDerivAt.isLittleO
  have h2 := hvx.hasFDerivAt.isLittleO
  rw [hd] at h2
  refine .of_isLittleO ?_
  rw [Asymptotics.isLittleO_iff] at h1 h2 ⊢
  intro c hc
  filter_upwards [h1 hc, h2 hc] with z h3 h4
  rw [Real.norm_eq_abs, abs_le] at h3 h4 ⊢
  rw [eu] at h3; rw [ev] at h4
  exact ⟨by linarith [h3.1, hul z], by linarith [h4.2, hvl z]⟩

/-- **An isotone function is differentiable almost everywhere.** On a vertical line it is monotone,
hence differentiable almost everywhere, and a causal ball bounds the oscillation of the function on a
ball by its variation on the vertical line. Hence the pointwise Lipschitz constant is finite almost
everywhere, and Stepanov's theorem applies. -/
theorem IsGlobal.ae_differentiableAt {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) :
    ∀ᵐ x, DifferentiableAt ℝ w x := by
  have hcov : ∀ᵐ x, x ∈ ⋃ n, lipPts w n := by
    refine ae_of_ae_fiber (MeasurableSet.iUnion fun n => (isClosed_lipPts w n).measurableSet)
      fun y => ?_
    filter_upwards [(hw.monotone_fiber y).ae_differentiableAt] with t ht
    set x := pt t y
    obtain ⟨C, hC⟩ := ht.hasDerivAt.isBigO_sub.bound
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hC
    obtain ⟨n, hn⟩ := exists_nat_ge (max (|C| * (d + 1)) ((d + 1) / δ * 2))
    have hd : (0 : ℝ) < d + 1 := by positivity
    refine mem_iUnion.2 ⟨n, fun z => ?_⟩
    set r := ‖z - x‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    by_cases hsm : (d + 1) * r < δ
    · obtain ⟨h1, h2⟩ := causalLE_ball (le_refl ‖z - x‖)
      rw [← hr] at h1 h2
      have h3 := hw.isotone _ _ h1
      have h4 := hw.isotone _ _ h2
      rw [sub_eq_add_neg, ← neg_smul] at h4
      rw [pt_add] at h3 h4
      have b1 := hball (y := t + (d + 1) * r) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]; exact hsm)
      have b2 := hball (y := t + -((d + 1) * r)) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]; exact hsm)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at b1 b2
      rw [abs_neg] at b2
      rw [abs_of_nonneg (a := (d + 1) * r) (by positivity)] at b1 b2
      have b3 : C * ((d + 1) * r) ≤ n * r := by
        calc C * ((d + 1) * r) ≤ |C| * ((d + 1) * r) := by gcongr; exact le_abs_self C
          _ = |C| * (d + 1) * r := by ring
          _ ≤ n * r := by gcongr; exact (le_max_left _ _).trans hn
      rw [abs_le]
      constructor
      · linarith [(abs_le.1 b2).1]
      · linarith [(abs_le.1 b1).2]
    · have h1 : |w z - w x| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hw.mem_Icc z).1, (hw.mem_Icc z).2,
          (hw.mem_Icc x).1, (hw.mem_Icc x).2]
      refine h1.trans ?_
      have h2 : (d + 1) / δ * 2 * r ≤ n * r := by
        gcongr; exact (le_max_right _ _).trans hn
      have h3 : 1 ≤ (d + 1) / δ * r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
      nlinarith
  filter_upwards [hcov, ae_all_iff.2 (ae_differentiableAt_of_mem_lipPts hw.mem_Icc)] with x h1 h2
  obtain ⟨n, hn⟩ := mem_iUnion.1 h1
  exact h2 n hn

lemma IsGlobal.aemeasurable {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) :
    AEMeasurable w := by
  have hm : MeasurableSet {x | ContinuousAt w x} := (IsGδ.setOfPred_continuousAt w).measurableSet
  have h1 : AEMeasurable w (volume.restrict {x | ContinuousAt w x}) :=
    ContinuousOn.aemeasurable (fun x hx => hx.continuousWithinAt) hm
  have h2 : volume.restrict {x | ContinuousAt w x} = volume :=
    Measure.restrict_eq_self_of_ae_mem (hw.ae_differentiableAt.mono fun x hx => hx.continuousAt)
  rwa [h2] at h1

/-! ### Extension by `0` in the past and by `1` in the future -/

/-- The extension of a function on the slab by `0` for `t ≤ 0` and by `1` for `t ≥ 1` (the values on
the two faces are forgotten). -/
noncomputable def ext (σ : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) : ℝ :=
  if x 0 ≤ 0 then 0 else if 1 ≤ x 0 then 1 else σ x

/-- Periodicity in space on the whole Minkowski space. -/
def PeriodicSpace (w : (Fin (d + 1) → ℝ) → ℝ) : Prop :=
  ∀ x, ∀ k : Fin d → ℤ, w (x + shift k) = w x

lemma ext_of_le (σ : (Fin (d + 1) → ℝ) → ℝ) {x : Fin (d + 1) → ℝ} (h : x 0 ≤ 0) : ext σ x = 0 := by
  simp [ext, h]

lemma ext_of_ge (σ : (Fin (d + 1) → ℝ) → ℝ) {x : Fin (d + 1) → ℝ} (h : 1 ≤ x 0) : ext σ x = 1 := by
  simp [ext, h, show ¬ x 0 ≤ 0 by linarith]

lemma ext_of_mem (σ : (Fin (d + 1) → ℝ) → ℝ) {x : Fin (d + 1) → ℝ} (h : x ∈ openSlab d) :
    ext σ x = σ x := by
  simp [ext, not_le.2 h.1, not_le.2 h.2]

lemma openSlab_subset : openSlab d ⊆ slab d := fun _ h => ⟨h.1.le, h.2.le⟩

lemma isGlobal_ext {σ : (Fin (d + 1) → ℝ) → ℝ} (h01 : ∀ x ∈ openSlab d, σ x ∈ Icc (0 : ℝ) 1)
    (h : ∀ x ∈ openSlab d, ∀ y ∈ openSlab d, CausalLE x y → σ x ≤ σ y) : IsGlobal (ext σ) := by
  have h1 : ∀ x, ext σ x ∈ Icc (0 : ℝ) 1 := fun x => by
    rcases le_or_gt (x 0) 0 with h | h
    · simp [ext_of_le σ h]
    rcases le_or_gt 1 (x 0) with h' | h'
    · simp [ext_of_ge σ h']
    · rw [ext_of_mem σ ⟨h, h'⟩]; exact h01 x ⟨h, h'⟩
  refine ⟨h1, fun x y hxy => ?_⟩
  have h2 := time_le hxy
  rcases le_or_gt (x 0) 0 with hx | hx
  · rw [ext_of_le σ hx]; exact (h1 y).1
  rcases le_or_gt 1 (y 0) with hy | hy
  · rw [ext_of_ge σ hy]; exact (h1 x).2
  · have hx' : x ∈ openSlab d := ⟨hx, h2.trans_lt hy⟩
    have hy' : y ∈ openSlab d := ⟨hx.trans_le h2, hy⟩
    rw [ext_of_mem σ hx', ext_of_mem σ hy']
    exact h x hx' y hy' hxy

lemma isGlobal_ext_of_isotone {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) : IsGlobal (ext σ) :=
  isGlobal_ext (fun x hx => hσ.mem_Icc x (openSlab_subset hx)) fun x hx y hy =>
    hσ.isotone x (openSlab_subset hx) y (openSlab_subset hy)

lemma IsGlobal.isIsotone {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) : IsIsotone w :=
  ⟨fun x _ => hw.mem_Icc x, fun x _ y _ => hw.isotone x y⟩

@[simp] lemma shift_zero_apply (k : Fin d → ℤ) : shift k 0 = 0 := rfl

lemma periodicSpace_ext {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : Periodic σ) : PeriodicSpace (ext σ) := by
  intro x k
  have h0 : (x + shift k) 0 = x 0 := by simp
  by_cases hx : x ∈ slab d
  · simp only [ext, h0, hσ x hx k]
  · simp only [slab, mem_ofPred_eq, mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · rw [ext_of_le σ (h0.trans_le hx.le), ext_of_le σ hx.le]
    · rw [ext_of_ge σ (hx.le.trans h0.ge), ext_of_ge σ hx.le]

lemma PeriodicSpace.periodic {w : (Fin (d + 1) → ℝ) → ℝ} (hw : PeriodicSpace w) : Periodic w :=
  fun x _ k => hw x k

lemma openSlab_mem_nhds {x : Fin (d + 1) → ℝ} (hx : x ∈ openSlab d) : openSlab d ∈ 𝓝 x :=
  isOpen_openSlab.mem_nhds hx

lemma ext_eventuallyEq (σ : (Fin (d + 1) → ℝ) → ℝ) {x : Fin (d + 1) → ℝ} (hx : x ∈ openSlab d) :
    ext σ =ᶠ[𝓝 x] σ := by
  filter_upwards [openSlab_mem_nhds hx] with y hy using ext_of_mem σ hy

/-! ### The differential in the open slab -/

/-- In the open slab the differential `grad f` is made of the usual partial derivatives. -/
lemma grad_eq (f : (Fin (d + 1) → ℝ) → ℝ) {x : Fin (d + 1) → ℝ} (hx : x ∈ openSlab d) :
    grad f x = (fderiv ℝ f x (e₀ d),
      WithLp.toLp 2 fun i : Fin d => fderiv ℝ f x (Pi.single i.succ 1)) := by
  simp only [grad, fderivWithin_of_mem_nhds (slab_mem_nhds hx), e₀]

lemma grad_congr {f f' : (Fin (d + 1) → ℝ) → ℝ} {x : Fin (d + 1) → ℝ} (hx : x ∈ openSlab d)
    (h : fderiv ℝ f x = fderiv ℝ f' x) : grad f x = grad f' x := by
  rw [grad_eq f hx, grad_eq f' hx, h]

lemma grad_ext (σ : (Fin (d + 1) → ℝ) → ℝ) {x : Fin (d + 1) → ℝ} (hx : x ∈ openSlab d) :
    grad (ext σ) x = grad σ x := grad_congr hx (ext_eventuallyEq σ hx).fderiv_eq

/-- An isotone function on the slab is differentiable almost everywhere. -/
theorem ae_differentiableAt_of_isotone {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) :
    ∀ᵐ x, x ∈ openSlab d → DifferentiableAt ℝ σ x := by
  filter_upwards [(isGlobal_ext_of_isotone hσ).ae_differentiableAt] with x hx hx'
  exact hx.congr_of_eventuallyEq (ext_eventuallyEq σ hx').symm

/-- If `f ≤ f'` with equality at `x`, the differentials at `x` are equal. -/
lemma fderiv_eq_of_le {f f' : (Fin (d + 1) → ℝ) → ℝ} {x : Fin (d + 1) → ℝ} (h : ∀ y, f y ≤ f' y)
    (he : f' x = f x) (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ f' x) :
    fderiv ℝ f' x = fderiv ℝ f x := by
  have hmin : IsLocalMin (fun z => f' z - f z) x := Eventually.of_forall fun z => by
    simp only [he, sub_self]; linarith [h z]
  have := hmin.fderiv_eq_zero
  rw [fderiv_fun_sub hf' hf] at this
  exact sub_eq_zero.1 this

/-! ### The vertically right-continuous representative -/

/-- The vertically right-continuous representative of an isotone function. -/
noncomputable def rc (w : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) : ℝ :=
  ⨅ n : ℕ, w (x + (1 / ((n : ℝ) + 1)) • e₀ d)

section rc
variable {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w)
include hw

lemma bdd_rc (x : Fin (d + 1) → ℝ) :
    BddBelow (range fun n : ℕ => w (x + (1 / ((n : ℝ) + 1)) • e₀ d)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact (hw.mem_Icc _).1⟩

lemma le_rc (x : Fin (d + 1) → ℝ) : w x ≤ rc w x :=
  le_ciInf fun _ => hw.isotone _ _ (causalLE_add_e₀ x (by positivity))

lemma rc_le {x : Fin (d + 1) → ℝ} {ε : ℝ} (hε : 0 < ε) : rc w x ≤ w (x + ε • e₀ d) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine (ciInf_le (bdd_rc hw x) n).trans (hw.isotone _ _ ?_)
  refine add_shift ?_ hn.le
  simpa using causalLE_add_e₀ x le_rfl

lemma isGlobal_rc : IsGlobal (rc w) := by
  refine ⟨fun x => ⟨(hw.mem_Icc x).1.trans (le_rc hw x),
    (rc_le hw one_pos).trans (hw.mem_Icc _).2⟩, fun x y h => ?_⟩
  exact le_ciInf fun n => (ciInf_le (bdd_rc hw x) n).trans (hw.isotone _ _ (add_shift h le_rfl))

lemma measurable_rc : Measurable (rc w) := by
  refine measurable_of_Iio fun c => IsOpen.measurableSet (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt (show rc w x < c from hx)
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε : 0 < ε := by positivity
  have hd : (0 : ℝ) < d + 1 := by positivity
  refine Metric.mem_nhds_iff.2 ⟨ε / 2 / (d + 1), by positivity, fun y hy => ?_⟩
  rw [mem_ball_iff_norm] at hy
  have h1 := (causalLE_ball hy.le).1
  have h2 : (d + 1) * (ε / 2 / (d + 1)) = ε / 2 := by field_simp
  rw [h2] at h1
  have h3 := add_shift h1 (le_refl (ε / 2))
  rw [add_assoc, ← add_smul, add_halves] at h3
  exact ((rc_le hw (half_pos hε)).trans (hw.isotone _ _ h3)).trans_lt hn

lemma rightCont_rc (y : Fin d → ℝ) (t : ℝ) :
    ContinuousWithinAt (fun t => rc w (pt t y)) (Ici t) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt (show rc w (pt t y) < rc w (pt t y) + ε by linarith)
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun {t'} ht' hd => ?_⟩
  have ht' : t ≤ t' := ht'
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht')] at hd
  have h1 := (isGlobal_rc hw).monotone_fiber y ht'
  have h2 := rc_le hw (x := pt t' y) (show 0 < t + 1 / ((n : ℝ) + 1) - t' by linarith)
  rw [pt_add, add_sub_cancel] at h2
  rw [pt_add] at hn
  dsimp only at h1
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

lemma rc_eq_of_continuousAt {x : Fin (d + 1) → ℝ} (hx : ContinuousAt w x) : rc w x = w x := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_rc hw x)
  have h1 : Tendsto (fun s : ℝ => w (x + s • e₀ d)) (𝓝[>] 0) (𝓝 (w x)) := by
    have hc : ContinuousAt (fun s : ℝ => x + s • e₀ d) 0 := by fun_prop
    have h2 : ContinuousAt w (x + (0 : ℝ) • e₀ d) := by simpa using hx
    have h3 := (ContinuousAt.comp (f := fun s : ℝ => x + s • e₀ d) h2 hc).tendsto
    simp only [Function.comp_def, zero_smul, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((h1.eventually (gt_mem_nhds (show w x < w x + ε by linarith))).and
    self_mem_nhdsWithin).exists
  exact (rc_le hw hs0).trans hs.le

omit hw in
lemma periodicSpace_rc (hp : PeriodicSpace w) : PeriodicSpace (rc w) := fun x k => by
  unfold rc
  congr 1; ext n
  rw [add_right_comm, hp]

end rc

/-- The representative used in the proof: right-continuous on the vertical lines inside the slab,
`0` for `t ≤ 0`, `1` for `t ≥ 1`. -/
noncomputable def reg (u : (Fin (d + 1) → ℝ) → ℝ) : (Fin (d + 1) → ℝ) → ℝ := ext (rc (ext u))

section reg
variable {u : (Fin (d + 1) → ℝ) → ℝ} (hu : IsIsotone u)
include hu

lemma isGlobal_reg : IsGlobal (reg u) :=
  isGlobal_ext_of_isotone (isGlobal_rc (isGlobal_ext_of_isotone hu)).isIsotone

lemma measurable_reg : Measurable (reg u) := by
  refine Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 0)) measurable_const ?_)
  exact measurable_rc (isGlobal_ext_of_isotone hu)

omit hu in
lemma periodicSpace_reg (hp : Periodic u) : PeriodicSpace (reg u) :=
  periodicSpace_ext (periodicSpace_rc (periodicSpace_ext hp)).periodic

lemma isFiber_reg (y : Fin d → ℝ) : RisingSun.IsFiber 0 1 fun t => reg u (pt t y) := by
  refine ⟨one_pos, (isGlobal_reg hu).monotone_fiber y, fun t ht => ?_, fun t ht => ext_of_le _ ht,
    fun t ht => ext_of_ge _ ht⟩
  refine ((rightCont_rc (isGlobal_ext_of_isotone hu) y t)).congr_of_eventuallyEq ?_
    (ext_of_mem _ (show pt t y ∈ openSlab d from ht))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] with t' ht'
  exact ext_of_mem _ (show pt t' y ∈ openSlab d from ht')

/-- Almost everywhere in the slab, `reg u` and `u` have the same value and the same differential. -/
lemma ae_reg : ∀ᵐ x, x ∈ openSlab d → DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (reg u) x ∧
    reg u x = u x ∧ grad (reg u) x = grad u x := by
  have h := isGlobal_ext_of_isotone hu
  filter_upwards [ae_differentiableAt_of_isotone hu, (isGlobal_reg hu).ae_differentiableAt,
    h.ae_differentiableAt, (isGlobal_rc h).ae_differentiableAt] with x h1 h2 h3 h4 hx
  have e1 := rc_eq_of_continuousAt h h3.continuousAt
  refine ⟨h1 hx, h2, by rw [reg, ext_of_mem _ hx, e1, ext_of_mem _ hx], ?_⟩
  rw [reg, grad_ext _ hx, ← grad_ext u hx]
  exact grad_congr hx (fderiv_eq_of_le (le_rc h) e1 h3 h4)

end reg

end EntropicTime.Sobolev
