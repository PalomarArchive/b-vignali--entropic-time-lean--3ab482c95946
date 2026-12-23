module

public import Mathlib
public import EntropicTime.ComplementCalculus
public import EntropicTime.Jump3

/-!
# Complements: the flow of a field of class `C^∞` is of class `C^∞`, up to the faces

`Jump.lean` builds the flow of a scalar field `g` on `[0, 1] × (0, L)`, its derivative `jac` with respect
to the label, and the label `lab` of the trajectory through a point; there they are only shown to be
continuous. Here `g` is of class `C^∞` on the strip, closed in time, and the three functions are shown
to be of class `C^∞` too. The regularity is bootstrapped from the two partial derivatives of the flow.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace EntropicTime.Complement
open EntropicTime.Jump

variable {L : ℝ} {g gr : ℝ × ℝ → ℝ}

lemma strip_eq (L : ℝ) : strip L = Str 0 L := rfl

/-- The derivative of the field in the second variable is of class `C^∞`. -/
lemma contDiffOn_gr (h : FlowData L g gr) (hg : ContDiffOn ℝ ∞ g (strip L)) :
    ContDiffOn ℝ ∞ gr (strip L) := by
  refine contDiffOn_infty.2 fun n => ?_
  obtain ⟨h1, h2⟩ := exists_space_deriv (a := 0) (b := L) (n := n) (hg.of_le (by exact_mod_cast le_top))
  refine h1.congr fun z hz => ?_
  exact (h.hasDeriv z.1 hz.1 z.2 hz.2).unique (h2 z hz)

/-- **The flow is of class `C^∞`** in the time and the label, up to the faces. -/
theorem contDiffOn_flow (h : FlowData L g gr) (hg : ContDiffOn ℝ ∞ g (strip L)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => flow h z.1 z.2) (strip L) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => jac h z.1 z.2) (strip L) := by
  have hgr := contDiffOn_gr h hg
  have hmaps : MapsTo (fun z : ℝ × ℝ => (z.1, flow h z.1 z.2)) (strip L) (strip L) :=
    fun z hz => ⟨hz.1, flow_mem h hz.1 hz.2⟩
  have hjac : ∀ n : ℕ, ContDiffOn ℝ n (fun z : ℝ × ℝ => flow h z.1 z.2) (strip L) →
      ContDiffOn ℝ n (fun z : ℝ × ℝ => jac h z.1 z.2) (strip L) := fun n hn => by
    have h1 : ContDiffOn ℝ n (fun z : ℝ × ℝ => gr (z.1, flow h z.1 z.2)) (strip L) :=
      (hgr.of_le (by exact_mod_cast le_top)).comp (contDiffOn_fst.prodMk hn) hmaps
    exact (contDiffOn_prim_nat (a := 0) (b := L) n h1).exp
  have main : ∀ n : ℕ, ContDiffOn ℝ n (fun z : ℝ × ℝ => flow h z.1 z.2) (strip L) := by
    intro n
    induction n with
    | zero => exact contDiffOn_zero.2 (continuousOn_flow h)
    | succ n ih =>
      refine contDiffOn_succ_of_partial (a := 0) (b := L) (A := fun z => g (z.1, flow h z.1 z.2))
        ((hg.of_le (by exact_mod_cast le_top)).comp (contDiffOn_fst.prodMk ih) hmaps) (hjac n ih)
        (fun z hz => flow_deriv h hz.1 hz.2) (fun z hz => hasDerivAt_flow h hz.1 hz.2)
  exact ⟨contDiffOn_infty.2 main, contDiffOn_infty.2 fun n => hjac n (main n)⟩

/-- The linear equivalence `(α, β) ↦ (α, m α + k β)`. -/
noncomputable def shear (m k : ℝ) (hk : k ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (lin m k))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (lin (-m / k) (1 / k)))
    (fun v => by ext <;> simp; field_simp; ring) (fun v => by ext <;> simp; field_simp; ring)

/-- **The label is of class `C^∞`** in the time and the position, up to the faces. -/
theorem contDiffOn_lab (h : FlowData L g gr) (hg : ContDiffOn ℝ ∞ g (strip L)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => lab h z.1 z.2) (strip L) := by
  obtain ⟨hf, hj⟩ := contDiffOn_flow h hg
  have hmaps : MapsTo (fun z : ℝ × ℝ => (z.1, lab h z.1 z.2)) (strip L) (strip L) :=
    fun z hz => ⟨hz.1, lab_mem h hz.1 hz.2⟩
  have hcl : ContinuousOn (fun z : ℝ × ℝ => (z.1, lab h z.1 z.2)) (strip L) :=
    continuousOn_fst.prodMk (continuousOn_lab h)
  -- the differential of the label
  have hd : ∀ z ∈ strip L, HasFDerivWithinAt (fun z : ℝ × ℝ => lab h z.1 z.2)
      (lin (-g z / jac h z.1 (lab h z.1 z.2)) (1 / jac h z.1 (lab h z.1 z.2))) (strip L) z := by
    intro z hz
    have hw := hmaps hz
    have hk := (jac_pos h z.1 (lab h z.1 z.2)).ne'
    have h1 : HasFDerivWithinAt (fun w : ℝ × ℝ => flow h w.1 w.2)
        (lin (g z) (jac h z.1 (lab h z.1 z.2))) (strip L) (z.1, lab h z.1 z.2) := by
      have h2 := hasFDerivWithinAt_of_partial (a := 0) (b := L) (F := fun w : ℝ × ℝ => flow h w.1 w.2)
        (A := fun w => g (w.1, flow h w.1 w.2)) (B := fun w => jac h w.1 w.2) hj.continuousOn
        (fun z hz => flow_deriv h hz.1 hz.2) (fun z hz => hasDerivAt_flow h hz.1 hz.2) hw
      simp only [flow_lab h hz.1 hz.2] at h2
      exact h2
    have h3 : HasFDerivWithinAt (fun w : ℝ × ℝ => (w.1, flow h w.1 w.2))
        (shear (g z) (jac h z.1 (lab h z.1 z.2)) hk : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (strip L)
        (z.1, lab h z.1 z.2) := hasFDerivWithinAt_fst.prodMk h1
    have h4 := HasFDerivWithinAt.of_local_left_inverse (g := fun z : ℝ × ℝ => (z.1, lab h z.1 z.2))
      (tendsto_nhdsWithin_iff.2 ⟨hcl z hz, eventually_mem_nhdsWithin.mono hmaps⟩) h3 hz
      (eventually_mem_nhdsWithin.mono fun w hw => by simp only [flow_lab h hw.1 hw.2])
    exact h4.snd
  refine contDiffOn_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiffOn_zero.2 (continuousOn_lab h)
  | succ n ih =>
    have h1 : ContDiffOn ℝ n (fun z : ℝ × ℝ => jac h z.1 (lab h z.1 z.2)) (strip L) :=
      ContDiffOn.comp (g := fun w : ℝ × ℝ => jac h w.1 w.2) (t := strip L)
        (f := fun z : ℝ × ℝ => (z.1, lab h z.1 z.2))
        (hj.of_le (by exact_mod_cast le_top)) (contDiffOn_fst.prodMk ih) hmaps
    have h0 : ∀ z ∈ strip L, jac h z.1 (lab h z.1 z.2) ≠ 0 := fun z _ => (jac_pos h _ _).ne'
    push_cast
    refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (uniqueDiffOn_Str (a := 0) (b := L))).2 ⟨fun h => by simp at h, _, contDiffOn_lin
      (((hg.of_le (by exact_mod_cast le_top)).neg).div h1 h0) (contDiffOn_const.div h1 h0), hd⟩

variable {U Ut Ur : ℝ × ℝ → ℝ}

/-- The partial derivatives of a profile of class `C^∞` are of class `C^∞`. -/
lemma contDiffOn_partials (h : StripData L U Ut Ur g gr) (hU : ∀ z ∈ strip L, ContDiffAt ℝ ∞ U z) :
    ContDiffOn ℝ ∞ Ut (strip L) ∧ ContDiffOn ℝ ∞ Ur (strip L) := by
  have h1 : ∀ v, ContDiffOn ℝ ∞ (fun z => fderiv ℝ U z v) (strip L) := fun v z hz =>
    (((hU z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
  refine ⟨(h1 (1, 0)).congr fun z hz => ?_, (h1 (0, 1)).congr fun z hz => ?_⟩ <;>
    simp [(h.derivU z hz).fderiv]

/-- The field of the trajectories is of class `C^∞`. -/
lemma contDiffOn_field (h : StripData L U Ut Ur g gr) (hU : ∀ z ∈ strip L, ContDiffAt ℝ ∞ U z) :
    ContDiffOn ℝ ∞ g (strip L) := by
  obtain ⟨h1, h2⟩ := contDiffOn_partials h hU
  exact ((h1.neg).div (h1.sub h2) fun z hz => (h.posS hz).ne').congr h.field

/-- **The density on the strip is of class `C^∞`** if the weight of the labels is. -/
theorem contDiffOn_dens (h : StripData L U Ut Ur g gr) (hU : ∀ z ∈ strip L, ContDiffAt ℝ ∞ U z)
    {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Ioo 0 L)) : ContDiffOn ℝ ∞ (dens h a) (strip L) := by
  obtain ⟨h1, h2⟩ := contDiffOn_partials h hU
  have hg := contDiffOn_field h hU
  have hl := contDiffOn_lab h.toFlowData hg
  have hm : MapsTo (fun z : ℝ × ℝ => (z.1, lab h.toFlowData z.1 z.2)) (strip L) (strip L) :=
    fun z hz => ⟨hz.1, lab_mem _ hz.1 hz.2⟩
  have h3 : ContDiffOn ℝ ∞ (sp Ut Ur) (strip L) :=
    (h1.mul (h1.sub (contDiffOn_const.mul h2))).div (h1.sub h2) fun z hz => (h.posS hz).ne'
  have h4 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => a (lab h.toFlowData z.1 z.2)) (strip L) :=
    ContDiffOn.comp (g := a) (t := Ioo 0 L) (f := fun z : ℝ × ℝ => lab h.toFlowData z.1 z.2) ha hl
      fun z hz => lab_mem _ hz.1 hz.2
  have h5 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => jac h.toFlowData z.1 (lab h.toFlowData z.1 z.2))
      (strip L) :=
    ContDiffOn.comp (g := fun w : ℝ × ℝ => jac h.toFlowData w.1 w.2) (t := strip L)
      (f := fun z : ℝ × ℝ => (z.1, lab h.toFlowData z.1 z.2)) (contDiffOn_flow h.toFlowData hg).2
      (contDiffOn_fst.prodMk hl) hm
  exact (h4.mul h3).div h5 fun z _ => (jac_pos _ _ _).ne'

end EntropicTime.Complement
