module

public import Mathlib
public import EntropicTime.ThresholdRes

/-!
# Smoothness in the three variables, and the chain rule
-/

@[expose] public section

open Real Set Filter Topology
open scoped ContDiff

namespace EntropicTime.Threshold

/-- The function of a triple. -/
def un (f : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ := f p.1 p.2.1 p.2.2

/-- A linear form on `ℝ³`. -/
noncomputable def lf (a b c : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) + b • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) + c • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

lemma lf_apply (a b c : ℝ) (x : ℝ × ℝ × ℝ) : lf a b c x = a * x.1 + b * x.2.1 + c * x.2.2 := by
  simp [lf]

/-- The differential from the partial derivatives. -/
lemma hasFDerivAt_un {f : ℝ → ℝ → ℝ → ℝ} {u v s a b c : ℝ} (h : DifferentiableAt ℝ (un f) (u, v, s))
    (hu : HasDerivAt (fun u => f u v s) a u) (hv : HasDerivAt (fun v => f u v s) b v)
    (hs : HasDerivAt (fun s => f u v s) c s) : HasFDerivAt (un f) (lf a b c) (u, v, s) := by
  have h1 := h.hasFDerivAt
  have a1 : fderiv ℝ (un f) (u, v, s) (1, 0, 0) = a := by
    have := h1.comp_hasDerivAt (f := fun u : ℝ => (u, v, s)) u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u (v, s)))
    exact this.unique hu
  have a2 : fderiv ℝ (un f) (u, v, s) (0, 1, 0) = b := by
    have := h1.comp_hasDerivAt (f := fun v : ℝ => (u, v, s)) v
      ((hasDerivAt_const v u).prodMk ((hasDerivAt_id v).prodMk (hasDerivAt_const v s)))
    exact this.unique hv
  have a3 : fderiv ℝ (un f) (u, v, s) (0, 0, 1) = c := by
    have := h1.comp_hasDerivAt (f := fun s : ℝ => (u, v, s)) s
      ((hasDerivAt_const s u).prodMk ((hasDerivAt_const s v).prodMk (hasDerivAt_id s)))
    exact this.unique hs
  convert h1 using 1
  refine ContinuousLinearMap.ext fun x => ?_
  have hx : x = x.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + x.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
      x.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by ext <;> simp
  rw [lf_apply]
  conv_rhs => rw [hx, map_add, map_add, map_smul, map_smul, map_smul, a1, a2, a3]
  simp only [smul_eq_mul]; ring

/-- Equality of the mixed derivatives for a smooth function. -/
lemma mixed {f fu fv : ℝ → ℝ → ℝ → ℝ} {u v s a : ℝ} (h : ContDiffAt ℝ 2 (un f) (u, v, s))
    (hu : ∀ᶠ p in 𝓝 (u, v, s), HasDerivAt (fun u => f u p.2.1 p.2.2) (un fu p) p.1)
    (hv : ∀ᶠ p in 𝓝 (u, v, s), HasDerivAt (fun v => f p.1 v p.2.2) (un fv p) p.2.1)
    (huv : HasDerivAt (fun u => fv u v s) a u) : HasDerivAt (fun v => fu u v s) a v := by
  have hd : ∀ᶠ p in 𝓝 (u, v, s), DifferentiableAt ℝ (un f) p := by
    filter_upwards [h.eventually (by simp)] with p hp using hp.differentiableAt (by simp)
  have e1 : ∀ᶠ p in 𝓝 (u, v, s), fderiv ℝ (un f) p (1, 0, 0) = un fu p := by
    filter_upwards [hu, hd] with p hp hdp
    have := hdp.hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u, p.2.1, p.2.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (p.2.1, p.2.2)))
    exact this.unique hp
  have e2 : ∀ᶠ p in 𝓝 (u, v, s), fderiv ℝ (un f) p (0, 1, 0) = un fv p := by
    filter_upwards [hv, hd] with p hp hdp
    have := hdp.hasFDerivAt.comp_hasDerivAt (f := fun v : ℝ => (p.1, v, p.2.2)) p.2.1
      ((hasDerivAt_const p.2.1 p.1).prodMk ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const _ p.2.2)))
    exact this.unique hp
  have hD : HasFDerivAt (fderiv ℝ (un f)) (fderiv ℝ (fderiv ℝ (un f)) (u, v, s)) (u, v, s) :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hsym := h.isSymmSndFDerivAt (by simp)
  have k1 : HasDerivAt (fun u => fv u v s) (fderiv ℝ (fderiv ℝ (un f)) (u, v, s) (1, 0, 0) (0, 1, 0)) u := by
    have h1 := hD.comp_hasDerivAt (f := fun u : ℝ => (u, v, s)) u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u (v, s)))
    have h2 := h1.clm_apply (hasDerivAt_const u ((0, 1, 0) : ℝ × ℝ × ℝ))
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv (by rw [map_zero, add_zero]; rfl)
    have hc : Tendsto (fun u : ℝ => (u, v, s)) (𝓝 u) (𝓝 (u, v, s)) :=
      (by fun_prop : Continuous fun u : ℝ => (u, v, s)).tendsto u
    filter_upwards [hc.eventually e2] with w hw using hw.symm
  have k2 : HasDerivAt (fun v => fu u v s) (fderiv ℝ (fderiv ℝ (un f)) (u, v, s) (0, 1, 0) (1, 0, 0)) v := by
    have h1 := hD.comp_hasDerivAt (f := fun v : ℝ => (u, v, s)) v
      ((hasDerivAt_const v u).prodMk ((hasDerivAt_id v).prodMk (hasDerivAt_const v s)))
    have h2 := h1.clm_apply (hasDerivAt_const v ((1, 0, 0) : ℝ × ℝ × ℝ))
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv (by rw [map_zero, add_zero])
    have hc : Tendsto (fun v : ℝ => (u, v, s)) (𝓝 v) (𝓝 (u, v, s)) :=
      (by fun_prop : Continuous fun v : ℝ => (u, v, s)).tendsto v
    filter_upwards [hc.eventually e1] with w hw using hw.symm
  rw [← k1.unique huv, hsym.eq]
  exact k2

namespace Prof
variable {k : ℕ} (P : Prof k)

/-- Smoothness at every point with `v, s > 0`. -/
def Sm (f : ℝ → ℝ → ℝ → ℝ) : Prop := ∀ p : ℝ × ℝ × ℝ, 0 < p.2.1 → 0 < p.2.2 → ContDiffAt ℝ ∞ (un f) p

lemma Sm.congr' {f : ℝ → ℝ → ℝ → ℝ} (h : Sm f) : ∀ p : ℝ × ℝ × ℝ, 0 < p.2.1 → 0 < p.2.2 →
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) p := h
lemma sm_const (c : ℝ) : Sm (fun _ _ _ => c) := fun _ _ _ => contDiffAt_const
lemma sm_v : Sm (fun _ v _ => v) := fun _ _ _ => (by unfold un; fun_prop)
lemma sm_u : Sm (fun u _ _ => u) := fun _ _ _ => (by unfold un; fun_prop)
lemma sm_s : Sm (fun _ _ s => s) := fun _ _ _ => (by unfold un; fun_prop)
section
variable {f g : ℝ → ℝ → ℝ → ℝ}
lemma Sm.add (hf : Sm f) (hg : Sm g) : Sm (fun u v s => f u v s + g u v s) :=
  fun p h h' => (hf p h h').add (hg p h h')
lemma Sm.sub (hf : Sm f) (hg : Sm g) : Sm (fun u v s => f u v s - g u v s) :=
  fun p h h' => (hf p h h').sub (hg p h h')
lemma Sm.neg (hf : Sm f) : Sm (fun u v s => -f u v s) := fun p h h' => (hf p h h').neg
lemma Sm.mul (hf : Sm f) (hg : Sm g) : Sm (fun u v s => f u v s * g u v s) :=
  fun p h h' => (hf p h h').mul (hg p h h')
lemma Sm.pow (hf : Sm f) (n : ℕ) : Sm (fun u v s => f u v s ^ n) :=
  fun p h h' => (hf p h h').pow n
lemma Sm.div (hf : Sm f) (hg : Sm g) (h0 : ∀ u v s, 0 < v → 0 < s → g u v s ≠ 0) :
    Sm (fun u v s => f u v s / g u v s) :=
  fun p h h' => (hf p h h').div (hg p h h') (h0 _ _ _ h h')
lemma Sm.div_const (hf : Sm f) (c : ℝ) : Sm (fun u v s => f u v s / c) :=
  fun p h h' => (hf p h h').div_const c
lemma Sm.comp {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : Sm f) : Sm (fun u v s => φ (f u v s)) :=
  fun p h h' => hφ.contDiffAt.comp p (hf p h h')
end

/-- Proves smoothness by composition. -/
macro "sm" : tactic => `(tactic| repeat' first
  | with_reducible assumption | with_reducible exact sm_const _ | with_reducible apply Sm.add
  | with_reducible apply Sm.sub | with_reducible apply Sm.mul | with_reducible apply Sm.neg
  | with_reducible apply Sm.div_const | with_reducible apply Sm.pow)

lemma contDiff_deriv {f f' : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ t, HasDerivAt f (f' t) t) :
    ContDiff ℝ ∞ f' := by
  have : f' = deriv f := funext fun t => (h t).deriv.symm
  rw [this]; exact smooth_deriv hf

lemma sm_A (i j l : ℕ) : Sm (P.A i j l) := by
  have h1 : Sm (fun u _ _ => P.a i u) := Sm.comp (P.ha_smooth i) sm_u
  have h2 : Sm (fun _ v _ => P.a j v) := Sm.comp (P.ha_smooth j) sm_v
  have h3 : Sm (fun _ _ s => P.a l s) := Sm.comp (P.ha_smooth l) sm_s
  unfold A; sm

lemma sm_S : Sm (fun _ v s => S v s) := by
  unfold S; exact ((sm_const 2).mul sm_s).div sm_v fun _ _ _ h _ => h.ne'
lemma sm_al : Sm (fun _ v s => al v s) := by
  unfold al; exact (sm_v.pow 2).div sm_s fun _ _ _ _ h => h.ne'
lemma sm_y : Sm P.y := by
  unfold y
  exact ((P.sm_A 0 0 0).mul sm_v).div ((sm_const 2).mul sm_s) fun _ _ _ _ h => by positivity
lemma sm_ta : Sm (fun _ v s => P.ta v s) := fun p h h' => by
  unfold un ta
  exact ((contDiffAt_snd.snd.log h'.ne').div_const 2).sub
    (contDiffAt_const.mul (contDiffAt_snd.fst.log h.ne'))

/-- All the functions of the construction are smooth for `v, s > 0`. -/
lemma smooth_all : Sm P.fp ∧ Sm P.FU ∧ Sm P.FN ∧ Sm P.FD ∧ Sm P.gg ∧
    ∀ K0 K1 K2, Sm (P.W K0 K1 K2) := by
  have hA := P.sm_A
  have hS := sm_S; have hal := sm_al; have hy := P.sm_y; have ht := P.sm_ta
  have hv := sm_v; have hu := sm_u; have hs := sm_s
  have cb1 := contDiff_deriv P.hb_smooth P.hb
  have cβ1 := contDiff_deriv P.hβ_smooth P.hβ
  have ce1 := contDiff_deriv contDiff_e0 hasDerivAt_e0
  have h1 := Sm.comp P.hb_smooth ht
  have h2 := Sm.comp cb1 ht
  have h3 := Sm.comp P.hH_smooth ht
  have h4 := Sm.comp P.hβ_smooth hal
  have h5 := Sm.comp cβ1 hal
  have h6 := Sm.comp P.hβ_smooth hy
  have h7 := Sm.comp cβ1 hy
  have h8 := Sm.comp contDiff_e0 hy
  have h9 := Sm.comp ce1 hy
  have h10 : Sm (fun u v s => w0 (P.y u v s)) := by
    simp only [w0_eq]; sm
  have A000 := hA 0 0 0; have A100 := hA 1 0 0; have A010 := hA 0 1 0; have A001 := hA 0 0 1
  have A110 := hA 1 1 0; have A101 := hA 1 0 1; have A200 := hA 2 0 0
  have hp0 : Sm P.p0 := by unfold p0; sm
  have heh : Sm (fun u v s => P.eh (P.y u v s) (P.p0 u v s) (P.ta v s)) := by unfold eh; sm
  have hEh : Sm (fun u v s => P.Eh (P.y u v s) (P.p0 u v s) (P.ta v s)) := by unfold Eh; sm
  have hehy : Sm (fun u v s => P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s)) := by unfold ehy; sm
  have hMm : Sm P.Mm := by unfold Mm; sm
  have hPp : Sm P.Pp := by unfold Pp; sm
  refine ⟨by unfold fp; sm, by unfold FU; sm, by unfold FN; sm, by unfold FD; sm, ?_, ?_⟩
  · have hc : Sm (fun u v s => s / (s + P.A 0 0 0 u v s ^ 2)) :=
      hs.div (hs.add (A000.pow 2)) fun _ _ _ _ h => by positivity
    unfold gg; sm
  · intro K0 K1 K2
    have ct : ContDiff ℝ ∞ th := by
      have : th = fun y => 1 - 8 * e1 y := by funext y; unfold th e1; ring
      rw [this]; exact contDiff_const.sub (contDiff_const.mul ce1)
    have h11 := Sm.comp ct hy
    have h12 : Sm (fun _ v s => v / √(s + v ^ 2)) := by
      have : Sm (fun _ v s => √(s + v ^ 2)) := fun p h h' => by
        have := (hs.add (hv.pow 2)) p h h'
        exact this.sqrt (by unfold un; positivity)
      exact hv.div this fun _ v s h h' => by positivity
    unfold W; sm

end Prof
end EntropicTime.Threshold
