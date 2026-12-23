module

public import Mathlib

/-!
# Complements: calculus on closed convex sets

Tools for functions of class `C^n` on a closed region, with one-sided derivatives on its boundary:
partial derivatives on a strip `[0, 1] × (a, b)`, primitives in time, and series of functions whose
derivatives of each order are uniformly summable. Mathlib has these statements on open sets or on the
whole space only.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace EntropicTime.Complement

/-! ### Partial derivatives on a strip closed in time -/

/-- The strip `[0, 1] × (a, b)`. -/
def Str (a b : ℝ) : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ioo a b

variable {a b : ℝ}

lemma convex_Str : Convex ℝ (Str a b) := (convex_Icc 0 1).prod (convex_Ioo a b)

lemma uniqueDiffOn_Str : UniqueDiffOn ℝ (Str a b) :=
  (uniqueDiffOn_Icc zero_lt_one).prod isOpen_Ioo.uniqueDiffOn

/-- The linear form with components `α`, `β`. -/
noncomputable def lin (α β : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  α • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] lemma lin_apply (α β : ℝ) (v : ℝ × ℝ) : lin α β v = α * v.1 + β * v.2 := by simp [lin]

/-- A function with a partial derivative `A` in time and a continuous partial derivative `B` in space
is differentiable on the strip, up to the faces. -/
lemma hasFDerivWithinAt_of_partial {F A B : ℝ × ℝ → ℝ} (hB : ContinuousOn B (Str a b))
    (h1 : ∀ z ∈ Str a b, HasDerivWithinAt (fun t => F (t, z.2)) (A z) (Icc 0 1) z.1)
    (h2 : ∀ z ∈ Str a b, HasDerivAt (fun y => F (z.1, y)) (B z) z.2) {z : ℝ × ℝ}
    (hz : z ∈ Str a b) : HasFDerivWithinAt F (lin (A z) (B z)) (Str a b) z := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have e1 : ∀ᶠ w in 𝓝[Str a b] z, |F (w.1, z.2) - F z - A z * (w.1 - z.1)| ≤ ε / 2 * |w.1 - z.1| := by
    have h3 := (hasDerivWithinAt_iff_isLittleO.1 (h1 z hz))
    have h4 := Asymptotics.isLittleO_iff.1 h3 (half_pos hε)
    have h5 : Tendsto (fun w : ℝ × ℝ => w.1) (𝓝[Str a b] z) (𝓝[Icc 0 1] z.1) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun w hw => hw.1⟩
    filter_upwards [h5.eventually h4] with w hw
    simpa [mul_comm] using hw
  obtain ⟨δ, hδ, H⟩ := Metric.continuousWithinAt_iff.1 (hB z hz) (ε / 2) (half_pos hε)
  have e2 : ∀ᶠ w in 𝓝[Str a b] z, |F w - F (w.1, z.2) - B z * (w.2 - z.2)| ≤ ε / 2 * |w.2 - z.2| := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ)]
      with w hw hwd
    have hin : ∀ y ∈ uIcc z.2 w.2, (w.1, y) ∈ Str a b ∧ dist (w.1, y) z < δ := by
      intro y hy
      have h3 : y ∈ Ioo a b := (convex_Ioo a b).ordConnected.uIcc_subset hz.2 hw.2 hy
      refine ⟨⟨hw.1, h3⟩, ?_⟩
      have h4 := Metric.mem_ball.1 hwd
      rw [Prod.dist_eq] at h4 ⊢
      refine max_lt (lt_of_le_of_lt (le_max_left _ _) h4) (lt_of_le_of_lt ?_
        (lt_of_le_of_lt (le_max_right _ _) h4))
      simpa [Real.dist_eq, abs_sub_comm] using abs_sub_left_of_mem_uIcc hy
    have h5 := (convex_uIcc z.2 w.2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => F (w.1, y) - B z * y) (f' := fun y => B (w.1, y) - B z) (C := ε / 2)
      (fun y hy => (((h2 _ (hin y hy).1).sub
        (by simpa using (hasDerivAt_id y).const_mul (B z)))).hasDerivWithinAt)
      (fun y hy => (by simpa [Real.dist_eq] using (H (hin y hy).1 (hin y hy).2).le))
      left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs] at h5
    convert h5 using 2
    ring
  filter_upwards [e1, e2] with w h3 h4
  have h5 : F w - F z - lin (A z) (B z) (w - z) = (F w - F (w.1, z.2) - B z * (w.2 - z.2)) +
      (F (w.1, z.2) - F z - A z * (w.1 - z.1)) := by simp; ring
  rw [h5, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  have h6 : |w.1 - z.1| ≤ ‖w - z‖ := norm_fst_le (w - z)
  have h7 : |w.2 - z.2| ≤ ‖w - z‖ := norm_snd_le (w - z)
  nlinarith

lemma contDiffOn_lin {n : ℕ∞ω} {s : Set (ℝ × ℝ)} {A B : ℝ × ℝ → ℝ} (hA : ContDiffOn ℝ n A s)
    (hB : ContDiffOn ℝ n B s) : ContDiffOn ℝ n (fun z => lin (A z) (B z)) s :=
  (hA.smul contDiffOn_const).add (hB.smul contDiffOn_const)

/-- If the two partial derivatives are of class `C^n` on the strip, the function is of class
`C^(n+1)`. -/
lemma contDiffOn_succ_of_partial {F A B : ℝ × ℝ → ℝ} {n : ℕ} (hA : ContDiffOn ℝ n A (Str a b))
    (hB : ContDiffOn ℝ n B (Str a b))
    (h1 : ∀ z ∈ Str a b, HasDerivWithinAt (fun t => F (t, z.2)) (A z) (Icc 0 1) z.1)
    (h2 : ∀ z ∈ Str a b, HasDerivAt (fun y => F (z.1, y)) (B z) z.2) :
    ContDiffOn ℝ (n + 1 : ℕ) F (Str a b) := by
  push_cast
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn uniqueDiffOn_Str]
  exact ⟨fun h => by simp at h, fun z => lin (A z) (B z), contDiffOn_lin hA hB,
    fun z hz => hasFDerivWithinAt_of_partial hB.continuousOn h1 h2 hz⟩

/-! ### Primitives in time -/

/-- The primitive in time. -/
noncomputable def prim (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := ∫ s in (0 : ℝ)..z.1, f (s, z.2)

lemma cont_line {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Str a b)) {y : ℝ} (hy : y ∈ Ioo a b) :
    ContinuousOn (fun s => f (s, y)) (Icc 0 1) :=
  hf.comp (f := fun s => (s, y)) (by fun_prop) fun _ hs => ⟨hs, hy⟩

lemma continuousOn_prim {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Str a b)) :
    ContinuousOn (prim f) (Str a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let G : (Str a b) → ℝ → ℝ := fun z s => f ((projIcc 0 1 zero_le_one s : ℝ), z.1.2)
  have hG : Continuous G.uncurry := by
    have : G.uncurry = f ∘ fun w : (Str a b) × ℝ => ((projIcc 0 1 zero_le_one w.2 : ℝ), w.1.1.2) := rfl
    rw [this]
    refine hf.comp_continuous ?_ fun w => ⟨(projIcc 0 1 zero_le_one w.2).2, w.1.2.2⟩
    exact ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd).prodMk (by fun_prop)
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hG (s := fun z => z.1.1) (by fun_prop)
  refine h1.congr fun z => ?_
  simp only [prim, Set.domRestrict_apply, G]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le z.2.1.1] at hs
  have : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans z.2.1.2⟩
  simp only [projIcc_of_mem zero_le_one this]

lemma prim_deriv_time {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Str a b)) {z : ℝ × ℝ}
    (hz : z ∈ Str a b) : HasDerivWithinAt (fun t => prim f (t, z.2)) (f z) (Icc 0 1) z.1 := by
  have hc := cont_line hf hz.2
  have : Fact (z.1 ∈ Icc (0 : ℝ) 1) := ⟨hz.1⟩
  refine intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 1) (t := Icc 0 1)
    (f := fun s => f (s, z.2)) ?_ ?_ (hc z.1 hz.1)
  · refine (hc.mono ?_).intervalIntegrable
    rw [uIcc_of_le hz.1.1]; exact Icc_subset_Icc_right hz.1.2
  · exact (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc z.1)

lemma prim_deriv_space {f f' : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Str a b))
    (hf' : ContinuousOn f' (Str a b)) (hd : ∀ z ∈ Str a b, HasDerivAt (fun y => f (z.1, y)) (f' z) z.2)
    {z : ℝ × ℝ} (hz : z ∈ Str a b) : HasDerivAt (fun y => prim f (z.1, y)) (prim f' z) z.2 := by
  obtain ⟨c, hc1, hc2⟩ := exists_between hz.2.1
  obtain ⟨e, he1, he2⟩ := exists_between hz.2.2
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc c e) := isCompact_Icc.prod isCompact_Icc
  have hKs : Icc (0 : ℝ) 1 ×ˢ Icc c e ⊆ Str a b :=
    prod_mono le_rfl fun y hy => ⟨hc1.trans_le hy.1, hy.2.trans_lt he2⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf'.mono hKs)
  have hI : uIoc 0 z.1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le hz.1.1]; exact fun s hs => ⟨hs.1.le, hs.2.trans hz.1.2⟩
  have hI' : uIcc 0 z.1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hz.1.1]; exact Icc_subset_Icc_right hz.1.2
  have hs : Ioo c e ∈ 𝓝 z.2 := Ioo_mem_nhds hc2 he1
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y s => f (s, y)) (F' := fun y s => f' (s, y)) (bound := fun _ => M) hs ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hs] with y hy
    exact ((cont_line hf ⟨hc1.trans hy.1, hy.2.trans he2⟩).mono hI).aestronglyMeasurable
      measurableSet_uIoc
  · exact ((cont_line hf hz.2).mono hI').intervalIntegrable
  · exact ((cont_line hf' hz.2).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact ae_of_all _ fun s hs y hy => hM (s, y) ⟨hI hs, hy.1.le, hy.2.le⟩
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun s hs y hy => hd (s, y) ⟨hI hs, hc1.trans hy.1, hy.2.trans he2⟩

/-- The derivative in space of a function of class `C^(n+1)` on the strip. -/
lemma exists_space_deriv {f : ℝ × ℝ → ℝ} {n : ℕ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Str a b)) :
    ContDiffOn ℝ n (fun z => fderivWithin ℝ f (Str a b) z (0, 1)) (Str a b) ∧
    ∀ z ∈ Str a b, HasDerivAt (fun y => f (z.1, y)) (fderivWithin ℝ f (Str a b) z (0, 1)) z.2 := by
  constructor
  · exact (hf.fderivWithin uniqueDiffOn_Str (by push_cast; exact le_rfl)).clm_apply contDiffOn_const
  · intro z hz
    have h1 := (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun y : ℝ => (z.1, y)) ((0 : ℝ), (1 : ℝ)) (Ioo a b) z.2 :=
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)).hasDerivWithinAt
    have h3 : MapsTo (fun y : ℝ => (z.1, y)) (Ioo a b) (Str a b) := fun y hy => ⟨hz.1, hy⟩
    exact (h1.comp_hasDerivWithinAt z.2 h2 h3).hasDerivAt (Ioo_mem_nhds hz.2.1 hz.2.2)

lemma contDiffOn_prim_nat (n : ℕ) : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ n f (Str a b) →
    ContDiffOn ℝ n (prim f) (Str a b) := by
  induction n with
  | zero => intro f hf; exact contDiffOn_zero.2 (continuousOn_prim hf.continuousOn)
  | succ n ih =>
    intro f hf
    obtain ⟨h1, h2⟩ := exists_space_deriv hf
    exact contDiffOn_succ_of_partial (hf.of_le (by exact_mod_cast n.le_succ)) (ih h1)
      (fun z hz => prim_deriv_time hf.continuousOn hz)
      (fun z hz => prim_deriv_space hf.continuousOn h1.continuousOn h2 hz)

/-! ### Series of functions of class `C^∞` on a convex set -/

section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [CompleteSpace G] {s : Set E}

/-- Differentiation of a series on a convex set, with one-sided derivatives. -/
lemma hasFDerivWithinAt_tsum (hs : Convex ℝ s) {f : ℕ → E → G} {f' : ℕ → E → E →L[ℝ] G} {v : ℕ → ℝ}
    (hv : Summable v) (hd : ∀ n, ∀ x ∈ s, HasFDerivWithinAt (f n) (f' n x) s x)
    (hb : ∀ n, ∀ x ∈ s, ‖f' n x‖ ≤ v n) (hf : ∀ x ∈ s, Summable fun n => f n x) {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt (fun y => ∑' n, f n y) (∑' n, f' n x) s x := by
  have hs' : Summable fun n => f' n x := .of_norm_bounded hv fun n => hb n x hx
  rw [hasFDerivWithinAt_iff_tendsto]
  have key : Tendsto (fun y => ∑' n, ‖y - x‖⁻¹ * ‖f n y - f n x - f' n x (y - x)‖) (𝓝[s] x)
      (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun n => 2 * v n) (hv.mul_left 2)
      (fun n => hasFDerivWithinAt_iff_tendsto.1 (hd n x hx)) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy n
    have h1 := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (hd n) (hb n) hx hy
    have h2 := (f' n x).le_of_opNorm_le (hb n x hx) (y - x)
    have h3 : ‖f n y - f n x - f' n x (y - x)‖ ≤ 2 * v n * ‖y - x‖ :=
      (norm_sub_le _ _).trans (by linarith)
    rw [norm_mul, norm_inv, norm_norm, norm_norm]
    rcases (norm_nonneg (y - x)).eq_or_lt with h4 | h4
    · rw [← h4]; simp; exact (norm_nonneg _).trans (hb n x hx)
    · rw [inv_mul_le_iff₀ h4]; linarith
  rw [tsum_zero] at key
  refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ key
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h5 : Summable fun n => f n y - f n x - f' n x (y - x) :=
    ((hf y hy).sub (hf x hx)).sub (hs'.mapL (ContinuousLinearMap.apply ℝ G (y - x)))
  have h6 : (∑' n, f n y) - (∑' n, f n x) - (∑' n, f' n x) (y - x) =
      ∑' n, (f n y - f n x - f' n x (y - x)) := by
    have h8 : Summable fun n => f' n x (y - x) := hs'.mapL (ContinuousLinearMap.apply ℝ G (y - x))
    rw [((hf y hy).sub (hf x hx)).tsum_sub h8, (hf y hy).tsum_sub (hf x hx)]
    congr 1
    exact (ContinuousLinearMap.apply ℝ G (y - x)).map_tsum hs'
  have h7 : Summable fun n => ‖f n y - f n x - f' n x (y - x)‖ := by
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hv.mul_left (2 * ‖y - x‖))
    have h1 := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (hd n) (hb n) hx hy
    have h2 := (f' n x).le_of_opNorm_le (hb n x hx) (y - x)
    exact (norm_sub_le _ _).trans (by linarith)
  rw [h6, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm h7) (by positivity)

/-- The iterated derivatives of a series on a convex set. -/
lemma iteratedFDerivWithin_tsum (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s) {f : ℕ → E → G}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) s) {v : ℕ → ℕ → ℝ} (hv : ∀ k, Summable (v k))
    (hb : ∀ k n, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ k (f n) s x‖ ≤ v k n) (k : ℕ) : ∀ x ∈ s,
    iteratedFDerivWithin ℝ k (fun y => ∑' n, f n y) s x = ∑' n, iteratedFDerivWithin ℝ k (f n) s x ∧
    HasFDerivWithinAt (iteratedFDerivWithin ℝ k (fun y => ∑' n, f n y) s)
      (∑' n, fderivWithin ℝ (iteratedFDerivWithin ℝ k (f n) s) s x) s x := by
  have hsum : ∀ k, ∀ x ∈ s, Summable fun n => iteratedFDerivWithin ℝ k (f n) s x := fun k x hx =>
    .of_norm_bounded (hv k) fun n => hb k n x hx
  have hder : ∀ k, ∀ x ∈ s, HasFDerivWithinAt (fun y => ∑' n, iteratedFDerivWithin ℝ k (f n) s y)
      (∑' n, fderivWithin ℝ (iteratedFDerivWithin ℝ k (f n) s) s x) s x := fun k x hx => by
    refine hasFDerivWithinAt_tsum hs (hv (k + 1)) (fun n y hy => ?_) (fun n y hy => ?_) (hsum k) hx
    · exact ((hf n).differentiableOn_iteratedFDerivWithin (by exact_mod_cast ENat.natCast_lt_top k)
        hu y hy).hasFDerivWithinAt
    · rw [norm_fderivWithin_iteratedFDerivWithin]; exact hb (k + 1) n y hy
  have main : ∀ x ∈ s, iteratedFDerivWithin ℝ k (fun y => ∑' n, f n y) s x =
      ∑' n, iteratedFDerivWithin ℝ k (f n) s x := by
    induction k with
    | zero =>
      intro x hx
      simp_rw [iteratedFDerivWithin_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv.map_tsum
    | succ k ih =>
      intro x hx
      simp_rw [iteratedFDerivWithin_succ_eq_comp_left, Function.comp]
      rw [fderivWithin_congr ih (ih x hx), (hder k x hx).fderivWithin (hu x hx)]
      exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) => E) G).symm.toContinuousLinearEquiv.map_tsum
  exact fun x hx => ⟨main x hx, (hder k x hx).congr main (main x hx)⟩

/-- **A series of functions of class `C^∞` on a convex set**, with uniformly summable derivatives of
every order, is of class `C^∞`, up to the boundary. -/
theorem contDiffOn_tsum (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s) {f : ℕ → E → G}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) s) {v : ℕ → ℕ → ℝ} (hv : ∀ k, Summable (v k))
    (hb : ∀ k n, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ k (f n) s x‖ ≤ v k n) :
    ContDiffOn ℝ ∞ (fun y => ∑' n, f n y) s :=
  contDiffOn_of_differentiableOn fun k _ x hx =>
    (iteratedFDerivWithin_tsum hs hu hf hv hb k x hx).2.differentiableWithinAt

end

end EntropicTime.Complement
