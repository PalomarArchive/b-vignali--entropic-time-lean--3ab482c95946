module

public import Mathlib
public import EntropicTime.Flow

/-!
# The flow of a `C^∞` vector field is `C^∞` in the time and the initial point

Mathlib has no theorem of smooth dependence on the initial data. `Flow.lean` proves the differentiability
in the initial point for a `C¹` field. Here we deduce the smoothness for a `C^∞` field, by induction: the
pair `(Φ_t x, dΦ_t(x) v)` is the flow of the tangent field `(x, v) ↦ (X x, dX(x) v)`, which is again smooth;
so if all flows are `C ^ n` in the initial point, the differential of each flow is `C ^ n`, and the flow is
`C ^ (n + 1)`. The smoothness in the time follows, since `Φ_t` is the flow at time `1` of `(τ, x) ↦ (0, τ X x)`,
started from `(t, x)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ContDiff

namespace SmoothFlow

section Cutoff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A smooth field on an open set agrees near a compact set with a smooth field with compact support. -/
lemma exists_cutoff_smooth {X : (ι → ℝ) → (ι → ℝ)} {O K : Set (ι → ℝ)} (hO : IsOpen O)
    (hX : ContDiffOn ℝ ∞ X O) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ (Y : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ)), ContDiff ℝ ∞ Y ∧ HasCompactSupport Y ∧
      IsOpen U ∧ K ⊆ U ∧ U ⊆ O ∧ EqOn Y X U := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨L', hL', hLL', hLO'⟩ := exists_compact_between hL hO hLO
  obtain ⟨f, hf, -, hfs, hf1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_interior (s := L')) hL.isClosed hLL'
  have hts : tsupport f ⊆ L' := by
    rw [tsupport, hfs]
    exact closure_minimal interior_subset hL'.isClosed
  have hf0 : ∀ y, y ∉ L' → f y = 0 := fun y hy => by
    by_contra h
    exact hy (hts (subset_tsupport f h))
  refine ⟨fun x => f x • X x, interior L, ?_, ?_, isOpen_interior, hKL,
    interior_subset.trans hLO, fun x hx => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ L'
    · exact hf.contDiffAt.smul (hX.contDiffAt (hO.mem_nhds (hLO' hx)))
    · have h1 : (fun x => f x • X x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hL'.isClosed.isOpen_compl.mem_nhds hx] with y hy
        simp [hf0 y hy]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  · exact HasCompactSupport.intro hL' fun x hx => by simp [hf0 x hx]
  · simp [(hf1 x).1 (interior_subset hx)]

end Cutoff

section Tangent
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two components of a point of `(ι ⊕ ι → ℝ) = (ι → ℝ) × (ι → ℝ)`. -/
noncomputable def pl : (ι ⊕ ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Sum.inl i)
noncomputable def pr : (ι ⊕ ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Sum.inr i)

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma pl_elim (x v : ι → ℝ) : pl (Sum.elim x v) = x := by ext i; simp [pl]
omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma pr_elim (x v : ι → ℝ) : pr (Sum.elim x v) = v := by ext i; simp [pr]

/-- The tangent field `(x, v) ↦ (X x, dX(x) v)`. -/
noncomputable def tangent (X : (ι → ℝ) → (ι → ℝ)) (w : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (X (pl w)) (fderiv ℝ X (pl w) (pr w))

omit [DecidableEq ι] in
lemma contDiff_elim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {f g : F → (ι → ℝ)} {x : F} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => (Sum.elim (f y) (g y) : ι ⊕ ι → ℝ)) x := by
  refine contDiffAt_pi.2 fun i => ?_
  rcases i with i | i
  · exact contDiffAt_pi.1 hf i
  · exact contDiffAt_pi.1 hg i

omit [DecidableEq ι] in
lemma contDiff_tangent {X : (ι → ℝ) → (ι → ℝ)} (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (tangent X) := by
  have hl : ContDiff ℝ ∞ (pl (ι := ι)) := (pl (ι := ι)).contDiff
  have hr : ContDiff ℝ ∞ (pr (ι := ι)) := (pr (ι := ι)).contDiff
  have h1 : ContDiff ℝ ∞ (fderiv ℝ X) := hX.fderiv_right (by simp)
  have h2 : ContDiff ℝ ∞ fun w : ι ⊕ ι → ℝ => X (pl w) := hX.comp hl
  have h3 : ContDiff ℝ ∞ fun w : ι ⊕ ι → ℝ => fderiv ℝ X (pl w) := h1.comp hl
  have h4 : ContDiff ℝ ∞ fun w : ι ⊕ ι → ℝ => fderiv ℝ X (pl w) (pr w) := h3.clm_apply hr
  exact contDiff_iff_contDiffAt.2 fun w => contDiff_elim h2.contDiffAt h4.contDiffAt

variable {X : (ι → ℝ) → (ι → ℝ)} {K : ℝ≥0} {Φ : ℝ → (ι → ℝ) → (ι → ℝ)}

/-- **The variational equation**: `t ↦ dΦ_t(x)` has the right derivative `dX(Φ_t x) ∘ dΦ_t(x)`. -/
lemma flow_variational (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) (hK : LipschitzWith K X)
    (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t) {t : ℝ}
    (ht : 0 ≤ t) (x : ι → ℝ) : HasDerivWithinAt (fun t => fderiv ℝ (Φ t) x)
      ((fderiv ℝ X (Φ t x)).comp (fderiv ℝ (Φ t) x)) (Ici t) t := by
  obtain ⟨T, hT, h⟩ := flow_small hX hc hK h0 hΦ
  obtain ⟨M, hM0, hM, hM1, -⟩ := h (Φ t x)
  have h1 : HasDerivWithinAt (fun s => fderiv ℝ (Φ s) (Φ t x)) (fderiv ℝ X (Φ t x)) (Ici 0) (t - t) := by
    rw [sub_self]
    refine hM1.congr_of_eventuallyEq ?_ (hM 0 ⟨le_rfl, hT.le⟩).fderiv
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)] with s h1 h2
    exact (hM s ⟨h1, le_of_lt h2⟩).fderiv
  have h2 : HasDerivWithinAt (fun r => r - t) 1 (Ici t) t := (hasDerivWithinAt_id t _).sub_const t
  have h3 := HasDerivWithinAt.scomp (h := fun r => r - t) t h1 h2 (fun r hr => by
    change (0 : ℝ) ≤ r - t; exact sub_nonneg.2 hr)
  rw [one_smul] at h3
  have h4 := h3.clm_comp (hasDerivWithinAt_const t (Ici t) (fderiv ℝ (Φ t) x))
  simp only [ContinuousLinearMap.comp_zero, add_zero] at h4
  have e : ∀ r ∈ Ici t, fderiv ℝ (Φ r) x =
      (fderiv ℝ (Φ (r - t)) (Φ t x)).comp (fderiv ℝ (Φ t) x) := fun r hr => by
    have := flow_fderiv_add hX hc hK h0 hΦ (sub_nonneg.2 hr) ht x
    rwa [sub_add_cancel] at this
  exact h4.congr e (e t self_mem_Ici)

/-- The differential of the flow gives the trajectories of the tangent field. -/
lemma sol_tangent (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) (hK : LipschitzWith K X)
    (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t) (x v : ι → ℝ)
    (T : ℝ) : Sol (tangent X) univ (fun t => Sum.elim (Φ t x) (fderiv ℝ (Φ t) x v)) T := by
  refine ⟨?_, fun _ _ => trivial, fun t ht => ?_⟩
  · refine continuousOn_pi.2 fun i => ?_
    rcases i with i | i
    · exact (continuous_apply i).comp_continuousOn (flow_continuous hΦ x).continuousOn
    · exact (continuous_apply i).comp_continuousOn
        ((flow_fderiv_continuousOn hX hc hK h0 hΦ x T).clm_apply continuousOn_const)
  · have h1 := (hΦ x t).hasDerivWithinAt (s := Ici t)
    have h2 := (flow_variational hX hc hK h0 hΦ ht.1 x).clm_apply (hasDerivWithinAt_const t (Ici t) v)
    simp only [map_zero, add_zero] at h2
    refine hasDerivWithinAt_pi.2 fun i => ?_
    rcases i with i | i
    · simpa [tangent] using hasDerivWithinAt_pi.1 h1 i
    · simpa [tangent] using hasDerivWithinAt_pi.1 h2 i

end Tangent

/-- The induction for the smoothness in the initial point. -/
lemma flow_contDiffAt_nat (n : ℕ) : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : (ι → ℝ) → (ι → ℝ)}
    {O : Set (ι → ℝ)} {T : ℝ} {F : ℝ → (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}, IsOpen O → ContDiffOn ℝ ∞ X O →
    0 ≤ T → (∀ᶠ y in 𝓝 x, F 0 y = y ∧ Sol X O (fun t => F t y) T) → ContDiffAt ℝ n (F T) x := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro ι _ _ X O T F x hO hX hT hF
    obtain ⟨hx0, hx⟩ := hF.self_of_nhds
    obtain ⟨Y, U, hY, hYc, hU, hKU, hUO, hYX⟩ := exists_cutoff_smooth hO hX
      (isCompact_Icc.image_of_continuousOn hx.cont)
      (by rintro _ ⟨t, ht, rfl⟩; exact hx.mem t ht)
    have hY1 : ContDiff ℝ 1 Y := hY.of_le (by simp)
    obtain ⟨K, hK⟩ := hY1.lipschitzWith_of_hasCompactSupport hYc (by simp)
    obtain ⟨B, hB⟩ := hYc.exists_bound_of_continuous hY.continuous
    obtain ⟨Φ, h0, hΦ⟩ := exists_flow (L := ⟨max B 0, le_max_right _ _⟩) hK
      fun x => (hB x).trans (le_max_left _ _)
    have hdiff := flow_differentiable hY1 hYc hK h0 hΦ hT
    -- the given flow is the flow of the field with compact support
    have hsolY : Sol Y U (fun t => Φ t x) T := by
      have hγ : EqOn (fun t => Φ t x) (fun t => F t x) (Icc 0 T) := by
        refine ODE_solution_unique (v := fun _ => Y) (fun _ => hK)
          (flow_continuous hΦ _).continuousOn (fun t _ => (hΦ _ t).hasDerivWithinAt) hx.cont
          (fun t ht => ?_) (by rw [h0, hx0])
        rw [hYX (hKU ⟨t, Ico_subset_Icc_self ht, rfl⟩)]; exact hx.deriv t ht
      exact ⟨(flow_continuous hΦ _).continuousOn, fun t ht => by
        have h := hγ ht
        simp only at h ⊢
        rw [h]; exact hKU ⟨t, ht, rfl⟩, fun t _ => (hΦ _ t).hasDerivWithinAt⟩
    have hFΦ : F T =ᶠ[𝓝 x] Φ T := by
      obtain ⟨ε, hε, hεU⟩ := (isCompact_Icc.image_of_continuousOn hsolY.cont).exists_thickening_subset_open
        hU (by rintro _ ⟨t, ht, rfl⟩; exact hsolY.mem t ht)
      have hE := Real.exp_pos (K * T)
      filter_upwards [hF, ball_mem_nhds x (show 0 < ε / Real.exp (K * T) by positivity)] with y hy hy'
      have h1 : ∀ t ∈ Icc 0 T, Φ t y ∈ U := fun t ht => by
        refine hεU (mem_thickening_iff.2 ⟨Φ t x, ⟨t, ht, rfl⟩, ?_⟩)
        refine (flow_dist hK h0 hΦ ht.1 y x).trans_lt ?_
        have h2 : dist y x < ε / Real.exp (K * T) := hy'
        rw [lt_div_iff₀ hE] at h2
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ dist_nonneg) h2
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 K.2)
      have h2 : Sol X O (fun t => Φ t y) T := ⟨(flow_continuous hΦ _).continuousOn,
        fun t ht => hUO (h1 t ht), fun t ht => by
          have := (hΦ y t).hasDerivWithinAt (s := Ici t)
          rwa [hYX (h1 t (Ico_subset_Icc_self ht))] at this⟩
      exact Sol.unique hO (hX.of_le (by simp)) hy.2 h2 (by rw [hy.1, h0]) ⟨hT, le_rfl⟩
    refine ContDiffAt.congr_of_eventuallyEq ?_ hFΦ
  · exact (contDiff_zero.2 hdiff.continuous).contDiffAt
  · have h1 : ∀ v, ContDiff ℝ n fun y => fderiv ℝ (Φ T) y v := fun v => by
      refine contDiff_iff_contDiffAt.2 fun y => ?_
      have h2 := ih (X := tangent Y) (O := univ) (T := T) (x := Sum.elim y v)
        (F := fun t w => Sum.elim (Φ t (pl w)) (fderiv ℝ (Φ t) (pl w) (pr w))) isOpen_univ
        (contDiff_tangent hY).contDiffOn hT (Eventually.of_forall fun w => ⟨?_, ?_⟩)
      · have h3 : ContDiffAt ℝ n (fun y : ι → ℝ => (Sum.elim y v : ι ⊕ ι → ℝ)) y :=
          contDiff_elim contDiffAt_id contDiffAt_const
        have h4 := (pr (ι := ι)).contDiff.contDiffAt.comp y (h2.comp y h3)
        refine h4.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        simp
      · have h4 : Φ 0 = id := funext h0
        ext i; rcases i with i | i <;> simp [h4, pl, pr]
      · exact sol_tangent hY1 hYc hK h0 hΦ _ _ T
    have h2 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (Φ T) :=
      contDiff_succ_iff_fderiv.2 ⟨hdiff, by simp, contDiff_clm_apply_iff.2 h1⟩
    exact_mod_cast h2.contDiffAt

/-- **Smooth dependence on the initial point.** Let `X` be a `C^∞` field on the open set `O` and `F` a map
such that, for all `y` near `x`, `t ↦ F t y` is a trajectory of `X` in `O` on `[0, T]` with origin `y`.
Then `y ↦ F T y` is `C^∞` at `x`. -/
theorem flow_contDiffAt {ι : Type} [Fintype ι] [DecidableEq ι] {X : (ι → ℝ) → (ι → ℝ)}
    {O : Set (ι → ℝ)} {T : ℝ} {F : ℝ → (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} (hO : IsOpen O)
    (hX : ContDiffOn ℝ ∞ X O) (hT : 0 ≤ T)
    (hF : ∀ᶠ y in 𝓝 x, F 0 y = y ∧ Sol X O (fun t => F t y) T) : ContDiffAt ℝ ∞ (F T) x :=
  contDiffAt_infty.2 fun n => flow_contDiffAt_nat n hO hX hT hF

lemma scomp_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {g' : E} {a s : ℝ}
    (hg : HasDerivWithinAt g g' (Ici (s * a)) (s * a))
    (h : HasDerivWithinAt (fun s : ℝ => s * a) a (Ici s) s) (ha : 0 ≤ a) :
    HasDerivWithinAt (fun s => g (s * a)) (a • g') (Ici s) s :=
  HasDerivWithinAt.scomp (h := fun s : ℝ => s * a) s hg h
    fun _ hr => mul_le_mul_of_nonneg_right hr ha

/-- **Smooth dependence on the time and the initial point.** With the same hypotheses, `(t, y) ↦ F t y` is
`C^∞` at `(t, x)` for `0 < t < T`. -/
theorem flow_joint_contDiffAt {ι : Type} [Fintype ι] [DecidableEq ι] {X : (ι → ℝ) → (ι → ℝ)}
    {O : Set (ι → ℝ)} {T : ℝ} {F : ℝ → (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} (hO : IsOpen O)
    (hX : ContDiffOn ℝ ∞ X O) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hF : ∀ᶠ y in 𝓝 x, F 0 y = y ∧ Sol X O (fun t => F t y) T) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (ι → ℝ) => F p.1 p.2) (t, x) := by
  -- the coordinates `(τ, y)` on `Option ι → ℝ`
  let π : (Option ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (some i)
  let θ : (Option ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) none
  let j : ℝ → (ι → ℝ) → (Option ι → ℝ) := fun τ y o => o.elim τ y
  have hj : ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : F' → ℝ} {g : F' → (ι → ℝ)}
      {z : F'}, ContDiffAt ℝ ∞ f z → ContDiffAt ℝ ∞ g z → ContDiffAt ℝ ∞ (fun y => j (f y) (g y)) z := by
    intro F' _ _ f g z hf hg
    refine contDiffAt_pi.2 fun i => ?_
    rcases i with _ | i
    · exact hf
    · exact contDiffAt_pi.1 hg i
  have hπj : ∀ τ y, π (j τ y) = y := fun τ y => rfl
  have hθj : ∀ τ y, θ (j τ y) = τ := fun τ y => rfl
  have key := flow_contDiffAt (X := fun w => j 0 (θ w • X (π w))) (O := π ⁻¹' O) (T := 1)
    (F := fun s w => j (θ w) (F (s * θ w) (π w))) (x := j t x) (hO.preimage π.continuous) ?_ zero_le_one ?_
  · have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × (ι → ℝ) => j p.1 p.2) (t, x) := hj contDiffAt_fst contDiffAt_snd
    have h2 := π.contDiff.contDiffAt.comp (t, x) (key.comp (t, x) h1)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    show F p.1 p.2 = F (1 * p.1) p.2
    rw [one_mul]
  · intro w hw
    have h1 : ContDiffAt ℝ ∞ (fun w => X (π w)) w :=
      (hX.contDiffAt (hO.mem_nhds hw)).comp w π.contDiff.contDiffAt
    exact (hj contDiffAt_const (θ.contDiff.contDiffAt.smul h1)).contDiffWithinAt
  · have h1 : ∀ᶠ w : Option ι → ℝ in 𝓝 (j t x), θ w ∈ Ioo 0 T :=
      (θ.continuous.tendsto _).eventually (isOpen_Ioo.mem_nhds ht)
    have h2 := (π.continuous.tendsto (j t x)).eventually hF
    filter_upwards [h1, h2] with w hw ⟨hw0, hws⟩
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s * θ w ∈ Icc 0 T := fun s hs =>
      ⟨mul_nonneg hs.1 hw.1.le, (mul_le_of_le_one_left hw.1.le hs.2).trans hw.2.le⟩
    refine ⟨?_, ?_, fun s hs => hws.mem _ (hmem s hs), fun s hs => ?_⟩
    · funext i
      rcases i with _ | i
      · rfl
      · show F (0 * θ w) (π w) i = w (some i)
        rw [zero_mul, hw0]; rfl
    · refine continuousOn_pi.2 fun i => ?_
      rcases i with _ | i
      · exact continuousOn_const
      · exact (continuous_apply i).comp_continuousOn
          (hws.cont.comp (by fun_prop) hmem)
    · have h3 := hws.deriv (s * θ w) ⟨(hmem s ⟨hs.1, hs.2.le⟩).1,
        (mul_le_of_le_one_left hw.1.le hs.2.le).trans_lt hw.2⟩
      have h4 : HasDerivWithinAt (fun s : ℝ => s * θ w) (θ w) (Ici s) s := by
        simpa using (hasDerivWithinAt_id s (Ici s)).mul_const (θ w)
      have h5 := scomp_right h3 h4 hw.1.le
      refine hasDerivWithinAt_pi.2 fun i => ?_
      rcases i with _ | i
      · exact hasDerivWithinAt_const _ _ _
      · exact hasDerivWithinAt_pi.1 h5 i

end SmoothFlow
