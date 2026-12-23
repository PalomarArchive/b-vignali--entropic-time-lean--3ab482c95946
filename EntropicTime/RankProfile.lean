module

public import Mathlib
public import EntropicTime.RankBoost

/-!
# Profiles, test functions and the tilted current

* `exists_profile`: every labeling of a sample is followed, up to a time shift `s`, by a
  competitor of class `C¹`: the largest label in the past of a point, regularized by convolution.
* `exists_tests`: a uniform deviation of the labels is detected by finitely many test functions.
* `exists_test_field`: a test function is the divergence of a continuous field (primitive in time).
* `tilted_bound`, `flux_tilted_le`: the current `ρ A(du)` tilted by a small multiple of a field.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace EntropicTime.RankLimit

/-! ### The profile of a labeling -/

section Profile
variable {d : ℕ}

lemma profile_shift_add (k k' : Fin d → ℤ) : shift (k + k') = shift k + shift k' := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [shift]

/-- `x` precedes `w` in the space with toric sections. -/
def profileReach (x w : Pt d) : Prop := ∃ k : Fin d → ℤ, CausalLE x (w + shift k)

lemma profileReach_mono {x w w' : Pt d} (h : profileReach x w) (hw : CausalLE w w') :
    profileReach x w' := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, Leaves.causalLE_trans hk ?_⟩
  rwa [CausalLE, add_sub_add_right_eq_sub]

lemma profileReach_shift (x w : Pt d) (k : Fin d → ℤ) :
    profileReach x (w + shift k) ↔ profileReach x w := by
  constructor
  · rintro ⟨k', h⟩
    exact ⟨k + k', by rwa [profile_shift_add, ← add_assoc]⟩
  · rintro ⟨k', h⟩
    refine ⟨-k + k', ?_⟩
    rwa [add_assoc, ← profile_shift_add, add_neg_cancel_left]

lemma measurableSet_profileReach (x : Pt d) : MeasurableSet {w | profileReach x w} := by
  have h : {w | profileReach x w} = ⋃ k : Fin d → ℤ, {w | CausalLE x (w + shift k)} := by
    ext w; simp [profileReach]
  rw [h]
  refine MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_
  have h1 : Continuous fun w : Pt d => split (w + shift k - x) := by unfold split; fun_prop
  exact isClosed_le (continuous_snd.comp h1).norm (continuous_fst.comp h1)

open Classical in
/-- The largest label among the points that precede `w`, and `0` if there is none. -/
noncomputable def profileRaw {N : ℕ} (x : Fin N → Pt d) (l : Fin N → ℝ) (w : Pt d) : ℝ :=
  ⨆ i, if profileReach (x i) w then l i else 0

variable {N : ℕ} {x : Fin N → Pt d} {l : Fin N → ℝ}

lemma measurable_profileRaw : Measurable (profileRaw x l) := by
  classical
  exact Measurable.iSup fun i => Measurable.ite (measurableSet_profileReach _) measurable_const
    measurable_const

lemma profileRaw_mem (hl : ∀ i, l i ∈ Icc (0 : ℝ) 1) (w : Pt d) :
    profileRaw x l w ∈ Icc (0 : ℝ) 1 := by
  classical
  refine ⟨Real.iSup_nonneg fun i => ?_, Real.iSup_le (fun i => ?_) zero_le_one⟩ <;> split_ifs
  exacts [(hl i).1, le_rfl, (hl i).2, zero_le_one]

lemma le_profileRaw {i : Fin N} {w : Pt d} (h : profileReach (x i) w) : l i ≤ profileRaw x l w := by
  classical
  have := le_ciSup (f := fun i => if profileReach (x i) w then l i else 0)
    (finite_range _).bddAbove i
  simp only [h, ite_true] at this
  exact this

lemma profileRaw_le {w : Pt d} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, profileReach (x i) w → l i ≤ c) :
    profileRaw x l w ≤ c := by
  classical
  refine Real.iSup_le (fun i => ?_) hc
  split_ifs with hi
  exacts [h i hi, hc]

lemma profileRaw_mono (hl : ∀ i, l i ∈ Icc (0 : ℝ) 1) {w w' : Pt d} (h : CausalLE w w') :
    profileRaw x l w ≤ profileRaw x l w' :=
  profileRaw_le (profileRaw_mem hl w').1 fun _ hi => le_profileRaw (profileReach_mono hi h)

lemma profileRaw_shift (w : Pt d) (k : Fin d → ℤ) :
    profileRaw x l (w + shift k) = profileRaw x l w := by
  classical
  exact congrArg iSup (funext fun i => if_congr (profileReach_shift _ _ _) rfl rfl)

/-- A vector close to a vector of the time axis is causal. -/
lemma profile_causal_near {t : Pt d} {s r : ℝ} (ht : ‖t‖ ≤ r) (hr : (d + 2) * r ≤ s) :
    Causal (split (Pi.single 0 s + t)) := by
  have h1 : split (Pi.single 0 s + t) = (s + t 0, (split t).2) := by
    ext <;> simp [split]
  rw [h1, Causal]
  have h2 := boost_split_norm_le t
  have h3 : |t 0| ≤ r := (norm_le_pi_norm t 0).trans ht
  have h4 : ((d : ℝ) + 1) * ‖t‖ ≤ (d + 1) * r := mul_le_mul_of_nonneg_left ht (by positivity)
  simp only []
  linarith [neg_le_of_abs_le h3]

set_option linter.unusedVariables false in
/-- Every labeling is followed by a competitor. -/
theorem exists_profile {N : ℕ} {x : Fin N → Pt d} (hx : ∀ i, x i ∈ box d) {l : Fin N → ℝ}
    (hl : l ∈ labelings (rel (torusR d) x) 0 1) {s : ℝ} (hs : 0 < s) :
    ∃ σ, IsCompetitor σ ∧ Follows s x l σ := by
  obtain ⟨hiso, hl0, hl1⟩ := hl
  have hl' : ∀ i, l i ∈ Icc (0 : ℝ) 1 := fun i => ⟨hl0 i, hl1 i⟩
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set r := s / (d + 2) with hr
  have hr0 : 0 < r := by positivity
  have hrs : (d + 2) * r = s := by rw [hr]; field_simp
  let f : ContDiffBump (0 : Pt d) := ⟨r / 2, r, by positivity, by linarith⟩
  let χ : Pt d → ℝ := f.normed volume
  let τ := profileRaw x l
  have hτ : ∀ w, τ w ∈ Icc (0 : ℝ) 1 := profileRaw_mem hl'
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => f.nonneg_normed t
  have hχi : Integrable χ := f.integrable_normed
  have hχ1 : ∫ t, χ t = 1 := f.integral_normed
  have hχs : ∀ t, χ t ≠ 0 → ‖t‖ < r := fun t ht => by
    have h1 : t ∈ Function.support (f.normed volume) := ht
    rw [f.support_normed_eq] at h1
    simpa using h1
  have hi : ∀ z, Integrable fun t => χ t * τ (z - t) := fun z => by
    refine hχi.mul_bdd (c := 1)
      ((measurable_profileRaw.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hτ _).1]
    exact (hτ _).2
  let σ : Pt d → ℝ := fun z => ∫ t, χ t * τ (z - t)
  have hge : ∀ z c, (∀ t, ‖t‖ < r → c ≤ τ (z - t)) → c ≤ σ z := fun z c h => by
    have h1 : ∫ t, χ t * c = c := by rw [integral_mul_const, hχ1, one_mul]
    rw [← h1]
    refine integral_mono (hχi.mul_const c) (hi z) fun t => ?_
    by_cases h2 : χ t = 0
    · simp [h2]
    · exact mul_le_mul_of_nonneg_left (h t (hχs t h2)) (hχ0 t)
  have hle : ∀ z c, (∀ t, ‖t‖ < r → τ (z - t) ≤ c) → σ z ≤ c := fun z c h => by
    have h1 : ∫ t, χ t * c = c := by rw [integral_mul_const, hχ1, one_mul]
    rw [← h1]
    refine integral_mono (hi z) (hχi.mul_const c) fun t => ?_
    by_cases h2 : χ t = 0
    · simp [h2]
    · exact mul_le_mul_of_nonneg_left (h t (hχs t h2)) (hχ0 t)
  have hloc : LocallyIntegrable τ := by
    refine (locallyIntegrable_const (1 : ℝ)).mono
      measurable_profileRaw.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hτ _).1, norm_one]
    exact (hτ _).2
  have hsm : ContDiff ℝ 1 σ :=
    f.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      f.contDiff_normed hloc
  refine ⟨σ, ⟨hsm.contDiffOn, fun z _ k => ?_, fun z _ => ⟨hge z 0 fun t _ => (hτ _).1,
    hle z 1 fun t _ => (hτ _).2⟩, fun z _ z' _ hzz => ?_⟩, fun i => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [τ]
    rw [add_sub_right_comm, profileRaw_shift]
  · refine integral_mono (hi z) (hi z') fun t => mul_le_mul_of_nonneg_left ?_ (hχ0 t)
    exact profileRaw_mono hl' (by rwa [CausalLE, sub_sub_sub_cancel_right])
  · refine hge _ _ fun t ht => le_profileRaw ⟨0, ?_⟩
    have h1 : x i + Pi.single 0 s - t + shift 0 - x i = Pi.single 0 s + -t := by
      have : shift (0 : Fin d → ℤ) = 0 := by
        funext j; refine Fin.cases ?_ (fun m => ?_) j <;> simp [shift]
      rw [this]; abel
    rw [CausalLE, h1]
    exact profile_causal_near (by rw [norm_neg]; exact ht.le) hrs.le
  · refine hle _ _ fun t ht => profileRaw_le (hl' i).1 fun j hj => hiso j i ?_
    have h1 : CausalLE (x i - Pi.single 0 s - t) (x i) := by
      have : x i - (x i - Pi.single 0 s - t) = Pi.single 0 s + t := by abel
      rw [CausalLE, this]
      exact profile_causal_near ht.le hrs.le
    obtain ⟨k, hk⟩ := hj
    refine ⟨profileReach_mono ⟨k, hk⟩ h1, ?_⟩
    rintro ⟨k', hk'⟩
    have h2 := hk.fst_nonneg
    have h3 := hk'.fst_nonneg
    have h4 : |t 0| ≤ ‖t‖ := norm_le_pi_norm t 0
    have h5 : r ≤ s := by nlinarith
    simp only [split, shift, Pi.sub_apply, Pi.add_apply, Fin.cons_zero, Pi.single_eq_same] at h2 h3
    linarith [neg_le_of_abs_le h4]

end Profile
/-! ### Test functions -/

section Tests
variable {d : ℕ} {ρ u : Pt d → ℝ}

/-- A nonnegative continuous function which is positive at a point of the box has a positive
integral on the box. -/
lemma profile_integral_pos {g : Pt d → ℝ} (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z) {c : Pt d}
    (hc : c ∈ box d) (hgc : 0 < g c) : 0 < ∫ z in box d, g z := by
  have hconv : Convex ℝ (box d) := convex_Icc _ _
  have hint : (interior (box d)).Nonempty := by
    refine ⟨fun _ => 1 / 2, ?_⟩
    rw [mem_interior_iff_mem_nhds, box, ← pi_univ_Icc]
    refine set_pi_mem_nhds finite_univ fun i _ => Icc_mem_nhds ?_ ?_ <;>
      simp only [Pi.zero_apply, Pi.one_apply] <;> norm_num
  have hcl : c ∈ closure (interior (box d)) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]; exact subset_closure hc
  have ho : IsOpen {z | 0 < g z} := isOpen_lt continuous_const hg
  have hne : ({z | 0 < g z} ∩ interior (box d)).Nonempty := mem_closure_iff.1 hcl _ ho hgc
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hg0)
    (hg.continuousOn.integrableOn_compact isCompact_box)]
  refine ((ho.inter isOpen_interior).measure_pos volume hne).trans_le (measure_mono ?_)
  exact fun z hz => ⟨(show 0 < g z from hz.1).ne', interior_subset hz.2⟩

/-- What a test function `g` does for the point `x'`: on its support, the points `z` are later than
`x'` (earlier if `T = -1`), even after a time shift `s`, and `u z` is close to `u x'`. -/
def profileGood (u : Pt d → ℝ) (T η s₁ : ℝ) (g : Pt d → ℝ) (x' : Pt d) : Prop :=
  ∀ s ∈ Ioo 0 s₁, ∀ z ∈ box d, g z ≠ 0 → x' 0 + T * s ∈ Icc (0 : ℝ) 1 ∧
    Causal (split (T • (z - (x' + Pi.single 0 (T * s))))) ∧ T * (u z - u x') ≤ η

lemma profile_local (hu : ContinuousOn u (slab d)) {T : ℝ} (hT : T = 1 ∨ T = -1) {x : Pt d}
    (hx : x ∈ box d) {r₀ η : ℝ} (hr₀ : 0 < r₀) (hxr : x 0 + T * r₀ ∈ Icc (0 : ℝ) 1) (hη : 0 < η) :
    ∃ (g : Pt d → ℝ) (s₁ : ℝ), Continuous g ∧ (∀ z, 0 ≤ g z) ∧ 0 < ∫ z in box d, g z ∧ 0 < s₁ ∧
      ∃ U ∈ 𝓝 x, ∀ x' ∈ U ∩ box d, profileGood u T η s₁ g x' := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hTT : T * T = 1 := by rcases hT with rfl | rfl <;> norm_num
  have hTa : |T| = 1 := by rcases hT with rfl | rfl <;> simp
  obtain ⟨e₁, he₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hu x (box_subset_slab hx)) (η / 4)
    (by positivity)
  set r := min r₀ (e₁ / 2) with hr
  have hr0 : 0 < r := by positivity
  set c : Pt d := x + Pi.single 0 (T * r) with hc
  have hc0 : c 0 = x 0 + T * r := by simp [hc]
  have hr1 : x 0 + T * r ∈ Icc (0 : ℝ) 1 := by
    have h2 : r ≤ r₀ := min_le_left _ _
    have h3 := hx.1 0
    have h4 := hx.2 0
    simp only [Pi.zero_apply, Pi.one_apply] at h3 h4
    rcases hT with rfl | rfl <;> constructor <;> linarith [hxr.1, hxr.2]
  have hcbox : c ∈ box d := by
    constructor <;> intro i <;> refine Fin.cases ?_ (fun j => ?_) i
    · rw [hc0]; exact hr1.1
    · simpa [hc] using hx.1 j.succ
    · rw [hc0]; exact hr1.2
    · simpa [hc] using hx.2 j.succ
  have hcx : dist c x < e₁ := by
    rw [hc, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, norm_mul, Real.norm_eq_abs, hTa,
      one_mul, Real.norm_eq_abs, abs_of_pos hr0]
    exact (min_le_right _ _).trans_lt (by linarith)
  have huc := h1 (box_subset_slab hcbox) hcx
  obtain ⟨e₂, he₂, h2⟩ := Metric.continuousWithinAt_iff.1 (hu c (box_subset_slab hcbox)) (η / 4)
    (by positivity)
  set κ := r / (2 * d + 5) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκr : (2 * d + 5) * κ = r := by rw [hκ]; field_simp
  let f : ContDiffBump c := ⟨min κ e₂ / 2, min κ e₂, by positivity, by
    have : 0 < min κ e₂ := by positivity
    linarith⟩
  have hf0 : ∀ z, 0 ≤ f z := fun z => f.nonneg
  have hfc : 0 < f c := f.pos_of_mem_ball (Metric.mem_ball_self f.rOut_pos)
  refine ⟨f, κ, f.continuous, hf0, profile_integral_pos f.continuous hf0 hcbox hfc, hκ0,
    Metric.ball x (min κ e₁), Metric.ball_mem_nhds _ (by positivity), ?_⟩
  rintro x' ⟨hx'1, hx'⟩ s hs z hz hfz
  have hzc : dist z c < min κ e₂ := by
    have : z ∈ Function.support f := hfz
    rw [f.support_eq] at this
    exact this
  have hx'2 : dist x' x < min κ e₁ := hx'1
  have hux' := h1 (box_subset_slab hx') (hx'2.trans_le (min_le_right _ _))
  have huz := h2 (box_subset_slab hz) (hzc.trans_le (min_le_right _ _))
  have hκ5 : 5 * κ ≤ r := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h3 : |x' 0 - x 0| < κ :=
      ((dist_le_pi_dist x' x 0).trans_lt hx'2).trans_le (min_le_left _ _)
    have h4 := hx'.1 0
    have h5 := hx'.2 0
    simp only [Pi.zero_apply, Pi.one_apply] at h4 h5
    have h6 := abs_lt.1 h3
    rcases hT with rfl | rfl <;> constructor <;> linarith [hr1.1, hr1.2, hs.1, hs.2]
  · have h3 : T • (z - (x' + Pi.single 0 (T * s))) =
        Pi.single 0 (r - s) + T • ((z - c) + (x - x')) := by
      have h4 : (Pi.single 0 (r - s) : Pt d) =
          T • (Pi.single 0 (T * r) - Pi.single 0 (T * s) : Pt d) := by
        rw [← Pi.single_sub, ← Pi.single_smul, smul_eq_mul, ← mul_sub, ← mul_assoc, hTT, one_mul]
      rw [h4, hc]
      module
    rw [h3]
    refine profile_causal_near (r := 2 * κ) ?_ ?_
    · rw [norm_smul, Real.norm_eq_abs, hTa, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm x x']
      linarith [hzc.trans_le (min_le_left _ _), hx'2.trans_le (min_le_left _ _)]
    · nlinarith [hs.2]
  · rw [Real.dist_eq] at huc hux' huz
    have h3 := abs_lt.1 huc
    have h4 := abs_lt.1 hux'
    have h5 := abs_lt.1 huz
    rcases hT with rfl | rfl <;> linarith

lemma profile_tests_compact (hu : ContinuousOn u (slab d)) {T : ℝ} (hT : T = 1 ∨ T = -1)
    {S : Set (Pt d)} (hS : IsCompact S) (hSb : S ⊆ box d) {η : ℝ} (hη : 0 < η)
    (hr : ∀ x ∈ S, ∃ r₀ > 0, x 0 + T * r₀ ∈ Icc (0 : ℝ) 1) :
    ∃ (F : Finset (Pt d → ℝ)) (a s₁ : ℝ), 0 < a ∧ 0 < s₁ ∧
      (∀ g ∈ F, Continuous g ∧ ∀ z, 0 ≤ g z) ∧
      ∀ x' ∈ S, ∃ g ∈ F, a ≤ ∫ z in box d, g z ∧ profileGood u T η s₁ g x' := by
  classical
  refine hS.induction_on (p := fun S' => ∃ (F : Finset (Pt d → ℝ)) (a s₁ : ℝ), 0 < a ∧ 0 < s₁ ∧
      (∀ g ∈ F, Continuous g ∧ ∀ z, 0 ≤ g z) ∧
      ∀ x' ∈ S', ∃ g ∈ F, a ≤ ∫ z in box d, g z ∧ profileGood u T η s₁ g x') ?_ ?_ ?_ ?_
  · exact ⟨∅, 1, 1, one_pos, one_pos, by simp, by simp⟩
  · rintro S₁ S₂ h ⟨F, a, s₁, ha, hs, hF, h1⟩
    exact ⟨F, a, s₁, ha, hs, hF, fun x hx => h1 x (h hx)⟩
  · rintro S₁ S₂ ⟨F, a, s₁, ha, hs, hF, h1⟩ ⟨F', a', s₁', ha', hs', hF', h1'⟩
    refine ⟨F ∪ F', min a a', min s₁ s₁', by positivity, by positivity, fun g hg => ?_, ?_⟩
    · rcases Finset.mem_union.1 hg with h | h
      exacts [hF g h, hF' g h]
    · rintro x (hx | hx)
      · obtain ⟨g, hg, h2, h3⟩ := h1 x hx
        exact ⟨g, Finset.mem_union_left _ hg, (min_le_left _ _).trans h2,
          fun s hs => h3 s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩⟩
      · obtain ⟨g, hg, h2, h3⟩ := h1' x hx
        exact ⟨g, Finset.mem_union_right _ hg, (min_le_right _ _).trans h2,
          fun s hs => h3 s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩⟩
  · intro x hx
    obtain ⟨r₀, hr₀, hxr⟩ := hr x hx
    obtain ⟨g, s₁, hg, hg0, hgi, hs₁, U, hU, h⟩ := profile_local hu hT (hSb hx) hr₀ hxr hη
    refine ⟨U ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin, {g},
      ∫ z in box d, g z, s₁, hgi, hs₁, ?_, fun x' hx' => ?_⟩
    · intro g' hg'
      rw [Finset.mem_singleton.1 hg']
      exact ⟨hg, hg0⟩
    · exact ⟨g, Finset.mem_singleton_self g, le_rfl, h x' ⟨hx'.1, hSb hx'.2⟩⟩

/-- If the label at `x'` exceeds `u x'` by `δ`, in the direction `T`, then so does the competitor on
the support of the test function, up to `δ / 2`. -/
lemma profile_test_lower (hu : ContinuousOn u (slab d)) {T δ a s₁ : ℝ} (hδ : 0 < δ) {g : Pt d → ℝ}
    (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z) (ha : a ≤ ∫ z in box d, g z) {x' : Pt d}
    (hgood : profileGood u T (δ / 2) s₁ g x') {s : ℝ} (hs : s ∈ Ioo 0 s₁) {σ : Pt d → ℝ}
    (hσ : IsCompetitor σ)
    (h : ∀ z ∈ box d, g z ≠ 0 → δ + T * u x' ≤ T * σ z) :
    δ / 2 * a ≤ T * ∫ z in box d, (σ z - u z) * g z := by
  have hi : IntegrableOn (fun z => (σ z - u z) * g z) (box d) :=
    (((hσ.smooth.continuousOn.sub hu).mono box_subset_slab).mul
      hg.continuousOn).integrableOn_compact isCompact_box
  rw [← integral_const_mul]
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((hg.continuousOn.integrableOn_compact isCompact_box).const_mul _)
    (hi.const_mul _) measurableSet_box fun z hz => ?_
  by_cases hgz : g z = 0
  · simp [hgz]
  · obtain ⟨-, -, h1⟩ := hgood s hs z hz hgz
    have h2 := h z hz hgz
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (hg0 z)

lemma profile_neg_shift (y z : Pt d) (s : ℝ) :
    (-1 : ℝ) • (z - (y + Pi.single 0 (-1 * s))) = y - Pi.single 0 s - z := by
  rw [neg_one_mul, Pi.single_neg, neg_one_smul]
  abel

/-- An excess of the label at `x i` passes to the competitor. -/
lemma profile_excess {N : ℕ} {x : Fin N → Pt d} {l : Fin N → ℝ} {i : Fin N} {δ s s₁ η : ℝ}
    {g σ : Pt d → ℝ} (h3 : profileGood u 1 η s₁ g (x i)) (hs : s ∈ Ioo 0 s₁) (hσ : IsCompetitor σ)
    (hf : Follows s x l σ) (hi : δ < l i - u (x i)) (z : Pt d) (hz : z ∈ box d) (hgz : g z ≠ 0) :
    δ + 1 * u (x i) ≤ 1 * σ z := by
  obtain ⟨h5, h6, -⟩ := h3 s hs z hz hgz
  rw [one_mul] at h5
  rw [one_mul, one_smul] at h6
  have h8 : x i + Pi.single 0 s ∈ slab d := by
    change (x i + Pi.single 0 s : Pt d) 0 ∈ Icc (0 : ℝ) 1
    rwa [Pi.add_apply, Pi.single_eq_same]
  have h7 := hσ.isotone _ h8 z (box_subset_slab hz) h6
  linarith [(hf i).1 h5.2]

/-- A defect of the label at `x i` passes to the competitor. -/
lemma profile_defect {N : ℕ} {x : Fin N → Pt d} {l : Fin N → ℝ} {i : Fin N} {δ s s₁ η : ℝ}
    {g σ : Pt d → ℝ} (h3 : profileGood u (-1) η s₁ g (x i)) (hs : s ∈ Ioo 0 s₁)
    (hσ : IsCompetitor σ) (hf : Follows s x l σ) (hi : δ < -(l i - u (x i))) (z : Pt d)
    (hz : z ∈ box d) (hgz : g z ≠ 0) : δ + -1 * u (x i) ≤ -1 * σ z := by
  obtain ⟨h5, h6, -⟩ := h3 s hs z hz hgz
  rw [profile_neg_shift] at h6
  rw [neg_one_mul, ← sub_eq_add_neg] at h5
  have h8 : x i - Pi.single 0 s ∈ slab d := by
    change (x i - Pi.single 0 s : Pt d) 0 ∈ Icc (0 : ℝ) 1
    rwa [Pi.sub_apply, Pi.single_eq_same]
  have h7 := hσ.isotone z (box_subset_slab hz) _ h8 h6
  linarith [(hf i).2 (by linarith [h5.1])]

/-- **From uniform to weak deviations.** Finitely many test functions, chosen before `s`. The sign
`false` tests an excess of the labels, `true` a defect. -/
theorem exists_tests (hu : IsTemporalSolution ρ u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset (Pt d → ℝ)) (a s₁ : ℝ), 0 < a ∧ 0 < s₁ ∧
      (∀ g ∈ F, Continuous g ∧ ∀ z, 0 ≤ g z) ∧
      ∀ (N : ℕ) (x : Fin N → Pt d) (_ : ∀ i, x i ∈ box d) (l : Fin N → ℝ)
        (_ : ∀ i, l i ∈ Icc (0 : ℝ) 1),
        (∃ i, δ < |l i - u (x i)|) → ∃ g ∈ F, ∃ b : Bool, ∀ s ∈ Ioo 0 s₁, ∀ σ, IsCompetitor σ →
          Follows s x l σ → a ≤ (if b then -1 else 1) * ∫ z in box d, (σ z - u z) * g z := by
  classical
  have huc := hu.smooth.continuousOn
  have hub := huc.mono (box_subset_slab (d := d))
  have hc₁ : IsCompact (box d ∩ u ⁻¹' Iic (1 - δ)) :=
    isCompact_box.of_isClosed_subset (hub.preimage_isClosed_of_isClosed isCompact_box.isClosed
      isClosed_Iic) inter_subset_left
  have hc₂ : IsCompact (box d ∩ u ⁻¹' Ici δ) :=
    isCompact_box.of_isClosed_subset (hub.preimage_isClosed_of_isClosed isCompact_box.isClosed
      isClosed_Ici) inter_subset_left
  obtain ⟨F, a, s₁, ha, hs₁, hF, h1⟩ := profile_tests_compact huc (Or.inl rfl) hc₁
    inter_subset_left (half_pos hδ) (by
      rintro x ⟨hx, hxu⟩
      have h2 : x 0 ≠ 1 := fun h => by
        have h3 : u x ≤ 1 - δ := hxu
        rw [hu.top x h] at h3; linarith
      have h4 : x 0 < 1 := lt_of_le_of_ne (hx.2 0) h2
      have h5 : 0 ≤ x 0 := hx.1 0
      exact ⟨1 - x 0, sub_pos.2 h4, by constructor <;> linarith⟩)
  obtain ⟨F', a', s₁', ha', hs₁', hF', h1'⟩ := profile_tests_compact huc (Or.inr rfl) hc₂
    inter_subset_left (half_pos hδ) (by
      rintro x ⟨hx, hxu⟩
      have h2 : x 0 ≠ 0 := fun h => by
        have h3 : δ ≤ u x := hxu
        rw [hu.bottom x h] at h3; linarith
      have h4 : 0 < x 0 := lt_of_le_of_ne (hx.1 0) (Ne.symm h2)
      have h5 : x 0 ≤ 1 := hx.2 0
      exact ⟨x 0, h4, by constructor <;> linarith⟩)
  refine ⟨F ∪ F', δ / 2 * min a a', min s₁ s₁', by positivity, by positivity, fun g hg => ?_, ?_⟩
  · rcases Finset.mem_union.1 hg with h | h
    exacts [hF g h, hF' g h]
  rintro N x hx l hl ⟨i, hi⟩
  rcases lt_abs.1 hi with hi | hi
  · obtain ⟨g, hg, h2, h3⟩ := h1 (x i) ⟨hx i, by
      change u (x i) ≤ 1 - δ
      linarith [(hl i).2]⟩
    refine ⟨g, Finset.mem_union_left _ hg, false, fun s hs σ hσ hf => ?_⟩
    have hs' : s ∈ Ioo 0 s₁ := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have h4 := profile_test_lower huc hδ (hF g hg).1 (hF g hg).2
      ((min_le_left a a').trans h2) h3 hs' hσ (profile_excess h3 hs' hσ hf hi)
    simpa using h4
  · obtain ⟨g, hg, h2, h3⟩ := h1' (x i) ⟨hx i, by
      change δ ≤ u (x i)
      linarith [(hl i).1]⟩
    refine ⟨g, Finset.mem_union_right _ hg, true, fun s hs σ hσ hf => ?_⟩
    have hs' : s ∈ Ioo 0 s₁' := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have h4 := profile_test_lower huc hδ (hF' g hg).1 (hF' g hg).2
      ((min_le_right a a').trans h2) h3 hs' hσ (profile_defect h3 hs' hσ hf hi)
    simpa using h4

end Tests
/-! ### The tilted current -/

section Tilted
variable {d : ℕ} {ρ u : Pt d → ℝ}

/-- The tilted current `ρ A(du) + ε K`. -/
noncomputable def tilted (ρ u : Pt d → ℝ) (K : Pt d → ℝ × EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (z : Pt d) : ℝ × EuclideanSpace ℝ (Fin d) := A (grad u z) + (ε / ρ z) • K z

lemma profile_pair_add_right {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p Y Z : ℝ × V) : pair p (Y + Z) = pair p Y + pair p Z := by
  simp only [pair, Prod.fst_add, Prod.snd_add, inner_add_right]; ring

lemma profile_continuousOn_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P Y : Pt d → ℝ × V} {s : Set (Pt d)} (hP : ContinuousOn P s) (hY : ContinuousOn Y s) :
    ContinuousOn (fun z => pair (P z) (Y z)) s :=
  (hP.fst.mul hY.fst).add (hP.snd.inner hY.snd)

lemma profile_integrableOn {f : Pt d → ℝ} (hf : ContinuousOn f (box d)) :
    IntegrableOn f (box d) := hf.integrableOn_compact isCompact_box

/-- Second order bound for the entropy at a perturbed vector. -/
lemma profile_log_q_tilt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p W : ℝ × V}
    (hp : Timelike p) {ε B : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hB : ε * B ≤ 1 / 2)
    (h1 : 2 * |pair p W| + |q p * q W| ≤ B) :
    -(1 / 2 * Real.log (q (A p + ε • W))) ≤
      1 / 2 * Real.log (q p) - ε * pair p W + (B + B ^ 2) * ε ^ 2 := by
  have hq := hp.q_pos
  set P := pair p W with hP
  set R := q p * q W with hR
  set h := 2 * (ε * P) + ε ^ 2 * R with hh
  have e1 : q (A p + ε • W) = (q p)⁻¹ * (1 + h) := by
    have : mink (A p) W = (q p)⁻¹ * P := by
      simp only [hP, mink, A, sharp, pair, Prod.smul_fst, Prod.smul_snd, inner_smul_left,
        inner_neg_left, smul_eq_mul, conj_trivial]
      ring
    rw [q_add, q_A hp, mink_smul_right, this, q_smul, hh, hR]
    field_simp
    ring
  have hP1 := abs_nonneg P
  have hR1 := abs_nonneg R
  have hB0 : 0 ≤ B := by linarith
  have h2 : |h| ≤ ε * B := by
    calc |h| ≤ |2 * (ε * P)| + |ε ^ 2 * R| := abs_add_le _ _
      _ = ε * (2 * |P|) + ε * (ε * |R|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε, abs_of_pos (pow_pos hε 2),
            abs_of_pos (two_pos)]
          ring
      _ ≤ ε * (2 * |P|) + ε * |R| := by
          have := mul_le_of_le_one_left hR1 hε1
          have := mul_le_mul_of_nonneg_left this hε.le
          linarith
      _ ≤ ε * B := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left h1 hε.le
  have h3 : 1 / 2 ≤ 1 + h := by linarith [neg_le_of_abs_le h2]
  have h4 : h - 2 * h ^ 2 ≤ Real.log (1 + h) := by
    have h5 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + h by linarith)
    refine le_trans ?_ h5
    have h6 : (1 + h)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have h7 : 1 - (1 + h)⁻¹ = h - h ^ 2 * (1 + h)⁻¹ := by
      have : 1 + h ≠ 0 := by linarith
      field_simp; ring
    rw [h7]
    nlinarith [sq_nonneg h]
  have h8 : h ^ 2 ≤ (ε * B) ^ 2 := sq_le_sq' (by linarith [neg_le_of_abs_le h2])
    (le_trans (le_abs_self _) h2)
  rw [e1, Real.log_mul (inv_pos.2 hq).ne' (by linarith), Real.log_inv]
  have h9 : -(ε ^ 2 * R) ≤ ε ^ 2 * (2 * B) := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [neg_le_abs R]) (sq_nonneg ε)
  nlinarith

/-- **The tilted current** is timelike for small `ε`, and its dual entropy is that of `u` up to the
flux through `K` and a term of order two. -/
theorem tilted_bound (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    {K : Pt d → ℝ × EuclideanSpace ℝ (Fin d)} (hK : Continuous K) :
    ∃ ε₀ > 0, ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioo 0 ε₀, ContinuousOn (tilted ρ u K ε) (box d) ∧
      (∀ z ∈ box d, Timelike (tilted ρ u K ε z)) ∧
      dualEnergy ρ (tilted ρ u K ε) ≤ energy ρ u - ε * flux u K + C * ε ^ 2 := by
  have hρc := hρ.continuousOn.mono (box_subset_slab (d := d))
  have hρ0 : ∀ z ∈ box d, 0 < ρ z := fun z hz => hρ.pos z (box_subset_slab hz)
  have hgc := (continuousOn_grad hu.smooth).mono (box_subset_slab (d := d))
  have hAc := (continuousOn_A hu.smooth hu.timelike).mono (box_subset_slab (d := d))
  have ht : ∀ z ∈ box d, Timelike (grad u z) := fun z hz => hu.timelike z (box_subset_slab hz)
  let W : Pt d → ℝ × EuclideanSpace ℝ (Fin d) := fun z => (ρ z)⁻¹ • K z
  have hWc : ContinuousOn W (box d) := (hρc.inv₀ fun z hz => (hρ0 z hz).ne').smul hK.continuousOn
  have hT : ∀ ε z, tilted ρ u K ε z = A (grad u z) + ε • W z := fun ε z => by
    simp only [tilted, W, smul_smul, div_eq_mul_inv]
  have hpc : ContinuousOn (fun z => pair (grad u z) (W z)) (box d) :=
    profile_continuousOn_pair hgc hWc
  have h0box : (0 : Pt d) ∈ box d := left_mem_Icc.2 zero_le_one
  obtain ⟨B, hB⟩ := isCompact_box.exists_bound_of_continuousOn
    ((hpc.abs.const_mul 2).add ((continuous_q.comp_continuousOn hgc).mul
      (continuous_q.comp_continuousOn hWc)).abs)
  have hB' : ∀ z ∈ box d, 2 * |pair (grad u z) (W z)| + |q (grad u z) * q (W z)| ≤ B :=
    fun z hz => (le_abs_self _).trans (hB z hz)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0box)
  obtain ⟨L, hL⟩ := isCompact_box.exists_bound_of_continuousOn hWc
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 h0box)
  obtain ⟨z₀, hz₀, hmin⟩ := isCompact_box.exists_isMinOn ⟨0, h0box⟩
    ((continuous_fst.comp_continuousOn hAc).sub (continuous_snd.comp_continuousOn hAc).norm)
  set m := (A (grad u z₀)).1 - ‖(A (grad u z₀)).2‖ with hm
  have hm0 : 0 < m := sub_pos.2 (timelike_A (ht z₀ hz₀))
  refine ⟨min 1 (min (1 / (2 * B + 1)) (m / (2 * L + 1))), by positivity, B + B ^ 2 + 1,
    by positivity, fun ε hε => ?_⟩
  obtain ⟨hε0, hε'⟩ := hε
  have hε1 : ε < 1 := hε'.trans_le (min_le_left _ _)
  have hε2 : ε * (2 * B + 1) < 1 :=
    (lt_div_iff₀ (by positivity)).1 (hε'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hε3 : ε * (2 * L + 1) < m :=
    (lt_div_iff₀ (by positivity)).1 (hε'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hTc : ContinuousOn (tilted ρ u K ε) (box d) :=
    (hAc.add (hWc.const_smul ε)).congr fun z _ => hT ε z
  have hTt : ∀ z ∈ box d, Timelike (tilted ρ u K ε z) := fun z hz => by
    have h1 : m ≤ (A (grad u z)).1 - ‖(A (grad u z)).2‖ := hmin hz
    have h2 : |ε * (W z).1| ≤ ε * L := by
      rw [abs_mul, abs_of_pos hε0]
      exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hL z hz)) hε0.le
    have h3 : ‖ε • (W z).2‖ ≤ ε * L := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans (hL z hz)) hε0.le
    have h4 := norm_add_le (A (grad u z)).2 (ε • (W z).2)
    rw [hT, Timelike]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linarith [neg_le_of_abs_le h2]
  refine ⟨hTc, hTt, ?_⟩
  have hlρ : ContinuousOn (fun z => 1 / ((d : ℝ) + 1) * Real.log (ρ z)) (box d) :=
    (hρc.log fun z hz => (hρ0 z hz).ne').const_mul _
  have i1 : IntegrableOn (fun z => ρ z * (-(1 / 2 * Real.log (q (tilted ρ u K ε z))) -
      1 / (d + 1) * Real.log (ρ z))) (box d) :=
    profile_integrableOn (hρc.mul ((((continuous_q.comp_continuousOn hTc).log
      fun z hz => (hTt z hz).q_pos.ne').const_mul _).neg.sub hlρ))
  have i2 : IntegrableOn (fun z => ρ z * (1 / 2 * Real.log (q (grad u z)) -
      1 / (d + 1) * Real.log (ρ z))) (box d) :=
    profile_integrableOn (hρc.mul ((((continuous_q.comp_continuousOn hgc).log
      fun z hz => (ht z hz).q_pos.ne').const_mul _).sub hlρ))
  have i3 : IntegrableOn (fun z => pair (grad u z) (K z)) (box d) :=
    profile_integrableOn (profile_continuousOn_pair hgc hK.continuousOn)
  have i4 : IntegrableOn ρ (box d) := profile_integrableOn hρc
  have e : energy ρ u - ε * flux u K + (B + B ^ 2 + 1) * ε ^ 2 =
      ∫ z in box d, (ρ z * (1 / 2 * Real.log (q (grad u z)) - 1 / (d + 1) * Real.log (ρ z)) -
        ε * pair (grad u z) (K z) + (B + B ^ 2 + 1) * ε ^ 2 * ρ z) := by
    have h5 := integral_add (i2.sub (i3.const_mul ε)) (i4.const_mul ((B + B ^ 2 + 1) * ε ^ 2))
    have h6 := integral_sub i2 (i3.const_mul ε)
    simp only [Pi.sub_apply] at h5
    rw [h5, h6, integral_const_mul, integral_const_mul, hρ.integral_eq_one, mul_one]
    rfl
  rw [e, dualEnergy]
  refine setIntegral_mono_on i1 ((i2.sub (i3.const_mul ε)).add (i4.const_mul _))
    measurableSet_box fun z hz => ?_
  have h7 := profile_log_q_tilt (ht z hz) hε0 hε1.le (by linarith) (hB' z hz)
  rw [← hT] at h7
  have h8 : ρ z * pair (grad u z) (W z) = pair (grad u z) (K z) := by
    simp only [W, pair_smul_right]
    rw [← mul_assoc, mul_inv_cancel₀ (hρ0 z hz).ne', one_mul]
  have h9 := mul_le_mul_of_nonneg_left h7 (hρ0 z hz).le
  have h10 : 0 ≤ ρ z * ε ^ 2 := mul_nonneg (hρ0 z hz).le (sq_nonneg _)
  rw [← h8]
  nlinarith

/-- Flux of a competitor through the tilted current. -/
theorem flux_tilted_le (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    {K : Pt d → ℝ × EuclideanSpace ℝ (Fin d)} (hK : Continuous K) (ε : ℝ) {σ : Pt d → ℝ}
    (hσ : IsCompetitor σ) :
    flux σ (fun z => ρ z • tilted ρ u K ε z) ≤ 1 + ε * flux σ K := by
  have hgc := (continuousOn_grad hσ.smooth).mono (box_subset_slab (d := d))
  have hAc := (continuousOn_A hu.smooth hu.timelike).mono (box_subset_slab (d := d))
  have hρc := hρ.continuousOn.mono (box_subset_slab (d := d))
  have i1 : IntegrableOn (fun z => ρ z * pair (grad σ z) (A (grad u z))) (box d) :=
    profile_integrableOn (hρc.mul (profile_continuousOn_pair hgc hAc))
  have i2 : IntegrableOn (fun z => pair (grad σ z) (K z)) (box d) :=
    profile_integrableOn (profile_continuousOn_pair hgc hK.continuousOn)
  have h1 := flux_le hρ hu hσ
  rw [integral_current_self hρ hu.timelike] at h1
  simp only [fderivWithin_current] at h1
  have h2 : flux σ (fun z => ρ z • tilted ρ u K ε z) =
      ∫ z in box d, (ρ z * pair (grad σ z) (A (grad u z)) + ε * pair (grad σ z) (K z)) := by
    refine setIntegral_congr_fun measurableSet_box fun z hz => ?_
    have h3 := (hρ.pos z (box_subset_slab hz)).ne'
    simp only [tilted, pair_smul_right, profile_pair_add_right]
    field_simp
  rw [h2, integral_add i1 (i2.const_mul ε), integral_const_mul]
  exact add_le_add h1 le_rfl

end Tilted
/-! ### The field of a test function -/

section Field
variable {d : ℕ} {ρ u : Pt d → ℝ}

/-- Integration on the box, first along the time lines. -/
lemma profile_fubini {f : Pt d → ℝ} (hf : ContinuousOn f (box d)) :
    ∫ z in box d, f z = ∫ y in Icc (0 : Fin d → ℝ) 1, ∫ t in (0 : ℝ)..1, f (Fin.cons t y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have hes : ∀ p : ℝ × (Fin d → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
  have hpre : e.symm ⁻¹' box d = Icc (0 : ℝ) 1 ×ˢ Icc (0 : Fin d → ℝ) 1 := by
    ext p
    simp only [mem_preimage, hes, box, mem_Icc, mem_prod, Pi.le_def, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, Pi.one_apply]
    tauto
  have hi : IntegrableOn (fun p => f (e.symm p)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : Fin d → ℝ) 1) := by
    rw [← hpre]
    exact (he.symm.integrableOn_comp_preimage e.symm.measurableEmbedding).2
      (hf.integrableOn_compact isCompact_box)
  rw [← he.symm.setIntegral_preimage_emb e.symm.measurableEmbedding, hpre, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [integral_prod_symm _ hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hes]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- The derivative along a time line. -/
lemma profile_hasDerivAt_line {w : Pt d → ℝ} (hw : ContDiffOn ℝ 1 w (slab d)) (y : Fin d → ℝ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => w (Fin.cons t y)) (grad w (Fin.cons t y)).1 t := by
  have hz : (Fin.cons t y : Pt d) 0 ∈ Ioo (0 : ℝ) 1 := by simpa using ht
  have h1 : HasFDerivAt w (fderivWithin ℝ w (slab d) (Fin.cons t y)) (Fin.cons t y : Pt d) :=
    ((hw.differentiableOn one_ne_zero _ ⟨hz.1.le, hz.2.le⟩).hasFDerivWithinAt).hasFDerivAt
      (slab_mem_nhds hz)
  have h2 : HasDerivAt (fun t : ℝ => (Fin.cons t y : Pt d)) (Pi.single 0 1) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, Pi.single_eq_same]
      exact hasDerivAt_id' t
    · simpa using hasDerivAt_const t (y j)
  exact h1.comp_hasDerivAt t h2

/-- The primitive of `g` along the time lines, from the time `t₀`. -/
noncomputable def profilePrim (g : Pt d → ℝ) (t₀ : ℝ) (z : Pt d) : ℝ :=
  ∫ r in t₀..z 0, g (Function.update z 0 r)

lemma continuous_profilePrim {g : Pt d → ℝ} (hg : Continuous g) (t₀ : ℝ) :
    Continuous (profilePrim g t₀) := by
  have h : Continuous (Function.uncurry fun (z : Pt d) (r : ℝ) => g (Function.update z 0 r)) :=
    hg.comp (continuous_fst.update 0 continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h (continuous_apply 0)

lemma profilePrim_cons (g : Pt d → ℝ) (t₀ t : ℝ) (y : Fin d → ℝ) :
    profilePrim g t₀ (Fin.cons t y) = ∫ r in t₀..t, g (Fin.cons r y) := by
  simp [profilePrim, Fin.update_cons_zero]

/-- Integration by parts along the time lines. -/
lemma profile_parts {w g : Pt d → ℝ} (hw : ContDiffOn ℝ 1 w (slab d)) (hg : Continuous g) (T t₀ : ℝ)
    (h0 : ∀ y, 0 ≤ w (Fin.cons 0 y) * (T * profilePrim g t₀ (Fin.cons 0 y)))
    (h1 : ∀ y, w (Fin.cons 1 y) * (T * profilePrim g t₀ (Fin.cons 1 y)) ≤ 0) :
    ∫ z in box d, ((grad w z).1 * (T * profilePrim g t₀ z) + T * (w z * g z)) ≤ 0 := by
  have hk := (continuous_profilePrim hg t₀).const_mul T
  have hgw := (continuousOn_grad hw).fst
  have hF : ContinuousOn (fun z => (grad w z).1 * (T * profilePrim g t₀ z) + T * (w z * g z))
      (slab d) :=
    (hgw.mul hk.continuousOn).add ((hw.continuousOn.mul hg.continuousOn).const_mul T)
  rw [profile_fubini (hF.mono box_subset_slab)]
  refine integral_nonpos fun y => ?_
  have hcons : Continuous fun t : ℝ => (Fin.cons t y : Pt d) :=
    continuous_pi fun i => Fin.cases (by simpa using continuous_id')
      (fun j => by simpa using continuous_const) i
  have hmaps : MapsTo (fun t : ℝ => (Fin.cons t y : Pt d)) (Icc 0 1) (slab d) := fun t ht => by
    simpa [slab] using ht
  have hgy : Continuous fun r : ℝ => g (Fin.cons r y) := hg.comp hcons
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun t => w (Fin.cons t y) * (T * profilePrim g t₀ (Fin.cons t y)))
    (f' := fun t => (grad w (Fin.cons t y)).1 * (T * profilePrim g t₀ (Fin.cons t y)) +
      T * (w (Fin.cons t y) * g (Fin.cons t y)))
    ((hw.continuousOn.comp hcons.continuousOn hmaps).mul (hk.comp hcons).continuousOn)
    (fun t ht => by
      have h3 : HasDerivAt (fun t => T * profilePrim g t₀ (Fin.cons t y))
          (T * g (Fin.cons t y)) t := by
        simp only [profilePrim_cons]
        exact (intervalIntegral.integral_hasDerivAt_right (hgy.intervalIntegrable _ _)
          (hgy.stronglyMeasurableAtFilter _ _) hgy.continuousAt).const_mul T
      convert (profile_hasDerivAt_line hw y ht).mul h3 using 1
      ring)
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]
      exact hF.comp hcons.continuousOn hmaps))
  change ∫ t in (0 : ℝ)..1, _ ≤ 0
  rw [h2]
  linarith [h0 y, h1 y]

/-- A test function is the divergence of a field. -/
theorem exists_test_field (hu : IsTemporalSolution ρ u) {g : Pt d → ℝ} (hg : Continuous g)
    (hg0 : ∀ z, 0 ≤ g z) (b : Bool) : ∃ K : Pt d → ℝ × EuclideanSpace ℝ (Fin d), Continuous K ∧
      ∀ σ, IsCompetitor σ → flux σ K - flux u K ≤
        -((if b then -1 else 1) * ∫ z in box d, (σ z - u z) * g z) := by
  obtain ⟨T, t₀, hTb, hp0, hp1⟩ : ∃ T t₀ : ℝ, (if b then -1 else 1 : ℝ) = T ∧
      (∀ y, 0 ≤ T * profilePrim g t₀ (Fin.cons 0 y)) ∧
      ∀ y, 0 ≤ T * profilePrim g t₀ (Fin.cons 1 y) := by
    have h : ∀ y : Fin d → ℝ, 0 ≤ ∫ r in (0 : ℝ)..1, g (Fin.cons r y) := fun y =>
      intervalIntegral.integral_nonneg zero_le_one fun r _ => hg0 _
    cases b
    · refine ⟨1, 0, by simp, fun y => ?_, fun y => ?_⟩
      · simp [profilePrim_cons]
      · simpa [profilePrim_cons] using h y
    · refine ⟨-1, 1, by simp, fun y => ?_, fun y => ?_⟩
      · rw [profilePrim_cons, intervalIntegral.integral_symm, neg_one_mul, neg_neg]
        exact h y
      · simp [profilePrim_cons]
  rw [hTb]
  have hk := (continuous_profilePrim hg t₀).const_mul T
  refine ⟨fun z => (T * profilePrim g t₀ z, 0), hk.prodMk continuous_const, fun σ hσ => ?_⟩
  set w : Pt d → ℝ := fun z => σ z + (-1) * u z with hw
  have hws : ContDiffOn ℝ 1 w (slab d) := hσ.smooth.add (contDiffOn_const.mul hu.smooth)
  have hface : ∀ (t : ℝ) (y : Fin d → ℝ), (Fin.cons t y : Pt d) 0 = t := fun t y => rfl
  have key := profile_parts hws hg T t₀ (fun y => by
      refine mul_nonneg ?_ (hp0 y)
      have h1 := (hσ.mem_Icc (Fin.cons 0 y) (by simp [slab])).1
      simp only [hw, hu.bottom _ (hface 0 y)]
      linarith) (fun y => by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (hp1 y)
      have h1 := (hσ.mem_Icc (Fin.cons 1 y) (by simp [slab])).2
      simp only [hw, hu.top _ (hface 1 y)]
      linarith)
  have hflux : ∀ f, ContDiffOn ℝ 1 f (slab d) → IntegrableOn
      (fun z => (grad f z).1 * (T * profilePrim g t₀ z)) (box d) := fun f hf =>
    profile_integrableOn (((continuousOn_grad hf).fst.mono box_subset_slab).mul hk.continuousOn)
  have hpair : ∀ f : Pt d → ℝ, flux f (fun z => (T * profilePrim g t₀ z, 0)) =
      ∫ z in box d, (grad f z).1 * (T * profilePrim g t₀ z) := fun f => by
    simp only [flux, pair, inner_zero_right, add_zero]
  have hi : IntegrableOn (fun z => (σ z - u z) * g z) (box d) :=
    profile_integrableOn (((hσ.smooth.continuousOn.sub hu.smooth.continuousOn).mono
      box_subset_slab).mul hg.continuousOn)
  have h2 : ∫ z in box d, ((grad w z).1 * (T * profilePrim g t₀ z) + T * (w z * g z)) =
      (∫ z in box d, (grad σ z).1 * (T * profilePrim g t₀ z)) -
        (∫ z in box d, (grad u z).1 * (T * profilePrim g t₀ z)) +
        T * ∫ z in box d, (σ z - u z) * g z := by
    have h3 := integral_add ((hflux σ hσ.smooth).sub (hflux u hu.smooth)) (hi.const_mul T)
    have h4 := integral_sub (hflux σ hσ.smooth) (hflux u hu.smooth)
    simp only [Pi.sub_apply] at h3
    rw [← h4, ← integral_const_mul, ← h3]
    refine setIntegral_congr_fun measurableSet_box fun z hz => ?_
    simp only [hw, grad_add_smul hσ.smooth hu.smooth (-1) (box_subset_slab hz), Prod.fst_add,
      Prod.smul_fst, smul_eq_mul]
    ring
  rw [h2] at key
  rw [hpair, hpair]
  linarith

end Field
end EntropicTime.RankLimit
