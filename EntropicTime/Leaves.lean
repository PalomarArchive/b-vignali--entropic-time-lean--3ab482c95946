module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.Duality
public import EntropicTime.RanksNo

/-!
# The smoothed leaves of a random birth order converge to the leaves of the entropic time

Setting: the flat slab `[0, 1] × ℝ ^ d / ℤ ^ d`, a density `ρ` and a temporal solution `u` of
`div (ρ A(du)) = 0`; by `slab_calibration`, `u` is the entropic time of `ρ`.

* Part 1 (deterministic, quantitative). If the ranks of a finite sample are `δ`-close to `u` and the
  sample meets all balls of radius `ε / 2`, each smoothed leaf is within Hausdorff distance
  `(δ + √2 M R ε) / m` of the leaf of `u`, where `m ≤ ∂ₜ u ≤ M` and `R` is the radius of the kernel.
* Part 2. An i.i.d. sample of law `ρ dx` meets all balls of radius `ε N / 2`, almost surely for `N`
  large, if `N (ε N) ^ D / log N → ∞`.
* Part 3. For a uniform random linear extension of the causal order of the sample, the smoothed leaves
  deviate only if the ranks do (`leaves_follow_ranks`, with no hypothesis on the ranks). So they
  converge to the leaves of `u` as soon as the ranks converge uniformly to `u`. The convergence of the
  ranks is the hypothesis `hrank` here; it is proved in `RankMain.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace EntropicTime.Leaves

variable {d : ℕ}

/-! ## Definitions -/

/-- `u` is a time function on the slab of class `C¹`: periodic, with timelike differential up to the
faces, `u = 0` and `u = 1` on the faces, and `m ≤ ∂ₜ u ≤ M`. -/
structure IsTimeFunction (u : (Fin (d + 1) → ℝ) → ℝ) (m M : ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 u (slab d)
  periodic : Periodic u
  timelike : ∀ x ∈ slab d, Timelike (grad u x)
  bottom : ∀ x : Fin (d + 1) → ℝ, x 0 = 0 → u x = 0
  top : ∀ x : Fin (d + 1) → ℝ, x 0 = 1 → u x = 1
  pos : 0 < m
  lower : ∀ x ∈ slab d, m ≤ (grad u x).1
  upper : ∀ x ∈ slab d, (grad u x).1 ≤ M

/-- A temporal solution is a time function, for some bounds `0 < m ≤ M`. -/
theorem exists_isTimeFunction {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hu : IsTemporalSolution ρ u) :
    ∃ m M, IsTimeFunction u m M := by
  have h0 : (0 : Fin (d + 1) → ℝ) ∈ box d := left_mem_Icc.2 zero_le_one
  have hc : ContinuousOn (fun x => (grad u x).1) (box d) :=
    continuous_fst.comp_continuousOn ((continuousOn_grad hu.smooth).mono box_subset_slab)
  obtain ⟨a, ha, hmin⟩ := isCompact_box.exists_isMinOn ⟨0, h0⟩ hc
  obtain ⟨b, hb, hmax⟩ := isCompact_box.exists_isMaxOn ⟨0, h0⟩ hc
  have key : ∀ x ∈ slab d, ∃ y ∈ box d, grad u x = grad u y := fun x hx => by
    obtain ⟨k, hk⟩ := exists_shift_mem_box hx
    exact ⟨_, hk, (grad_periodic hu.periodic hx k).symm⟩
  refine ⟨(grad u a).1, (grad u b).1, hu.smooth, hu.periodic, hu.timelike, hu.bottom, hu.top,
    (hu.timelike a (box_subset_slab ha)).fst_pos, fun x hx => ?_, fun x hx => ?_⟩ <;>
  obtain ⟨y, hy, h⟩ := key x hx <;> rw [h]
  · exact hmin hy
  · exact hmax hy

/-! ## Part 1: the deterministic estimate -/

lemma torusDist_nonneg (x y : Fin (d + 1) → ℝ) : 0 ≤ torusDist x y := infDist_nonneg

lemma eu_sub (x y : Fin (d + 1) → ℝ) : eu x - eu y = eu (x - y) := by simp [eu]

lemma norm_eu_sq (v : Fin (d + 1) → ℝ) : ‖eu v‖ ^ 2 = v 0 ^ 2 + ‖(split v).2‖ ^ 2 := by
  simp [eu, split, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]

section TimeFunction
variable {u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ}

lemma IsTimeFunction.M_pos (hu : IsTimeFunction u m M) : 0 < M := by
  have h : (0 : Fin (d + 1) → ℝ) ∈ slab d := box_subset_slab (left_mem_Icc.2 zero_le_one)
  exact hu.pos.trans_le ((hu.lower 0 h).trans (hu.upper 0 h))

/-- The differential of `u` is bounded by `√2 M` for the Euclidean norm. -/
lemma IsTimeFunction.abs_deriv_le (hu : IsTimeFunction u m M) {x : Fin (d + 1) → ℝ}
    (hx : x ∈ slab d) (v : Fin (d + 1) → ℝ) :
    |fderivWithin ℝ u (slab d) x v| ≤ √2 * M * ‖eu v‖ := by
  rw [fderivWithin_eq_pair]
  have h1 : |pair (grad u x) (split v)| ≤ M * (|v 0| + ‖(split v).2‖) := by
    have h2 := abs_real_inner_le_norm (grad u x).2 (split v).2
    have h3 : ‖(grad u x).2‖ ≤ M := (hu.timelike x hx).le.trans (hu.upper x hx)
    have h4 : |(grad u x).1| ≤ M := by
      rw [abs_of_pos (hu.timelike x hx).fst_pos]; exact hu.upper x hx
    calc |pair (grad u x) (split v)| ≤ |(grad u x).1 * v 0| +
          |inner ℝ (grad u x).2 (split v).2| := abs_add_le _ _
      _ ≤ M * |v 0| + M * ‖(split v).2‖ := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
            (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
      _ = _ := by ring
  have h5 : |v 0| + ‖(split v).2‖ ≤ √2 * ‖eu v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt zero_le_two, norm_eu_sq, ← sq_abs (v 0)]
    nlinarith [sq_nonneg (|v 0| - ‖(split v).2‖)]
  calc _ ≤ M * (√2 * ‖eu v‖) := h1.trans (mul_le_mul_of_nonneg_left h5 hu.M_pos.le)
    _ = _ := by ring

lemma IsTimeFunction.lipschitz (hu : IsTimeFunction u m M) {x y : Fin (d + 1) → ℝ}
    (hx : x ∈ slab d) (hy : y ∈ slab d) : |u y - u x| ≤ √2 * M * ‖eu y - eu x‖ := by
  let l : ℝ → (Fin (d + 1) → ℝ) := fun s => x + s • (y - x)
  have hlm : MapsTo l (Icc 0 1) (slab d) := fun s hs => by
    have h := convex_slab hx hy (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s) hs.1 (by ring)
    have : l s = (1 - s) • x + s • y := by simp only [l]; module
    rwa [this]
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (u ∘ l)
      (fderivWithin ℝ u (slab d) (l s) (y - x)) (Icc 0 1) s := by
    intro s hs
    have h1 : HasDerivWithinAt l (y - x) (Icc 0 1) s := by
      have := (((hasDerivAt_id s).smul_const (y - x)).const_add x).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1)
      rwa [one_smul] at this
    exact (hu.smooth.differentiableOn one_ne_zero (l s)
      (hlm hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s h1 hlm
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' hd
    (C := √2 * M * ‖eu (y - x)‖) fun s hs =>
      hu.abs_deriv_le (hlm (Ico_subset_Icc_self hs)) (y - x)
  simpa [l, eu_sub] using this

/-- `|u x - u y| ≤ √2 M dist (x, y)` for the distance of the torus. -/
lemma IsTimeFunction.abs_sub_lt (hu : IsTimeFunction u m M) {x y : Fin (d + 1) → ℝ}
    (hx : x ∈ slab d) (hy : y ∈ slab d) {r : ℝ} (h : torusDist x y < r) :
    |u x - u y| < √2 * M * r := by
  obtain ⟨z, ⟨k, rfl⟩, hz⟩ := (infDist_lt_iff (range_nonempty _)).1 h
  have h1 := hu.lipschitz (shift_mem hy k) hx
  rw [hu.periodic y hy k, ← dist_eq_norm] at h1
  have hM := hu.M_pos
  exact h1.trans_lt (mul_lt_mul_of_pos_left hz (by positivity))

/-- The vertical line through `z`. -/
def line (z : Fin (d + 1) → ℝ) (t : ℝ) : Fin (d + 1) → ℝ := Function.update z 0 t

lemma line_mem (z : Fin (d + 1) → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : line z t ∈ slab d := by
  simpa [slab, line] using ht

lemma continuous_line (z : Fin (d + 1) → ℝ) : Continuous (line z) :=
  continuous_const.update 0 continuous_id

lemma dist_line (z : Fin (d + 1) → ℝ) (s t : ℝ) : dist (eu (line z s)) (eu (line z t)) = |s - t| := by
  have h : line z s - line z t = Pi.single 0 (s - t) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [line]
  rw [dist_eq_norm, eu_sub, h]
  simp [eu]

lemma IsTimeFunction.continuousOn_line (hu : IsTimeFunction u m M) (z : Fin (d + 1) → ℝ) :
    ContinuousOn (fun t => u (line z t)) (Icc 0 1) :=
  hu.smooth.continuousOn.comp (continuous_line z).continuousOn fun _ ht => line_mem z ht

/-- `u` grows at least at the rate `m` on vertical lines. -/
lemma IsTimeFunction.line_growth (hu : IsTimeFunction u m M) (z : Fin (d + 1) → ℝ) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    m * (t - s) ≤ u (line z t) - u (line z s) := by
  have hd : ∀ r ∈ interior (Icc (0 : ℝ) 1),
      HasDerivAt (fun t => u (line z t)) (grad u (line z r)).1 r := by
    intro r hr
    rw [interior_Icc] at hr
    have hrs := line_mem z ⟨hr.1.le, hr.2.le⟩
    have h1 : HasFDerivAt u (fderivWithin ℝ u (slab d) (line z r)) (line z r) :=
      (hu.smooth.differentiableOn one_ne_zero _ hrs).hasFDerivWithinAt.hasFDerivAt
        (slab_mem_nhds (by simpa [line] using hr))
    exact h1.comp_hasDerivAt r (hasDerivAt_update z 0 r)
  refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 1) (hu.continuousOn_line z)
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) (fun r hr => ?_) s hs t ht hst
  rw [(hd r hr).deriv]
  exact hu.lower _ (line_mem z (interior_subset hr))

/-- On each vertical line, `u` takes each value of `[0, 1]`. -/
lemma IsTimeFunction.exists_line (hu : IsTimeFunction u m M) (z : Fin (d + 1) → ℝ) {h : ℝ}
    (hh : h ∈ Icc (0 : ℝ) 1) : ∃ t ∈ Icc (0 : ℝ) 1, u (line z t) = h := by
  have h1 := intermediate_value_Icc zero_le_one (hu.continuousOn_line z)
  rw [hu.bottom _ (by simp [line]), hu.top _ (by simp [line])] at h1
  exact h1 hh

/-- On a vertical line, two points where `u` differs by at most `κ` are at distance at most
`κ / m`. -/
lemma IsTimeFunction.abs_line_le (hu : IsTimeFunction u m M) (z : Fin (d + 1) → ℝ) {s t κ : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (h : |u (line z t) - u (line z s)| ≤ κ) :
    |t - s| ≤ κ / m := by
  have hm := hu.pos
  rw [le_div_iff₀ hm]
  rcases le_total s t with hst | hst
  · have := hu.line_growth z hs ht hst
    rw [abs_of_nonneg (by linarith)]
    linarith [le_abs_self (u (line z t) - u (line z s))]
  · have := hu.line_growth z ht hs hst
    rw [abs_of_nonpos (by linarith)]
    linarith [neg_abs_le (u (line z t) - u (line z s))]

end TimeFunction

section Deterministic
variable {u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} {K : ℝ → ℝ} {R ε δ h : ℝ} {N : ℕ}
  {x : Fin N → (Fin (d + 1) → ℝ)} {r : Fin N → ℕ}

/-- The sample meets every ball of radius `ε / 2` centered in the slab. -/
def Covers (ε : ℝ) {N : ℕ} (x : Fin N → (Fin (d + 1) → ℝ)) : Prop :=
  ∀ z ∈ slab d, ∃ i, torusDist z (x i) < ε / 2

lemma kernel_nonneg (hK : IsKernel K R) (hε : 0 < ε) (z y : Fin (d + 1) → ℝ) :
    0 ≤ kernel K ε z y :=
  mul_nonneg (by positivity) (hK.nonneg _ (div_nonneg (torusDist_nonneg _ _) hε.le))

lemma denominator_pos (hK : IsKernel K R) (hε : 0 < ε) (hc : Covers ε x) {z : Fin (d + 1) → ℝ}
    (hz : z ∈ slab d) : 0 < ∑ i, kernel K ε z (x i) := by
  obtain ⟨i, hi⟩ := hc z hz
  refine Finset.sum_pos' (fun i _ => kernel_nonneg hK hε z (x i)) ⟨i, Finset.mem_univ _, ?_⟩
  refine mul_pos (by positivity) (hK.pos _ (div_nonneg (torusDist_nonneg _ _) hε.le) ?_)
  rw [div_lt_iff₀ hε]; linarith

lemma dist_lt_of_kernel_ne (hK : IsKernel K R) (hε : 0 < ε) {z y : Fin (d + 1) → ℝ}
    (h : kernel K ε z y ≠ 0) : torusDist z y < R * ε := by
  by_contra hc
  exact h (by rw [kernel, hK.zero _ ((le_div_iff₀ hε).2 (not_lt.1 hc)), mul_zero])

/-- Below the leaf, at depth `δ + √2 M R ε`, all points that count are among the first ones. -/
lemma field_eq_one (hu : IsTimeFunction u m M) (hK : IsKernel K R) (hε : 0 < ε)
    (hx : ∀ i, x i ∈ slab d) (hr : ∀ i, |(r i : ℝ) / N - u (x i)| ≤ δ) (hc : Covers ε x)
    {z : Fin (d + 1) → ℝ} (hz : z ∈ slab d)
    (hz' : u z ≤ h - (δ + √2 * M * R * ε)) : smoothedField K ε x r h z = 1 := by
  have hD := denominator_pos hK hε hc hz
  rw [smoothedField, div_eq_one_iff_eq hD.ne']
  refine Finset.sum_filter_of_ne fun i _ hi => ?_
  have h1 := hu.abs_sub_lt hz (hx i) (dist_lt_of_kernel_ne hK hε hi)
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  refine Nat.le_floor ?_
  rw [← div_le_iff₀ hN]
  linarith [(abs_le.1 (hr i)).2, (abs_lt.1 h1).1]

/-- Above the leaf, at height `δ + √2 M R ε`, no point that counts is among the first ones. -/
lemma field_eq_zero (hu : IsTimeFunction u m M) (hK : IsKernel K R) (hε : 0 < ε)
    (hx : ∀ i, x i ∈ slab d) (hr : ∀ i, |(r i : ℝ) / N - u (x i)| ≤ δ)
    (hh : 0 ≤ h) {z : Fin (d + 1) → ℝ} (hz : z ∈ slab d)
    (hz' : h + (δ + √2 * M * R * ε) ≤ u z) : smoothedField K ε x r h z = 0 := by
  rw [smoothedField, Finset.sum_eq_zero, zero_div]
  intro i hi
  by_contra hne
  have h1 := hu.abs_sub_lt hz (hx i) (dist_lt_of_kernel_ne hK hε hne)
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  have h2 := (Nat.le_floor_iff (by positivity)).1 (Finset.mem_filter.1 hi).2
  rw [← div_le_iff₀ hN] at h2
  linarith [(abs_le.1 (hr i)).1, (abs_lt.1 h1).2]

lemma isClosed_euSlab : IsClosed (euSlab d) :=
  (isClosed_Icc.preimage (continuous_apply 0)).preimage (PiLp.continuous_ofLp 2 _)

lemma IsTimeFunction.continuousOn_eu (hu : IsTimeFunction u m M) :
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin (d + 1)) => u (WithLp.ofLp z)) (euSlab d) :=
  hu.smooth.continuousOn.comp (PiLp.continuous_ofLp 2 _).continuousOn fun _ hz => hz

/-- **The smoothed leaves are close to the leaves (deterministic, quantitative).** Let `u` be a `C¹`
time function on the slab `[0, 1] × ℝ ^ d / ℤ ^ d` with `m ≤ ∂ₜ u ≤ M`, and `x 0, …, x (N - 1)` points
of the slab with ranks `r i` such that `|r i / N - u (x i)| ≤ δ`. Suppose that every ball of radius
`ε / 2` contains one of the points. Put `κ = δ + √2 M R ε`, `R` being the radius of the kernel. Then for
every level `h ∈ [κ, 1 - κ]` the Hausdorff distance of the smoothed leaf at level `h` and scale `ε` and
of the leaf `{u = h}` is at most `κ / m`. -/
theorem hausdorff_smoothedLeaf_le (hu : IsTimeFunction u m M) (hK : IsKernel K R) (hε : 0 < ε)
    (hx : ∀ i, x i ∈ slab d) (hr : ∀ i, |(r i : ℝ) / N - u (x i)| ≤ δ) (hc : Covers ε x)
    (h1 : δ + √2 * M * R * ε ≤ h) (h2 : h ≤ 1 - (δ + √2 * M * R * ε)) :
    hausdorffEDist (smoothedLeaf K ε x r h) (leaf u h) ≤
      ENNReal.ofReal ((δ + √2 * M * R * ε) / m) := by
  set κ := δ + √2 * M * R * ε with hκ
  have hκ0 : 0 ≤ κ := by
    -- the ranks and the covering give `δ ≥ 0`, `R > 0`
    have h0 : (0 : Fin (d + 1) → ℝ) ∈ slab d := box_subset_slab (left_mem_Icc.2 zero_le_one)
    obtain ⟨i, -⟩ := hc 0 h0
    have hδ : 0 ≤ δ := (abs_nonneg _).trans (hr i)
    have hR : 0 < R := by
      by_contra hR
      exact (hK.pos 0 le_rfl (by norm_num)).ne' (hK.zero 0 (not_lt.1 hR))
    have := hu.M_pos
    positivity
  have hh : h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine hausdorffEDist_le_of_mem_edist ?_ ?_
  · -- a point of the smoothed leaf is close to the leaf
    rintro z ⟨hz1, hz2⟩
    have hcont := hu.continuousOn_eu
    have hup : z ∈ euSlab d ∩ (fun z => u (WithLp.ofLp z)) ⁻¹' Iic (h + κ) := by
      refine closure_minimal ?_ (hcont.preimage_isClosed_of_isClosed isClosed_euSlab isClosed_Iic) hz1
      rintro w ⟨hw, hw'⟩
      refine ⟨hw, ?_⟩
      by_contra hcon
      rw [field_eq_zero hu hK hε hx hr hh.1 hw (not_le.1 hcon).le] at hw'
      norm_num at hw'
    have hlo : z ∈ euSlab d ∩ (fun z => u (WithLp.ofLp z)) ⁻¹' Ici (h - κ) := by
      refine closure_minimal ?_ (hcont.preimage_isClosed_of_isClosed isClosed_euSlab isClosed_Ici) hz2
      rintro w ⟨hw, hw'⟩
      refine ⟨hw, ?_⟩
      by_contra hcon
      refine hw' ⟨hw, ?_⟩
      rw [field_eq_one hu hK hε hx hr hc hw (not_le.1 hcon).le]
      norm_num
    obtain ⟨t, ht, hut⟩ := hu.exists_line (WithLp.ofLp z) hh
    have hz0 : line (WithLp.ofLp z) (WithLp.ofLp z 0) = WithLp.ofLp z := by simp [line]
    refine ⟨eu (line (WithLp.ofLp z) t),
      ⟨(line_mem (WithLp.ofLp z) ht : line (WithLp.ofLp z) t ∈ slab d), hut⟩, ?_⟩
    have h3 : edist z (eu (line (WithLp.ofLp z) t)) =
        ENNReal.ofReal |WithLp.ofLp z 0 - t| := by
      rw [← dist_line (WithLp.ofLp z), hz0, edist_dist]
      rfl
    rw [h3]
    refine ENNReal.ofReal_le_ofReal (hu.abs_line_le (WithLp.ofLp z) ht hup.1 ?_)
    rw [hz0, hut, abs_le]
    exact ⟨by linarith [show h - κ ≤ u (WithLp.ofLp z) from hlo.2],
      by linarith [show u (WithLp.ofLp z) ≤ h + κ from hup.2]⟩
  · -- the smoothed field passes from `1` to `0` along the vertical line
    rintro z ⟨hz, huz⟩
    set y := WithLp.ofLp z with hy
    have hz0 : line y (y 0) = y := by simp [line]
    obtain ⟨a, ha, hua⟩ := hu.exists_line y (h := h - κ) ⟨by linarith, by linarith [hh.2]⟩
    obtain ⟨b, hb, hub⟩ := hu.exists_line y (h := h + κ) ⟨by linarith [hh.1], by linarith⟩
    let c : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := fun t =>
      eu (line y (projIcc (min a b) (max a b) min_le_max t))
    have hcc : Continuous c := (PiLp.continuous_toLp 2 _).comp
      ((continuous_line y).comp (continuous_subtype_val.comp continuous_projIcc))
    have hab : Icc (min a b) (max a b) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)
    have hcm : ∀ t, c t ∈ euSlab d := fun t =>
      line_mem y (hab (projIcc (min a b) (max a b) min_le_max t).2)
    have hcI : ∀ t ∈ Icc (min a b) (max a b), c t = eu (line y t) := fun t ht => by
      simp only [c, projIcc_of_mem _ ht]
    have hca : c a ∈ region K ε x r h := by
      rw [hcI a ⟨min_le_left _ _, le_max_left _ _⟩]
      refine ⟨line_mem y ha, ?_⟩
      change 1 / 2 < smoothedField K ε x r h (line y a)
      rw [field_eq_one hu hK hε hx hr hc (line_mem y ha) hua.le]; norm_num
    have hcb : c b ∉ region K ε x r h := by
      rw [hcI b ⟨min_le_right _ _, le_max_right _ _⟩]
      rintro ⟨-, h3⟩
      change 1 / 2 < smoothedField K ε x r h (line y b) at h3
      rw [field_eq_zero hu hK hε hx hr hh.1 (line_mem y hb) hub.ge] at h3
      norm_num at h3
    obtain ⟨t, htf⟩ := (nonempty_frontier_iff (s := c ⁻¹' region K ε x r h)).2
      ⟨⟨a, hca⟩, fun h3 => hcb (h3 ▸ mem_univ b : b ∈ c ⁻¹' region K ε x r h)⟩
    set t' := (projIcc (min a b) (max a b) min_le_max t : ℝ) with ht'def
    have ht' : min a b ≤ t' ∧ t' ≤ max a b := (projIcc (min a b) (max a b) min_le_max t).2
    have hct : c t = eu (line y t') := rfl
    refine ⟨c t, ⟨?_, ?_⟩, ?_⟩
    · exact map_mem_closure hcc htf.1 fun _ h => h
    · have h3 : t ∈ closure (c ⁻¹' region K ε x r h)ᶜ := by
        rw [closure_compl]; exact htf.2
      exact map_mem_closure hcc h3 fun s hs => ⟨hcm s, hs⟩
    · have ea : |a - y 0| ≤ κ / m := by
        refine hu.abs_line_le y hz ha ?_
        rw [hz0, hua, huz, show h - κ - h = -κ by ring, abs_neg, abs_of_nonneg hκ0]
      have eb : |b - y 0| ≤ κ / m := by
        refine hu.abs_line_le y hz hb ?_
        rw [hz0, hub, huz, show h + κ - h = κ by ring, abs_of_nonneg hκ0]
      rw [hct, show z = eu (line y (y 0)) by rw [hz0]; rfl, edist_dist, dist_line]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_sub_comm]
      rw [abs_le] at ea eb ⊢
      constructor
      · linarith [le_min (show y 0 - κ / m ≤ a by linarith) (show y 0 - κ / m ≤ b by linarith)]
      · linarith [max_le (show a ≤ y 0 + κ / m by linarith) (show b ≤ y 0 + κ / m by linarith)]

end Deterministic

/-! ## Part 2: the sample meets all small balls -/

section Covering

/-- The cells of side `1 / n` of the fundamental domain. -/
noncomputable def cell (n : ℕ) (k : Fin (d + 1) → Fin n) : Set (Fin (d + 1) → ℝ) :=
  Icc (fun i => (k i : ℝ) / n) (fun i => ((k i : ℝ) + 1) / n)

lemma exists_cell {n : ℕ} (hn : 0 < n) {z : Fin (d + 1) → ℝ} (hz : z ∈ box d) :
    ∃ k, z ∈ cell n k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ i, ∃ j : Fin n, (j : ℝ) / n ≤ z i ∧ z i ≤ ((j : ℝ) + 1) / n := by
    intro i
    have h0 : 0 ≤ z i := hz.1 i
    have h1 : z i ≤ 1 := hz.2 i
    rcases h1.lt_or_eq with h1 | h1
    · have h2 : ⌊z i * n⌋₊ < n := by
        rw [Nat.floor_lt (by positivity)]
        nlinarith
      refine ⟨⟨⌊z i * n⌋₊, h2⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hn']; exact Nat.floor_le (by positivity)
      · rw [le_div_iff₀ hn']; exact (Nat.lt_floor_add_one _).le
    · refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
      · rw [h1, div_le_one hn']; exact_mod_cast Nat.sub_le n 1
      · rw [h1, le_div_iff₀ hn', one_mul]
        have : n = (n - 1) + 1 := by omega
        exact_mod_cast this.le
  choose k hk using key
  exact ⟨k, fun i => (hk i).1, fun i => (hk i).2⟩

lemma cell_subset_box {n : ℕ} (k : Fin (d + 1) → Fin n) : cell n k ⊆ box d := by
  intro z hz
  constructor <;> intro i
  · exact le_trans (by simp only [Pi.zero_apply]; positivity) (hz.1 i)
  · refine (hz.2 i).trans ?_
    have hn : (0 : ℝ) < n := by exact_mod_cast (k i).pos
    simp only [Pi.one_apply]
    rw [div_le_one hn]
    exact_mod_cast (k i).2

lemma volume_cell {n : ℕ} (k : Fin (d + 1) → Fin n) :
    volume (cell n k) = ENNReal.ofReal ((1 / (n : ℝ)) ^ (d + 1)) := by
  rw [cell, Real.volume_Icc_pi]
  have : ∀ i, ((k i : ℝ) + 1) / n - (k i : ℝ) / n = 1 / n := fun i => by ring
  simp only [this]
  rw [Finset.prod_const, ENNReal.ofReal_pow (by positivity)]
  simp

lemma dist_of_mem_cell {n : ℕ} {k : Fin (d + 1) → Fin n} {x y : Fin (d + 1) → ℝ}
    (hx : x ∈ cell n k) (hy : y ∈ cell n k) : dist (eu x) (eu y) ≤ ((d : ℝ) + 1) / n := by
  rw [dist_eq_norm, eu_sub]
  have h1 : ‖eu (x - y)‖ ≤ ∑ i, |(x - y) i| := by
    have h2 : ‖eu (x - y)‖ ^ 2 ≤ (∑ i, |(x - y) i|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
    exact le_of_sq_le_sq h2 (Finset.sum_nonneg fun i _ => abs_nonneg _)
  refine h1.trans ?_
  have h3 : ∀ i ∈ Finset.univ, |(x - y) i| ≤ 1 / (n : ℝ) := by
    intro i _
    have a1 := hx.1 i; have a2 := hx.2 i; have b1 := hy.1 i; have b2 := hy.2 i
    simp only at a1 a2 b1 b2
    have : ((k i : ℝ) + 1) / n = (k i : ℝ) / n + 1 / n := by ring
    rw [this] at a2 b2
    rw [Pi.sub_apply, abs_le]; constructor <;> linarith
  refine (Finset.sum_le_card_nsmul _ _ _ h3).trans (le_of_eq ?_)
  simp; ring

/-- If every cell of side `1 / n`, `(d + 1) / n < ε / 2`, contains a sample point, the sample meets
every ball of radius `ε / 2`. -/
lemma covers_of_cells {ε : ℝ} {n N : ℕ} (hn : 0 < n) (hnε : ((d : ℝ) + 1) / n < ε / 2)
    {x : Fin N → (Fin (d + 1) → ℝ)} (h : ∀ k : Fin (d + 1) → Fin n, ∃ i, x i ∈ cell n k) :
    Covers ε x := by
  intro z hz
  obtain ⟨k, hk⟩ := exists_shift_mem_box hz
  obtain ⟨c, hc⟩ := exists_cell hn hk
  obtain ⟨i, hi⟩ := h c
  refine ⟨i, (infDist_lt_iff (range_nonempty _)).2 ⟨_, ⟨-k, rfl⟩, ?_⟩⟩
  have h1 := (dist_of_mem_cell hc hi).trans_lt hnε
  have h2 : eu z - eu (x i + shift (-k)) = eu (z + shift k) - eu (x i) := by
    rw [eu_sub, eu_sub]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [shift]; ring
  rwa [dist_eq_norm, h2, ← dist_eq_norm]

/-- The density is bounded below, so the cells have mass at least `c / n ^ (d + 1)`. -/
lemma exists_mass_lower {ρ : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ) :
    ∃ c > 0, ∀ (n : ℕ) (k : Fin (d + 1) → Fin n), c / (n : ℝ) ^ (d + 1) ≤ (mass ρ).real (cell n k) := by
  have := isProbabilityMeasure_mass hρ
  obtain ⟨a, ha, hmin⟩ := isCompact_box.exists_isMinOn (s := box d)
    ⟨0, left_mem_Icc.2 zero_le_one⟩ (hρ.continuousOn.mono box_subset_slab)
  have ha0 := hρ.pos a (box_subset_slab ha)
  refine ⟨ρ a, ha0, fun n k => ?_⟩
  have hm : MeasurableSet (cell n k) := measurableSet_Icc
  have h1 : ENNReal.ofReal (ρ a / (n : ℝ) ^ (d + 1)) ≤ mass ρ (cell n k) := by
    rw [mass, withDensity_apply _ hm, Measure.restrict_restrict hm,
      inter_eq_self_of_subset_left (cell_subset_box k)]
    calc ENNReal.ofReal (ρ a / (n : ℝ) ^ (d + 1)) = ENNReal.ofReal (ρ a) * volume (cell n k) := by
          rw [volume_cell, ← ENNReal.ofReal_mul ha0.le]; congr 1; rw [one_div, inv_pow]; rfl
      _ = ∫⁻ _ in cell n k, ENNReal.ofReal (ρ a) := by rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' hm fun x hx =>
          ENNReal.ofReal_le_ofReal (hmin (cell_subset_box k hx))
  rw [Measure.real]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → (Fin (d + 1) → ℝ)} {ρ : (Fin (d + 1) → ℝ) → ℝ}

/-- The probability that some cell of side `1 / n` contains none of the first `N` points. -/
lemma prob_empty_cell_le (hρ : IsDensity ρ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = mass ρ) {c : ℝ}
    (hc : ∀ (n : ℕ) (k : Fin (d + 1) → Fin n), c / (n : ℝ) ^ (d + 1) ≤ (mass ρ).real (cell n k))
    (n N : ℕ) :
    P {ω | ∃ k : Fin (d + 1) → Fin n, ∀ i : Fin N, X i ω ∉ cell n k} ≤
      ENNReal.ofReal ((n : ℝ) ^ (d + 1) * Real.exp (-(N * (c / (n : ℝ) ^ (d + 1))))) := by
  have := isProbabilityMeasure_mass hρ
  have h1 : {ω | ∃ k : Fin (d + 1) → Fin n, ∀ i : Fin N, X i ω ∉ cell n k} =
      ⋃ k : Fin (d + 1) → Fin n, ⋂ i ∈ Finset.range N, X i ⁻¹' (cell n k)ᶜ := by
    ext ω
    simp only [mem_iUnion, mem_iInter, Finset.mem_range, mem_preimage, mem_compl_iff]
    exact exists_congr fun k => ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩
  have h2 : ∀ k : Fin (d + 1) → Fin n, P (⋂ i ∈ Finset.range N, X i ⁻¹' (cell n k)ᶜ) ≤
      ENNReal.ofReal (Real.exp (-(N * (c / (n : ℝ) ^ (d + 1))))) := by
    intro k
    have hm : MeasurableSet (cell n k) := measurableSet_Icc
    rw [hind.measure_inter_preimage_eq_mul (Finset.range N) (sets := fun _ => (cell n k)ᶜ)
      fun _ _ => hm.compl]
    have h3 : ∀ i ∈ Finset.range N, P (X i ⁻¹' (cell n k)ᶜ) ≤
        ENNReal.ofReal (Real.exp (-(c / (n : ℝ) ^ (d + 1)))) := by
      intro i _
      rw [← Measure.map_apply (hX i) hm.compl, hlaw i, ← ofReal_measureReal,
        probReal_compl_eq_one_sub hm]
      refine ENNReal.ofReal_le_ofReal ?_
      have := Real.add_one_le_exp (-(c / (n : ℝ) ^ (d + 1)))
      linarith [hc n k]
    refine (Finset.prod_le_pow_card _ _ _ h3).trans (le_of_eq ?_)
    rw [Finset.card_range, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2; ring
  rw [h1]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun k _ => h2 k).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq ?_
  congr 1
  simp

/-- **Covering.** If `ε N → 0`, `ε N > 0` and `N (ε N) ^ D / log N → ∞`, `D = d + 1`, then for `N` large the
probability that some ball of radius `ε N / 2` contains none of the first `N` points is at most
`1 / N ^ 2`. -/
theorem prob_not_covers_le (hρ : IsDensity ρ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = mass ρ) {ε : ℕ → ℝ} (hε : ∀ N, 0 < ε N)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hεN : Tendsto (fun N : ℕ => N * ε N ^ (d + 1) / Real.log N) atTop atTop) :
    ∀ᶠ N : ℕ in atTop, P {ω | ¬ Covers (ε N) fun i : Fin N => X i ω} ≤
      ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
  obtain ⟨c, hc0, hc⟩ := exists_mass_lower hρ
  set C : ℝ := (2 * ((d : ℝ) + 1) + 2) ^ (d + 1) with hC
  have hC0 : 0 < C := by positivity
  have hlogN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hεN.eventually_ge_atTop (3 * C / c), hε0.eventually (gt_mem_nhds one_pos),
    hlogN.eventually_ge_atTop 1, hlogN.eventually_ge_atTop (c / 3), eventually_gt_atTop 0]
    with N h1 h2 h3 h3' h4
  have hNpos : (0 : ℝ) < N := by exact_mod_cast h4
  have he := hε N
  set n : ℕ := ⌈2 * ((d : ℝ) + 1) / ε N⌉₊ + 1 with hn
  have hn0 : 0 < n := Nat.succ_pos _
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlow : 2 * ((d : ℝ) + 1) / ε N < n := by
    rw [hn]; push_cast; linarith [Nat.le_ceil (2 * ((d : ℝ) + 1) / ε N)]
  have hup : (n : ℝ) ≤ (2 * ((d : ℝ) + 1) + 2) / ε N := by
    have h5 := (Nat.ceil_lt_add_one (show 0 ≤ 2 * ((d : ℝ) + 1) / ε N by positivity)).le
    have h6 : 1 ≤ 1 / ε N := by rw [le_div_iff₀ he]; linarith
    rw [hn]; push_cast
    have h7 : (2 * ((d : ℝ) + 1) + 2) / ε N = 2 * ((d : ℝ) + 1) / ε N + 2 * (1 / ε N) := by ring
    rw [h7]; linarith
  have hnε : ((d : ℝ) + 1) / n < ε N / 2 := by
    rw [div_lt_iff₀ he] at hlow
    rw [div_lt_div_iff₀ hn0' two_pos]; linarith
  have hnD : (n : ℝ) ^ (d + 1) ≤ C / ε N ^ (d + 1) := by
    rw [hC, ← div_pow]; exact pow_le_pow_left₀ hn0'.le hup _
  -- the exponent
  have hexp : 3 * Real.log N ≤ N * (c / (n : ℝ) ^ (d + 1)) := by
    rw [le_div_iff₀ (by linarith), div_mul_eq_mul_div, div_le_iff₀ hc0] at h1
    have h8 : c * ε N ^ (d + 1) / C ≤ c / (n : ℝ) ^ (d + 1) := by
      rw [div_le_div_iff₀ hC0 (by positivity)]
      have := (le_div_iff₀ (by positivity : 0 < ε N ^ (d + 1))).1 hnD
      nlinarith
    calc 3 * Real.log N ≤ N * (c * ε N ^ (d + 1) / C) := by
          rw [← mul_div_assoc, le_div_iff₀ hC0]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 hNpos.le
  have hnN : (n : ℝ) ^ (d + 1) ≤ N := by
    have h9 : c ≤ N * (c / (n : ℝ) ^ (d + 1)) := by linarith
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h9
    nlinarith
  calc P {ω | ¬ Covers (ε N) fun i : Fin N => X i ω}
      ≤ P {ω | ∃ k : Fin (d + 1) → Fin n, ∀ i : Fin N, X i ω ∉ cell n k} := by
        refine measure_mono fun ω hω => ?_
        by_contra hcon
        refine hω (covers_of_cells hn0 hnε fun k => ?_)
        by_contra hk
        exact hcon ⟨k, fun i hi => hk ⟨i, hi⟩⟩
    _ ≤ _ := prob_empty_cell_le hρ hX hind hlaw hc n N
    _ ≤ ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h10 : Real.exp (-(N * (c / (n : ℝ) ^ (d + 1)))) ≤ ((N : ℝ) ^ 3)⁻¹ := by
          rw [← Real.exp_log (pow_pos hNpos 3), ← Real.exp_neg, Real.log_pow]
          refine Real.exp_le_exp.2 ?_
          push_cast; linarith
        calc _ ≤ (N : ℝ) * ((N : ℝ) ^ 3)⁻¹ :=
              mul_le_mul hnN h10 (Real.exp_pos _).le hNpos.le
          _ = _ := by field_simp

/-- Almost surely, for `N` large, the first `N` points meet every ball of radius `ε N / 2`. -/
theorem ae_eventually_covers (hρ : IsDensity ρ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = mass ρ) {ε : ℕ → ℝ} (hε : ∀ N, 0 < ε N)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hεN : Tendsto (fun N : ℕ => N * ε N ^ (d + 1) / Real.log N) atTop atTop) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, Covers (ε N) fun i : Fin N => X i ω := by
  obtain ⟨N₀, h0⟩ := eventually_atTop.1 (prob_not_covers_le hρ hX hind hlaw hε hε0 hεN)
  have hs : Summable fun N : ℕ => 1 / (N : ℝ) ^ 2 := Real.summable_one_div_nat_pow.2 one_lt_two
  have h1 := ae_eventually_notMem (μ := P)
    (s := fun N => if N₀ ≤ N then {ω | ¬ Covers (ε N) fun i : Fin N => X i ω} else ∅) (by
      refine ne_top_of_le_ne_top (hs.tsum_ofReal_ne_top) (_root_.tsum_le_tsum fun N => ?_)
      by_cases h : N₀ ≤ N
      · simpa only [h, ite_true] using h0 N h
      · simp [h])
  filter_upwards [h1] with ω hω
  filter_upwards [hω, eventually_ge_atTop N₀] with N h2 h3
  simpa [h3] using h2

end Covering

/-! ## Part 3: random birth orders -/

section Random

lemma causalLE_trans {x y z : Fin (d + 1) → ℝ} (h1 : CausalLE x y) (h2 : CausalLE y z) :
    CausalLE x z := by
  have h3 : split (z - x) = split (y - x) + split (z - y) := by
    ext <;> simp [split]
  unfold CausalLE Causal at *
  rw [h3, Prod.fst_add, Prod.snd_add]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- For a given sample that meets the small balls, the leaves deviate only if the ranks do. -/
theorem leafDev_le_rankDev {u : (Fin (d + 1) → ℝ) → ℝ} {m M R ε δ η s : ℝ} {K : ℝ → ℝ}
    (hu : IsTimeFunction u m M) (hK : IsKernel K R) (hε : 0 < ε) {N : ℕ}
    {x : Fin N → (Fin (d + 1) → ℝ)} (hx : ∀ i, x i ∈ slab d) (hc : Covers ε x)
    (h1 : δ + √2 * M * R * ε ≤ η) (h2 : (δ + √2 * M * R * ε) / m ≤ s) :
    leafDev K ε u η s x ≤ rankDev u δ x := by
  classical
  unfold leafDev rankDev RankJump.devProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.2 (Finset.card_le_card fun L hL => ?_)
  rw [Finset.mem_filter] at hL ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  by_contra hbad
  refine absurd hL.2 (not_lt.2 (iSup₂_le fun h hh => ?_))
  refine (hausdorff_smoothedLeaf_le hu hK hε hx (δ := δ) (fun i => ?_) hc (h1.trans hh.1)
    (hh.2.trans (by linarith))).trans (ENNReal.ofReal_le_ofReal h2)
  by_contra hcon
  refine hbad ⟨i, mem_univ _, ?_⟩
  rw [Fintype.card_fin]
  exact not_le.1 hcon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → (Fin (d + 1) → ℝ)} {ρ u : (Fin (d + 1) → ℝ) → ℝ} {K : ℝ → ℝ} {R η s : ℝ}
  {ε : ℕ → ℝ}

lemma ae_sample_mem (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = mass ρ) :
    ∀ᵐ ω ∂P, ∀ i, X i ω ∈ slab d := by
  rw [ae_all_iff]
  intro i
  refine ae_of_ae_map (p := fun x => x ∈ slab d) (hX i).aemeasurable ?_
  rw [hlaw i]
  exact (mass_ac ρ).ae_le ((ae_restrict_mem measurableSet_box).mono fun x hx => box_subset_slab hx)

/-- **The smoothed leaves deviate only if the ranks deviate** (deterministic and geometric step of
Theorem 17.7 and Corollary 17.9, with no hypothesis on the ranks). Let `ρ` be a density on
`[0, 1] × ℝ ^ d / ℤ ^ d`, `u` a temporal solution (so `u` is the entropic time, by `slab_calibration`),
`X 0, X 1, …` independent points of law `ρ dx`, and `ε N → 0` scales with `N (ε N) ^ D / log N → ∞`,
`D = d + 1`. For all `η, s > 0` there is `δ > 0` such that, conditionally on the first `N` points and for
a uniform random linear extension of their causal order,

`P(sup_{h ∈ [η, 1 - η]} d_H (smoothed leaf, {u = h}) > s) ≤ P(max_i |rank i / N - u (X i)| > δ)`

(a) almost surely for all large `N`;
(b) outside an event of probability at most `1 / N ^ 2`, for all large `N`. -/
theorem leaves_follow_ranks (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u) (hK : IsKernel K R)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = mass ρ)
    (hε : ∀ N, 0 < ε N) (hε0 : Tendsto ε atTop (𝓝 0))
    (hεN : Tendsto (fun N : ℕ => N * ε N ^ (d + 1) / Real.log N) atTop atTop)
    (hη : 0 < η) (hs : 0 < s) :
    ∃ δ > 0,
      (∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, leafDev K (ε N) u η s (fun i : Fin N => X i ω) ≤
        rankDev u δ (fun i : Fin N => X i ω)) ∧
      ∀ᶠ N : ℕ in atTop, P {ω | ¬ leafDev K (ε N) u η s (fun i : Fin N => X i ω) ≤
        rankDev u δ (fun i : Fin N => X i ω)} ≤ ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
  obtain ⟨m, M, hm⟩ := exists_isTimeFunction hu
  have hm0 := hm.pos
  set a := min η (s * m) with ha
  have ha0 : 0 < a := lt_min hη (by positivity)
  have hsmall : ∀ᶠ N in atTop, a / 2 + √2 * M * R * ε N ≤ a := by
    have h1 : Tendsto (fun N => a / 2 + √2 * M * R * ε N) atTop (𝓝 (a / 2 + √2 * M * R * 0)) :=
      (hε0.const_mul _).const_add _
    refine (h1.eventually (gt_mem_nhds ?_)).mono fun N hN => hN.le
    rw [mul_zero]; linarith
  have key : ∀ N, a / 2 + √2 * M * R * ε N ≤ a → ∀ ω, (∀ i, X i ω ∈ slab d) →
      Covers (ε N) (fun i : Fin N => X i ω) →
      leafDev K (ε N) u η s (fun i : Fin N => X i ω) ≤ rankDev u (a / 2) (fun i : Fin N => X i ω) :=
    fun N hN ω hω hc => leafDev_le_rankDev hm hK (hε N) (fun i => hω i) hc
      (hN.trans (min_le_left _ _)) ((div_le_iff₀ hm0).2 (hN.trans (min_le_right _ _)))
  have hmem := ae_sample_mem hX hlaw
  refine ⟨a / 2, by positivity, ?_, ?_⟩
  · filter_upwards [ae_eventually_covers hρ hX hind hlaw hε hε0 hεN, hmem] with ω h1 h2
    filter_upwards [h1, hsmall] with N h3 h4
    exact key N h4 ω h2 h3
  · filter_upwards [prob_not_covers_le hρ hX hind hlaw hε hε0 hεN, hsmall] with N h1 h2
    refine le_trans (measure_mono_ae ?_) h1
    filter_upwards [hmem] with ω h3 h4 h5
    exact h4 (key N h2 ω h3 h5)

/-- **Convergence of the smoothed leaves, given the convergence of the ranks** (Theorem 17.7,
Corollary 17.9, Corollary E (a), on the flat slab). In the setting of `leaves_follow_ranks`, **suppose that
the normalized ranks of a uniform birth order converge to `u` uniformly, in probability** (hypothesis
`hrank`, proved in `RankMain.lean`). Then,
for all `η, s > 0`, the conditional probability given the points that
`sup_{h ∈ [η, 1 - η]} d_H (smoothed leaf at level h, {u = h}) > s` tends to `0` in probability. Since
these conditional probabilities lie in `[0, 1]`, this is the convergence in probability jointly in the
points and the order. -/
theorem smoothed_leaves_converge (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    (hK : IsKernel K R)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = mass ρ)
    (hε : ∀ N, 0 < ε N) (hε0 : Tendsto ε atTop (𝓝 0))
    (hεN : Tendsto (fun N : ℕ => N * ε N ^ (d + 1) / Real.log N) atTop atTop)
    (hrank : ∀ δ > 0, ∀ κ > 0, Tendsto (fun N : ℕ =>
      P {ω | κ ≤ rankDev u δ (fun i : Fin N => X i ω)}) atTop (𝓝 0))
    (hη : 0 < η) (hs : 0 < s) :
    ∀ κ > 0, Tendsto (fun N : ℕ =>
      P {ω | κ ≤ leafDev K (ε N) u η s (fun i : Fin N => X i ω)}) atTop (𝓝 0) := by
  intro κ hκ
  obtain ⟨δ, hδ, -, h⟩ := leaves_follow_ranks hρ hu hK hX hind hlaw hε hε0 hεN hη hs
  have h1 : Tendsto (fun N : ℕ => ENNReal.ofReal (1 / (N : ℝ) ^ 2) +
      P {ω | κ ≤ rankDev u δ (fun i : Fin N => X i ω)}) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => ENNReal.ofReal (1 / (N : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h3 := ENNReal.tendsto_ofReal
        (Real.summable_one_div_nat_pow.2 one_lt_two).tendsto_atTop_zero
      rwa [ENNReal.ofReal_zero] at h3
    simpa using h2.add (hrank δ hδ κ hκ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) (h.mono fun N hN => ?_)
  refine (measure_mono (t := {ω | ¬ leafDev K (ε N) u η s (fun i : Fin N => X i ω) ≤
    rankDev u δ (fun i : Fin N => X i ω)} ∪ {ω | κ ≤ rankDev u δ (fun i : Fin N => X i ω)})
      fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add hN le_rfl))
  by_cases hc : leafDev K (ε N) u η s (fun i : Fin N => X i ω) ≤ rankDev u δ (fun i : Fin N => X i ω)
  · exact Or.inr (le_trans hω hc)
  · exact Or.inl hc

/-- **Exponential rate, given the rate of the ranks** (second statement of Theorem 17.7). If, for
every `δ > 0`, almost surely the conditional probability that some rank deviates by more than `δ` is at
most `exp (-θ N)` for `N` large (proved in `RankMain.lean`), then the same
holds for the smoothed leaves. -/
theorem smoothed_leaves_exponential (hρ : IsDensity ρ) (hu : IsTemporalSolution ρ u)
    (hK : IsKernel K R)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = mass ρ)
    (hε : ∀ N, 0 < ε N) (hε0 : Tendsto ε atTop (𝓝 0))
    (hεN : Tendsto (fun N : ℕ => N * ε N ^ (d + 1) / Real.log N) atTop atTop)
    (hrank : ∀ δ > 0, ∃ θ > 0, ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      rankDev u δ (fun i : Fin N => X i ω) ≤ Real.exp (-(θ * N)))
    (hη : 0 < η) (hs : 0 < s) :
    ∃ θ > 0, ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      leafDev K (ε N) u η s (fun i : Fin N => X i ω) ≤ Real.exp (-(θ * N)) := by
  obtain ⟨δ, hδ, h, -⟩ := leaves_follow_ranks hρ hu hK hX hind hlaw hε hε0 hεN hη hs
  obtain ⟨θ, hθ, h2⟩ := hrank δ hδ
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [h, h2] with ω h3 h4
  filter_upwards [h3, h4] with N h5 h6
  exact h5.trans h6

end Random

end EntropicTime.Leaves
