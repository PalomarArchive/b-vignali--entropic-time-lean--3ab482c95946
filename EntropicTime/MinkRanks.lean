module

public import EntropicTime.RanksNo

/-! Minkowski space in light-cone coordinates and the boxes near a null segment. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace RankJump

/-- Minkowski space of dimension `k + 2` in light-cone coordinates `(u, v, w)`, where
`u = t + x`, `v = t - x` and `w` is the transverse part. -/
abbrev Coord (k : ℕ) : Type := ℝ × ℝ × EuclideanSpace ℝ (Fin k)

/-- `Coord k` with the causal order of Minkowski space. -/
def Mink (k : ℕ) : Type := Coord k

namespace Mink
variable {k : ℕ}

noncomputable instance : NormedAddCommGroup (Mink k) := inferInstanceAs (NormedAddCommGroup (Coord k))
noncomputable instance : NormedSpace ℝ (Mink k) := inferInstanceAs (NormedSpace ℝ (Coord k))
noncomputable instance : MeasureSpace (Mink k) := inferInstanceAs (MeasureSpace (Coord k))
instance : BorelSpace (Mink k) := inferInstanceAs (BorelSpace (Coord k))
instance : OpensMeasurableSpace (Mink k) := inferInstanceAs (OpensMeasurableSpace (Coord k))

/-- The light-cone coordinates and the transverse part. -/
def u (x : Mink k) : ℝ := x.1
def v (x : Mink k) : ℝ := x.2.1
def w (x : Mink k) : EuclideanSpace ℝ (Fin k) := x.2.2

/-- Reverse Cauchy–Schwarz inequality in light-cone coordinates. -/
lemma cone_add {F : Type*} [NormedAddCommGroup F] {p q : F} {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : ‖p‖ ^ 2 ≤ a * b) (hq : ‖q‖ ^ 2 ≤ c * d) :
    ‖p + q‖ ^ 2 ≤ (a + c) * (b + d) := by
  have h1 : ‖p + q‖ ≤ ‖p‖ + ‖q‖ := norm_add_le p q
  have h2 : (‖p‖ * ‖q‖) ^ 2 ≤ (a * d) * (c * b) := by
    calc (‖p‖ * ‖q‖) ^ 2 = ‖p‖ ^ 2 * ‖q‖ ^ 2 := by ring
      _ ≤ (a * b) * (c * d) := by gcongr
      _ = _ := by ring
  have h3 : 2 * (‖p‖ * ‖q‖) ≤ a * d + c * b := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (a * d - c * b)]
  have h4 := norm_nonneg (p + q)
  nlinarith [norm_nonneg p, norm_nonneg q]

/-- The causal order: `y` precedes `x` when `x - y` lies in the closed future cone. -/
instance : Preorder (Mink k) where
  le y x := 0 ≤ u x - u y ∧ 0 ≤ v x - v y ∧ ‖w x - w y‖ ^ 2 ≤ (u x - u y) * (v x - v y)
  le_refl x := by simp
  le_trans x y z h1 h2 := by
    obtain ⟨a1, a2, a3⟩ := h1
    obtain ⟨b1, b2, b3⟩ := h2
    refine ⟨by linarith, by linarith, ?_⟩
    have h := cone_add a1 a2 b1 b2 a3 b3
    have e : w y - w x + (w z - w y) = w z - w x := sub_add_sub_cancel' _ _ _
    rw [e] at h
    convert h using 1
    ring

lemma le_def {x y : Mink k} : y ≤ x ↔
    0 ≤ u x - u y ∧ 0 ≤ v x - v y ∧ ‖w x - w y‖ ^ 2 ≤ (u x - u y) * (v x - v y) := Iff.rfl

/-- The chronological relation: `x - y` lies in the open future cone. -/
def Chron (y x : Mink k) : Prop :=
  0 < u x - u y ∧ 0 < v x - v y ∧ ‖w x - w y‖ ^ 2 < (u x - u y) * (v x - v y)

/-- In the coordinates `t = (u + v) / 2`, `x = (u - v) / 2`, the order is the usual one:
`x² + |w|² ≤ t²` and `t ≥ 0`. -/
lemma cone_iff (a b c : ℝ) (hc : 0 ≤ c) :
    (0 ≤ a ∧ 0 ≤ b ∧ c ≤ a * b) ↔
      (0 ≤ (a + b) / 2 ∧ ((a - b) / 2) ^ 2 + c ≤ ((a + b) / 2) ^ 2) := by
  have e : ((a + b) / 2) ^ 2 - ((a - b) / 2) ^ 2 = a * b := by ring
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have h3 : c ≤ a * b := by linarith
    refine ⟨?_, ?_, h3⟩
    · by_contra h
      nlinarith
    · by_contra h
      nlinarith

/-- The point of parameter `s` on the null line `v = 0`, `w = 0`. -/
def null (s : ℝ) : Mink k := (s, 0, 0)

/-- A box around a piece of the null line. -/
def box (I J : Set ℝ) (r : ℝ) : Set (Mink k) := {x | u x ∈ I ∧ v x ∈ J ∧ ‖w x‖ ≤ r}

lemma mem_box {I J : Set ℝ} {r : ℝ} {x : Mink k} :
    x ∈ box I J r ↔ u x ∈ I ∧ v x ∈ J ∧ ‖w x‖ ≤ r := Iff.rfl

lemma box_eq (I J : Set ℝ) (r : ℝ) :
    (box I J r : Set (Coord k)) = I ×ˢ J ×ˢ Metric.closedBall 0 r := by
  refine Set.ext fun x : Coord k => ?_
  change _ ↔ x.1 ∈ I ∧ x.2.1 ∈ J ∧ x.2.2 ∈ Metric.closedBall 0 r
  rw [mem_closedBall_zero_iff]
  rfl

lemma measurable_box {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J) (r : ℝ) :
    MeasurableSet (box I J r : Set (Mink k)) := by
  have h : MeasurableSet (box I J r : Set (Coord k)) := by
    rw [box_eq]
    exact hI.prod (hJ.prod Metric.isClosed_closedBall.measurableSet)
  exact h

/-- The volume of the transverse unit ball. -/
noncomputable def ω (k : ℕ) : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal

lemma ω_pos (k : ℕ) : 0 < ω k :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

lemma volume_box {I J : Set ℝ} {r : ℝ} (hr : 0 < r) :
    volume (box I J r : Set (Mink k)) =
      volume I * (volume J * ENNReal.ofReal (r ^ k * ω k)) := by
  have h1 : volume (box I J r : Set (Mink k)) =
      volume I * (volume J * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) := by
    change (volume.prod (volume.prod volume)) (box I J r : Set (Coord k)) = _
    rw [box_eq, Measure.prod_prod, Measure.prod_prod]
  rw [h1, Measure.addHaar_closedBall _ _ hr.le, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (by positivity), ω, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

lemma norm_eq (x : Mink k) : ‖x‖ = max |u x| (max |v x| ‖w x‖) := rfl

/-- The key inequality: a point `y` in the past of the box near the early part of the null line
is in the chronological past of the box near the later part, unless `v y` is of order `δ`. -/
lemma past_key {g L δ : ℝ} (hg : 0 < g) (hL : 0 < L) (hδ : 0 < δ) {x y z : Mink k}
    (hyx : y ≤ x) (hΔ : u x - u y ≤ L) (hxz : 2 * g ≤ u z - u x)
    (hxv : v x ≤ 2 * δ) (hzv : -(2 * δ) ≤ v z)
    (hxw : ‖w x‖ ^ 2 ≤ g * δ) (hzw : ‖w z‖ ^ 2 ≤ g * δ)
    (hv : v y < -((11 + 8 * L / g) * δ)) : Chron y z := by
  obtain ⟨h1, h2, h3⟩ := hyx
  set D := u x - u y with hD
  set V := -v y with hV
  have hVb : (11 + 8 * L / g) * δ < V := by simp only [hV]; linarith
  have hLg : 0 < L / g := div_pos hL hg
  have hgV : 11 * (g * δ) + 8 * (L * δ) < g * V := by
    have := mul_lt_mul_of_pos_left hVb hg
    have e : g * ((11 + 8 * L / g) * δ) = 11 * (g * δ) + 8 * (L * δ) := by field_simp
    linarith
  have hgδ := mul_pos hg hδ
  have hLδ := mul_pos hL hδ
  have hV2 : 2 * δ < V := by
    have : 0 < 8 * L / g := by positivity
    nlinarith
  have h3' : ‖w x - w y‖ ^ 2 ≤ D * (V + 2 * δ) :=
    h3.trans (mul_le_mul_of_nonneg_left (by simp only [hV]; linarith) h1)
  -- the two transverse steps
  have hα : ‖w z - w x‖ ^ 2 ≤ 4 * (g * δ) := by
    have := norm_sub_le (w z) (w x)
    nlinarith [norm_nonneg (w z - w x), norm_nonneg (w z), norm_nonneg (w x),
      sq_nonneg (‖w z‖ - ‖w x‖)]
  have hsum : ‖w z - w y‖ ≤ ‖w z - w x‖ + ‖w x - w y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hyoung : ‖w z - w y‖ ^ 2 ≤ (1 + L / g) * ‖w z - w x‖ ^ 2 + (1 + g / L) * ‖w x - w y‖ ^ 2 := by
    have a0 := norm_nonneg (w z - w y)
    set α := ‖w z - w x‖
    set β := ‖w x - w y‖
    have e : (1 + L / g) * α ^ 2 + (1 + g / L) * β ^ 2 - (α + β) ^ 2 =
        (L * α - g * β) ^ 2 / (L * g) := by field_simp; ring
    have e2 : 0 ≤ (L * α - g * β) ^ 2 / (L * g) := by positivity
    have e3 : ‖w z - w y‖ ^ 2 ≤ (α + β) ^ 2 := pow_le_pow_left₀ a0 hsum 2
    linarith
  have hb1 : (1 + L / g) * ‖w z - w x‖ ^ 2 ≤ 4 * (g * δ) + 4 * (L * δ) := by
    calc _ ≤ (1 + L / g) * (4 * (g * δ)) := by gcongr
      _ = _ := by field_simp
  have hb2 : (1 + g / L) * ‖w x - w y‖ ^ 2 ≤
      D * V + g * V + 2 * (L * δ) + 2 * (g * δ) := by
    calc _ ≤ (1 + g / L) * (D * (V + 2 * δ)) := by gcongr
      _ = D * V + 2 * (D * δ) + (D / L) * (g * V + 2 * (g * δ)) := by field_simp
      _ ≤ D * V + 2 * (L * δ) + 1 * (g * V + 2 * (g * δ)) := by
          have : D / L ≤ 1 := (div_le_one hL).2 hΔ
          have hgV0 : 0 ≤ g * V + 2 * (g * δ) := by linarith
          gcongr
      _ = _ := by ring
  have hzu : 2 * g + D ≤ u z - u y := by simp only [hD]; linarith
  have hzv' : V - 2 * δ ≤ v z - v y := by simp only [hV]; linarith
  refine ⟨by linarith, by linarith, ?_⟩
  have hfin : (2 * g + D) * (V - 2 * δ) ≤ (u z - u y) * (v z - v y) :=
    mul_le_mul hzu hzv' (by linarith) (by linarith)
  refine lt_of_lt_of_le ?_ hfin
  have hDδ : D * δ ≤ L * δ := by gcongr
  nlinarith

/-- `τ` jumps from `a` to `b` along the null segment `{(s, 0, 0) : s₁ < s < s₂}`: it is at most
`a` before (chronologically) and at least `b` after each point of the segment. -/
def JumpsAlong (τ : Mink k → ℝ) (a b s₁ s₂ : ℝ) : Prop :=
  ∀ s, s₁ < s → s < s₂ → (∀ y, Chron y (null s) → τ y ≤ a) ∧ (∀ x, Chron (null s) x → b ≤ τ x)

@[simp] lemma u_null (s : ℝ) : u (null s : Mink k) = s := rfl
@[simp] lemma v_null (s : ℝ) : v (null s : Mink k) = 0 := rfl
@[simp] lemma w_null (s : ℝ) : w (null s : Mink k) = 0 := rfl

/-- The scale at sample size `N`: its power `k + 2` is `1 / N`. -/
noncomputable def scale (k N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / ((k : ℝ) + 2)))

lemma scale_pos {N : ℕ} (hN : 0 < N) : 0 < scale k N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

lemma scale_pow {N : ℕ} (hN : 0 < N) : scale k N ^ (k + 2) = 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [scale, ← Real.rpow_natCast, ← Real.rpow_mul hN'.le]
  have : -(1 / ((k : ℝ) + 2)) * ((k + 2 : ℕ) : ℝ) = -1 := by
    push_cast
    have : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  rw [this, Real.rpow_neg_one, one_div]

lemma scale_tendsto (k : ℕ) : Tendsto (scale k) atTop (𝓝 0) := by
  have h : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  exact (tendsto_rpow_neg_atTop h).comp tendsto_natCast_atTop_atTop

/-- The boxes and the tube exist in Minkowski space. -/
theorem exists_boxes {μ : Measure (Mink k)} [IsProbabilityMeasure μ] {τ : Mink k → ℝ}
    {K O : Set (Mink k)} {a b s₁ s₂ s₀ m M R : ℝ} (h1 : s₁ < s₀) (h2 : s₀ < s₂)
    (hτ : JumpsAlong τ a b s₁ s₂) (hK : K ∈ 𝓝 (null s₀)) (hO : O ∈ 𝓝 (null s₀))
    (hm : 0 < m) (hmμ : ∀ A ⊆ O, MeasurableSet A → ENNReal.ofReal m * volume A ≤ μ A)
    (hM : 0 ≤ M) (hMμ : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal M * volume A)
    (hR : μ {x | R < ‖x‖} = 0) :
    ∃ c > 0, ∃ C : ℝ, ∃ B B' T : ℕ → Set (Mink k),
      ∀ᶠ N in atTop, Boxes μ τ K a b c C N (B N) (B' N) (T N) := by
  obtain ⟨r, hr, hrKO⟩ := Metric.mem_nhds_iff.1 (inter_mem hK hO)
  -- the length `g` of the boxes
  set g := min (r / 4) (min ((s₀ - s₁) / 4) ((s₂ - s₀) / 4)) with hgdef
  have hg : 0 < g := by
    refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hgr : g ≤ r / 4 := min_le_left _ _
  have hg1 : g ≤ (s₀ - s₁) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hg2 : g ≤ (s₂ - s₀) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set R' := max R (|s₀| + 2 * g) with hR'
  have hR'0 : 0 < R' := lt_of_lt_of_le (by have := abs_nonneg s₀; linarith) (le_max_right _ _)
  set L := 2 * R' with hLdef
  have hL : 0 < L := by linarith
  set A := 11 + 8 * L / g with hA
  have hA0 : 0 < A := by positivity
  set q := √g + √(L * (A + 2)) with hq
  have hq0 : 0 < q := by have := Real.sqrt_pos.2 hg; positivity
  have hsg : 0 < √g := Real.sqrt_pos.2 hg
  let e : ℕ → ℝ := scale k
  let B : ℕ → Set (Mink k) := fun N =>
    box (Set.Icc (s₀ - 2 * g) (s₀ - g)) (Set.Icc (e N ^ 2) (2 * e N ^ 2)) (√g / 2 * e N)
  let B' : ℕ → Set (Mink k) := fun N =>
    box (Set.Icc (s₀ + g) (s₀ + 2 * g)) (Set.Icc (-(2 * e N ^ 2)) (-(e N ^ 2))) (√g / 2 * e N)
  let S : ℕ → Set (Mink k) := fun N =>
    box (Set.Icc (-R') R') (Set.Icc (-(A * e N ^ 2)) (2 * e N ^ 2)) (q * e N)
  let F : Set (Mink k) := {x | R < ‖x‖}
  have hF : MeasurableSet F := measurableSet_lt measurable_const measurable_norm
  refine ⟨m * (g * ((√g / 2) ^ k * ω k)), by have := ω_pos k; positivity,
    M * (L * ((A + 2) * (q ^ k * ω k))), B, B', fun N => S N ∪ F, ?_⟩
  have hsmall : ∀ᶠ N : ℕ in atTop, 2 * e N ^ 2 < r ∧ √g / 2 * e N < r := by
    have t1 : Tendsto (fun N => 2 * e N ^ 2) atTop (𝓝 (2 * 0 ^ 2)) :=
      ((scale_tendsto k).pow 2).const_mul 2
    have t2 : Tendsto (fun N => √g / 2 * e N) atTop (𝓝 (√g / 2 * 0)) :=
      (scale_tendsto k).const_mul _
    exact (t1.eventually (gt_mem_nhds (by simpa using hr))).and
      (t2.eventually (gt_mem_nhds (by simpa using hr)))
  filter_upwards [hsmall, eventually_gt_atTop 0] with N ⟨hN1, hN2⟩ hN0
  have he : 0 < e N := scale_pos hN0
  have he2 : 0 < e N ^ 2 := by positivity
  have hpow : e N ^ 2 * e N ^ k = 1 / N := by rw [← scale_pow (k := k) hN0]; ring
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hrad : 0 < √g / 2 * e N := by positivity
  have hsq : ∀ t : ℝ, 0 ≤ t → t ≤ √g / 2 * e N → t ^ 2 ≤ g * e N ^ 2 / 4 := by
    intro t ht0 ht
    calc t ^ 2 ≤ (√g / 2 * e N) ^ 2 := pow_le_pow_left₀ ht0 ht 2
      _ = (√g) ^ 2 * e N ^ 2 / 4 := by ring
      _ = _ := by rw [Real.sq_sqrt hg.le]
  have hge : 0 < g * e N ^ 2 := by positivity
  -- both boxes lie in the ball of radius `r`
  have hball : ∀ x : Mink k, |u x - s₀| ≤ 2 * g → |v x| ≤ 2 * e N ^ 2 → ‖w x‖ ≤ √g / 2 * e N →
      x ∈ K ∩ O := by
    intro x hx1 hx2 hx3
    refine hrKO ?_
    rw [mem_ball_iff_norm, norm_eq]
    have e1 : u (x - null s₀) = u x - s₀ := rfl
    have e2 : v (x - null s₀) = v x - 0 := rfl
    have e3 : w (x - null s₀) = w x - 0 := rfl
    rw [e1, e2, e3, sub_zero, sub_zero]
    exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
  have hBK : B N ⊆ K ∩ O := by
    rintro x ⟨hx1, hx2, hx3⟩
    refine hball x ?_ ?_ hx3
    · rw [abs_le]; exact ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
    · rw [abs_le]; exact ⟨by linarith [hx2.1], hx2.2⟩
  have hBK' : B' N ⊆ K ∩ O := by
    rintro x ⟨hx1, hx2, hx3⟩
    refine hball x ?_ ?_ hx3
    · rw [abs_le]; exact ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
    · rw [abs_le]; exact ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
  have hBm : MeasurableSet (B N) := measurable_box measurableSet_Icc measurableSet_Icc _
  have hBm' : MeasurableSet (B' N) := measurable_box measurableSet_Icc measurableSet_Icc _
  have hSm : MeasurableSet (S N) := measurable_box measurableSet_Icc measurableSet_Icc _
  have hmassB : ∀ A' : Set (Mink k), MeasurableSet A' → A' ⊆ O →
      volume A' = ENNReal.ofReal (g * (e N ^ 2 * ((√g / 2 * e N) ^ k * ω k))) →
      m * (g * ((√g / 2) ^ k * ω k)) / N ≤ μ.real A' := by
    intro A' h1 h2 h3
    have h4 := hmμ A' h2 h1
    rw [h3, ← ENNReal.ofReal_mul hm.le] at h4
    rw [measureReal_def]
    refine le_of_eq_of_le ?_ ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h4)
    rw [div_eq_mul_one_div, ← hpow, mul_pow]
    ring
  have hω := ω_pos k
  refine ⟨hBm, hBm', hSm.union hF, ?_, fun x hx => (hBK hx).1, fun x hx => (hBK' hx).1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hx'
    have := hx.2.1.1
    have := hx'.2.1.2
    linarith
  · rintro x ⟨hx1, hx2, hx3⟩
    refine (hτ (s₀ - 3 * g) (by linarith) (by linarith)).2 x ?_
    have := hsq _ (norm_nonneg _) hx3
    refine ⟨by simp; linarith [hx1.1], by simp; linarith [hx2.1], ?_⟩
    simp only [u_null, v_null, w_null, sub_zero]
    have h5 : g * e N ^ 2 ≤ (u x - (s₀ - 3 * g)) * v x :=
      mul_le_mul (by linarith [hx1.1]) hx2.1 he2.le (by linarith [hx1.1])
    linarith
  · rintro z ⟨hz1, hz2, hz3⟩
    refine (hτ (s₀ + 3 * g) (by linarith) (by linarith)).1 z ?_
    have := hsq _ (norm_nonneg _) hz3
    refine ⟨by simp; linarith [hz1.2], by simp; linarith [hz2.2], ?_⟩
    simp only [u_null, v_null, w_null, zero_sub, norm_neg]
    have h5 : g * e N ^ 2 ≤ (s₀ + 3 * g - u z) * (-v z) :=
      mul_le_mul (by linarith [hz1.2]) (by linarith [hz2.2]) he2.le (by linarith [hz1.2])
    linarith
  · rintro x ⟨hx1, -, -⟩ z ⟨hz1, -, -⟩ hzx
    have := hzx.le.1
    linarith [hx1.2, hz1.1]
  · rintro x ⟨hx1, hx2, hx3⟩ z ⟨hz1, hz2, hz3⟩ y hyx hyT
    have hyR : ‖y‖ ≤ R' := by
      by_contra h
      exact hyT (Or.inr (lt_of_le_of_lt (le_max_left _ _) (not_le.1 h)))
    have hyu : |u y| ≤ R' := by
      rw [norm_eq] at hyR
      exact (le_max_left _ _).trans hyR
    have hxu : u x ≤ R' := by
      have h3 : |s₀| + 2 * g ≤ R' := le_max_right _ _
      have := le_abs_self s₀
      linarith [hx1.2]
    have hΔ : u x - u y ≤ L := by linarith [(abs_le.1 hyu).1]
    have hxw := hsq _ (norm_nonneg _) hx3
    have hzw := hsq _ (norm_nonneg _) hz3
    by_cases hv : v y < -(A * e N ^ 2)
    · have h5 := past_key hg hL he2 hyx.le hΔ (z := z) (by linarith [hx1.2, hz1.1]) hx2.2 hz2.1
        (by linarith) (by linarith) hv
      refine ⟨⟨h5.1.le, h5.2.1.le, h5.2.2.le⟩, fun h6 => ?_⟩
      have := h6.1
      linarith [h5.1]
    · exfalso
      refine hyT (Or.inl ⟨abs_le.1 hyu, ⟨not_lt.1 hv, ?_⟩, ?_⟩)
      · have := hyx.le.2.1
        linarith [hx2.2]
      · obtain ⟨p1, p2, p3⟩ := hyx.le
        have h6 : ‖w x - w y‖ ^ 2 ≤ (√(L * (A + 2)) * e N) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          calc _ ≤ (u x - u y) * (v x - v y) := p3
            _ ≤ L * ((A + 2) * e N ^ 2) := by
                refine mul_le_mul hΔ ?_ p2 hL.le
                have := not_lt.1 hv
                linarith [hx2.2]
            _ = _ := by ring
        have h7 := abs_le_of_sq_le_sq' h6 (by positivity) |>.2
        have h8 : ‖w y‖ ≤ ‖w x‖ + ‖w x - w y‖ := by
          have := norm_sub_le (w x) (w x - w y)
          rwa [sub_sub_cancel] at this
        have : √g / 2 * e N ≤ √g * e N := by nlinarith
        calc ‖w y‖ ≤ √g * e N + √(L * (A + 2)) * e N := by linarith
          _ = q * e N := by rw [hq]; ring
  · refine hmassB _ hBm (fun x hx => (hBK hx).2) ?_
    rw [volume_box hrad, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  · refine hmassB _ hBm' (fun x hx => (hBK' hx).2) ?_
    rw [volume_box hrad, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  · have hsub : B N ∪ B' N ∪ (S N ∪ F) ⊆ S N ∪ F := by
      have hR2 : |s₀| + 2 * g ≤ R' := le_max_right _ _
      have ha1 := le_abs_self s₀
      have ha2 := neg_abs_le s₀
      have hAe : 2 * e N ^ 2 ≤ A * e N ^ 2 := by
        have : (2 : ℝ) ≤ A := by
          have : 0 < 8 * L / g := by positivity
          linarith
        gcongr
      have hqe : √g / 2 * e N ≤ q * e N := by
        have := Real.sqrt_nonneg (L * (A + 2))
        gcongr
        linarith
      rintro x ((⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩) | hx)
      · refine Or.inl ⟨⟨by linarith [hx1.1], by linarith [hx1.2]⟩, ⟨?_, hx2.2⟩, hx3.trans hqe⟩
        linarith [hx2.1]
      · refine Or.inl ⟨⟨by linarith [hx1.1], by linarith [hx1.2]⟩, ⟨?_, ?_⟩, hx3.trans hqe⟩
        · linarith [hx2.1]
        · linarith [hx2.2]
      · exact hx
    have h3 : μ (B N ∪ B' N ∪ (S N ∪ F)) ≤ μ (S N) := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [show μ F = 0 from hR, add_zero]
    have h4 := h3.trans (hMμ _ hSm)
    rw [volume_box (by positivity), Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by nlinarith), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul hM] at h4
    rw [measureReal_def]
    have e5 : M * ((R' - -R') * ((2 * e N ^ 2 - -(A * e N ^ 2)) * ((q * e N) ^ k * ω k))) =
        M * (L * ((A + 2) * (q ^ k * ω k))) / N := by
      rw [div_eq_mul_one_div _ (N : ℝ), ← hpow, mul_pow]
      ring
    rw [e5] at h4
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h4

end Mink
end RankJump
