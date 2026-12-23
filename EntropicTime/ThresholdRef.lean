module

public import Mathlib
public import EntropicTime.ThresholdCone

/-!
# The reference multiplier and the monotone function

`gg` is an explicit multiplier with `gg q(df)` bounded above and below. `W` is a bounded function which
increases along the trajectories fast enough to control all the error terms; it replaces the count of the
passages through the regions of the article.
-/

@[expose] public section

open Real Set Filter Topology
open scoped ContDiff

namespace EntropicTime.Threshold
namespace Prof
variable {k : ℕ} (P : Prof k)

/-- The reference multiplier: `1` outside the cone, `s / (s + A²)` in the core and `α H(τ)` in the
oscillating tail. -/
noncomputable def gg (u v s : ℝ) : ℝ := P.β (al v s) + (1 - P.β (al v s)) *
  ((1 - P.β (P.y u v s)) * (s / (s + P.A 0 0 0 u v s ^ 2)) +
    P.β (P.y u v s) * (al v s * P.H (P.ta v s)))

variable {u v s : ℝ}

lemma T_of_al_le (hv : 0 < v) (hs : 0 < s) (h : al v s ≤ 1) :
    P.T u v s = P.Th (P.y u v s) (P.p0 u v s) (P.ta v s) := by
  have hz := P.hβ_zero _ (abs_le.2 ⟨by linarith [al_pos hv hs], h⟩)
  simp [T, hz.1, hz.2.1]

lemma S_sq (hv : 0 < v) (hs : 0 < s) : S v s ^ 2 = 4 * s / al v s := by
  unfold S al; field_simp; norm_num

lemma core_eq (hv : 0 < v) (hs : 0 < s) : s / (s + P.A 0 0 0 u v s ^ 2) =
    al v s / (al v s + 4 * P.y u v s ^ 2) := by
  have h1 := al_pos hv hs
  have h2 : P.A 0 0 0 u v s = P.y u v s * S v s := (P.y_mul_S hv hs).symm
  have h3 : P.A 0 0 0 u v s ^ 2 = P.y u v s ^ 2 * (4 * s / al v s) := by
    rw [h2, mul_pow, S_sq hv hs]
  rw [h3, div_eq_div_iff (by positivity) (by positivity)]
  field_simp

lemma core_mem (hv : 0 < v) (hs : 0 < s) : 0 < s / (s + P.A 0 0 0 u v s ^ 2) ∧
    s / (s + P.A 0 0 0 u v s ^ 2) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (P.A 0 0 0 u v s)])⟩

/-- The constant in the lower bound of the multiplier in the layer. -/
noncomputable def cg : ℝ := 1 / (P.L * (P.Λ + 4 * P.Λ ^ 2))

lemma cg_pos : 0 < P.cg := by
  have := P.hL; have := P.hΛ
  unfold cg; positivity

lemma cg_le : P.cg ≤ 1 / P.L ∧ P.cg ≤ 1 / (P.Λ + 4 * P.Λ ^ 2) ∧ P.cg ≤ 1 := by
  have h1 := P.hL; have h2 := P.hΛ
  have h3 : 1 ≤ P.Λ + 4 * P.Λ ^ 2 := by nlinarith
  unfold cg
  refine ⟨one_div_le_one_div_of_le (by linarith) (by nlinarith),
    one_div_le_one_div_of_le (by linarith) (by nlinarith), ?_⟩
  rw [div_le_one (by positivity)]; nlinarith

lemma inner_ge (hv : 0 < v) (hs : 0 < s) (hy : 1 ≤ P.y u v s) (ha : al v s ≤ P.Λ) :
    P.cg * al v s ≤ (1 - P.β (P.y u v s)) * (s / (s + P.A 0 0 0 u v s ^ 2)) +
      P.β (P.y u v s) * (al v s * P.H (P.ta v s)) := by
  have h1 := P.hβ_mem (P.y u v s)
  have h2 := P.cg_le; have h3 := P.cg_pos
  have ha0 := al_pos hv hs
  have hL := P.hL; have hΛ := P.hΛ
  have h4 : P.cg * al v s ≤ al v s * P.H (P.ta v s) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (h2.1.trans ?_) ha0.le
    rw [one_div]; exact (P.hHL _).1
  by_cases hyΛ : P.Λ ≤ P.y u v s
  · rw [(P.hβ_one _ hyΛ).1]; linarith
  · push Not at hyΛ
    have h5 : P.cg * al v s ≤ s / (s + P.A 0 0 0 u v s ^ 2) := by
      rw [P.core_eq hv hs, div_eq_mul_one_div, mul_comm]
      refine mul_le_mul_of_nonneg_left (h2.2.1.trans ?_) ha0.le
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h6 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 h1.2)
    have h7 := mul_le_mul_of_nonneg_left h4 h1.1
    linarith

lemma gg_lower (hv : 0 < v) (hs : 0 < s) : 0 < P.gg u v s ∧
    (1 ≤ P.y u v s → al v s ≤ P.Λ → P.cg * al v s / P.Λ ≤ P.gg u v s) ∧
    (1 ≤ al v s → P.cg / 5 ≤ P.gg u v s) := by
  have h0 := P.hβ_mem (al v s)
  have h1 := P.hβ_mem (P.y u v s)
  have h2 := P.cg_le; have h3 := P.cg_pos
  have ha0 := al_pos hv hs
  have hc := P.core_mem (u := u) hv hs
  have hH : 0 < P.H (P.ta v s) := lt_of_lt_of_le (inv_pos.2 (by linarith [P.hL])) (P.hHL _).1
  have hΛ := P.hΛ
  set I := (1 - P.β (P.y u v s)) * (s / (s + P.A 0 0 0 u v s ^ 2)) +
      P.β (P.y u v s) * (al v s * P.H (P.ta v s)) with hI
  have hI0 : 0 < I := by
    rcases h1.1.eq_or_lt with h | h
    · rw [hI, ← h]; linarith [hc.1]
    · have := mul_pos h (mul_pos ha0 hH)
      have := mul_nonneg (sub_nonneg.2 h1.2) hc.1.le
      linarith
  have hgg : P.gg u v s = P.β (al v s) + (1 - P.β (al v s)) * I := rfl
  have hmin : ∀ m : ℝ, m ≤ 1 → m ≤ I → m ≤ P.gg u v s := by
    intro m hm1 hm2
    rw [hgg]
    have := mul_le_mul_of_nonneg_left hm2 (sub_nonneg.2 h0.2)
    have := mul_le_mul_of_nonneg_left hm1 h0.1
    linarith
  refine ⟨lt_of_lt_of_le (lt_min one_pos hI0) (hmin _ (min_le_left _ _) (min_le_right _ _)),
    fun hy ha => ?_, fun ha => ?_⟩
  · have h4 := P.inner_ge hv hs hy ha
    refine hmin _ ?_ ?_
    · rw [div_le_one (by linarith)]
      calc P.cg * al v s ≤ 1 * P.Λ := mul_le_mul h2.2.2 ha ha0.le (by norm_num)
        _ = P.Λ := one_mul _
    · refine le_trans ?_ h4
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_pos h3 ha0]
  · by_cases haΛ : P.Λ ≤ al v s
    · rw [hgg, (P.hβ_one _ haΛ).1]; linarith [h2.2.2]
    push Not at haΛ
    by_cases hy : P.y u v s ≤ 1
    · have hy0 := P.y_nonneg (u := u) hv hs
      have h5 : 1 / 5 ≤ s / (s + P.A 0 0 0 u v s ^ 2) := by
        rw [P.core_eq hv hs, div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      have h6 : I = s / (s + P.A 0 0 0 u v s ^ 2) := by
        rw [hI, (P.hβ_zero _ (abs_le.2 ⟨by linarith, hy⟩)).1]; ring
      refine hmin _ (by linarith [h2.2.2]) ?_
      rw [h6]; linarith [h2.2.2]
    · push Not at hy
      refine hmin _ (by linarith [h2.2.2]) (le_trans ?_ (P.inner_ge hv hs hy.le haΛ.le))
      nlinarith

/-- `r = 4 T / α`; the square of the gradient is comparable to `1 + r`. -/
noncomputable def rr (u v s : ℝ) : ℝ := 4 * P.T u v s / al v s

lemma rr_mem (hv : 0 < v) (hs : 0 < s) : 0 ≤ P.rr u v s ∧ (1 ≤ al v s → 1 + P.rr u v s ≤ 409) ∧
    al v s * (1 + P.rr u v s) = al v s + 4 * P.T u v s := by
  have ha0 := al_pos hv hs
  obtain ⟨-, T0, T1, -⟩ := P.T_c (u := u) hv hs
  refine ⟨by unfold rr; positivity, fun ha => ?_, by unfold rr; field_simp⟩
  have : P.rr u v s ≤ 408 := by unfold rr; rw [div_le_iff₀ ha0]; nlinarith
  linarith

lemma gg_mul_lower (hv : 0 < v) (hs : 0 < s) :
    P.cg / (400 * P.Λ) ≤ P.gg u v s * (1 + P.rr u v s) := by
  have hΛ := P.hΛ; have h3 := P.cg_pos; have h2 := P.cg_le
  have ha0 := al_pos hv hs
  have hy0 := P.y_nonneg (u := u) hv hs
  obtain ⟨gp, gl, gl2⟩ := P.gg_lower (u := u) hv hs
  have hlay := P.layer (t := P.ta v s) hy0 (P.p0_mem u v s)
  obtain ⟨hr0, -, her⟩ := P.rr_mem (u := u) hv hs
  have hsm : P.cg / (400 * P.Λ) ≤ P.cg / 5 := by gcongr; linarith
  by_cases ha : 1 ≤ al v s
  · have := gl2 ha
    have := mul_nonneg gp.le hr0
    linarith
  push Not at ha
  have hT := P.T_of_al_le (u := u) hv hs ha.le
  have hz := P.hβ_zero _ (abs_le.2 ⟨by linarith, ha.le⟩ : |al v s| ≤ 1)
  by_cases hy : P.y u v s ≤ 1
  · have hz' := P.hβ_zero _ (abs_le.2 ⟨by linarith, hy⟩ : |P.y u v s| ≤ 1)
    have e : P.gg u v s = al v s / (al v s + 4 * P.y u v s ^ 2) := by
      rw [← P.core_eq hv hs]; simp [gg, hz.1, hz'.1]
    have hT' : P.y u v s ^ 2 / 32 ≤ P.T u v s := by
      rw [hT, (hlay.2.2.2.2.1 hy).1]; exact w0_ge hy0 hy
    have h5 : (al v s + 4 * P.y u v s ^ 2) / 32 ≤ al v s * (1 + P.rr u v s) := by
      rw [her]; linarith
    have h6 : 1 / 32 ≤ P.gg u v s * (1 + P.rr u v s) := by
      rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have h7 : P.cg / (400 * P.Λ) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [h2.2.2]
    linarith
  · push Not at hy
    have hT' : 1 / 40 ≤ P.T u v s := by rw [hT]; exact hlay.2.2.2.2.2 hy.le
    have h5 := gl hy.le (by linarith)
    have h6 : P.cg * al v s / P.Λ * P.rr u v s ≤ P.gg u v s * P.rr u v s :=
      mul_le_mul_of_nonneg_right h5 hr0
    have h7 : P.cg * al v s / P.Λ * P.rr u v s = P.cg / P.Λ * (4 * P.T u v s) := by
      unfold rr; field_simp
    have h8 : P.cg / P.Λ * (1 / 10) ≤ P.cg / P.Λ * (4 * P.T u v s) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 : P.cg / (400 * P.Λ) ≤ P.cg / P.Λ * (1 / 10) := by
      have : P.cg / (400 * P.Λ) = P.cg / P.Λ * (1 / 400) := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    linarith

lemma core_mul_upper (hv : 0 < v) (hs : 0 < s) :
    s / (s + P.A 0 0 0 u v s ^ 2) * (1 + P.rr u v s) ≤ 409 := by
  have ha0 := al_pos hv hs
  have hc := P.core_mem (u := u) hv hs
  have hy0 := P.y_nonneg (u := u) hv hs
  have hlay := P.layer (t := P.ta v s) hy0 (P.p0_mem u v s)
  obtain ⟨hr0, hr1, her⟩ := P.rr_mem (u := u) hv hs
  obtain ⟨-, T0, T1, -⟩ := P.T_c (u := u) hv hs
  by_cases ha : 1 ≤ al v s
  · calc _ ≤ 1 * 409 := mul_le_mul hc.2 (hr1 ha) (by linarith) (by norm_num)
      _ = _ := by norm_num
  push Not at ha
  have hT := P.T_of_al_le (u := u) hv hs ha.le
  rw [P.core_eq hv hs, div_mul_eq_mul_div, div_le_iff₀ (by positivity), her]
  by_cases hy : P.y u v s ≤ 1
  · rw [hT, (hlay.2.2.2.2.1 hy).1]
    have h1 := w0_le (P.y u v s)
    have h2 := sq_nonneg (P.y u v s)
    linarith
  · push Not at hy
    have : 1 ≤ P.y u v s ^ 2 := by nlinarith
    linarith

lemma gg_mul_upper (hv : 0 < v) (hs : 0 < s) :
    P.gg u v s * (1 + P.rr u v s) ≤ P.L * (P.Λ + 408) + 818 := by
  have hL := P.hL; have hΛ := P.hΛ
  have h0 := P.hβ_mem (al v s)
  have h1 := P.hβ_mem (P.y u v s)
  have ha0 := al_pos hv hs
  have hH1 := P.hHL (P.ta v s)
  obtain ⟨hr0, hr1, her⟩ := P.rr_mem (u := u) hv hs
  obtain ⟨-, T0, T1, -⟩ := P.T_c (u := u) hv hs
  have hcr := P.core_mul_upper (u := u) hv hs
  have h50 : 0 ≤ P.L * (P.Λ + 408) := by positivity
  have hβr : P.β (al v s) * (1 + P.rr u v s) ≤ 409 := by
    by_cases ha : al v s ≤ 1
    · rw [(P.hβ_zero _ (abs_le.2 ⟨by linarith, ha⟩)).1]; norm_num
    · push Not at ha
      calc _ ≤ 1 * 409 := mul_le_mul h0.2 (hr1 ha.le) (by linarith) (by norm_num)
        _ = _ := by norm_num
  by_cases hΛ' : P.Λ ≤ al v s
  · have e : P.gg u v s = 1 := by simp [gg, (P.hβ_one _ hΛ').1]
    have := hr1 (by linarith)
    rw [e]; linarith
  push Not at hΛ'
  have h5 : al v s * P.H (P.ta v s) * (1 + P.rr u v s) ≤ P.L * (P.Λ + 408) := by
    have : al v s * P.H (P.ta v s) * (1 + P.rr u v s) =
        P.H (P.ta v s) * (al v s * (1 + P.rr u v s)) := by ring
    rw [this, her]
    exact mul_le_mul hH1.2.1 (by linarith) (by positivity) (by linarith)
  have h6 : ((1 - P.β (P.y u v s)) * (s / (s + P.A 0 0 0 u v s ^ 2)) +
      P.β (P.y u v s) * (al v s * P.H (P.ta v s))) * (1 + P.rr u v s) ≤
        409 + P.L * (P.Λ + 408) := by
    have a1 := mul_le_mul_of_nonneg_left hcr (sub_nonneg.2 h1.2)
    have a2 := mul_le_mul_of_nonneg_left h5 h1.1
    have a3 := mul_le_mul_of_nonneg_right h1.2 h50
    have a4 := h1.1
    linarith
  unfold gg
  set I := (1 - P.β (P.y u v s)) * (s / (s + P.A 0 0 0 u v s ^ 2)) +
      P.β (P.y u v s) * (al v s * P.H (P.ta v s))
  have h9 : (P.β (al v s) + (1 - P.β (al v s)) * I) * (1 + P.rr u v s) =
      P.β (al v s) * (1 + P.rr u v s) + (1 - P.β (al v s)) * (I * (1 + P.rr u v s)) := by ring
  rw [h9]
  have h10 := mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 h0.2)
  have h11 := mul_nonneg h0.1 (show 0 ≤ 409 + P.L * (P.Λ + 408) by linarith)
  linarith

/-- **The reference density `gg q(df)` is bounded above and below.** -/
theorem gg_mem : ∃ m M : ℝ, 0 < m ∧ ∀ u v s, 0 < v → 0 < s →
    m * s ≤ P.gg u v s * P.sq u v s ∧ P.gg u v s * P.sq u v s ≤ M * s := by
  have hL := P.hL; have hΛ := P.hΛ; have h3 := P.cg_pos
  refine ⟨P.cg / (400 * P.Λ) / 10 ^ 4, 9 * (P.L * (P.Λ + 408) + 818), by positivity,
    fun u v s hv hs => ?_⟩
  obtain ⟨-, -, g1, g2, -, g3, g4⟩ := P.cone (u := u) hv hs
  have gp := (P.gg_lower (u := u) hv hs).1
  have ha0 := al_pos hv hs
  have hS2 : S v s ^ 2 * P.T u v s = s * P.rr u v s := by
    rw [S_sq hv hs]; unfold rr; field_simp
  have hr0 := (P.rr_mem (u := u) hv hs).1
  have lower := P.gg_mul_lower (u := u) hv hs
  have upper := P.gg_mul_upper (u := u) hv hs
  rw [hS2] at g3 g4
  have hsr := mul_nonneg hs.le hr0
  constructor
  · have h5 : s * (1 + P.rr u v s) ≤ 10 ^ 4 * P.sq u v s := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 gp.le
    have h7 := mul_le_mul_of_nonneg_left lower hs.le
    have h8 : P.cg / (400 * P.Λ) / 10 ^ 4 * s = s * (P.cg / (400 * P.Λ)) / 10 ^ 4 := by ring
    rw [h8, div_le_iff₀ (by norm_num)]
    linarith
  · have h5 : P.sq u v s ≤ 9 * (s * (1 + P.rr u v s)) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 gp.le
    have h7 := mul_le_mul_of_nonneg_left upper hs.le
    linarith

/-! ### The monotone function -/

/-- `s (df)♯ · ∇ y` and `s (df)♯ · ∇ ln α / 2`. -/
noncomputable def Gy (u v s : ℝ) : ℝ := P.FN u v s * P.A 1 0 0 u v s +
  P.FU u v s * (P.A 0 0 0 u v s + v * P.A 0 1 0 u v s) -
  4 * P.FD u v s * (-P.y u v s + v / 2 * P.A 0 0 1 u v s)
noncomputable def Ga (u v s : ℝ) : ℝ := S v s * P.FU u v s + 2 * P.FD u v s

lemma c_abs (hv : 0 < v) (hs : 0 < s) : |P.c u v s| ≤ 8 := by
  obtain ⟨h1, h2, h3, -⟩ := P.T_c (u := u) hv hs
  rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_left (by norm_num)]
  nlinarith

lemma T_c_small (hv : 0 < v) (hs : 0 < s) (hy : P.y u v s ≤ 1) :
    P.T u v s ≤ 2 * P.y u v s ∧ |P.c u v s| ≤ 2 * P.y u v s := by
  have hy0 := P.y_nonneg (u := u) hv hs
  have hlay := (P.layer (t := P.ta v s) hy0 (P.p0_mem u v s)).2.2.2.2.1 hy
  have h2 := P.x2_mem (u := u) hv hs
  have h3 := P.hβ_mem (al v s)
  have h4 := (P.eh_mem (t := P.ta v s) hy0 (P.p0_mem u v s)).2.2
  have h5 := w0_mem (P.y u v s)
  have h6 := w0_le (P.y u v s)
  have h7 : w0 (P.y u v s) ≤ P.y u v s := by nlinarith
  have h8 : (1 - P.β (al v s)) * w0 (P.y u v s) ≤ P.y u v s := by nlinarith [h3.1, h3.2]
  have h9 : 0 ≤ (1 - P.β (al v s)) * w0 (P.y u v s) := mul_nonneg (by linarith [h3.2]) h5.1
  unfold T c
  rw [hlay.1, hlay.2, abs_of_nonneg (by linarith [h2.1])]
  constructor <;> linarith [h2.2.1]

/-- `S T` and `S |c|` are bounded by the amplitude. -/
lemma ST_le (hv : 0 < v) (hs : 0 < s) : S v s * P.T u v s ≤ 102 * P.A 0 0 0 u v s ∧
    S v s * |P.c u v s| ≤ 8 * P.A 0 0 0 u v s := by
  have hS := S_pos hv hs
  have hy0 := P.y_nonneg (u := u) hv hs
  have e := P.y_mul_S (u := u) hv hs
  have hA := P.A_nonneg u v s
  obtain ⟨-, h2, h3, -⟩ := P.T_c (u := u) hv hs
  have h4 := P.c_abs (u := u) hv hs
  by_cases hy : P.y u v s ≤ 1
  · obtain ⟨a1, a2⟩ := P.T_c_small hv hs hy
    have b1 := mul_le_mul_of_nonneg_left a1 hS.le
    have b2 := mul_le_mul_of_nonneg_left a2 hS.le
    constructor <;> nlinarith
  · push Not at hy
    have h5 : S v s ≤ P.A 0 0 0 u v s := by nlinarith
    have b1 := mul_le_mul_of_nonneg_left h3 hS.le
    have b2 := mul_le_mul_of_nonneg_left h4 hS.le
    constructor <;> linarith

lemma y_mul_s (hv : 0 < v) (hs : 0 < s) : P.y u v s * s = P.A 0 0 0 u v s * v / 2 := by
  unfold y; field_simp

lemma Gy_ge (hv : 0 < v) (hs : 0 < s) :
    2 / 5 * P.A 0 0 0 u v s - (v + s) ≤ P.Gy u v s := by
  obtain ⟨θ, hθ, hN⟩ := P.FN_eq (u := u) hv hs
  obtain ⟨θ', h1, h2, h3, hD⟩ := P.FD_eq (u := u) hv hs
  have hU := abs_le.1 (P.FU_mem (u := u) hv hs)
  obtain ⟨-, T0, -, g4⟩ := P.T_c (u := u) hv hs
  have hc := P.c_abs (u := u) hv hs
  obtain ⟨hT, -⟩ := P.ST_le (u := u) hv hs
  have hS := S_pos hv hs
  have e := S_mul_v (s := s) hv
  have hA := P.A_nonneg u v s
  have hy0 := P.y_nonneg (u := u) hv hs
  have e2 := P.y_mul_S (u := u) hv hs
  have e3 := P.y_mul_s (u := u) hv hs
  have s1 := P.A_small (i := 1) (j := 0) (l := 0) (by norm_num) (by norm_num) (by norm_num) u v s
  have s2 := P.A_small (i := 0) (j := 1) (l := 0) (by norm_num) (by norm_num) (by norm_num) u v s
  have s3 := P.A_small (i := 0) (j := 0) (l := 1) (by norm_num) (by norm_num) (by norm_num) u v s
  have s4 := (le_abs_self _).trans
    (P.A_small (i := 0) (j := 0) (l := 0) (by norm_num) (by norm_num) (by norm_num) u v s)
  unfold Gy
  rw [hN, hD]
  generalize P.T u v s = T at *
  generalize P.c u v s = c at *
  generalize P.FU u v s = U at *
  generalize P.A 1 0 0 u v s = A1 at *
  generalize P.A 0 1 0 u v s = A2 at *
  generalize P.A 0 0 1 u v s = A3 at *
  generalize P.A 0 0 0 u v s = A at *
  generalize P.y u v s = y at *
  generalize S v s = S at *
  have hθ' := abs_le.1 hθ
  have hST : 0 ≤ S * T := mul_nonneg hS.le T0
  -- the terms
  have t1 : |(v * (1 + θ) + S * T) * A1| ≤ (2 * v + 102 * A) * (1 / 10 ^ 8) := by
    rw [abs_mul]
    refine mul_le_mul ?_ s1 (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  have t2 : |U * (v * A2)| ≤ 2 * (v * (1 / 10 ^ 8)) := by
    rw [abs_mul, abs_mul, abs_of_pos hv]
    refine mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) ?_ (by positivity) (by norm_num)
    exact mul_le_mul_of_nonneg_left s2 hv.le
  have t3 : (1 - 1 / 10 ^ 7) * A ≤ U * A := mul_le_mul_of_nonneg_right (by linarith) hA
  have t4 : |y * θ'| ≤ 1 / 10 ^ 7 * (A * v / 2) := by
    rw [abs_mul, abs_of_nonneg hy0]
    calc _ ≤ y * (1 / 10 ^ 7 * s) := mul_le_mul_of_nonneg_left h1 hy0
      _ = 1 / 10 ^ 7 * (y * s) := by ring
      _ = _ := by rw [e3]
  have t5 : A * c ≤ 127 / 1000 * A := by nlinarith
  have t6 : |v * A3 * θ'| ≤ v * (1 / 10 ^ 8) * (1 / 10 ^ 7) := by
    rw [abs_mul, abs_mul, abs_of_pos hv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left s3 hv.le) h2 (abs_nonneg _) (by positivity)
  have t7 : |s * A3 * c| ≤ s * (1 / 10 ^ 8) * 8 := by
    rw [abs_mul, abs_mul, abs_of_pos hs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left s3 hs.le) hc (abs_nonneg _) (by positivity)
  have e5 : (v * (1 + θ) + S * T) * A1 + U * (A + v * A2) - 4 * (θ' - S * c) * (-y + v / 2 * A3) =
      (v * (1 + θ) + S * T) * A1 + U * (v * A2) + U * A + 4 * (y * θ') - 4 * (A * c) -
        2 * (v * A3 * θ') + 4 * (s * A3 * c) := by
    linear_combination (-4 * c) * e2 + (2 * c * A3) * e
  rw [e5]
  have b1 := (abs_le.1 t1).1; have b2 := (abs_le.1 t2).1; have b4 := (abs_le.1 t4).1
  have b6 := (abs_le.1 t6).2; have b7 := (abs_le.1 t7).1
  have hAv : A * v ≤ 1 / 10 ^ 8 * v := mul_le_mul_of_nonneg_right s4 hv.le
  linarith

lemma Ga_mem (hv : 0 < v) (hs : 0 < s) : S v s / 2 ≤ P.Ga u v s ∧ P.Ga u v s ≤ 20 * S v s := by
  refine ⟨(P.cone (u := u) hv hs).2.2.2.2.1, ?_⟩
  obtain ⟨θ', h1, h2, h3, hD⟩ := P.FD_eq (u := u) hv hs
  have hU := abs_le.1 (P.FU_mem (u := u) hv hs)
  have hc := abs_le.1 (P.c_abs (u := u) hv hs)
  have hS := S_pos hv hs
  have k3 := (abs_le.1 h3).2
  unfold Ga
  rw [hD]
  have a1 := mul_nonneg hS.le (show 0 ≤ 2 - P.FU u v s by linarith)
  have a2 := mul_nonneg hS.le (show 0 ≤ 8 + P.c u v s by linarith)
  linarith

/-- **The potential of the trajectories near the axis**: `|∇ ln s|` is controlled
by `∇ ln (1 + y²)` and the three basic terms. -/
lemma log_control (hv : 0 < v) (hs : 0 < s) :
    4 * |P.FD u v s| ≤ 80 * (2 * P.y u v s / (1 + P.y u v s ^ 2) * P.Gy u v s) +
      200 * (s + v + if al v s ≤ 1 ∧ P.y u v s ≤ P.Λ then P.A 0 0 0 u v s else 0) := by
  obtain ⟨θ', h1, h2, h3, hD⟩ := P.FD_eq (u := u) hv hs
  have hS := S_pos hv hs
  have hy0 := P.y_nonneg (u := u) hv hs
  have e2 := P.y_mul_S (u := u) hv hs
  have hA := P.A_nonneg u v s
  have hG := P.Gy_ge (u := u) hv hs
  have hc := P.c_abs (u := u) hv hs
  have hFD : |P.FD u v s| ≤ 1 / 10 ^ 7 * s + S v s * |P.c u v s| := by
    rw [hD]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hS]; linarith
  set r := 2 * P.y u v s / (1 + P.y u v s ^ 2) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; nlinarith [sq_nonneg (P.y u v s - 1)]
  have hrG : r * (2 / 5 * P.A 0 0 0 u v s) - (v + s) ≤ r * P.Gy u v s := by
    have := mul_le_mul_of_nonneg_left hG hr0
    nlinarith
  have hite : 0 ≤ (if al v s ≤ 1 ∧ P.y u v s ≤ P.Λ then P.A 0 0 0 u v s else 0) := by
    split_ifs <;> [exact hA; exact le_rfl]
  by_cases hy : P.y u v s ≤ 1
  · have a1 := mul_le_mul_of_nonneg_left (P.T_c_small hv hs hy).2 hS.le
    have a2 : S v s * |P.c u v s| ≤ 2 * P.A 0 0 0 u v s := by linarith
    have a3 : 0 ≤ r * (2 / 5 * P.A 0 0 0 u v s) := by positivity
    have a4 : P.A 0 0 0 u v s ≤ 2 * v +
        if al v s ≤ 1 ∧ P.y u v s ≤ P.Λ then P.A 0 0 0 u v s else 0 := by
      by_cases ha1 : al v s ≤ 1
      · rw [ite_eq_left ⟨ha1, by linarith [P.hΛ]⟩]; linarith
      · push Not at ha1
        have := al_mul_S hv hs
        have h5 : S v s ≤ 2 * v := by nlinarith
        have h6 : P.A 0 0 0 u v s ≤ S v s := by nlinarith
        linarith
    linarith
  · push Not at hy
    have a1 := mul_le_mul_of_nonneg_left hc hS.le
    have a2 : S v s ≤ r * P.A 0 0 0 u v s := by
      rw [← e2, hr, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_pos hS (show 0 < P.y u v s ^ 2 - 1 by nlinarith)]
    linarith

end Prof
end EntropicTime.Threshold
