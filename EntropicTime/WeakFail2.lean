module

public import Mathlib
public import EntropicTime.WeakFail

/-!
# The weak Euler-Lagrange equation can fail (Theorem 10.1): sectors and trajectories

The half-cell below the front, `0 < y < 1/2`, `0 < t < 1/4 + y`, is
`K = {(p, b) | 0 < p, 0 < p + b < 8, p - b < 4}` in the null coordinates `p = 2 - 8 t + 8 y`,
`b = 8 t + 8 y - 2`. It is the union of three sectors. In each of them there are functions `X p`, `Y b` such
that the entropic time is a function of `X + Y` and the label of the trajectory a function of `X - Y`.
All trajectories end at `P = (0, 0)` (labels `ω < 2/3`) or at `Q = (0, 8)` (labels `ω > 2/3`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.WeakFail

/-! ## Generic lemmas on separable sectors -/

/-- A continuous linear map of the plane given by its four coefficients. -/
noncomputable def mat (α β γ δ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (α • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (γ • ContinuousLinearMap.fst ℝ ℝ ℝ + δ • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma det_mat (α β γ δ : ℝ) : (mat α β γ δ).det = α * δ - β * γ := by
  have h : LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (mat α β γ δ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = !![α, β; γ, δ] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, mat]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), h,
    Matrix.det_fin_two_of]

/-- The map `(p, b) ↦ (label, time)` of a separable sector. -/
def psi (X Y k f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (k (X z.1 - Y z.2), f (X z.1 + Y z.2))

lemma hasFDerivAt_time {X Y f : ℝ → ℝ} {X' Y' f' : ℝ} {z : ℝ × ℝ} (hX : HasDerivAt X X' z.1)
    (hY : HasDerivAt Y Y' z.2) (hf : HasDerivAt f f' (X z.1 + Y z.2)) :
    HasFDerivAt (fun z : ℝ × ℝ => f (X z.1 + Y z.2))
      ((f' * X') • ContinuousLinearMap.fst ℝ ℝ ℝ + (f' * Y') • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h1 := (HasDerivAt.comp_hasFDerivAt (h₂ := X) z hX
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))).add (HasDerivAt.comp_hasFDerivAt (h₂ := Y) z hY
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))
  have h2 := HasDerivAt.comp_hasFDerivAt (h₂ := f) z hf h1
  refine h2.congr_fderiv ?_
  rw [smul_add, smul_smul, smul_smul]

lemma hasFDerivAt_label {X Y k : ℝ → ℝ} {X' Y' k' : ℝ} {z : ℝ × ℝ} (hX : HasDerivAt X X' z.1)
    (hY : HasDerivAt Y Y' z.2) (hk : HasDerivAt k k' (X z.1 - Y z.2)) :
    HasFDerivAt (fun z : ℝ × ℝ => k (X z.1 - Y z.2))
      ((k' * X') • ContinuousLinearMap.fst ℝ ℝ ℝ + (-(k' * Y')) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h1 := (HasDerivAt.comp_hasFDerivAt (h₂ := X) z hX
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))).sub (HasDerivAt.comp_hasFDerivAt (h₂ := Y) z hY
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))
  have h2 := HasDerivAt.comp_hasFDerivAt (h₂ := k) z hk h1
  refine h2.congr_fderiv ?_
  module

/-- Change of variables on a separable sector: the trajectories `Λ` carry the measure `dω ds` to the density
`2 k' f' X' Y'`. -/
lemma lintegral_sector {K S : Set (ℝ × ℝ)} (hK : MeasurableSet K) {X Y k f X' Y' k' f' : ℝ → ℝ}
    {Λ : ℝ × ℝ → ℝ × ℝ} (hX : ∀ z ∈ K, HasDerivAt X (X' z.1) z.1)
    (hY : ∀ z ∈ K, HasDerivAt Y (Y' z.2) z.2)
    (hk : ∀ z ∈ K, HasDerivAt k (k' (X z.1 - Y z.2)) (X z.1 - Y z.2))
    (hf : ∀ z ∈ K, HasDerivAt f (f' (X z.1 + Y z.2)) (X z.1 + Y z.2))
    (h1 : ∀ z ∈ K, psi X Y k f z ∈ S ∧ Λ (psi X Y k f z) = z)
    (h2 : ∀ w ∈ S, Λ w ∈ K ∧ psi X Y k f (Λ w) = w) (F : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ w in S, F (Λ w) = ∫⁻ z in K,
      ENNReal.ofReal |2 * k' (X z.1 - Y z.2) * f' (X z.1 + Y z.2) * X' z.1 * Y' z.2| * F z := by
  have himg : psi X Y k f '' K = S := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact (h1 z hz).1
    · intro hw; exact ⟨Λ w, (h2 w hw).1, (h2 w hw).2⟩
  have hinj : InjOn (psi X Y k f) K := fun z hz z' hz' h => by
    rw [← (h1 z hz).2, h, (h1 z' hz').2]
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK (f := psi X Y k f)
    (f' := fun z => mat (k' (X z.1 - Y z.2) * X' z.1) (-(k' (X z.1 - Y z.2) * Y' z.2))
      (f' (X z.1 + Y z.2) * X' z.1) (f' (X z.1 + Y z.2) * Y' z.2)) (fun z hz =>
      ((hasFDerivAt_label (hX z hz) (hY z hz) (hk z hz)).prodMk
        (hasFDerivAt_time (hX z hz) (hY z hz) (hf z hz))).hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hK fun z hz => ?_
  simp only [det_mat, (h1 z hz).2]
  congr 3; ring

/-- Along a trajectory of a separable sector the two null coordinates contribute equally to the growth of the
entropic time. -/
lemma sector_ode {X Y k f p b : ℝ → ℝ} {X' Y' k' f' p' b' s ω : ℝ} (hX : HasDerivAt X X' (p s))
    (hY : HasDerivAt Y Y' (b s)) (hk : HasDerivAt k k' (X (p s) - Y (b s)))
    (hf : HasDerivAt f f' (X (p s) + Y (b s))) (hk' : k' ≠ 0)
    (hp : HasDerivAt p p' s) (hb : HasDerivAt b b' s)
    (h : ∀ᶠ r in 𝓝 s, psi X Y k f (p r, b r) = (ω, r)) :
    p' * (f' * X') = 1 / 2 ∧ b' * (f' * Y') = 1 / 2 := by
  have hXp : HasDerivAt (fun r => X (p r)) (X' * p') s := hX.comp s hp
  have hYb : HasDerivAt (fun r => Y (b r)) (Y' * b') s := hY.comp s hb
  have h1 : HasDerivAt (fun r => f (X (p r) + Y (b r))) (f' * (X' * p' + Y' * b')) s :=
    HasDerivAt.comp (h₂ := f) s hf (hXp.add hYb)
  have h2 : HasDerivAt (fun r => k (X (p r) - Y (b r))) (k' * (X' * p' - Y' * b')) s :=
    HasDerivAt.comp (h₂ := k) s hk (hXp.sub hYb)
  have e1 := h1.unique ((hasDerivAt_id s).congr_of_eventuallyEq
    (h.mono fun r hr => congrArg Prod.snd hr))
  have e2 := h2.unique ((hasDerivAt_const s ω).congr_of_eventuallyEq
    (h.mono fun r hr => congrArg Prod.fst hr))
  have e3 : X' * p' - Y' * b' = 0 := (mul_eq_zero.1 e2).resolve_left hk'
  constructor
  · linear_combination e1 / 2 + f' / 2 * e3
  · linear_combination e1 / 2 - f' / 2 * e3

/-! ## The three sectors -/

/-- The half-cell below the front, in null coordinates. -/
def K : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.1 + z.2 ∧ z.1 + z.2 < 8 ∧ z.1 - z.2 < 4}

/-- The sector `b > 0`: trajectories that converge to `Q`. -/
def K1 : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 8 ∧ z.1 - z.2 < 4}
/-- The sector `-g p < b ≤ 0`, between the bottom and `K1`. -/
def K2 : Set (ℝ × ℝ) := {z | z.2 ≤ 0 ∧ -z.2 < g z.1 ∧ z.1 - z.2 < 4}
/-- The fan `-p < b ≤ -g p`: trajectories that converge to `P`. -/
def K3 : Set (ℝ × ℝ) := {z | z.2 < 0 ∧ -z.2 < z.1 ∧ g z.1 ≤ -z.2 ∧ z.1 - z.2 < 4}

lemma continuous_dG : Continuous dG := continuous_const.max continuous_G

lemma measurableSet_K1 : MeasurableSet K1 := by
  have hg := continuous_g.measurable
  simp only [K1, ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals exact measurableSet_lt (by fun_prop) (by fun_prop)
lemma measurableSet_K2 : MeasurableSet K2 := by
  have hg := continuous_g.measurable
  simp only [K2, ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals first
    | exact measurableSet_lt (by fun_prop) (by fun_prop)
    | exact measurableSet_le (by fun_prop) (by fun_prop)
lemma measurableSet_K3 : MeasurableSet K3 := by
  have hg := continuous_g.measurable
  simp only [K3, ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals first
    | exact measurableSet_lt (by fun_prop) (by fun_prop)
    | exact measurableSet_le (by fun_prop) (by fun_prop)

lemma K2_pos {z : ℝ × ℝ} (hz : z ∈ K2) : 0 < z.1 := by
  by_contra h
  have h1 := g_strictMono.monotone (not_lt.1 h)
  rw [g_zero] at h1
  linarith [hz.1, hz.2.1]

lemma K_eq : K = K1 ∪ (K2 ∪ K3) := by
  ext z
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases lt_or_ge 0 z.2 with h | h
    · exact Or.inl ⟨h1, h, h3, h4⟩
    · rcases lt_or_ge (-z.2) (g z.1) with h5 | h5
      · exact Or.inr (Or.inl ⟨h, h5, h4⟩)
      · exact Or.inr (Or.inr ⟨by linarith [g_pos h1], by linarith, h5, h4⟩)
  · rintro (⟨h1, h2, h3, h4⟩ | h | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1, by linarith, h3, h4⟩
    · have h0 := K2_pos h
      have := g_lt h0
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h0, by linarith, by linarith, h3⟩
    · exact ⟨by linarith, by linarith, by linarith, h4⟩

lemma disj23 : Disjoint K2 K3 := by
  rw [Set.disjoint_left]; rintro z ⟨_, h, _⟩ ⟨_, _, h', _⟩; linarith
lemma disj1 : Disjoint K1 (K2 ∪ K3) := by
  rw [Set.disjoint_left]; rintro z ⟨_, h, _⟩ (⟨h', _⟩ | ⟨h', _⟩) <;> linarith

/-- `√(1 - 2 s)`: it decreases from `1` to `0` when the time `s` goes from `0` to `1/2`. -/
noncomputable def rt (s : ℝ) : ℝ := √(1 - 2 * s)

lemma rt_nonneg (s : ℝ) : 0 ≤ rt s := Real.sqrt_nonneg _
lemma rt_pos {s : ℝ} (h : s < 1 / 2) : 0 < rt s := Real.sqrt_pos.2 (by linarith)
lemma rt_sq {s : ℝ} (h : s ≤ 1 / 2) : rt s ^ 2 = 1 - 2 * s := Real.sq_sqrt (by linarith)
lemma rt_lt_one {s : ℝ} (h : 0 < s) : rt s < 1 := by
  rw [rt, Real.sqrt_lt' one_pos]; linarith
lemma rt_anti {s s' : ℝ} (h : s ≤ s') : rt s' ≤ rt s := Real.sqrt_le_sqrt (by linarith)
lemma rt_half : rt (1 / 2) = 0 := by simp [rt]
lemma rt_zero : rt 0 = 1 := by simp [rt]
lemma continuous_rt : Continuous rt := by unfold rt; fun_prop
lemma differentiableAt_rt {s : ℝ} (h : s < 1 / 2) : DifferentiableAt ℝ rt s := by
  unfold rt; exact DifferentiableAt.sqrt (by fun_prop) (by linarith)
lemma rt_of_sq {s x : ℝ} (hx : 0 ≤ x) (h : 1 - 2 * s = x ^ 2) : rt s = x := by
  rw [rt, h, Real.sqrt_sq hx]

/-- The trajectory of the fan with label `ω ∈ (0, 2/3]`: `G p = e ^ (1 + 3 ω / 2) √(1 - 2 s)` and
`G (-b) = e ^ (1 - 3 ω / 2) √(1 - 2 s)`. -/
noncomputable def traj3 (ω s : ℝ) : ℝ × ℝ :=
  (H (Real.exp (1 + 3 * ω / 2) * rt s), -H (Real.exp (1 - 3 * ω / 2) * rt s))

/-- The trajectory with label `η = 18 ω - 12` before the line `b = 0`. -/
noncomputable def traj2 (η s : ℝ) : ℝ × ℝ :=
  (H (Real.exp 2 * G ((2 * rt s + η) / 2)), (η - 2 * rt s) / 2)

/-- The trajectory with label `η = 18 ω - 12` after the line `b = 0`. -/
noncomputable def traj1 (η s : ℝ) : ℝ × ℝ :=
  (H (Real.exp 2 * √(G (2 * rt s) * G η)), 8 - H (Real.exp 7 * √(G (2 * rt s) / G η)))

/-- The trajectories below the front, with labels `ω ∈ (0, 1)`, in null coordinates. The parameter
`s ∈ (0, 1/2)` is the value of the entropic time. -/
noncomputable def traj (ω s : ℝ) : ℝ × ℝ :=
  if ω ≤ 2 / 3 then traj3 ω s else
    if 18 * ω - 12 ≤ 2 * rt s then traj2 (18 * ω - 12) s else traj1 (18 * ω - 12) s

/-! ### The fan -/

noncomputable def lG (p : ℝ) : ℝ := Real.log (G p)

lemma hasDerivAt_lG {p : ℝ} (h : 0 < p) : HasDerivAt lG (dG p / G p) p :=
  (hasDerivAt_G p).log (G_pos h).ne'

lemma exp_lG {p : ℝ} (h : 0 < p) : Real.exp (lG p) = G p := Real.exp_log (G_pos h)

lemma lG_le {p : ℝ} (h : 0 < p) : lG p ≤ p - 1 := by
  rw [lG, Real.log_le_iff_le_exp (G_pos h)]; exact G_le_exp p

lemma hasDerivAt_neg_comp {F : ℝ → ℝ} {F' c b : ℝ} (h : HasDerivAt F F' (c - b)) :
    HasDerivAt (fun b => F (c - b)) (-F') b := by
  have := HasDerivAt.scomp (g₁ := F) b h ((hasDerivAt_id b).const_sub c)
  rw [neg_one_smul] at this
  exact this

noncomputable def Y3 (b : ℝ) : ℝ := lG (0 - b)
noncomputable def k3 (v : ℝ) : ℝ := v / 3
noncomputable def f3 (v : ℝ) : ℝ := (1 - Real.exp (v - 2)) / 2

/-- The labels and times of the fan. -/
noncomputable def S3 : Set (ℝ × ℝ) := Ioc 0 (2 / 3) ×ˢ Ioo 0 (1 / 2)

lemma hasDerivAt_k3 (v : ℝ) : HasDerivAt k3 (1 / 3) v := (hasDerivAt_id v).div_const 3
lemma hasDerivAt_f3 (v : ℝ) : HasDerivAt f3 (-(Real.exp (v - 2)) / 2) v := by
  have := ((((hasDerivAt_id v).sub_const 2).exp).const_sub 1).div_const 2
  rwa [mul_one] at this

lemma sector3_left {z : ℝ × ℝ} (hz : z ∈ K3) : psi lG Y3 k3 f3 z ∈ S3 ∧
    traj3 (psi lG Y3 k3 f3 z).1 (psi lG Y3 k3 f3 z).2 = z := by
  obtain ⟨p, b⟩ := z
  obtain ⟨h1, h2, h3, h4⟩ := hz
  simp only at h1 h2 h3 h4
  have hp : 0 < p := by linarith
  have hr : 0 < 0 - b := by linarith
  have e1 := lG_le hp
  have e2 := lG_le hr
  have e3 : lG (0 - b) < lG p := Real.log_lt_log (G_pos hr) (G_strictMono (by linarith))
  have e4 : lG p ≤ 2 + lG (0 - b) := by
    have h5 := G_strictMono.monotone h3
    rw [G_g] at h5
    rw [lG, Real.log_le_iff_le_exp (G_pos hp), Real.exp_add, exp_lG hr, zero_sub]
    calc G p = Real.exp 2 * (Real.exp (-2) * G p) := by
          rw [← mul_assoc, ← Real.exp_add]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
  have hrt : rt (f3 (lG p + lG (0 - b))) = Real.exp ((lG p + lG (0 - b) - 2) / 2) := by
    refine rt_of_sq (Real.exp_pos _).le ?_
    rw [← Real.exp_nat_mul, f3]; push_cast; ring_nf
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · simp only [psi, k3, Y3]; linarith
  · simp only [psi, k3, Y3]; linarith
  · simp only [psi, f3, Y3]
    have := Real.exp_lt_one_iff.2 (show lG p + lG (0 - b) - 2 < 0 by linarith)
    linarith
  · simp only [psi, f3, Y3]
    linarith [Real.exp_pos (lG p + lG (0 - b) - 2)]
  · simp only [psi, traj3, Y3, hrt, ← Real.exp_add]
    rw [show 1 + 3 * k3 (lG p - lG (0 - b)) / 2 + (lG p + lG (0 - b) - 2) / 2 = lG p by
        unfold k3; ring,
      show 1 - 3 * k3 (lG p - lG (0 - b)) / 2 + (lG p + lG (0 - b) - 2) / 2 = lG (0 - b) by
        unfold k3; ring, exp_lG hp, exp_lG hr, H_G, H_G]
    simp

lemma lG_H_mul {c q : ℝ} (hq : 0 < q) : lG (H (Real.exp c * q)) = c + Real.log q := by
  rw [lG, G_H, Real.log_mul (Real.exp_pos _).ne' hq.ne', Real.log_exp]

lemma H_exp {c : ℝ} (hc : 0 ≤ c) : H (Real.exp c) = 1 + c := by
  rw [H_of_ge (Real.one_le_exp hc), Real.log_exp]

lemma two_log_rt {s : ℝ} (h : s < 1 / 2) : Real.exp (2 * Real.log (rt s)) = 1 - 2 * s := by
  rw [← rt_sq h.le, ← Real.log_rpow (rt_pos h), Real.exp_log (Real.rpow_pos_of_pos (rt_pos h) _)]
  norm_cast

lemma sector3_right {w : ℝ × ℝ} (hw : w ∈ S3) : traj3 w.1 w.2 ∈ K3 ∧
    psi lG Y3 k3 f3 (traj3 w.1 w.2) = w := by
  obtain ⟨ω, s⟩ := w
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  simp only at h1 h2 h3 h4 ⊢
  have hq := rt_pos h4
  have hq1 := rt_lt_one h3
  have a1 : ∀ c, 0 ≤ c → H (Real.exp c * rt s) < 1 + c := fun c hc => by
    rw [← H_exp hc]
    exact H_strictMono (by nlinarith [Real.exp_pos c])
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [traj3]
    linarith [H_pos (mul_pos (Real.exp_pos (1 - 3 * ω / 2)) hq)]
  · simp only [traj3, neg_neg]
    exact H_strictMono (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) hq)
  · simp only [traj3, neg_neg]
    rw [g, G_H, ← mul_assoc, ← Real.exp_add]
    exact H_strictMono.monotone (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hq.le)
  · simp only [traj3]
    linarith [a1 (1 + 3 * ω / 2) (by linarith), a1 (1 - 3 * ω / 2) (by linarith)]
  · simp only [psi, traj3, Y3, zero_sub, neg_neg, lG_H_mul hq]
    refine Prod.ext ?_ ?_
    · simp only [k3]; ring
    · simp only [f3]
      rw [show 1 + 3 * ω / 2 + Real.log (rt s) + (1 - 3 * ω / 2 + Real.log (rt s)) - 2 =
        2 * Real.log (rt s) by ring, two_log_rt h4]
      ring

/-! ### The intermediate sector -/

noncomputable def dg (p : ℝ) : ℝ := (dG (g p))⁻¹ * (Real.exp (-2) * dG p)
noncomputable def Y2 (b : ℝ) : ℝ := 0 - b
noncomputable def k2 (v : ℝ) : ℝ := (12 + v) / 18
noncomputable def f2 (v : ℝ) : ℝ := (1 - v ^ 2 / 4) / 2

lemma hasDerivAt_Y2 (b : ℝ) : HasDerivAt Y2 (-1) b := by
  exact (hasDerivAt_id b).const_sub 0
lemma hasDerivAt_k2 (v : ℝ) : HasDerivAt k2 (1 / 18) v := ((hasDerivAt_id v).const_add 12).div_const 18
lemma hasDerivAt_f2 (v : ℝ) : HasDerivAt f2 (-v / 4) v := by
  have := ((((hasDerivAt_id v).pow 2).div_const 4).const_sub 1).div_const 2
  refine this.congr_deriv ?_
  simp; ring

/-- The labels and times of the intermediate sector. -/
def S2 : Set (ℝ × ℝ) :=
  {w | 2 / 3 < w.1 ∧ w.1 < 1 ∧ 0 < w.2 ∧ w.2 < 1 / 2 ∧ 18 * w.1 - 12 ≤ 2 * rt w.2}

lemma g_three : g 3 = 1 := by
  rw [g, G_of_ge (by norm_num), ← Real.exp_add]; norm_num [H]

lemma g_of_ge {p : ℝ} (h : 3 ≤ p) : g p = p - 2 := by
  rw [g, G_of_ge (by linarith), ← Real.exp_add, H_exp (by linarith)]; ring

lemma K2_lt {z : ℝ × ℝ} (hz : z ∈ K2) : g z.1 - z.2 < 2 := by
  obtain ⟨_, h2, h3⟩ := hz
  rcases le_total 3 z.1 with h | h
  · rw [g_of_ge h]; linarith
  · have := g_strictMono.monotone h
    rw [g_three] at this; linarith

lemma H_exp_two_G_le {x : ℝ} (h : 0 ≤ x) : H (Real.exp 2 * G x) ≤ x + 2 := by
  rw [← G_strictMono.le_iff_le, G_H, G_of_ge (by linarith : 1 ≤ x + 2)]
  calc Real.exp 2 * G x ≤ Real.exp 2 * Real.exp (x - 1) :=
        mul_le_mul_of_nonneg_left (G_le_exp x) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma g_H_exp_two (x : ℝ) : g (H (Real.exp 2 * G x)) = x := by
  rw [g, G_H, ← mul_assoc, ← Real.exp_add]; norm_num [H_G]

lemma H_exp_two_g (p : ℝ) : H (Real.exp 2 * G (g p)) = p := by
  rw [G_g, ← mul_assoc, ← Real.exp_add]; norm_num [H_G]

lemma sector2_left {z : ℝ × ℝ} (hz : z ∈ K2) : psi g Y2 k2 f2 z ∈ S2 ∧
    traj2 (18 * (psi g Y2 k2 f2 z).1 - 12) (psi g Y2 k2 f2 z).2 = z := by
  have h5 := K2_lt hz
  have h0 := g_pos (K2_pos hz)
  obtain ⟨h1, h2, h3⟩ := hz
  have hrt : rt (f2 (g z.1 + (0 - z.2))) = (g z.1 - z.2) / 2 := by
    refine rt_of_sq (by linarith) ?_
    rw [f2]; ring
  have he : 18 * k2 (g z.1 - (0 - z.2)) - 12 = g z.1 + z.2 := by unfold k2; ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [psi, Y2, hrt, he]
  · unfold k2; linarith
  · unfold k2; linarith
  · unfold f2; nlinarith
  · unfold f2; nlinarith
  · linarith
  · refine Prod.ext ?_ ?_
    · simp only [traj2, hrt]
      rw [show (2 * ((g z.1 - z.2) / 2) + (g z.1 + z.2)) / 2 = g z.1 by ring, H_exp_two_g]
    · simp only [traj2, hrt]; ring

lemma sector2_right {w : ℝ × ℝ} (hw : w ∈ S2) : traj2 (18 * w.1 - 12) w.2 ∈ K2 ∧
    psi g Y2 k2 f2 (traj2 (18 * w.1 - 12) w.2) = w := by
  obtain ⟨ω, s⟩ := w
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw
  simp only at h1 h2 h3 h4 h5 ⊢
  have hq := rt_pos h4
  have hq1 := rt_lt_one h3
  have h6 := H_exp_two_G_le (x := (2 * rt s + (18 * ω - 12)) / 2) (by linarith)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [traj2]; linarith
  · simp only [traj2, g_H_exp_two]; linarith
  · simp only [traj2]; linarith
  · simp only [psi, traj2, Y2, g_H_exp_two]
    refine Prod.ext ?_ ?_
    · simp only [k2]; ring
    · simp only [f2]
      have := rt_sq h4.le
      linear_combination -this / 2

/-! ### The sector at `Q` -/

noncomputable def Y1 (b : ℝ) : ℝ := lG (8 - b)
noncomputable def k1 (v : ℝ) : ℝ := (12 + H (Real.exp (5 + v))) / 18
noncomputable def f1 (v : ℝ) : ℝ := (1 - H (Real.exp (v - 9)) ^ 2 / 4) / 2
/-- The derivative of `v ↦ H (exp v)`. -/
noncomputable def dHe (v : ℝ) : ℝ := (dG (H (Real.exp v)))⁻¹ * Real.exp v

lemma dHe_pos (v : ℝ) : 0 < dHe v := mul_pos (inv_pos.2 (dG_pos _)) (Real.exp_pos _)

lemma hasDerivAt_He (v : ℝ) : HasDerivAt (fun v => H (Real.exp v)) (dHe v) v :=
  (hasDerivAt_H _).comp v (Real.hasDerivAt_exp v)

lemma hasDerivAt_k1 (v : ℝ) : HasDerivAt k1 (dHe (5 + v) / 18) v := by
  have h := (hasDerivAt_He (5 + v)).comp v ((hasDerivAt_id v).const_add 5)
  rw [mul_one] at h
  exact (h.const_add 12).div_const 18
lemma hasDerivAt_f1 (v : ℝ) :
    HasDerivAt f1 (-(H (Real.exp (v - 9)) * dHe (v - 9)) / 4) v := by
  have h := (hasDerivAt_He (v - 9)).comp v ((hasDerivAt_id v).sub_const 9)
  rw [mul_one] at h
  have := (((h.pow 2).div_const 4).const_sub 1).div_const 2
  refine this.congr_deriv ?_
  simp; ring

/-- The labels and times of the sector at `Q`. -/
def S1 : Set (ℝ × ℝ) :=
  {w | w.1 < 1 ∧ 0 < w.2 ∧ w.2 < 1 / 2 ∧ 2 * rt w.2 < 18 * w.1 - 12}

lemma sqrt_exp_eq {x : ℝ} : √(Real.exp x) = Real.exp (x / 2) := by rw [Real.exp_half]

lemma traj1_eq {η s : ℝ} (hη : 0 < η) (hs : s < 1 / 2) : traj1 η s =
    (H (Real.exp (2 + (lG (2 * rt s) + lG η) / 2)),
      8 - H (Real.exp (7 + (lG (2 * rt s) - lG η) / 2))) := by
  have hq : 0 < 2 * rt s := by linarith [rt_pos hs]
  rw [traj1, ← exp_lG hη, ← exp_lG hq, ← Real.exp_add, ← Real.exp_sub, sqrt_exp_eq, sqrt_exp_eq,
    ← Real.exp_add, ← Real.exp_add]

lemma lG_lt {x y : ℝ} (hx : 0 < x) (h : x < y) : lG x < lG y :=
  Real.log_lt_log (G_pos hx) (G_strictMono h)

lemma lG_of_ge {x : ℝ} (hx : 1 ≤ x) : lG x = x - 1 := by rw [lG, G_of_ge hx, Real.log_exp]

lemma lG_He (v : ℝ) : lG (H (Real.exp v)) = v := by rw [lG, G_H, Real.log_exp]

lemma H_exp_lG {p : ℝ} (h : 0 < p) : H (Real.exp (lG p)) = p := by rw [exp_lG h, H_G]

lemma He_lt {v w : ℝ} (h : v < w) : H (Real.exp v) < H (Real.exp w) :=
  H_strictMono (Real.exp_lt_exp.2 h)

lemma sector1_left {z : ℝ × ℝ} (hz : z ∈ K1) : psi lG Y1 k1 f1 z ∈ S1 ∧
    traj1 (18 * (psi lG Y1 k1 f1 z).1 - 12) (psi lG Y1 k1 f1 z).2 = z := by
  obtain ⟨p, b⟩ := z
  obtain ⟨h1, h2, h3, h4⟩ := hz
  simp only at h1 h2 h3 h4
  have hr : 0 < 8 - b := by linarith
  have e1 := lG_le h1
  have e2 := lG_le hr
  have e3 : lG p < lG (8 - b) := lG_lt h1 (by linarith)
  have e4 : lG (8 - b) < 7 := by
    have := lG_lt hr (show 8 - b < 8 by linarith)
    rw [lG_of_ge (x := 8) (by norm_num)] at this; linarith
  set ζ := H (Real.exp (lG p + lG (8 - b) - 9)) with hζ
  set η := H (Real.exp (5 + (lG p - lG (8 - b)))) with hη
  have hζ0 : 0 < ζ := H_pos (Real.exp_pos _)
  have hη0 : 0 < η := H_pos (Real.exp_pos _)
  have hζ2 : ζ < 2 := by
    have := He_lt (show lG p + lG (8 - b) - 9 < 1 by linarith)
    rw [H_exp zero_le_one] at this; linarith
  have hη6 : η < 6 := by
    have := He_lt (show 5 + (lG p - lG (8 - b)) < 5 by linarith)
    rw [H_exp (c := 5) (by norm_num)] at this; linarith
  have hζη : ζ < η := He_lt (by linarith)
  have hrt : rt (f1 (lG p + lG (8 - b))) = ζ / 2 := by
    refine rt_of_sq (by linarith) ?_
    rw [f1, ← hζ]; ring
  have he : 18 * k1 (lG p - lG (8 - b)) - 12 = η := by unfold k1; rw [← hη]; ring
  have hs0 : 0 < f1 (lG p + lG (8 - b)) := by unfold f1; rw [← hζ]; nlinarith
  have hs1 : f1 (lG p + lG (8 - b)) < 1 / 2 := by unfold f1; rw [← hζ]; nlinarith
  refine ⟨⟨?_, hs0, hs1, ?_⟩, ?_⟩ <;> simp only [psi, Y1]
  · unfold k1; rw [← hη]; linarith
  · rw [hrt, he]; linarith
  · rw [he, traj1_eq hη0 hs1, hrt, show 2 * (ζ / 2) = ζ by ring, hζ, hη, lG_He, lG_He,
      show 2 + (lG p + lG (8 - b) - 9 + (5 + (lG p - lG (8 - b)))) / 2 = lG p by ring,
      show 7 + (lG p + lG (8 - b) - 9 - (5 + (lG p - lG (8 - b)))) / 2 = lG (8 - b) by ring,
      H_exp_lG h1, H_exp_lG hr]
    simp

lemma He_le_or (v : ℝ) : H (Real.exp v) < 1 ∨ H (Real.exp v) = 1 + v := by
  rcases lt_or_ge v 0 with h | h
  · left
    have := He_lt h
    rwa [H_exp le_rfl, add_zero] at this
  · right; exact H_exp h

lemma sector1_right {w : ℝ × ℝ} (hw : w ∈ S1) : traj1 (18 * w.1 - 12) w.2 ∈ K1 ∧
    psi lG Y1 k1 f1 (traj1 (18 * w.1 - 12) w.2) = w := by
  obtain ⟨ω, s⟩ := w
  obtain ⟨h1, h2, h3, h4⟩ := hw
  simp only at h1 h2 h3 h4 ⊢
  have hq := rt_pos h3
  have hq1 := rt_lt_one h2
  have hη : 0 < 18 * ω - 12 := by linarith
  rw [traj1_eq hη h3]
  have e1 : lG (2 * rt s) < lG (18 * ω - 12) := lG_lt (by linarith) h4
  have e2 : lG (2 * rt s) < 1 := by
    have := lG_lt (x := 2 * rt s) (y := 2) (by linarith) (by linarith)
    rw [lG_of_ge (x := 2) (by norm_num)] at this; linarith
  have e3 : lG (18 * ω - 12) < 5 := by
    have := lG_lt hη (show 18 * ω - 12 < 6 by linarith)
    rw [lG_of_ge (x := 6) (by norm_num)] at this; linarith
  set A := 2 + (lG (2 * rt s) + lG (18 * ω - 12)) / 2 with hA
  set B := 7 + (lG (2 * rt s) - lG (18 * ω - 12)) / 2 with hB
  have hAB : H (Real.exp A) < H (Real.exp B) := He_lt (by linarith)
  have hB8 : H (Real.exp B) < 8 := by
    have := He_lt (show B < 7 by linarith)
    rw [H_exp (c := 7) (by norm_num)] at this; linarith
  refine ⟨⟨H_pos (Real.exp_pos _), ?_, ?_, ?_⟩, ?_⟩
  · simp only; linarith
  · simp only; linarith
  · simp only
    rcases He_le_or A with h5 | h5 <;> rcases He_le_or B with h6 | h6 <;> linarith
  · simp only [psi, Y1, sub_sub_cancel, lG_He]
    refine Prod.ext ?_ ?_
    · simp only [k1]
      rw [show 5 + (A - B) = lG (18 * ω - 12) by rw [hA, hB]; ring, H_exp_lG hη]; ring
    · simp only [f1]
      rw [show A + B - 9 = lG (2 * rt s) by rw [hA, hB]; ring, H_exp_lG (by linarith)]
      linear_combination -(rt_sq h3.le) / 2

end EntropicTime.WeakFail
