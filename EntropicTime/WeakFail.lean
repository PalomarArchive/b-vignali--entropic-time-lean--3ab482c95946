module

public import Mathlib
public import EntropicTime.Duality
public import EntropicTime.Trajectories

/-!
# The weak Euler-Lagrange equation can fail (Theorem 10.1): the entropic time of the example

Dimension `1 + 1`, slab `[0, 1] × ℝ / ℤ`, coordinates `(t, x)`. The points are `P = (1/4, 0)` and
`Q = (3/4, 1/2)`; they are joined by two null segments, `x = t - 1/4` and `x = 1/4 - t`.

This first file defines the function `u` and proves that it is continuous, isotone and periodic, with the
values `0` and `1` on the faces. The formulas are given in the null coordinates
`a = 8 (t - y) - 2`, `b = 8 (t + y) - 2`, where `y` is the distance from `x` to the integers.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.WeakFail

/-! ## Two real functions -/

/-- `G p = p` for `p ≤ 1` and `G p = exp (p - 1)` for `p ≥ 1`: a function of class `C¹`. -/
noncomputable def G (p : ℝ) : ℝ := if p ≤ 1 then p else Real.exp (p - 1)

/-- The inverse of `G`: `H v = v` for `v ≤ 1` and `H v = 1 + log v` for `v ≥ 1`. -/
noncomputable def H (v : ℝ) : ℝ := if v ≤ 1 then v else 1 + Real.log v

/-- The derivative of `G`. -/
noncomputable def dG (p : ℝ) : ℝ := max 1 (G p)

lemma G_of_le {p : ℝ} (h : p ≤ 1) : G p = p := by simp [G, h]
lemma G_of_ge {p : ℝ} (h : 1 ≤ p) : G p = Real.exp (p - 1) := by
  rcases h.eq_or_lt with h | h
  · subst h; simp [G]
  · simp [G, not_le.2 h]
lemma H_of_le {p : ℝ} (h : p ≤ 1) : H p = p := by simp [H, h]
lemma H_of_ge {p : ℝ} (h : 1 ≤ p) : H p = 1 + Real.log p := by
  rcases h.eq_or_lt with h | h
  · subst h; simp [H]
  · simp [H, not_le.2 h]

lemma G_le_exp (p : ℝ) : G p ≤ Real.exp (p - 1) := by
  unfold G; split_ifs
  · linarith [Real.add_one_le_exp (p - 1)]
  · exact le_rfl

lemma one_le_G {p : ℝ} (h : 1 ≤ p) : 1 ≤ G p := by
  rw [G_of_ge h]; exact Real.one_le_exp (by linarith)

lemma one_le_H {p : ℝ} (h : 1 ≤ p) : 1 ≤ H p := by
  rw [H_of_ge h]; linarith [Real.log_nonneg h]

lemma H_G (p : ℝ) : H (G p) = p := by
  rcases le_total p 1 with h | h
  · rw [G_of_le h, H_of_le h]
  · rw [H_of_ge (one_le_G h), G_of_ge h, Real.log_exp]; ring

lemma G_H (v : ℝ) : G (H v) = v := by
  rcases le_total v 1 with h | h
  · rw [H_of_le h, G_of_le h]
  · rw [G_of_ge (one_le_H h), H_of_ge h, add_sub_cancel_left, Real.exp_log (by linarith)]

lemma G_strictMono : StrictMono G := by
  intro p p' h
  rcases le_total p' 1 with h' | h'
  · rwa [G_of_le (h.le.trans h'), G_of_le h']
  · rcases le_total p 1 with h'' | h''
    · rcases h''.eq_or_lt with h3 | h3
      · rw [G_of_ge h3.ge, G_of_ge h']; exact Real.exp_lt_exp.2 (by linarith)
      · rw [G_of_le h'']; exact h3.trans_le (one_le_G h')
    · rw [G_of_ge h'', G_of_ge h']; exact Real.exp_lt_exp.2 (by linarith)

lemma H_strictMono : StrictMono H := by
  intro v v' h
  rw [← G_strictMono.lt_iff_lt, G_H, G_H]; exact h

lemma H_zero : H 0 = 0 := H_of_le zero_le_one
lemma G_zero : G 0 = 0 := G_of_le zero_le_one
lemma G_pos {p : ℝ} (h : 0 < p) : 0 < G p := by rw [← G_zero]; exact G_strictMono h
lemma H_pos {p : ℝ} (h : 0 < p) : 0 < H p := by rw [← H_zero]; exact H_strictMono h
lemma G_nonneg {p : ℝ} (h : 0 ≤ p) : 0 ≤ G p := by rw [← G_zero]; exact G_strictMono.monotone h
lemma H_nonneg {p : ℝ} (h : 0 ≤ p) : 0 ≤ H p := by rw [← H_zero]; exact H_strictMono.monotone h
lemma dG_pos (p : ℝ) : 0 < dG p := lt_max_of_lt_left one_pos
lemma one_le_dG (p : ℝ) : 1 ≤ dG p := le_max_left _ _
lemma G_le_dG (p : ℝ) : G p ≤ dG p := le_max_right _ _
lemma le_G (p : ℝ) : p ≤ G p := by
  rcases le_total p 1 with h | h
  · rw [G_of_le h]
  · rw [G_of_ge h]; linarith [Real.add_one_le_exp (p - 1)]

lemma hasDerivAt_G (p : ℝ) : HasDerivAt G (dG p) p := by
  have e : ∀ p : ℝ, HasDerivAt (fun p : ℝ => Real.exp (p - 1)) (Real.exp (p - 1)) p := fun p => by
    simpa using ((hasDerivAt_id p).sub_const 1).exp
  rcases lt_trichotomy p 1 with h | h | h
  · have h1 : dG p = 1 := by rw [dG, G_of_le h.le, max_eq_left h.le]
    rw [h1]
    refine (hasDerivAt_id p).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx using G_of_le (le_of_lt hx)
  · subst h
    have h1 : dG 1 = 1 := by simp [dG, G]
    rw [h1, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · exact ((hasDerivAt_id (1 : ℝ)).hasDerivWithinAt).congr (fun x hx => G_of_le hx)
        (G_of_le le_rfl)
    · have := (e 1).hasDerivWithinAt (s := Ici 1)
      rw [sub_self, Real.exp_zero] at this
      exact this.congr (fun x hx => G_of_ge hx) (G_of_ge le_rfl)
  · have h1 : dG p = Real.exp (p - 1) := by
      rw [dG, max_eq_right (one_le_G h.le), G_of_ge h.le]
    rw [h1]
    refine (e p).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx using G_of_ge (le_of_lt hx)

lemma continuous_G : Continuous G :=
  continuous_iff_continuousAt.2 fun p => (hasDerivAt_G p).continuousAt

lemma G_surjective : Function.Surjective G := fun v => ⟨H v, G_H v⟩

lemma continuous_H : Continuous H := by
  let e : ℝ ≃o ℝ := G_strictMono.orderIsoOfSurjective G G_surjective
  have : H = e.symm := by
    funext v
    apply e.injective
    rw [e.apply_symm_apply]
    exact G_H v
  rw [this]; exact e.symm.continuous

lemma hasDerivAt_H (v : ℝ) : HasDerivAt H (dG (H v))⁻¹ v :=
  HasDerivAt.of_local_left_inverse continuous_H.continuousAt (hasDerivAt_G (H v)) (dG_pos _).ne'
    (Eventually.of_forall G_H)

lemma dG_H (v : ℝ) : dG (H v) = max 1 v := by rw [dG, G_H]

/-- `g p = H (e⁻² G p)`: the conformal change of the null coordinate `p` outside the fan at `P`. -/
noncomputable def g (p : ℝ) : ℝ := H (Real.exp (-2) * G p)

lemma G_g (p : ℝ) : G (g p) = Real.exp (-2) * G p := G_H _
lemma g_zero : g 0 = 0 := by simp [g, G_zero, H_zero]
lemma g_strictMono : StrictMono g := fun _ _ h =>
  H_strictMono (mul_lt_mul_of_pos_left (G_strictMono h) (Real.exp_pos _))
lemma g_pos {p : ℝ} (h : 0 < p) : 0 < g p := by rw [← g_zero]; exact g_strictMono h
lemma g_nonneg {p : ℝ} (h : 0 ≤ p) : 0 ≤ g p := by rw [← g_zero]; exact g_strictMono.monotone h
lemma continuous_g : Continuous g :=
  continuous_H.comp (continuous_const.mul continuous_G)

lemma exp_neg_two_lt_one : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)

lemma g_lt {p : ℝ} (h : 0 < p) : g p < p := by
  rw [← G_strictMono.lt_iff_lt, G_g]
  have := G_pos h
  nlinarith [exp_neg_two_lt_one]

lemma G_eight : G 8 = Real.exp 7 := by rw [G_of_ge (by norm_num)]; norm_num

lemma hasDerivAt_g (p : ℝ) : HasDerivAt g ((dG (g p))⁻¹ * (Real.exp (-2) * dG p)) p :=
  (hasDerivAt_H _).comp p ((hasDerivAt_G p).const_mul _)

/-! ## The defect function `M` and the function `u` -/

/-- `Mfun` in the sector `b ≥ 0`: `ζ ^ 2 / 4` with `G ζ = e⁻⁹ G p G (8 - b)`. The trajectories converge
to `Q`. -/
noncomputable def m1 (p b : ℝ) : ℝ := H (Real.exp (-9) * G p * G (max 0 (8 - b))) ^ 2 / 4

/-- `Mfun` in the sector `b ≤ 0`, `-b ≤ g p`: `ζ ^ 2 / 4` with `ζ = g p - b`. The trajectories go from the
bottom to the sector `b ≥ 0`. -/
noncomputable def m2 (p b : ℝ) : ℝ := (g p - b) ^ 2 / 4

/-- `Mfun` in the fan `b ≤ 0`, `g p ≤ -b`: `e⁻² G p G (-b)`. The trajectories converge to `P`. (The minimum
with `2` plays no role in the slab.) -/
noncomputable def m3 (p b : ℝ) : ℝ := Real.exp (-2) * G p * G (min 2 (-b))

/-- The coordinate `p`, restricted to `[0, 8]`. -/
noncomputable def clip (p : ℝ) : ℝ := max 0 (min 8 p)

/-- `Mfun p b = 1 - 2 u` below the front, at the point of null coordinates `a = -p` and `b`; it is `0` for
`p ≤ 0`, on the front and above it. -/
noncomputable def Mfun (p b : ℝ) : ℝ :=
  if 0 ≤ b then min 1 (m1 (clip p) b) else
    if g (clip p) ≤ -b then min 1 (m3 (clip p) b) else min 1 (m2 (clip p) b)

lemma clip_nonneg (p : ℝ) : 0 ≤ clip p := le_max_left _ _
lemma clip_le (p : ℝ) : clip p ≤ 8 := max_le (by norm_num) (min_le_left _ _)
lemma clip_of_mem {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 8) : clip p = p := by
  rw [clip, min_eq_right h', max_eq_right h]
lemma clip_of_nonpos {p : ℝ} (h : p ≤ 0) : clip p = 0 := by
  rw [clip, min_eq_right (by linarith), max_eq_left h]
lemma clip_mono : Monotone clip := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
lemma continuous_clip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)

lemma min_one_sq_eq {r : ℝ} (hr : 0 ≤ r) : min 1 (Real.exp 0 * G r * G (min 2 r)) = min 1 (r ^ 2) := by
  rw [Real.exp_zero, one_mul]
  rcases le_total r 1 with h | h
  · rw [min_eq_right (by linarith : r ≤ 2), G_of_le h]; ring_nf
  · have h1 := one_le_G h
    have h2 := one_le_G (le_min (by norm_num : (1 : ℝ) ≤ 2) h)
    rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith)]

/-- On the ray that separates the fan from the next sector the two formulas agree. -/
lemma m3_eq {p b : ℝ} (hp : 0 ≤ p) (h : g p = -b) : min 1 (m3 p b) = min 1 (m2 p b) := by
  have h1 : m3 p b = Real.exp 0 * G (g p) * G (min 2 (g p)) := by
    rw [m3, ← G_g, ← h, Real.exp_zero, one_mul]
  have h2 : m2 p b = g p ^ 2 := by rw [m2, show b = - g p by linarith]; ring
  rw [h1, h2, min_one_sq_eq (g_nonneg hp)]

lemma m1_zero {p : ℝ} : m1 p 0 = m2 p 0 := by
  have : Real.exp (-9) * G p * G (max 0 (8 - 0)) = Real.exp (-2) * G p := by
    rw [sub_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 8), G_eight, mul_right_comm,
      ← Real.exp_add]
    norm_num
  rw [m1, m2, this, sub_zero, g]

lemma m1_nonneg (p b : ℝ) : 0 ≤ m1 p b := by unfold m1; positivity
lemma m2_nonneg (p b : ℝ) : 0 ≤ m2 p b := by unfold m2; positivity
lemma m3_nonneg {p b : ℝ} (hp : 0 ≤ p) (hb : b ≤ 0) : 0 ≤ m3 p b :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (G_nonneg hp))
    (G_nonneg (le_min (by norm_num) (by linarith)))

lemma Mfun_nonneg (p b : ℝ) : 0 ≤ Mfun p b := by
  unfold Mfun; split_ifs with h1 h2
  · exact le_min zero_le_one (m1_nonneg _ _)
  · exact le_min zero_le_one (m3_nonneg (clip_nonneg _) (by linarith))
  · exact le_min zero_le_one (m2_nonneg _ _)

lemma Mfun_le_one (p b : ℝ) : Mfun p b ≤ 1 := by
  unfold Mfun; split_ifs <;> exact min_le_left _ _

lemma Mfun_of_nonpos {p : ℝ} (hp : p ≤ 0) (b : ℝ) : Mfun p b = 0 := by
  unfold Mfun
  rw [clip_of_nonpos hp]
  split_ifs with h1 h2
  · simp [m1, G_zero, H_zero]
  · simp [m3, G_zero]
  · rw [g_zero] at h2; exact absurd (by linarith) h2

lemma continuous_Mfun : Continuous fun z : ℝ × ℝ => Mfun z.1 z.2 := by
  have hc : Continuous fun z : ℝ × ℝ => clip z.1 := continuous_clip.comp continuous_fst
  have h1 : Continuous fun z : ℝ × ℝ => min 1 (m1 (clip z.1) z.2) := by
    refine continuous_const.min (((continuous_H.comp ((continuous_const.mul
      (continuous_G.comp hc)).mul (continuous_G.comp ?_))).pow 2).div_const _)
    fun_prop
  have h2 : Continuous fun z : ℝ × ℝ => min 1 (m2 (clip z.1) z.2) :=
    continuous_const.min ((((continuous_g.comp hc).sub continuous_snd).pow 2).div_const _)
  have h3 : Continuous fun z : ℝ × ℝ => min 1 (m3 (clip z.1) z.2) := by
    refine continuous_const.min ((continuous_const.mul
      (continuous_G.comp hc)).mul (continuous_G.comp ?_))
    fun_prop
  refine Continuous.if_le h1 (Continuous.if_le h3 h2 (continuous_g.comp hc) continuous_snd.neg ?_)
    continuous_const continuous_snd ?_
  · intro z hz; exact m3_eq (clip_nonneg _) hz
  · intro z hz
    rw [← hz]
    split_ifs with h
    · rw [neg_zero] at h
      rw [m1_zero, m3_eq (clip_nonneg _) (by
        rw [neg_zero]; exact le_antisymm h (g_nonneg (clip_nonneg _)))]
    · rw [m1_zero]

lemma sq_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x ^ 2 / 4 ≤ y ^ 2 / 4 := by nlinarith

lemma m1_mono {p p' b b' : ℝ} (hp : 0 ≤ p) (h : p ≤ p') (hb : b' ≤ b) : m1 p b ≤ m1 p' b' := by
  have e := Real.exp_pos (-9)
  have h1 : (0 : ℝ) ≤ max 0 (8 - b) := le_max_left _ _
  refine sq_mono (H_nonneg ?_) (H_strictMono.monotone ?_)
  · exact mul_nonneg (mul_nonneg e.le (G_nonneg hp)) (G_nonneg h1)
  · refine mul_le_mul (mul_le_mul_of_nonneg_left (G_strictMono.monotone h) e.le)
      (G_strictMono.monotone (max_le_max le_rfl (by linarith))) (G_nonneg h1)
      (mul_nonneg e.le (G_nonneg (hp.trans h)))

lemma m2_mono {p p' b b' : ℝ} (hp : 0 ≤ p) (h : p ≤ p') (hb : b' ≤ b) (hb0 : b ≤ 0) :
    m2 p b ≤ m2 p' b' :=
  sq_mono (by linarith [g_nonneg hp]) (by linarith [g_strictMono.monotone h])

lemma m3_mono {p p' b b' : ℝ} (hp : 0 ≤ p) (h : p ≤ p') (hb : b' ≤ b) (hb0 : b ≤ 0) :
    m3 p b ≤ m3 p' b' := by
  have e := Real.exp_pos (-2)
  refine mul_le_mul (mul_le_mul_of_nonneg_left (G_strictMono.monotone h) e.le)
      (G_strictMono.monotone (min_le_min le_rfl (by linarith)))
      (G_nonneg (le_min (by norm_num) (by linarith)))
      (mul_nonneg e.le (G_nonneg (hp.trans h)))

lemma min_m3_le {p b : ℝ} (hp : 0 ≤ p) (hb : g p ≤ -b) : min 1 (g p ^ 2) ≤ min 1 (m3 p b) := by
  have h0 := g_nonneg hp
  rw [← min_one_sq_eq h0]
  refine min_le_min le_rfl ?_
  rw [m3, ← G_g, Real.exp_zero, one_mul]
  exact mul_le_mul_of_nonneg_left (G_strictMono.monotone (min_le_min le_rfl hb)) (G_nonneg h0)

lemma le_min_m3 {p b r : ℝ} (hp : 0 ≤ p) (hb : g p ≤ r) (hr : r = -b) :
    min 1 (m3 p b) ≤ min 1 (r ^ 2) := by
  have h0 := g_nonneg hp
  rw [← min_one_sq_eq (h0.trans hb)]
  refine min_le_min le_rfl ?_
  rw [m3, ← G_g, Real.exp_zero, one_mul, ← hr]
  exact mul_le_mul_of_nonneg_right (G_strictMono.monotone hb)
    (G_nonneg (le_min (by norm_num) (h0.trans hb)))

lemma Mfun_mono_left (b : ℝ) : Monotone fun p => Mfun p b := by
  intro p p' h
  have h := clip_mono h
  have hp := clip_nonneg p
  simp only [Mfun]
  generalize clip p = p at *
  generalize clip p' = p' at *
  have hg := g_strictMono.monotone h
  split_ifs with h1 h2 h3 h3
  · exact min_le_min le_rfl (m1_mono hp h le_rfl)
  · exact min_le_min le_rfl (m3_mono hp h le_rfl (by linarith))
  · refine (le_min_m3 hp h2 rfl).trans (min_le_min le_rfl ?_)
    rw [m2]; nlinarith
  · exact absurd (hg.trans h3) h2
  · exact min_le_min le_rfl (m2_mono hp h le_rfl (by linarith))

lemma Mfun_anti_right (p : ℝ) : Antitone fun b => Mfun p b := by
  intro b b' h
  have hp := clip_nonneg p
  simp only [Mfun]
  generalize clip p = p at *
  have h0 := g_nonneg hp
  have key : b < 0 → 0 ≤ b' → min 1 (m1 p b') ≤ min 1 (g p ^ 2 / 4) := fun _ h2 => by
    have := m1_mono hp le_rfl h2
    rw [m1_zero, m2, sub_zero] at this
    exact min_le_min le_rfl this
  split_ifs with h1 h2 h3 h3 h4 h4
  · exact min_le_min le_rfl (m1_mono hp le_rfl h)
  · refine (key (by linarith) h1).trans (le_trans (min_le_min le_rfl ?_) (min_m3_le hp h3))
    nlinarith
  · refine (key (by linarith) h1).trans (min_le_min le_rfl ?_)
    rw [m2]; nlinarith
  · linarith
  · exact min_le_min le_rfl (m3_mono hp le_rfl h (by linarith))
  · linarith
  · linarith
  · refine le_trans (min_le_min le_rfl ?_) (min_m3_le hp (by assumption))
    rw [m2]; nlinarith
  · exact min_le_min le_rfl (m2_mono hp le_rfl h (by linarith))


/-- On the bottom face (`a + b = -4`) the defect function is `1`. -/
lemma Mfun_face {p b : ℝ} (h : p - b = 4) (h0 : 0 ≤ p + b) (h8 : p + b ≤ 8) : Mfun p b = 1 := by
  have hc : clip p = p := clip_of_mem (by linarith) (by linarith)
  unfold Mfun
  rw [hc]
  have gg : 3 ≤ p → g p = p - 2 := fun h3 => by
    have h4 : 1 ≤ Real.exp (-2) * Real.exp (p - 1) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    rw [g, G_of_ge (by linarith), H_of_ge h4, ← Real.exp_add, Real.log_exp]; ring
  split_ifs with h1 h2
  · rw [min_eq_left]
    have h3 : Real.exp (-9) * G p * G (max 0 (8 - b)) = Real.exp 1 := by
      rw [max_eq_right (by linarith), G_of_ge (by linarith), G_of_ge (by linarith),
        ← Real.exp_add, ← Real.exp_add]
      congr 1; linarith
    rw [m1, h3, H_of_ge (Real.one_le_exp zero_le_one), Real.log_exp]; norm_num
  · rw [min_eq_left]
    have h3 : 1 ≤ -b := by
      by_contra hb
      have := gg (by linarith); linarith
    rw [m3, min_eq_right (by linarith), G_of_ge (by linarith), G_of_ge h3, ← Real.exp_add,
      ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  · rw [min_eq_left]
    have h3 : 3 ≤ p := by
      by_contra hb
      have h4 := g_strictMono (show p < 3 by linarith)
      have h5 : g 3 = 1 := by
        rw [g, G_of_ge (by norm_num), ← Real.exp_add]; norm_num [H]
      linarith
    rw [m2, gg h3, show p - 2 - b = 2 by linarith]; norm_num

/-! ## Lipschitz bounds -/

lemma H_mul_G_lip {c p p' : ℝ} (hc : 0 ≤ c) (h : p ≤ p') :
    H (c * G p') - H (c * G p) ≤ max 1 c * (p' - p) := by
  have hd : ∀ p, HasDerivAt (fun p => H (c * G p)) ((dG (H (c * G p)))⁻¹ * (c * dG p)) p :=
    fun p => (hasDerivAt_H _).comp p ((hasDerivAt_G p).const_mul c)
  refine Convex.image_sub_le_mul_sub_of_deriv_le convex_univ
    (fun p _ => (hd p).continuousAt.continuousWithinAt)
    (fun p _ => (hd p).differentiableAt.differentiableWithinAt) ?_ p (mem_univ _) p' (mem_univ _) h
  intro p _
  rw [(hd p).deriv, dG_H, inv_mul_le_iff₀ (by positivity), dG]
  rcases le_total 1 (G p) with h1 | h1
  · rw [max_eq_right h1]
    nlinarith [le_max_left 1 (c * G p), le_max_right 1 (c * G p), le_max_left 1 c]
  · rw [max_eq_left h1]
    nlinarith [le_max_left 1 (c * G p), le_max_right 1 c, le_max_left 1 c]

lemma min_sq_lip {z z' : ℝ} (hz : 0 ≤ z) (h : z ≤ z') :
    min 1 (z' ^ 2 / 4) - min 1 (z ^ 2 / 4) ≤ z' - z := by
  rcases le_total z' 2 with h1 | h1
  · rw [min_eq_right (by nlinarith), min_eq_right (by nlinarith)]; nlinarith
  · rw [min_eq_left (by nlinarith : (1 : ℝ) ≤ z' ^ 2 / 4)]
    rcases le_total z 2 with h2 | h2
    · rw [min_eq_right (by nlinarith)]; nlinarith
    · rw [min_eq_left (by nlinarith)]; linarith

lemma min_one_H {v : ℝ} : min 1 v = min 1 (H v) := by
  rcases le_total v 1 with h | h
  · rw [H_of_le h]
  · rw [min_eq_left h, min_eq_left (one_le_H h)]

lemma min_one_lip {z z' : ℝ} (h : z ≤ z') : min 1 z' - min 1 z ≤ z' - z := by
  rcases le_total z' 1 with h1 | h1
  · rw [min_eq_right h1, min_eq_right (h.trans h1)]
  · rw [min_eq_left h1]
    rcases le_total z 1 with h2 | h2
    · rw [min_eq_right h2]; linarith
    · rw [min_eq_left h2]; linarith

lemma g_lip {p p' : ℝ} (h : p ≤ p') : g p' - g p ≤ p' - p := by
  have := H_mul_G_lip (Real.exp_pos (-2)).le h
  rwa [max_eq_left exp_neg_two_lt_one.le, one_mul] at this

lemma m3_lip_left {p p' b : ℝ} (h : p ≤ p') (hb : b ≤ 0) :
    min 1 (m3 p' b) - min 1 (m3 p b) ≤ p' - p := by
  have h2 : 0 ≤ G (min 2 (-b)) := G_nonneg (le_min (by norm_num) (by linarith))
  have h3 : G (min 2 (-b)) ≤ Real.exp 1 :=
    (G_strictMono.monotone (min_le_left _ _)).trans ((G_le_exp 2).trans (by norm_num))
  set c := Real.exp (-2) * G (min 2 (-b)) with hc
  have hc0 : 0 ≤ c := mul_nonneg (Real.exp_pos _).le h2
  have hc1 : c ≤ 1 := by
    have : c ≤ Real.exp (-2) * Real.exp 1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    rw [← Real.exp_add] at this
    exact this.trans (Real.exp_le_one_iff.2 (by norm_num))
  have e : ∀ p, m3 p b = c * G p := fun p => by rw [m3, hc]; ring
  rw [e, e, min_one_H, min_one_H (v := c * G p)]
  have h4 := H_mul_G_lip hc0 h
  rw [max_eq_left hc1, one_mul] at h4
  exact (min_one_lip (H_strictMono.monotone (mul_le_mul_of_nonneg_left
    (G_strictMono.monotone h) hc0))).trans h4

lemma Mfun_lip_left (b : ℝ) {p p' : ℝ} (h : p ≤ p') : Mfun p' b - Mfun p b ≤ p' - p := by
  have h1 : clip p' - clip p ≤ p' - p := by
    unfold clip
    rcases le_total 8 p with h1 | h1 <;> rcases le_total 8 p' with h2 | h2 <;>
      rcases le_total 0 p with h3 | h3 <;> rcases le_total 0 p' with h4 | h4 <;>
      simp only [h1, h2, h3, h4, min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;>
      norm_num <;> linarith
  refine le_trans ?_ h1
  have h := clip_mono h
  have hp := clip_nonneg p
  have hp8 := clip_le p'
  simp only [Mfun]
  generalize clip p = p at *
  generalize clip p' = p' at *
  have hg := g_strictMono.monotone h
  have hgl := g_lip h
  have hg0 := g_nonneg hp
  split_ifs with h1 h2 h3 h3
  · set c := Real.exp (-9) * G (max 0 (8 - b)) with hc
    have hc0 : 0 ≤ c := mul_nonneg (Real.exp_pos _).le (G_nonneg (le_max_left _ _))
    have hc1 : c ≤ 1 := by
      have : c ≤ Real.exp (-9) * G 8 := mul_le_mul_of_nonneg_left
        (G_strictMono.monotone (max_le (by norm_num) (by linarith))) (Real.exp_pos _).le
      rw [G_eight, ← Real.exp_add] at this
      exact this.trans (Real.exp_le_one_iff.2 (by norm_num))
    have e : ∀ p, m1 p b = H (c * G p) ^ 2 / 4 := fun p => by rw [m1, hc]; ring_nf
    rw [e, e]
    have h4 := H_mul_G_lip hc0 h
    rw [max_eq_left hc1, one_mul] at h4
    exact (min_sq_lip (H_nonneg (mul_nonneg hc0 (G_nonneg hp))) (H_strictMono.monotone
      (mul_le_mul_of_nonneg_left (G_strictMono.monotone h) hc0))).trans h4
  · exact m3_lip_left h (by linarith)
  · exact absurd (hg.trans h2) h3
  · -- through the ray `g p₀ = -b`
    obtain ⟨p₀, hp₀, h0⟩ := intermediate_value_Icc h continuous_g.continuousOn
      ⟨h3, (not_le.1 h2).le⟩
    have h4 := m3_lip_left hp₀.1 (b := b) (by linarith)
    rw [m3_eq (hp.trans hp₀.1) h0] at h4
    have h5 := min_sq_lip (z := g p₀ - b) (z' := g p' - b) (by linarith)
      (by linarith [g_strictMono.monotone hp₀.2])
    have h6 := g_lip hp₀.2
    simp only [m2] at *
    linarith
  · have h5 := min_sq_lip (z := g p - b) (z' := g p' - b) (by linarith) (by linarith)
    simp only [m2]
    linarith

lemma m3_lip_right {p b b' : ℝ} (hp : 0 ≤ p) (h : b ≤ b') (hb : g p ≤ -b') :
    min 1 (m3 p b) - min 1 (m3 p b') ≤ b' - b := by
  have hg := g_nonneg hp
  have h0 := G_nonneg hg
  have hm : min 2 (-b') ≤ min 2 (-b) := min_le_min le_rfl (by linarith)
  have hl : min 2 (-b) - min 2 (-b') ≤ b' - b := by
    rcases le_total 2 (-b) with h1 | h1 <;> rcases le_total 2 (-b') with h2 | h2 <;>
      simp only [h1, h2, min_eq_left, min_eq_right] <;> linarith
  rcases le_total (G (g p)) 1 with h1 | h1
  · have h4 := H_mul_G_lip h0 hm
    rw [max_eq_left h1, one_mul] at h4
    rw [m3, m3, ← G_g, min_one_H, min_one_H (v := G (g p) * G (min 2 (-b')))]
    exact ((min_one_lip (H_strictMono.monotone (mul_le_mul_of_nonneg_left
      (G_strictMono.monotone hm) h0))).trans h4).trans hl
  · have h2 : 1 ≤ m3 p b' := by
      have h3 : 1 ≤ g p := by
        by_contra h3
        have := G_strictMono (not_le.1 h3)
        rw [G_of_le le_rfl] at this; linarith
      rw [m3, ← G_g]
      nlinarith [one_le_G (le_min (by norm_num : (1 : ℝ) ≤ 2) (h3.trans hb))]
    rw [min_eq_left h2]
    linarith [min_le_left 1 (m3 p b)]

lemma m1_lip_right {p b b' : ℝ} (hp : 0 ≤ p) (hp8 : p ≤ 8) (h : b ≤ b') :
    min 1 (m1 p b) - min 1 (m1 p b') ≤ b' - b := by
  have hm : max 0 (8 - b') ≤ max 0 (8 - b) := max_le_max le_rfl (by linarith)
  have hl : max 0 (8 - b) - max 0 (8 - b') ≤ b' - b := by
    rcases le_total 0 (8 - b) with h1 | h1 <;> rcases le_total 0 (8 - b') with h2 | h2 <;>
      simp only [h1, h2, max_eq_left, max_eq_right] <;> linarith
  have hc0 : 0 ≤ Real.exp (-9) * G p := mul_nonneg (Real.exp_pos _).le (G_nonneg hp)
  have hc1 : Real.exp (-9) * G p ≤ 1 := by
    have : Real.exp (-9) * G p ≤ Real.exp (-9) * G 8 := mul_le_mul_of_nonneg_left
      (G_strictMono.monotone hp8) (Real.exp_pos _).le
    rw [G_eight, ← Real.exp_add] at this
    exact this.trans (Real.exp_le_one_iff.2 (by norm_num))
  have h4 := H_mul_G_lip hc0 hm
  rw [max_eq_left hc1, one_mul] at h4
  exact ((min_sq_lip (H_nonneg (mul_nonneg hc0 (G_nonneg (le_max_left _ _))))
    (H_strictMono.monotone (mul_le_mul_of_nonneg_left (G_strictMono.monotone hm) hc0))).trans h4).trans
      hl

lemma Mfun_lip_right_neg (p : ℝ) {b b' : ℝ} (h : b ≤ b') (hb : b' ≤ 0) :
    Mfun p b - Mfun p b' ≤ b' - b := by
  have h0' : ∀ b, b ≤ 0 → Mfun p b = if g (clip p) ≤ -b then min 1 (m3 (clip p) b) else
      min 1 (m2 (clip p) b) := by
    intro b hb
    unfold Mfun
    split_ifs with h1 h2 h2
    · have h3 : b = 0 := le_antisymm hb h1
      subst h3
      rw [m1_zero, m3_eq (clip_nonneg _) (le_antisymm h2 (by
        rw [neg_zero]; exact g_nonneg (clip_nonneg _)))]
    · have h3 : b = 0 := le_antisymm hb h1
      subst h3
      rw [m1_zero]
    · rfl
    · rfl
  rw [h0' b (h.trans hb), h0' b' hb]
  have hp := clip_nonneg p
  generalize clip p = p at *
  have hg0 := g_nonneg hp
  split_ifs with h1 h2 h2
  · exact m3_lip_right hp h h2
  · have h3 := m3_lip_right hp (b := b) (b' := - g p) (by linarith) (by linarith)
    rw [m3_eq hp (b := - g p) (by ring)] at h3
    have h5 := min_sq_lip (z := g p - b') (z' := g p - (- g p)) (by linarith) (by linarith)
    simp only [m2] at *
    linarith
  · linarith
  · have h5 := min_sq_lip (z := g p - b') (z' := g p - b) (by linarith) (by linarith)
    simp only [m2]
    linarith

lemma Mfun_lip_right (p : ℝ) {b b' : ℝ} (h : b ≤ b') : Mfun p b - Mfun p b' ≤ b' - b := by
  have hpos : ∀ b b' : ℝ, 0 ≤ b → b ≤ b' → Mfun p b - Mfun p b' ≤ b' - b := by
    intro b b' hb h
    simp only [Mfun, hb, hb.trans h, ite_true]
    exact m1_lip_right (clip_nonneg _) (clip_le _) h
  rcases le_total b' 0 with h1 | h1
  · exact Mfun_lip_right_neg p h h1
  · rcases le_total 0 b with h2 | h2
    · exact hpos b b' h2 h
    · linarith [Mfun_lip_right_neg p h2 le_rfl, hpos 0 b' le_rfl h1]

lemma Mfun_lip (p p' b b' : ℝ) : |Mfun p b - Mfun p' b'| ≤ |p - p'| + |b - b'| := by
  have h1 : |Mfun p b - Mfun p' b| ≤ |p - p'| := by
    rcases le_total p p' with h | h
    · rw [abs_sub_comm, abs_sub_comm p, abs_of_nonneg (sub_nonneg.2 (Mfun_mono_left b h)),
        abs_of_nonneg (sub_nonneg.2 h)]
      exact Mfun_lip_left b h
    · rw [abs_of_nonneg (sub_nonneg.2 (Mfun_mono_left b h)), abs_of_nonneg (sub_nonneg.2 h)]
      exact Mfun_lip_left b h
  have h2 : |Mfun p' b - Mfun p' b'| ≤ |b - b'| := by
    rcases le_total b b' with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 (Mfun_anti_right p' h)), abs_sub_comm b,
        abs_of_nonneg (sub_nonneg.2 h)]
      exact Mfun_lip_right p' h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Mfun_anti_right p' h)),
        abs_of_nonneg (sub_nonneg.2 h)]
      exact Mfun_lip_right p' h
  calc _ = |(Mfun p b - Mfun p' b) + (Mfun p' b - Mfun p' b')| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

/-! ## The entropic time of the example -/

/-- The distance from `x` to the integers. -/
noncomputable def dist0 (x : ℝ) : ℝ := |x - round x|

lemma dist0_eq (x : ℝ) : dist0 x = ‖(x : UnitAddCircle)‖ := (UnitAddCircle.norm_eq).symm

lemma dist0_nonneg (x : ℝ) : 0 ≤ dist0 x := abs_nonneg _

lemma dist0_le (x : ℝ) : dist0 x ≤ 1 / 2 := by
  rw [dist0_eq]; simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := (x : UnitAddCircle))

lemma dist0_lip (x y : ℝ) : |dist0 x - dist0 y| ≤ |x - y| := by
  rw [dist0_eq, dist0_eq]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

lemma dist0_add_int (x : ℝ) (k : ℤ) : dist0 (x + k) = dist0 x := by
  simp [dist0]

lemma dist0_of_le_half {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 2) : dist0 x = x := by
  rw [dist0_eq, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by
    rw [abs_one, abs_of_nonneg h0]; exact h), abs_of_nonneg h0]

lemma dist0_of_half_le {x : ℝ} (h0 : 1 / 2 ≤ x) (h : x ≤ 1) : dist0 x = 1 - x := by
  have h1 : dist0 x = dist0 (x - 1) := by
    have := dist0_add_int (x - 1) 1
    rw [← this]; push_cast; ring_nf
  rw [h1, dist0_eq, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by
    rw [abs_one, abs_of_nonpos (by linarith)]; linarith), abs_of_nonpos (by linarith)]
  ring

/-- Minus the null coordinate `a`: `p = 2 - 8 t + 8 y`, with `y` the distance from `x` to `ℤ`. It is
positive below the front `t = 1/4 + y`, negative above. -/
noncomputable def nullP (z : Fin 2 → ℝ) : ℝ := 2 - 8 * z 0 + 8 * dist0 (z 1)

/-- The null coordinate `b = 8 t + 8 y - 2`. -/
noncomputable def nullB (z : Fin 2 → ℝ) : ℝ := 8 * z 0 + 8 * dist0 (z 1) - 2

/-- The entropic time of the example. Below the front `t = 1/4 + y` it is `(1 - Mfun p b) / 2`, above it is
given by the symmetry `(t, y) ↦ (1 - t, 1/2 - y)`, which exchanges `u` and `1 - u`; it is `1/2` on the
front. -/
noncomputable def u (z : Fin 2 → ℝ) : ℝ :=
  (1 - Mfun (nullP z) (nullB z) + Mfun (-nullP z) (8 - nullB z)) / 2

lemma causalLE_iff {x y : Fin 2 → ℝ} : CausalLE (d := 1) x y ↔ |y 1 - x 1| ≤ y 0 - x 0 := by
  simp [CausalLE, Causal, split, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

lemma u_mem (z : Fin 2 → ℝ) : u z ∈ Icc (0 : ℝ) 1 := by
  have h1 := Mfun_nonneg (nullP z) (nullB z)
  have h2 := Mfun_le_one (nullP z) (nullB z)
  have h3 := Mfun_nonneg (-nullP z) (8 - nullB z)
  have h4 := Mfun_le_one (-nullP z) (8 - nullB z)
  constructor <;> unfold u <;> linarith

lemma u_isIsotone : IsIsotone (d := 1) u := by
  refine ⟨fun z _ => u_mem z, fun z _ z' _ h => ?_⟩
  rw [causalLE_iff] at h
  have h1 := abs_le.1 (dist0_lip (z' 1) (z 1))
  have h2 : nullP z' ≤ nullP z := by unfold nullP; linarith [h1.2]
  have h3 : nullB z ≤ nullB z' := by unfold nullB; linarith [h1.1]
  have h4 := (Mfun_mono_left (nullB z') h2).trans (Mfun_anti_right (nullP z) h3)
  have h5 := (Mfun_mono_left (8 - nullB z) (neg_le_neg h2)).trans
    (Mfun_anti_right (-nullP z') (sub_le_sub_left h3 8))
  simp only at h4 h5
  unfold u; linarith

/-- `u` is Lipschitz on the whole plane. -/
lemma u_lipschitz : LipschitzWith 32 u := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  have h0 : |z 0 - z' 0| ≤ dist z z' := dist_le_pi_dist z z' 0
  have h1 : |z 1 - z' 1| ≤ dist z z' := dist_le_pi_dist z z' 1
  have h2 := (dist0_lip (z 1) (z' 1)).trans h1
  have e1 : |nullP z - nullP z'| ≤ 16 * dist z z' := by
    rw [abs_le] at *; unfold nullP; constructor <;> linarith [h0.1, h0.2, h2.1, h2.2]
  have e2 : |nullB z - nullB z'| ≤ 16 * dist z z' := by
    rw [abs_le] at *; unfold nullB; constructor <;> linarith [h0.1, h0.2, h2.1, h2.2]
  have h3 := Mfun_lip (nullP z) (nullP z') (nullB z) (nullB z')
  have h4 := Mfun_lip (-nullP z) (-nullP z') (8 - nullB z) (8 - nullB z')
  rw [show -nullP z - -nullP z' = -(nullP z - nullP z') by ring, abs_neg,
    show 8 - nullB z - (8 - nullB z') = -(nullB z - nullB z') by ring, abs_neg] at h4
  rw [Real.dist_eq]
  have h5 := abs_le.1 (h3.trans (add_le_add e1 e2))
  have h6 := abs_le.1 (h4.trans (add_le_add e1 e2))
  push_cast
  rw [abs_le]; unfold u; constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]

lemma dist0_shift (z : Fin 2 → ℝ) (k : Fin 1 → ℤ) :
    (z + shift k) 0 = z 0 ∧ dist0 ((z + shift k) 1) = dist0 (z 1) := by
  refine ⟨by simp [shift], ?_⟩
  have : (z + shift k) 1 = z 1 + (k 0 : ℝ) := by
    simp only [Pi.add_apply, shift]; rfl
  rw [this, dist0_add_int]

lemma u_periodic : Periodic (d := 1) u := by
  intro z _ k
  obtain ⟨h0, h1⟩ := dist0_shift z k
  simp only [u, nullP, nullB, h0, h1]

lemma u_bottom {z : Fin 2 → ℝ} (h : z 0 = 0) : u z = 0 := by
  have h1 := dist0_nonneg (z 1)
  have h2 := dist0_le (z 1)
  rw [u, Mfun_face (by unfold nullP nullB; linarith) (by unfold nullP nullB; linarith)
    (by unfold nullP nullB; linarith), Mfun_of_nonpos (by unfold nullP; linarith)]
  norm_num

lemma u_top {z : Fin 2 → ℝ} (h : z 0 = 1) : u z = 1 := by
  have h1 := dist0_nonneg (z 1)
  have h2 := dist0_le (z 1)
  rw [u, Mfun_of_nonpos (by unfold nullP; linarith),
    Mfun_face (by unfold nullP nullB; linarith) (by unfold nullP nullB; linarith)
    (by unfold nullP nullB; linarith)]
  norm_num

end EntropicTime.WeakFail
