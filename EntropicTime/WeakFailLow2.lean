module

public import Mathlib
public import EntropicTime.WeakFailLow1

/-!
# A density bounded below: the time and the stream function in the half-cell

Null coordinates `(p, b)` of `WeakFail.lean`. There are four sectors: `b ≥ 0`; the fan `b ≤ -gg p`; and
between them `p ≤ 1` and `p ≥ 1`. The sector `-gg p ≤ b ≤ 0`, `p ≤ 1` is the one of the article (sector II):
`ζ = p exp (arctan (2 z))` and `Y = 1 / (1 / (1 - 2 z) - log p)`, with `z = -b / p`.
-/

@[expose] public section

open Set Filter Topology

namespace EntropicTime.WeakFail.Low

/-- Continuity on two closed pieces. -/
lemma contOn_glue {X : Type*} [TopologicalSpace X] {f h : X → ℝ} {s : Set X} (hh : ContinuousOn h s)
    (h1 : ContinuousOn f (s ∩ {x | h x ≤ 0})) (h2 : ContinuousOn f (s ∩ {x | 0 ≤ h x})) :
    ContinuousOn f s := by
  intro x hx
  rcases lt_trichotomy (h x) 0 with h3 | h3 | h3
  · exact (h1 x ⟨hx, h3.le⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (hh x hx (Iic_mem_nhds h3)))
  · refine ((h1 x ⟨hx, h3.le⟩).union (h2 x ⟨hx, h3.ge⟩)).mono fun y hy => ?_
    rcases le_total (h y) 0 with h4 | h4
    · exact Or.inl ⟨hy, h4⟩
    · exact Or.inr ⟨hy, h4⟩
  · exact (h2 x ⟨hx, h3.le⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (hh x hx (Ici_mem_nhds h3)))

/-! ## The time -/

/-- `ζ` in the sector `b ≥ 0`. -/
noncomputable def ζ₁ (p b : ℝ) : ℝ := T (H (Real.exp (-7) / 2 * G p * G (8 - b)))
/-- `ζ` in the fan. -/
noncomputable def ζ₂ (p b : ℝ) : ℝ := 2 * c₁ * H √(G p / 2 * G (-b))
/-- `ζ` in the sector `-gg p ≤ b ≤ 0`, `p ≤ 1`. -/
noncomputable def ζ₃ (p b : ℝ) : ℝ := p * Real.exp (Real.arctan (2 * -b / p))
/-- `ζ` in the sector `-gg p ≤ b ≤ 0`, `p ≥ 1`. -/
noncomputable def ζ₄ (p b : ℝ) : ℝ := T (gg p - b)

/-- The function `ζ`; the time is `u = (1 - Φ ζ / Φ ζ₀) / 2`. -/
noncomputable def ζ (p b : ℝ) : ℝ :=
  if 0 ≤ b then ζ₁ p b else if b ≤ -gg p then ζ₂ p b else if p ≤ 1 then ζ₃ p b else ζ₄ p b

lemma gg_nonneg {p : ℝ} (h : 0 ≤ p) : 0 ≤ gg p := by rw [← gg_zero]; exact gg_strictMono.monotone h

lemma ζ_eq₁ {p b : ℝ} (h : 0 ≤ b) : ζ p b = ζ₁ p b := ite_eq_left h

lemma ζ_eq₂ {p b : ℝ} (hp : 0 ≤ p) (h : b ≤ -gg p) : ζ p b = ζ₂ p b := by
  by_cases h1 : 0 ≤ b
  · have h2 : gg p = 0 := le_antisymm (by linarith) (gg_nonneg hp)
    have h3 : p = 0 := gg_strictMono.injective (h2.trans gg_zero.symm)
    have h4 : b = 0 := by linarith
    subst h3 h4
    rw [ζ_eq₁ le_rfl]; simp [ζ₁, ζ₂, G_zero, H_zero, T_zero]
  · rw [ζ, ite_eq_right h1, ite_eq_left h]

lemma H_half_G (p : ℝ) : H (G p / 2) = gg p := rfl

lemma ζ₁_zero (p : ℝ) : ζ₁ p 0 = T (gg p) := by
  rw [ζ₁, sub_zero, G_eight, gg]
  congr 2
  rw [show Real.exp (-7) / 2 * G p * Real.exp 7 = Real.exp (-7) * Real.exp 7 * (G p / 2) by ring,
    ← Real.exp_add]; norm_num

lemma ζ₃_zero {p : ℝ} (h : p ≤ 1) : ζ₃ p 0 = T (gg p) := by
  rw [ζ₃, gg_of_le h, T_of_le (by linarith)]; simp; ring

lemma ζ₂_border {p : ℝ} (h : 0 ≤ p) : ζ₂ p (-gg p) = 2 * c₁ * gg p := by
  rw [ζ₂, neg_neg, G_gg, Real.sqrt_mul_self (by linarith [G_nonneg h])]; rfl

lemma ζ₃_border {p : ℝ} (h0 : 0 ≤ p) (h : p ≤ 1) : ζ₃ p (-gg p) = 2 * c₁ * gg p := by
  rcases h0.eq_or_lt with h1 | h1
  · subst h1; simp [ζ₃, gg_zero]
  · rw [ζ₃, gg_of_le h, neg_neg, show 2 * (p / 2) / p = 1 by field_simp, Real.arctan_one, c₁]; ring

lemma ζ₄_border {p : ℝ} (h : 1 ≤ p) : ζ₄ p (-gg p) = 2 * c₁ * gg p := by
  have := gg_strictMono.monotone h
  rw [gg_one] at this
  rw [ζ₄, T_of_ge (by linarith)]; ring

lemma ζ₃_one {b : ℝ} (h1 : -gg 1 ≤ b) (h2 : b ≤ 0) : ζ₃ 1 b = ζ₄ 1 b := by
  rw [gg_one] at h1
  rw [ζ₄, gg_one, T_mid (by linarith) (by linarith), ζ₃, one_mul, div_one]; congr 2; ring

lemma ζ_eq₃ {p b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (h : -gg p ≤ b) (h' : b ≤ 0) : ζ p b = ζ₃ p b := by
  rcases h'.eq_or_lt with h1 | h1
  · subst h1; rw [ζ_eq₁ le_rfl, ζ₁_zero, ζ₃_zero hp']
  rcases h.eq_or_lt with h2 | h2
  · subst h2; rw [ζ_eq₂ hp le_rfl, ζ₂_border hp, ζ₃_border hp hp']
  rw [ζ, ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 h2), ite_eq_left hp']

lemma ζ_eq₄ {p b : ℝ} (hp : 1 ≤ p) (h : -gg p ≤ b) (h' : b ≤ 0) : ζ p b = ζ₄ p b := by
  rcases h'.eq_or_lt with h1 | h1
  · subst h1; rw [ζ_eq₁ le_rfl, ζ₁_zero, ζ₄, sub_zero]
  rcases h.eq_or_lt with h2 | h2
  · subst h2; rw [ζ_eq₂ (by linarith) le_rfl, ζ₂_border (by linarith), ζ₄_border hp]
  rcases hp.eq_or_lt with h3 | h3
  · subst h3; rw [ζ_eq₃ zero_le_one le_rfl h h', ζ₃_one h h']
  rw [ζ, ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 h2), ite_eq_right (not_le.2 h3)]

lemma continuous_ζ₁ : Continuous fun z : ℝ × ℝ => ζ₁ z.1 z.2 := by
  have := continuous_G; have := continuous_H; have := continuous_T
  unfold ζ₁; fun_prop

lemma continuous_ζ₂ : Continuous fun z : ℝ × ℝ => ζ₂ z.1 z.2 := by
  have := continuous_G; have := continuous_H
  unfold ζ₂; fun_prop

lemma continuous_ζ₃ : Continuous fun z : ℝ × ℝ => ζ₃ z.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases h : z.1 = 0
  · have h1 : Tendsto (fun z : ℝ × ℝ => |z.1| * Real.exp (Real.pi / 2)) (𝓝 z) (𝓝 0) := by
      have : Continuous fun z : ℝ × ℝ => |z.1| * Real.exp (Real.pi / 2) := by fun_prop
      simpa [h] using this.tendsto z
    have h2 : ζ₃ z.1 z.2 = 0 := by simp [ζ₃, h]
    rw [ContinuousAt, h2]
    refine squeeze_zero_norm (fun w => ?_) h1
    rw [ζ₃, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (Real.arctan_lt_pi_div_two _).le) (abs_nonneg _)
  · unfold ζ₃
    exact continuousAt_fst.mul (Real.continuous_exp.continuousAt.comp
      (Real.continuous_arctan.continuousAt.comp
        ((continuousAt_const.mul continuousAt_snd.neg).div continuousAt_fst h)))

lemma continuous_ζ₄ : Continuous fun z : ℝ × ℝ => ζ₄ z.1 z.2 := by
  have := continuous_gg; have := continuous_T
  unfold ζ₄; fun_prop

lemma continuousOn_ζ : ContinuousOn (fun z : ℝ × ℝ => ζ z.1 z.2) {z | 0 ≤ z.1} := by
  have hg := continuous_gg
  refine contOn_glue (h := fun z => z.2) (by fun_prop) ?_ ?_
  · refine contOn_glue (h := fun z => z.2 + gg z.1) (by fun_prop) ?_ ?_
    · exact continuous_ζ₂.continuousOn.congr fun z hz => ζ_eq₂ hz.1.1 (by
        have : z.2 + gg z.1 ≤ 0 := hz.2
        linarith)
    · refine contOn_glue (h := fun z => z.1 - 1) (by fun_prop) ?_ ?_
      · exact continuous_ζ₃.continuousOn.congr fun z hz => by
          have h1 : 0 ≤ z.1 := hz.1.1.1
          have h2 : z.2 ≤ 0 := hz.1.1.2
          have h3 : 0 ≤ z.2 + gg z.1 := hz.1.2
          have h4 : z.1 - 1 ≤ 0 := hz.2
          exact ζ_eq₃ h1 (by linarith) (by linarith) h2
      · exact continuous_ζ₄.continuousOn.congr fun z hz => by
          have h2 : z.2 ≤ 0 := hz.1.1.2
          have h3 : 0 ≤ z.2 + gg z.1 := hz.1.2
          have h4 : 0 ≤ z.1 - 1 := hz.2
          exact ζ_eq₄ (by linarith) (by linarith) h2
  · exact continuous_ζ₁.continuousOn.congr fun z hz => ζ_eq₁ hz.2

lemma ζ_zero {b : ℝ} : ζ 0 b = 0 := by
  rcases le_total 0 b with h | h
  · rw [ζ_eq₁ h]; simp [ζ₁, G_zero, H_zero, T_zero]
  · rw [ζ_eq₂ le_rfl (by simpa [gg_zero] using h)]; simp [ζ₂, G_zero, H_zero]

/-! ## Monotonicity of the time -/

lemma ζ_anti {p : ℝ} (hp : 0 < p) : StrictAntiOn (ζ p) (Iic 8) := by
  have hg := gg_pos hp
  have e : Iic (8 : ℝ) = Iic (-gg p) ∪ (Icc (-gg p) 0 ∪ Icc 0 8) := by
    ext x; simp only [mem_Iic, mem_union, mem_Icc]
    constructor
    · intro h
      rcases le_total x (-gg p) with h1 | h1
      · exact Or.inl h1
      · rcases le_total x 0 with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h2, h⟩)
    · rintro (h | h | h) <;> linarith
  have a1 : StrictAntiOn (ζ p) (Iic (-gg p)) := by
    intro x hx y hy hxy
    rw [ζ_eq₂ hp.le hx, ζ_eq₂ hp.le hy]
    have h1 : 0 < G (-y) := G_pos (by linarith [show y ≤ -gg p from hy])
    refine mul_lt_mul_of_pos_left (H_strictMono (Real.sqrt_lt_sqrt ?_ ?_)) (by linarith [c₁_pos])
    · have := G_pos hp; positivity
    · exact mul_lt_mul_of_pos_left (G_strictMono (by linarith)) (by linarith [G_pos hp])
  have a2 : StrictAntiOn (ζ p) (Icc (-gg p) 0) := by
    intro x hx y hy hxy
    rcases le_total p 1 with h1 | h1
    · rw [ζ_eq₃ hp.le h1 hx.1 hx.2, ζ_eq₃ hp.le h1 hy.1 hy.2]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (Real.arctan_strictMono ?_)) hp
      exact div_lt_div_of_pos_right (by linarith) hp
    · rw [ζ_eq₄ h1 hx.1 hx.2, ζ_eq₄ h1 hy.1 hy.2]
      exact T_strictMono (by linarith)
  have a3 : StrictAntiOn (ζ p) (Icc 0 8) := by
    intro x hx y hy hxy
    rw [ζ_eq₁ hx.1, ζ_eq₁ hy.1]
    refine T_strictMono (H_strictMono (mul_lt_mul_of_pos_left (G_strictMono (by linarith)) ?_))
    have := G_pos hp; positivity
  rw [e]
  refine a1.union (a2.union a3 ⟨⟨by linarith, le_rfl⟩, fun x hx => hx.2⟩
    ⟨⟨le_rfl, by norm_num⟩, fun x hx => hx.1⟩) isGreatest_Iic ⟨Or.inl ⟨le_rfl, by linarith⟩, ?_⟩
  rintro x (hx | hx)
  · exact hx.1
  · linarith [hx.1]

lemma ζ₃_mono {r : ℝ} (hr : 0 < r) : StrictMonoOn (fun p => ζ₃ p (-r)) (Ioi 0) := by
  have hd : ∀ p > (0 : ℝ), HasDerivAt (fun p => ζ₃ p (-r)) (Real.exp (Real.arctan (2 * -(-r) / p)) *
      ((p ^ 2 - 2 * r * p + 4 * r ^ 2) / (p ^ 2 + 4 * r ^ 2))) p := by
    intro p hp
    have h1 : HasDerivAt (fun p : ℝ => 2 * -(-r) / p) (-(2 * r) / p ^ 2) p := by
      refine ((hasDerivAt_const p (2 * -(-r))).div (hasDerivAt_id p) hp.ne').congr_deriv ?_
      simp only [id]; ring
    refine ((hasDerivAt_id p).mul h1.arctan.exp).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  have hx : 0 < x := hx
  rw [(hd x hx).deriv]
  have : 0 < x ^ 2 - 2 * r * x + 4 * r ^ 2 := by nlinarith [sq_nonneg (x - r), sq_pos_of_pos hr]
  positivity

lemma ζ_mono {b : ℝ} (hb : b < 8) : StrictMonoOn (fun p => ζ p b) (Ici 0) := by
  rcases le_total 0 b with h0 | h0
  · intro x hx y hy hxy
    simp only [ζ_eq₁ h0]
    refine T_strictMono (H_strictMono (mul_lt_mul_of_pos_right ?_ (G_pos (by linarith))))
    exact mul_lt_mul_of_pos_left (G_strictMono hxy) (by positivity)
  rcases h0.eq_or_lt with h1 | h1
  · subst h1; intro x hx y hy hxy
    simp only [ζ_eq₁ le_rfl]
    refine T_strictMono (H_strictMono (mul_lt_mul_of_pos_right ?_ (G_pos (by linarith))))
    exact mul_lt_mul_of_pos_left (G_strictMono hxy) (by positivity)
  -- `P` is the solution of `gg P = -b`
  obtain ⟨P, hP⟩ : ∃ P, gg P = -b := ⟨H (2 * G (-b)), by
    rw [gg, G_H, mul_div_cancel_left₀ _ two_ne_zero, H_G]⟩
  have hP0 : 0 < P := gg_strictMono.lt_iff_lt.1 (by rw [gg_zero, hP]; linarith)
  have a1 : StrictMonoOn (fun p => ζ p b) (Icc 0 P) := by
    intro x hx y hy hxy
    have hx' := gg_strictMono.monotone hx.2
    have hy' := gg_strictMono.monotone hy.2
    simp only
    rw [ζ_eq₂ hx.1 (by linarith), ζ_eq₂ hy.1 (by linarith)]
    refine mul_lt_mul_of_pos_left (H_strictMono (Real.sqrt_lt_sqrt ?_ ?_)) (by linarith [c₁_pos])
    · have := G_nonneg hx.1; have := G_pos (show 0 < -b by linarith); positivity
    · exact mul_lt_mul_of_pos_right (by linarith [G_strictMono hxy]) (G_pos (by linarith))
  have a3 : ∀ Q, P ≤ Q → 1 ≤ Q → StrictMonoOn (fun p => ζ p b) (Ici Q) := by
    intro Q h1 h2 x hx y hy hxy
    have hx : Q ≤ x := hx
    have hx' := gg_strictMono.monotone (h1.trans hx)
    have hy' := gg_strictMono.monotone ((h1.trans hx).trans hxy.le)
    simp only
    rw [ζ_eq₄ (by linarith) (by linarith) h0, ζ_eq₄ (by linarith) (by linarith) h0]
    exact T_strictMono (by linarith [gg_strictMono hxy])
  have a2 : StrictMonoOn (fun p => ζ p b) (Ici P) := by
    rcases le_total 1 P with h1 | h1
    · exact a3 P le_rfl h1
    · have a4 : StrictMonoOn (fun p => ζ p b) (Icc P 1) := by
        intro x hx y hy hxy
        have hx' := gg_strictMono.monotone hx.1
        have hy' := gg_strictMono.monotone hy.1
        simp only
        rw [ζ_eq₃ (hP0.le.trans hx.1) hx.2 (by linarith) h0,
          ζ_eq₃ (hP0.le.trans hy.1) hy.2 (by linarith) h0]
        have := ζ₃_mono (r := -b) (by linarith) (hP0.trans_le hx.1) (hP0.trans_le hy.1) hxy
        simpa only [neg_neg] using this
      rw [← Icc_union_Ici_eq_Ici h1]
      exact a4.union (a3 1 h1 le_rfl) ⟨⟨h1, le_rfl⟩, fun x hx => hx.2⟩ isLeast_Ici
  rw [← Icc_union_Ici_eq_Ici hP0.le]
  exact a1.union a2 ⟨⟨hP0.le, le_rfl⟩, fun x hx => hx.2⟩ isLeast_Ici

/-! ## The labels -/

/-- The value of `Y` on the side `p + b = 8`. -/
noncomputable def ym : ℝ := 2 * (8 - Real.log 2)

lemma log_two_bounds : 0 < Real.log 2 ∧ Real.log 2 < 1 :=
  ⟨Real.log_pos (by norm_num), by linarith [Real.log_two_lt_d9]⟩

lemma ym_pos : 0 < ym := by unfold ym; linarith [log_two_bounds.2]

/-- `Y` in the sector `b ≥ 0`. -/
noncomputable def Y₁ (p b : ℝ) : ℝ := σ (H (Real.exp 7 / 2 * G p / G (8 - b)))
/-- `Y` in the sector `-gg p ≤ b ≤ 0`, `p ≤ 1`. -/
noncomputable def Y₃ (p b : ℝ) : ℝ := (p + 2 * b) / (p - (p + 2 * b) * Real.log p)
/-- `Y` in the sector `-gg p ≤ b ≤ 0`, `p ≥ 1`. -/
noncomputable def Y₄ (p b : ℝ) : ℝ := 2 * (gg p + b)
/-- The label in the fan. -/
noncomputable def l₂ (p b : ℝ) : ℝ := (Real.log (G p) - Real.log (G (-b))) * (2 / (3 * Real.log 2))

/-- The label of the trajectories. -/
noncomputable def lab (p b : ℝ) : ℝ :=
  if 0 ≤ b then 2 / 3 + Y₁ p b / (3 * ym) else if b ≤ -gg p then l₂ p b else
    if p ≤ 1 then 2 / 3 + Y₃ p b / (3 * ym) else 2 / 3 + Y₄ p b / (3 * ym)

lemma lab_eq₁ {p b : ℝ} (h : 0 ≤ b) : lab p b = 2 / 3 + Y₁ p b / (3 * ym) := ite_eq_left h

lemma lab_eq₂ {p b : ℝ} (hp : 0 < p) (h : b ≤ -gg p) : lab p b = l₂ p b := by
  have := gg_pos hp
  rw [lab, ite_eq_right (not_le.2 (by linarith)), ite_eq_left h]

lemma l₂_border {p : ℝ} (hp : 0 < p) : l₂ p (-gg p) = 2 / 3 := by
  have h1 := G_pos hp
  have h2 := log_two_bounds.1
  rw [l₂, neg_neg, G_gg, Real.log_div h1.ne' two_ne_zero]
  field_simp
  ring

lemma Y₁_zero {p : ℝ} : Y₁ p 0 = σ (gg p) := by
  rw [Y₁, sub_zero, G_eight, gg]
  congr 2
  have := Real.exp_pos 7
  field_simp

lemma Y₃_zero {p : ℝ} (hp : 0 < p) (h : p ≤ 1) : Y₃ p 0 = σ (gg p) := by
  rw [Y₃, gg_of_le h, σ_of_le (by linarith), show 2 * (p / 2) = p by ring, mul_zero, add_zero]
  have := Real.log_nonpos hp.le h
  have h1 : 1 - Real.log p ≠ 0 := by linarith
  have h2 : p - p * Real.log p ≠ 0 := by
    rw [show p - p * Real.log p = p * (1 - Real.log p) by ring]; exact mul_ne_zero hp.ne' h1
  field_simp

lemma Y₄_zero {p : ℝ} (h : 1 ≤ p) : Y₄ p 0 = σ (gg p) := by
  have := gg_strictMono.monotone h
  rw [gg_one] at this
  rw [Y₄, σ_of_ge this, add_zero]

lemma Y₃_one {b : ℝ} : Y₃ 1 b = Y₄ 1 b := by
  rw [Y₃, Y₄, gg_one, Real.log_one]; ring

lemma lab_eq₃ {p b : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (h : -gg p ≤ b) (h' : b ≤ 0) :
    lab p b = 2 / 3 + Y₃ p b / (3 * ym) := by
  rcases h'.eq_or_lt with h1 | h1
  · subst h1; rw [lab_eq₁ le_rfl, Y₁_zero, Y₃_zero hp hp']
  rcases h.eq_or_lt with h2 | h2
  · subst h2; rw [lab_eq₂ hp le_rfl, l₂_border hp, Y₃, gg_of_le hp', show p + 2 * -(p / 2) = 0 by ring]; norm_num
  rw [lab, ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 h2), ite_eq_left hp']

lemma lab_eq₄ {p b : ℝ} (hp : 1 ≤ p) (h : -gg p ≤ b) (h' : b ≤ 0) :
    lab p b = 2 / 3 + Y₄ p b / (3 * ym) := by
  rcases h'.eq_or_lt with h1 | h1
  · subst h1; rw [lab_eq₁ le_rfl, Y₁_zero, Y₄_zero hp]
  rcases h.eq_or_lt with h2 | h2
  · subst h2; rw [lab_eq₂ (by linarith) le_rfl, l₂_border (by linarith), Y₄]; norm_num
  rcases hp.eq_or_lt with h3 | h3
  · subst h3; rw [lab_eq₃ one_pos le_rfl h h', Y₃_one]
  rw [lab, ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 h2), ite_eq_right (not_le.2 h3)]

/-- The argument of `σ` in the sector `b ≥ 0`. -/
lemma η_pos {p b : ℝ} (hp : 0 < p) (hb : b < 8) : 0 < H (Real.exp 7 / 2 * G p / G (8 - b)) := by
  have h1 := G_pos hp
  have h2 := G_pos (show 0 < 8 - b by linarith)
  exact H_pos (by positivity)

lemma Y₃_den {p b : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (h : -gg p ≤ b) : p ≤ p - (p + 2 * b) * Real.log p := by
  rw [gg_of_le hp'] at h
  nlinarith [Real.log_nonpos hp.le hp']

lemma continuousOn_lab : ContinuousOn (fun z : ℝ × ℝ => lab z.1 z.2) {z | 0 < z.1 ∧ z.2 < 8} := by
  have hg := continuous_gg
  have hG := continuous_G
  have hH := continuous_H
  refine contOn_glue (h := fun z => z.2) (by fun_prop) ?_ ?_
  · refine contOn_glue (h := fun z => z.2 + gg z.1) (by fun_prop) ?_ ?_
    · refine ContinuousOn.congr (f := fun z => l₂ z.1 z.2) ?_ fun z hz => lab_eq₂ hz.1.1.1 (by
        have : z.2 + gg z.1 ≤ 0 := hz.2
        linarith)
      intro z hz
      have h1 : 0 < z.1 := hz.1.1.1
      have h2 : z.2 + gg z.1 ≤ 0 := hz.2
      have h3 := gg_pos h1
      have h4 := (G_pos h1).ne'
      have h5 := (G_pos (show 0 < -z.2 by linarith)).ne'
      refine ContinuousAt.continuousWithinAt ?_
      unfold l₂
      refine ContinuousAt.mul (ContinuousAt.sub (ContinuousAt.log (by fun_prop) h4)
        (ContinuousAt.log (by fun_prop) h5)) continuousAt_const
    · refine contOn_glue (h := fun z => z.1 - 1) (by fun_prop) ?_ ?_
      · refine ContinuousOn.congr (f := fun z => 2 / 3 + Y₃ z.1 z.2 / (3 * ym)) ?_ fun z hz => by
          have h1 : 0 < z.1 := hz.1.1.1.1
          have h2 : z.2 ≤ 0 := hz.1.1.2
          have h3 : 0 ≤ z.2 + gg z.1 := hz.1.2
          have h4 : z.1 - 1 ≤ 0 := hz.2
          exact lab_eq₃ h1 (by linarith) (by linarith) h2
        intro z hz
        have h1 : 0 < z.1 := hz.1.1.1.1
        have h3 : 0 ≤ z.2 + gg z.1 := hz.1.2
        have h4 : z.1 - 1 ≤ 0 := hz.2
        have h5 := Y₃_den (b := z.2) h1 (by linarith) (by linarith)
        refine ContinuousAt.continuousWithinAt ?_
        have c1 : ContinuousAt (fun z : ℝ × ℝ => z.1 + 2 * z.2) z := by fun_prop
        have c2 : ContinuousAt (fun z : ℝ × ℝ => Real.log z.1) z := continuousAt_fst.log h1.ne'
        have c3 : ContinuousAt (fun z : ℝ × ℝ => Y₃ z.1 z.2) z :=
          c1.div (continuousAt_fst.sub (c1.mul c2)) (h1.trans_le h5).ne'
        exact continuousAt_const.add (c3.div_const _)
      · refine ContinuousOn.congr (f := fun z => 2 / 3 + Y₄ z.1 z.2 / (3 * ym)) ?_ fun z hz => by
          have h2 : z.2 ≤ 0 := hz.1.1.2
          have h3 : 0 ≤ z.2 + gg z.1 := hz.1.2
          have h4 : 0 ≤ z.1 - 1 := hz.2
          exact lab_eq₄ (by linarith) (by linarith) h2
        unfold Y₄; fun_prop
  · refine ContinuousOn.congr (f := fun z => 2 / 3 + Y₁ z.1 z.2 / (3 * ym)) ?_ fun z hz => by
      have h2 : 0 ≤ z.2 := hz.2
      exact lab_eq₁ h2
    intro z hz
    have h1 := (G_pos (show 0 < 8 - z.2 by linarith [show z.2 < 8 from hz.1.2])).ne'
    refine ContinuousAt.continuousWithinAt ?_
    have c1 : ContinuousAt (fun z : ℝ × ℝ => Real.exp 7 / 2 * G z.1) z := by fun_prop
    have c2 : ContinuousAt (fun z : ℝ × ℝ => G (8 - z.2)) z := by fun_prop
    have c3 : ContinuousAt (fun z : ℝ × ℝ => H (Real.exp 7 / 2 * G z.1 / G (8 - z.2))) z :=
      hH.continuousAt.comp (c1.div c2 h1)
    have c4 : ContinuousAt (fun z : ℝ × ℝ => Y₁ z.1 z.2) z :=
      ContinuousAt.comp (g := σ) (hasDerivAt_σ (η_pos hz.1.1 hz.1.2)).continuousAt c3
    exact continuousAt_const.add (c4.div_const _)

lemma div_ym {x y : ℝ} (h : x < y) : 2 / 3 + x / (3 * ym) < 2 / 3 + y / (3 * ym) := by
  have := div_lt_div_of_pos_right h (by linarith [ym_pos] : 0 < 3 * ym)
  linarith

lemma lab_mono_b {p : ℝ} (hp : 0 < p) : StrictMonoOn (lab p) (Iio 8) := by
  have hg := gg_pos hp
  have e : Iio (8 : ℝ) = Iic (-gg p) ∪ (Icc (-gg p) 0 ∪ Ico 0 8) := by
    ext x; simp only [mem_Iio, mem_Iic, mem_union, mem_Icc, mem_Ico]
    constructor
    · intro h
      rcases le_total x (-gg p) with h1 | h1
      · exact Or.inl h1
      · rcases le_total x 0 with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h2, h⟩)
    · rintro (h | h | h) <;> linarith
  have a1 : StrictMonoOn (lab p) (Iic (-gg p)) := by
    intro x hx y hy hxy
    rw [lab_eq₂ hp hx, lab_eq₂ hp hy]
    have h1 : 0 < G (-y) := G_pos (by linarith [show y ≤ -gg p from hy])
    have h2 := Real.log_lt_log h1 (G_strictMono (show -y < -x by linarith))
    exact mul_lt_mul_of_pos_right (by linarith) (by have := log_two_bounds.1; positivity)
  have a2 : StrictMonoOn (lab p) (Icc (-gg p) 0) := by
    intro x hx y hy hxy
    rcases le_total p 1 with h1 | h1
    · rw [lab_eq₃ hp h1 hx.1 hx.2, lab_eq₃ hp h1 hy.1 hy.2]
      refine div_ym ?_
      have h2 := Y₃_den hp h1 hx.1
      have h3 := Y₃_den hp h1 hy.1
      rw [Y₃, Y₃, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [lab_eq₄ h1 hx.1 hx.2, lab_eq₄ h1 hy.1 hy.2]
      exact div_ym (by unfold Y₄; linarith)
  have a3 : StrictMonoOn (lab p) (Ico 0 8) := by
    intro x hx y hy hxy
    rw [lab_eq₁ hx.1, lab_eq₁ hy.1]
    refine div_ym (σ_strictMonoOn (η_pos hp hx.2) (η_pos hp hy.2) (H_strictMono ?_))
    refine div_lt_div_of_pos_left ?_ (G_pos (by linarith [hy.2])) (G_strictMono (by linarith))
    have := G_pos hp; positivity
  rw [e]
  refine a1.union (a2.union a3 ⟨⟨by linarith, le_rfl⟩, fun x hx => hx.2⟩
    ⟨⟨le_rfl, by norm_num⟩, fun x hx => hx.1⟩) isGreatest_Iic ⟨Or.inl ⟨le_rfl, by linarith⟩, ?_⟩
  rintro x (hx | hx)
  · exact hx.1
  · linarith [hx.1]

lemma lab_mono_p {b : ℝ} (hb : b < 8) : StrictMonoOn (fun p => lab p b) (Ioi 0) := by
  rcases le_total 0 b with h0 | h0
  · intro x hx y hy hxy
    simp only [lab_eq₁ h0]
    refine div_ym (σ_strictMonoOn (η_pos hx hb) (η_pos hy hb) (H_strictMono ?_))
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (G_strictMono hxy) (by positivity))
      (G_pos (by linarith))
  rcases h0.eq_or_lt with h1 | h1
  · subst h1; intro x hx y hy hxy
    simp only [lab_eq₁ le_rfl, Y₁_zero]
    exact div_ym (σ_strictMonoOn (gg_pos hx) (gg_pos hy) (gg_strictMono hxy))
  obtain ⟨P, hP⟩ : ∃ P, gg P = -b := ⟨H (2 * G (-b)), by
    rw [gg, G_H, mul_div_cancel_left₀ _ two_ne_zero, H_G]⟩
  have hP0 : 0 < P := gg_strictMono.lt_iff_lt.1 (by rw [gg_zero, hP]; linarith)
  have a1 : StrictMonoOn (fun p => lab p b) (Ioc 0 P) := by
    intro x hx y hy hxy
    have hx' := gg_strictMono.monotone hx.2
    have hy' := gg_strictMono.monotone hy.2
    simp only
    rw [lab_eq₂ hx.1 (by linarith), lab_eq₂ hy.1 (by linarith)]
    have h2 := Real.log_lt_log (G_pos hx.1) (G_strictMono hxy)
    exact mul_lt_mul_of_pos_right (by linarith) (by have := log_two_bounds.1; positivity)
  have a3 : ∀ Q, P ≤ Q → 1 ≤ Q → StrictMonoOn (fun p => lab p b) (Ici Q) := by
    intro Q h1 h2 x hx y hy hxy
    have hx : Q ≤ x := hx
    have hx' := gg_strictMono.monotone (h1.trans hx)
    have hy' := gg_strictMono.monotone ((h1.trans hx).trans hxy.le)
    simp only
    rw [lab_eq₄ (by linarith) (by linarith) h0, lab_eq₄ (by linarith) (by linarith) h0]
    exact div_ym (by unfold Y₄; linarith [gg_strictMono hxy])
  have a2 : StrictMonoOn (fun p => lab p b) (Ici P) := by
    rcases le_total 1 P with h1 | h1
    · exact a3 P le_rfl h1
    · have a4 : StrictMonoOn (fun p => lab p b) (Icc P 1) := by
        intro x hx y hy hxy
        have hx' := gg_strictMono.monotone hx.1
        have hy' := gg_strictMono.monotone hy.1
        have hx0 := hP0.trans_le hx.1
        have hy0 := hP0.trans_le hy.1
        simp only
        rw [lab_eq₃ hx0 hx.2 (by linarith) h0, lab_eq₃ hy0 hy.2 (by linarith) h0]
        refine div_ym ?_
        have h2 := Y₃_den (b := b) hx0 hx.2 (by linarith)
        have h3 := Y₃_den (b := b) hy0 hy.2 (by linarith)
        have h4 := Real.log_lt_log hx0 hxy
        have h5 : 0 ≤ x + 2 * b := by rw [gg_of_le hx.2] at hx'; linarith
        rw [Y₃, Y₃, div_lt_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_nonneg (mul_nonneg h5 (by linarith : 0 ≤ y + 2 * b)) (sub_nonneg.2 h4.le)]
      rw [← Icc_union_Ici_eq_Ici h1]
      exact a4.union (a3 1 h1 le_rfl) ⟨⟨h1, le_rfl⟩, fun x hx => hx.2⟩ isLeast_Ici
  rw [← Ioc_union_Ici_eq_Ioi hP0]
  exact a1.union a2 ⟨⟨hP0, le_rfl⟩, fun x hx => hx.2⟩ isLeast_Ici

/-! ## Values on the sides -/

lemma lab_axis {p : ℝ} (hp : 0 < p) : lab p (-p) = 0 := by
  rw [lab_eq₂ hp (by linarith [gg_lt hp]), l₂, neg_neg, sub_self, zero_mul]

lemma lab_axis' {p : ℝ} (hp : 0 < p) (h : p ≤ 8) : lab p (8 - p) = 1 := by
  have h1 := (G_pos hp).ne'
  have h2 := log_two_bounds
  have h3 : (1 : ℝ) ≤ Real.exp 7 / 2 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have h4 := ym_pos
  rw [lab_eq₁ (by linarith), Y₁, sub_sub_cancel, mul_div_cancel_right₀ _ h1, H_of_ge h3,
    Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp, σ_of_ge (by linarith),
    show 2 * (1 + (7 - Real.log 2)) = ym by unfold ym; ring]
  field_simp
  norm_num

lemma lab_P {p b : ℝ} (hp : 0 < p) (hb : b < 8) (h : lab p b ≤ 2 / 3) : b ≤ 0 := by
  by_contra h1
  have h1 := not_le.1 h1
  rw [lab_eq₁ h1.le] at h
  have h2 := σ_pos (η_pos hp hb)
  have h3 : 0 < Y₁ p b / (3 * ym) := div_pos h2 (by linarith [ym_pos])
  linarith

lemma lab_border {p b : ℝ} (hp : 0 < p) (hb : b < 8) (h : lab p b = 2 / 3) : b = -gg p := by
  have h1 := lab_eq₂ hp (le_refl (-gg p))
  rw [l₂_border hp] at h1
  exact (lab_mono_b hp).injOn hb (show -gg p < 8 by linarith [gg_pos hp]) (h.trans h1.symm)

lemma lab_Q (ω : ℝ) (hω : ω > 2 / 3) (ε : ℝ) (hε : ε > 0) : ∃ δ > (0 : ℝ), ∀ p b : ℝ, 0 < p → p < δ →
    0 ≤ p + b → b ≤ 8 - ε → lab p b < ω := by
  set e := min ε 8 with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have h1 : Tendsto (fun p => H (Real.exp 7 / 2 * G p / G (8 - (8 - e)))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hG := continuous_G
      have hH := continuous_H
      have : Continuous fun p => H (Real.exp 7 / 2 * G p / G (8 - (8 - e))) :=
        hH.comp ((continuous_const.mul hG).div_const _)
      have h2 := this.tendsto 0
      simp only [G_zero, mul_zero, zero_div, H_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp using η_pos hp (by linarith)
  have h2 : Tendsto (fun p => 2 / 3 + Y₁ p (8 - e) / (3 * ym)) (𝓝[>] 0) (𝓝 (2 / 3)) := by
    have h3 := ((tendsto_σ.comp h1).div_const (3 * ym)).const_add (2 / 3)
    rw [zero_div, add_zero] at h3
    exact h3
  obtain ⟨δ, hδ, h3⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (h2.eventually (gt_mem_nhds hω))
  refine ⟨δ, hδ, fun p b hp hp' _ hb => ?_⟩
  have h4 : 2 / 3 + Y₁ p (8 - e) / (3 * ym) < ω := h3 ⟨hp, hp'⟩
  rw [← lab_eq₁ (by linarith [min_le_right ε 8])] at h4
  have h5 : b ≤ 8 - e := by linarith [min_le_left ε 8]
  exact ((lab_mono_b hp).monotoneOn (show b < 8 by linarith) (show 8 - e < 8 by linarith) h5).trans_lt h4

end EntropicTime.WeakFail.Low
