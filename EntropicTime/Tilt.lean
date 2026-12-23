module

public import Mathlib
public import EntropicTime.Duality

/-!
# The tilt bound in dimension `1 + 1`

Points of the plane are `![t, x]`. The null coordinates are `u = t - x`, `v = t + x`, so
`∂_u = (∂_t - ∂_x) / 2` and `∂_v = (∂_t + ∂_x) / 2` (`nullU`, `nullV`). A classical temporal solution
`τ` for the density `ρ` solves `∂_u (ρ / τ_u) + ∂_v (ρ / τ_v) = 0` with `τ_u, τ_v > 0`. The *tilt*
`m = ln (τ_u / τ_v)` records the direction of the gradient: `|∂_x τ| / ∂_t τ = tanh (|m| / 2)`, so a
bound of `|m|` keeps `dτ` away from the light cone. The file proves the a priori bound of `|m|` that
is used in Theorem 3.6 of the article.

* `closed_tilt_equation` (Lemma 3.4): `m` satisfies an equation in which `τ` does not appear.
* `weighted_max_core` (Lemma 3.5): the maximum principle for `m + ln ρ - ln Y`, with the weight
  `Y = (2 - e ^ (-K t)) / K`.
* `region_tilt_bound`: the bound for a region `0 ≤ t ≤ f x` between two spacelike curves, `τ` being
  constant on each of them. This is the normal form of Lemma 3.3.
* `slab_tilt_bound`: the bound for the slab `[0, 1] × ℝ / ℤ` of `Duality.lean`, for a solution in the
  sense of `IsTemporalSolution`; `maximizer_tilt_bound`: the same for a maximizer of the entropy;
  `exists_uniform_angle_bound`: the same without explicit constants.

The constant is explicit. If `|∂_u ln ρ|, |∂_v ln ρ| ≤ k₁`, `∂_u² ln ρ, ∂_v² ln ρ ≥ -k₂`,
`osc (ln ρ) ≤ ω`, if the region has height at most `T` and its upper face has slope at most `s`, then
`e ^ |m| ≤ 2 e ^ ω max ((1 + s) / (1 - s), 2 √(k₂ / (k₁ + 1)) e ^ ((k₁ + 1) T))`.
The article keeps `B = sup β₂⁺`; we use the simpler bound `β₂ ≤ -2 ∂_u² ln ρ`, proved here.

Not proved here: the existence of a classical solution (the deformation of the density and the
elliptic estimates of Theorem 3.6), and its regularity `C³` inside, which is assumed.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Real
open scoped Pointwise

namespace EntropicTime.Tilt

/-! ## Directional derivatives -/

section Dir
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e e₁ e₂ : E} {O : Set E}

/-- The derivative of `f` in the direction `e`. -/
noncomputable def D (e : E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x e

lemma contDiffOn_D (hO : IsOpen O) {n : ℕ} {f : E → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f O) (e : E) :
    ContDiffOn ℝ n (D e f) O :=
  (hf.fderiv_of_isOpen hO (by norm_cast)).clm_apply contDiffOn_const

lemma D_congr (hO : IsOpen O) {f g : E → ℝ} (h : EqOn f g O) {x : E} (hx : x ∈ O) :
    D e f x = D e g x := by
  rw [D, D, (h.eventuallyEq_of_mem (hO.mem_nhds hx)).fderiv_eq]

lemma D_comm {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (e₁ e₂ : E) :
    D e₁ (D e₂ f) x = D e₂ (D e₁ f) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : ∀ a b : E, D a (D b f) x = fderiv ℝ (fderiv ℝ f) x a b := fun a b => by
    have : HasFDerivAt (D b f) ((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x h1.hasFDerivAt
    rw [D, this.fderiv]; rfl
  rw [h2, h2]
  exact (hf.isSymmSndFDerivAt (by simp)) e₁ e₂

variable {f g : E → ℝ} {x : E}

lemma hasDerivAt_line (hf : DifferentiableAt ℝ f x) (e : E) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (D e f x) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by simpa using hf.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

lemma hasDerivAt_line' {s : ℝ} (hf : DifferentiableAt ℝ f (x + s • e)) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (D e f (x + s • e)) s := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • e) e s := by
    simpa using ((hasDerivAt_id s).smul_const e).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt s h1

lemma D_eq_of_line (hf : DifferentiableAt ℝ f x) {a : ℝ}
    (h : HasDerivAt (fun s : ℝ => f (x + s • e)) a 0) : D e f x = a :=
  (hasDerivAt_line hf e).unique h

lemma D_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D e (fun y => f y + g y) x = D e f x + D e g x := by
  simp only [D]; rw [fderiv_fun_add hf hg]; rfl

lemma D_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D e (fun y => f y - g y) x = D e f x - D e g x := by
  simp only [D]; rw [fderiv_fun_sub hf hg]; rfl

lemma D_neg : D e (fun y => -f y) x = -D e f x := by
  simp only [D]; rw [fderiv_fun_neg]; rfl

lemma D_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D e (fun y => f y * g y) x = D e f x * g x + f x * D e g x := by
  simp only [D]; rw [fderiv_fun_mul hf hg]; simp; ring

lemma D_exp (hf : DifferentiableAt ℝ f x) : D e (fun y => exp (f y)) x = exp (f x) * D e f x := by
  simp only [D]; rw [fderiv_exp hf]; simp

lemma D_log (hf : DifferentiableAt ℝ f x) (h0 : f x ≠ 0) :
    D e (fun y => log (f y)) x = D e f x / f x := by
  simp only [D]; rw [fderiv.log hf h0]; simp; ring

lemma D_div (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h0 : g x ≠ 0) :
    D e (fun y => f y / g y) x = (D e f x - f x * (D e g x / g x)) / g x := by
  have hd : DifferentiableAt ℝ (fun y => f y / g y) x := by
    simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv h0)
  refine D_eq_of_line hd ?_
  have := (hasDerivAt_line hf e).fun_div (hasDerivAt_line hg e) (by simpa using h0)
  refine this.congr_deriv ?_
  simp only [zero_smul, add_zero]; field_simp

end Dir

/-! ## The closed tilt equation -/

section Closed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e₁ e₂ : E} {O : Set E}

/-- **The first-order relations of Lemma 3.4.** Let `ρ > 0` be `C²` and `τ` be `C³` on an open set,
with `τ_1 = D e₁ τ > 0`, `τ_2 = D e₂ τ > 0` and `∂₁ (ρ / τ_1) + ∂₂ (ρ / τ_2) = 0`. For `r = ln ρ`,
`m = ln (τ_1 / τ_2)` and `n = ln (τ_1 τ_2)`: `n_1 = r_1 + e^m (r_2 + m_2)` and
`n_2 = r_2 + e^(-m) (r_1 - m_1)`. The two directions are arbitrary. -/
theorem first_order_relations (hO : IsOpen O) {ρ τ : E → ℝ} (hρ : ContDiffOn ℝ 2 ρ O)
    (hρ0 : ∀ x ∈ O, 0 < ρ x) (hτ : ContDiffOn ℝ 3 τ O)
    (h₁ : ∀ x ∈ O, 0 < D e₁ τ x) (h₂ : ∀ x ∈ O, 0 < D e₂ τ x)
    (heq : ∀ x ∈ O, D e₁ (fun y => ρ y / D e₁ τ y) x + D e₂ (fun y => ρ y / D e₂ τ y) x = 0)
    {r m n : E → ℝ} (hr : r = fun x => log (ρ x)) (hm : m = fun x => log (D e₁ τ x / D e₂ τ x))
    (hn : n = fun x => log (D e₁ τ x * D e₂ τ x)) :
    ∀ x ∈ O, D e₁ n x = D e₁ r x + exp (m x) * (D e₂ r x + D e₂ m x) ∧
      D e₂ n x = D e₂ r x + exp (-m x) * (D e₁ r x - D e₁ m x) := by
  intro x hx
  have hxO := hO.mem_nhds hx
  have d1 : DifferentiableAt ℝ (D e₁ τ) x :=
    ((contDiffOn_D (n := 2) hO hτ e₁).contDiffAt hxO).differentiableAt (by norm_num)
  have d2 : DifferentiableAt ℝ (D e₂ τ) x :=
    ((contDiffOn_D (n := 2) hO hτ e₂).contDiffAt hxO).differentiableAt (by norm_num)
  have dρ : DifferentiableAt ℝ ρ x := (hρ.contDiffAt hxO).differentiableAt (by norm_num)
  have p1 := h₁ x hx
  have p2 := h₂ x hx
  have pρ := hρ0 x hx
  have hmE : EqOn m (fun x => log (D e₁ τ x) - log (D e₂ τ x)) O := fun y hy => by
    rw [hm]; exact Real.log_div (h₁ y hy).ne' (h₂ y hy).ne'
  have hnE : EqOn n (fun x => log (D e₁ τ x) + log (D e₂ τ x)) O := fun y hy => by
    rw [hn]; exact Real.log_mul (h₁ y hy).ne' (h₂ y hy).ne'
  have hDm : ∀ e, D e m x = D e (D e₁ τ) x / D e₁ τ x - D e (D e₂ τ) x / D e₂ τ x := fun e => by
    rw [D_congr hO hmE hx, D_sub (d1.log p1.ne') (d2.log p2.ne'), D_log d1 p1.ne', D_log d2 p2.ne']
  have hDn : ∀ e, D e n x = D e (D e₁ τ) x / D e₁ τ x + D e (D e₂ τ) x / D e₂ τ x := fun e => by
    rw [D_congr hO hnE hx, D_add (d1.log p1.ne') (d2.log p2.ne'), D_log d1 p1.ne', D_log d2 p2.ne']
  have hDr : ∀ e, D e r x = D e ρ x / ρ x := fun e => by rw [hr, D_log dρ pρ.ne']
  have hem : exp (m x) = D e₁ τ x / D e₂ τ x := by rw [hm]; exact Real.exp_log (div_pos p1 p2)
  have hem' : exp (-m x) = D e₂ τ x / D e₁ τ x := by rw [Real.exp_neg, hem, inv_div]
  have hc : D e₁ (D e₂ τ) x = D e₂ (D e₁ τ) x :=
    D_comm ((hτ.contDiffAt hxO).of_le (by norm_num)) e₁ e₂
  have h := heq x hx
  rw [D_div dρ d1 p1.ne', D_div dρ d2 p2.ne'] at h
  simp only [hDm, hDn, hDr, hem, hem', hc]
  generalize D e₁ (D e₁ τ) x = a at *
  generalize D e₂ (D e₂ τ) x = b at *
  generalize D e₂ (D e₁ τ) x = c at *
  generalize D e₁ τ x = p at *
  generalize D e₂ τ x = q at *
  generalize ρ x = R at *
  generalize D e₁ ρ x = ρ₁ at *
  generalize D e₂ ρ x = ρ₂ at *
  have h' : (ρ₁ - R * (a / p)) * q + (ρ₂ - R * (b / q)) * p = 0 := by
    have : (ρ₁ - R * (a / p)) * q + (ρ₂ - R * (b / q)) * p =
      ((ρ₁ - R * (a / p)) / p + (ρ₂ - R * (b / q)) / q) * (p * q) := by field_simp
    rw [this, h, zero_mul]
  field_simp at h' ⊢
  constructor <;> linear_combination -h'

/-- **Closed tilt equation** (Lemma 3.4). With the notation of `first_order_relations`, `m` is `C²` and
`e^(-m) (m_11 - m_1² + r_1 m_1 - r_11) + e^m (m_22 + m_2² + r_2 m_2 + r_22) = 0`. The divergence form of
the same equation is not stated. -/
theorem closed_tilt_equation (hO : IsOpen O) {ρ τ : E → ℝ} (hρ : ContDiffOn ℝ 2 ρ O)
    (hρ0 : ∀ x ∈ O, 0 < ρ x) (hτ : ContDiffOn ℝ 3 τ O)
    (h₁ : ∀ x ∈ O, 0 < D e₁ τ x) (h₂ : ∀ x ∈ O, 0 < D e₂ τ x)
    (heq : ∀ x ∈ O, D e₁ (fun y => ρ y / D e₁ τ y) x + D e₂ (fun y => ρ y / D e₂ τ y) x = 0)
    {r m : E → ℝ} (hr : r = fun x => log (ρ x)) (hm : m = fun x => log (D e₁ τ x / D e₂ τ x)) :
    ContDiffOn ℝ 2 m O ∧ ∀ x ∈ O,
      exp (-m x) * (D e₁ (D e₁ m) x - D e₁ m x ^ 2 + D e₁ r x * D e₁ m x - D e₁ (D e₁ r) x) +
      exp (m x) * (D e₂ (D e₂ m) x + D e₂ m x ^ 2 + D e₂ r x * D e₂ m x + D e₂ (D e₂ r) x) = 0 := by
  have c1 := contDiffOn_D (n := 2) hO hτ e₁
  have c2 := contDiffOn_D (n := 2) hO hτ e₂
  have cm : ContDiffOn ℝ 2 m O := by
    rw [hm]
    exact ((c1.div c2 fun x hx => (h₂ x hx).ne').log
      fun x hx => (div_pos (h₁ x hx) (h₂ x hx)).ne')
  have cr : ContDiffOn ℝ 2 r O := by
    rw [hr]; exact hρ.log fun x hx => (hρ0 x hx).ne'
  set n : E → ℝ := fun x => log (D e₁ τ x * D e₂ τ x) with hn
  have cn : ContDiffOn ℝ 2 n O :=
    (c1.mul c2).log fun x hx => (mul_pos (h₁ x hx) (h₂ x hx)).ne'
  have hfo := first_order_relations hO hρ hρ0 hτ h₁ h₂ heq hr hm hn
  refine ⟨cm, fun x hx => ?_⟩
  have hxO := hO.mem_nhds hx
  have dm : DifferentiableAt ℝ m x := (cm.contDiffAt hxO).differentiableAt (by norm_num)
  have dD : ∀ {f : E → ℝ}, ContDiffOn ℝ 2 f O → ∀ e, DifferentiableAt ℝ (D e f) x := fun hf e =>
    ((contDiffOn_D (n := 1) hO hf e).contDiffAt hxO).differentiableAt (by norm_num)
  have hc := D_comm (cn.contDiffAt hxO) e₂ e₁
  rw [D_congr hO (fun y hy => (hfo y hy).1) hx, D_congr hO (fun y hy => (hfo y hy).2) hx,
    D_add (dD cr _) (dm.exp.fun_mul ((dD cr _).fun_add (dD cm _))),
    D_add (dD cr _) (dm.fun_neg.exp.fun_mul ((dD cr _).fun_sub (dD cm _))),
    D_mul dm.exp ((dD cr _).fun_add (dD cm _)), D_mul dm.fun_neg.exp ((dD cr _).fun_sub (dD cm _)),
    D_add (dD cr _) (dD cm _), D_sub (dD cr _) (dD cm _), D_exp dm, D_exp dm.fun_neg, D_neg,
    D_comm (cr.contDiffAt hxO) e₂ e₁] at hc
  linear_combination hc

end Closed

/-! ## The weighted maximum principle -/

section MaxPrinciple

/-- At a local maximum of `f` along a line, the second derivative is nonpositive. -/
lemma second_deriv_nonpos {f f' : ℝ → ℝ} {c : ℝ} (h1 : ∀ᶠ s in 𝓝 0, HasDerivAt f (f' s) s)
    (h2 : HasDerivAt f' c 0) (hmax : IsLocalMax f 0) : c ≤ 0 := by
  by_contra! hc
  have e1 : deriv f =ᶠ[𝓝 0] f' := h1.mono fun s hs => hs.deriv
  have h3 : deriv (deriv f) 0 = c := by rw [e1.deriv_eq, h2.deriv]
  have h4 : deriv f 0 = 0 := hmax.deriv_eq_zero
  have hmin := isLocalMin_of_deriv_deriv_pos (by rw [h3]; exact hc) h4
    h1.self_of_nhds.continuousAt
  have h5 : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hmin, hmax] with s h h' using le_antisymm h' h
  have h6 : deriv f =ᶠ[𝓝 0] fun _ => 0 := by
    have := h5.deriv; simpa using this
  rw [h6.deriv_eq] at h3
  simp at h3
  exact hc.ne h3

/-- At an interior local maximum, the directional derivatives of first order vanish and those of
second order are nonpositive. -/
lemma D_at_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set E} (hO : IsOpen O)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f O) {x : E} (hx : x ∈ O) (hmax : IsLocalMax f x) (e : E) :
    D e f x = 0 ∧ D e (D e f) x ≤ 0 := by
  have hxO := hO.mem_nhds hx
  refine ⟨by rw [D, hmax.fderiv_eq_zero]; rfl, ?_⟩
  have hc : ContinuousAt (fun s : ℝ => x + s • e) 0 := by fun_prop
  have hx0 : x + (0 : ℝ) • e = x := by simp
  have hO' : ∀ᶠ s : ℝ in 𝓝 0, x + s • e ∈ O := hc.preimage_mem_nhds (by rwa [hx0])
  refine second_deriv_nonpos (f := fun s : ℝ => f (x + s • e)) (f' := fun s => D e f (x + s • e))
    ?_ ?_ ?_
  · filter_upwards [hO'] with s hs
    exact hasDerivAt_line' ((hf.contDiffAt (hO.mem_nhds hs)).differentiableAt (by norm_num))
  · exact hasDerivAt_line (((contDiffOn_D (n := 1) hO hf e).contDiffAt hxO).differentiableAt
      (by norm_num)) e
  · have : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • e), f y ≤ f x := by rw [hx0]; exact hmax
    have := hc.eventually this
    simpa [IsLocalMax, IsMaxFilter] using this

/-- The weight `Y t = (2 - e ^ (-K t)) / K` of Lemma 3.5. -/
noncomputable def weight (K t : ℝ) : ℝ := (2 - exp (-(K * t))) / K

/-- The logarithmic derivative of the weight. -/
noncomputable def weightLog (K t : ℝ) : ℝ := K * exp (-(K * t)) / (2 - exp (-(K * t)))

lemma weight_facts {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) :
    0 < 2 - exp (-(K * t)) ∧ 0 < weight K t ∧
    HasDerivAt (fun t => log (weight K t)) (weightLog K t) t ∧
    HasDerivAt (weightLog K) (-(K * weightLog K t) - weightLog K t ^ 2) t := by
  have he : exp (-(K * t)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hK.le ht; linarith)
  have h0 : 0 < 2 - exp (-(K * t)) := by linarith
  have hE : HasDerivAt (fun t => exp (-(K * t))) (-(K * exp (-(K * t)))) t := by
    refine (((hasDerivAt_id t).const_mul K).fun_neg.exp).congr_deriv ?_
    simp; ring
  have hw : 0 < weight K t := div_pos h0 hK
  refine ⟨h0, hw, ?_, ?_⟩
  · have h1 : HasDerivAt (weight K) (exp (-(K * t))) t := by
      refine ((hE.const_sub 2).div_const K).congr_deriv ?_
      field_simp
    refine (h1.log hw.ne').congr_deriv ?_
    rw [weight, weightLog]; field_simp
  · refine ((hE.const_mul K).fun_div (hE.const_sub 2) h0.ne').congr_deriv ?_
    rw [weightLog]; field_simp

/-- The translation of the plane by `P` in the space direction. -/
def trans (P : ℝ) : Fin 2 → ℝ := Pi.single 1 P

/-- The derivatives of `φ = ln ρ - ln Y` in a direction `e` with time component `1 / 2`. -/
lemma D_phi {O : Set (Fin 2 → ℝ)} (hO : IsOpen O) {K : ℝ} (hK0 : 0 < K) (ht : ∀ x ∈ O, 0 ≤ x 0)
    {r : (Fin 2 → ℝ) → ℝ} (hr : ContDiffOn ℝ 2 r O) {φ : (Fin 2 → ℝ) → ℝ}
    (hφ : φ = fun x => r x - log (weight K (x 0))) {e : Fin 2 → ℝ} (he : e 0 = 1 / 2) :
    ∀ x ∈ O, D e φ x = D e r x - weightLog K (x 0) / 2 ∧
      D e (D e φ) x = D e (D e r) x + (K * weightLog K (x 0) + weightLog K (x 0) ^ 2) / 4 := by
  have hpr : ∀ x ∈ O, D e φ x = D e r x - weightLog K (x 0) / 2 := by
    intro x hx
    have hxO := hO.mem_nhds hx
    have dr : DifferentiableAt ℝ r x := (hr.contDiffAt hxO).differentiableAt (by norm_num)
    have h1 := (weight_facts hK0 (ht x hx)).2.2.1
    have h2 : HasFDerivAt (fun x : Fin 2 → ℝ => log (weight K (x 0))) _ x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun t => log (weight K t)) x h1
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
    rw [hφ, D_sub dr h2.differentiableAt]
    congr 1
    rw [D, h2.fderiv]
    simp [he]; ring
  refine fun z hz => ⟨hpr z hz, ?_⟩
  rw [D_congr hO hpr hz]
  have dr : DifferentiableAt ℝ (D e r) z := ((contDiffOn_D (n := 1) hO hr e).contDiffAt
    (hO.mem_nhds hz)).differentiableAt (by norm_num)
  have h1 := ((weight_facts hK0 (ht z hz)).2.2.2).div_const 2
  have h2 : HasFDerivAt (fun x : Fin 2 → ℝ => weightLog K (x 0) / 2) _ z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t => weightLog K t / 2) z h1
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  rw [D_sub dr h2.differentiableAt]
  have : D e (fun x : Fin 2 → ℝ => weightLog K (x 0) / 2) z =
    -(K * weightLog K (z 0) + weightLog K (z 0) ^ 2) / 4 := by
    rw [D, h2.fderiv]
    simp [he]; ring
  rw [this]; ring

/-- **Weighted maximum principle** (Lemma 3.5), upper bound. `R` is a closed set in `0 ≤ t ≤ tp`,
invariant under `x ↦ x + P`; `O ⊆ R` is open; `m`, `r` are periodic, continuous on `R` and `C²` on `O`,
where `m` solves the closed tilt equation. With `K = 2 k₁ + 2`, `φ = r - ln Y`, `B ≥ sup β₂`,
`β₂ = -φ_11 - φ_1² - r_1 φ_1 - r_11` and `c₁ = (K / 4) e ^ (-K tp)`, if `m ≤ M₀` on `R \ O` and
`φ ≤ S` on `R`, then `e^m ≤ max (e^M₀) (√(B / c₁)) · e^(S - φ)`. This is
`m ≤ max (M₀, ½ ln (B / c₁)) + osc φ`, where the second term disappears if `B ≤ 0`.
The lower bound of `m` follows by exchange of `e₁`, `e₂` and `m ↦ -m`. -/
theorem weighted_max_core {R O : Set (Fin 2 → ℝ)} (hR : IsClosed R) (hO : IsOpen O) (hOR : O ⊆ R)
    {P tp : ℝ} (hP : 0 < P) (hRt : ∀ x ∈ R, x 0 ∈ Icc 0 tp)
    (hRP : ∀ x ∈ R, ∀ k : ℤ, x + trans (k * P) ∈ R)
    {e₁ e₂ : Fin 2 → ℝ} (he₂ : e₂ 0 = 1 / 2)
    {r m : (Fin 2 → ℝ) → ℝ} (hrc : ContinuousOn r R) (hr : ContDiffOn ℝ 2 r O)
    (hrP : ∀ x ∈ R, ∀ k : ℤ, r (x + trans (k * P)) = r x)
    (hmc : ContinuousOn m R) (hm : ContDiffOn ℝ 2 m O)
    (hmP : ∀ x ∈ R, ∀ k : ℤ, m (x + trans (k * P)) = m x)
    (heq : ∀ x ∈ O,
      exp (-m x) * (D e₁ (D e₁ m) x - D e₁ m x ^ 2 + D e₁ r x * D e₁ m x - D e₁ (D e₁ r) x) +
      exp (m x) * (D e₂ (D e₂ m) x + D e₂ m x ^ 2 + D e₂ r x * D e₂ m x + D e₂ (D e₂ r) x) = 0)
    {k₁ B K c₁ : ℝ} (hk : 0 ≤ k₁) (hK : K = 2 * k₁ + 2) (hc₁ : c₁ = K / 4 * exp (-(K * tp)))
    (hk₂ : ∀ x ∈ O, |D e₂ r x| ≤ k₁) {φ : (Fin 2 → ℝ) → ℝ}
    (hφ : φ = fun x => r x - log (weight K (x 0)))
    (hB : ∀ x ∈ O, -D e₁ (D e₁ φ) x - D e₁ φ x ^ 2 - D e₁ r x * D e₁ φ x - D e₁ (D e₁ r) x ≤ B)
    {M₀ S : ℝ} (hM₀ : ∀ x ∈ R \ O, m x ≤ M₀) (hS : ∀ x ∈ R, φ x ≤ S) :
    ∀ x ∈ R, exp (m x) ≤ max (exp M₀) (√(B / c₁)) * exp (S - φ x) := by
  have hK0 : 0 < K := by linarith
  have cφ : ContinuousOn φ R := by
    rw [hφ]
    refine hrc.sub fun x hx => ?_
    exact ((weight_facts hK0 (hRt x hx).1).2.2.1.continuousAt.comp
      (f := fun x : Fin 2 → ℝ => x 0) (continuous_apply 0).continuousAt).continuousWithinAt
  have hφP : ∀ x ∈ R, ∀ k : ℤ, φ (x + trans (k * P)) = φ x := fun x hx k => by
    have : (x + trans (k * P)) 0 = x 0 := by simp [trans]
    simp only [hφ, hrP x hx k, this]
  intro x₀ hx₀
  -- reduction to the compact part
  let C : Set (Fin 2 → ℝ) := R ∩ Icc (fun _ => 0) ![tp, P]
  have hC : IsCompact C := isCompact_Icc.inter_left hR
  have hred : ∀ x ∈ R, ∃ k : ℤ, x + trans (k * P) ∈ C := by
    intro x hx
    refine ⟨-⌊x 1 / P⌋, hRP x hx _, ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [trans] using (hRt x hx).1
      · have := Int.floor_le (x 1 / P)
        rw [le_div_iff₀ hP] at this
        simp [trans]; linarith
    · intro i
      fin_cases i
      · simpa [trans] using (hRt x hx).2
      · have := (Int.lt_floor_add_one (x 1 / P)).le
        rw [div_le_iff₀ hP] at this
        simp [trans]; linarith
  have hCne : C.Nonempty := let ⟨k, hk⟩ := hred x₀ hx₀; ⟨_, hk⟩
  obtain ⟨z, hzC, hz⟩ := hC.exists_isMaxOn hCne ((hmc.add cφ).mono inter_subset_left)
  have hzR : z ∈ R := hzC.1
  have hmax : ∀ x ∈ R, m x + φ x ≤ m z + φ z := fun x hx => by
    obtain ⟨k, hk⟩ := hred x hx
    have := hz hk
    simpa [hmP x hx k, hφP x hx k] using this
  suffices h : exp (m z) ≤ max (exp M₀) (√(B / c₁)) by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hmax x₀ hx₀, hS z hzR])
  by_cases hzO : z ∈ O
  swap
  · exact (Real.exp_le_exp.2 (hM₀ z ⟨hzR, hzO⟩)).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have hzn := hO.mem_nhds hzO
  have cφ2 : ContDiffOn ℝ 2 φ O := by
    rw [hφ]
    refine hr.sub ?_
    have h1 : ContDiff ℝ 2 fun x : Fin 2 → ℝ => 2 - exp (-(K * x 0)) := by fun_prop
    exact (h1.contDiffOn.div_const K).log fun x hx =>
      (weight_facts hK0 (hRt x (hOR hx)).1).2.1.ne'
  have hlm : IsLocalMax (fun x => m x + φ x) z :=
    mem_of_superset (hO.mem_nhds hzO) fun x hx => hmax x (hOR hx)
  have key : ∀ e : Fin 2 → ℝ, D e m z = -D e φ z ∧ D e (D e m) z ≤ -D e (D e φ) z := by
    intro e
    have dd : ∀ {f : (Fin 2 → ℝ) → ℝ}, ContDiffOn ℝ 2 f O → ∀ x ∈ O, DifferentiableAt ℝ f x :=
      fun hf x hx => (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)
    have dD : ∀ {f : (Fin 2 → ℝ) → ℝ}, ContDiffOn ℝ 2 f O → DifferentiableAt ℝ (D e f) z :=
      fun hf => ((contDiffOn_D (n := 1) hO hf e).contDiffAt hzn).differentiableAt (by norm_num)
    obtain ⟨h1, h2⟩ := D_at_max hO (hm.add cφ2) hzO hlm e
    have hE : EqOn (D e (fun x => m x + φ x)) (fun x => D e m x + D e φ x) O := fun x hx =>
      D_add (dd hm x hx) (dd cφ2 x hx)
    have h1' := hE hzO
    have h2' := D_congr (e := e) hO hE hzO
    rw [D_add (dD hm) (dD cφ2)] at h2'
    change D e (fun x => m x + φ x) z = 0 at h1
    change D e (D e (fun x => m x + φ x)) z ≤ 0 at h2
    simp only at h1'
    constructor <;> linarith
  obtain ⟨a1, a2⟩ := key e₁
  obtain ⟨b1, b2⟩ := key e₂
  have hE := heq z hzO
  have hBz := hB z hzO
  -- the coefficient `β₁`
  have hc0 : 0 < c₁ := by rw [hc₁]; positivity
  have hβ : -D e₂ (D e₂ φ) z + D e₂ φ z ^ 2 - D e₂ r z * D e₂ φ z + D e₂ (D e₂ r) z ≤ -c₁ := by
    obtain ⟨hpr, hw⟩ := D_phi hO hK0 (fun x hx => (hRt x (hOR hx)).1) hr hφ he₂ z hzO
    rw [hw, hpr]
    obtain ⟨h0, h1, -, -⟩ := weight_facts (t := z 0) hK0 (hRt z hzR).1
    have hy : 2 * c₁ ≤ weightLog K (z 0) := by
      have h3 : exp (-(K * tp)) ≤ exp (-(K * z 0)) :=
        Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_left (hRt z hzR).2 hK0.le; linarith)
      rw [weightLog, le_div_iff₀ h0, hc₁]
      have h4 := Real.exp_pos (-(K * tp))
      have h5 := Real.exp_pos (-(K * z 0))
      nlinarith [mul_nonneg hK0.le (sub_nonneg.2 h3), mul_pos (mul_pos hK0 h4) h5]
    have h2 := (abs_le.1 (hk₂ z hzO)).1
    have h6 : weightLog K (z 0) / 2 * (-(K / 2) - D e₂ r z) ≤ -c₁ := by
      nlinarith
    linear_combination h6
  have h7 : c₁ * exp (m z) ≤ B * exp (-m z) := by
    rw [a1, b1] at hE
    have e1 := Real.exp_pos (-m z)
    have e2 := Real.exp_pos (m z)
    nlinarith [mul_le_mul_of_nonneg_left a2 e1.le, mul_le_mul_of_nonneg_left b2 e2.le,
      mul_le_mul_of_nonneg_left hBz e1.le, mul_le_mul_of_nonneg_left hβ e2.le]
  have h8 : c₁ * exp (2 * m z) ≤ B := by
    have := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (m z)).le
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add] at this
    simpa [two_mul] using this
  have h9 : exp (2 * m z) ≤ B / c₁ := by rw [le_div_iff₀ hc0]; linarith
  refine Real.le_sqrt_of_sq_le ?_
  rwa [← Real.exp_nat_mul]

/-- The constant of the tilt bound, for a density `ρ` with `|∂_u ln ρ|, |∂_v ln ρ| ≤ k₁`,
`∂_u² ln ρ, ∂_v² ln ρ ≥ -k₂` and `osc (ln ρ) ≤ ω`, on a region of height at most `T` whose upper face
has slope at most `s`. -/
noncomputable def tiltConst (s k₁ k₂ ω T : ℝ) : ℝ :=
  2 * exp ω * max ((1 + s) / (1 - s)) (2 * √(k₂ / (k₁ + 1)) * exp ((k₁ + 1) * T))

/-- The upper bound with explicit constants, for two directions `e₁`, `e₂`. -/
theorem weighted_max_explicit {R O : Set (Fin 2 → ℝ)} (hR : IsClosed R) (hO : IsOpen O)
    (hOR : O ⊆ R)
    {P T : ℝ} (hP : 0 < P) (hRt : ∀ x ∈ R, x 0 ∈ Icc 0 T)
    (hRP : ∀ x ∈ R, ∀ k : ℤ, x + trans (k * P) ∈ R)
    {e₁ e₂ : Fin 2 → ℝ} (he₁ : e₁ 0 = 1 / 2) (he₂ : e₂ 0 = 1 / 2)
    {r m : (Fin 2 → ℝ) → ℝ} (hrc : ContinuousOn r R) (hr : ContDiffOn ℝ 2 r O)
    (hrP : ∀ x ∈ R, ∀ k : ℤ, r (x + trans (k * P)) = r x)
    (hmc : ContinuousOn m R) (hm : ContDiffOn ℝ 2 m O)
    (hmP : ∀ x ∈ R, ∀ k : ℤ, m (x + trans (k * P)) = m x)
    (heq : ∀ x ∈ O,
      exp (-m x) * (D e₁ (D e₁ m) x - D e₁ m x ^ 2 + D e₁ r x * D e₁ m x - D e₁ (D e₁ r) x) +
      exp (m x) * (D e₂ (D e₂ m) x + D e₂ m x ^ 2 + D e₂ r x * D e₂ m x + D e₂ (D e₂ r) x) = 0)
    {k₁ k₂ ω s : ℝ} (hk : 0 ≤ k₁)
    (hk₁ : ∀ x ∈ O, |D e₂ r x| ≤ k₁) (hk₂ : ∀ x ∈ O, -k₂ ≤ D e₁ (D e₁ r) x)
    (hω : ∀ x ∈ R, ∀ y ∈ R, r x ≤ r y + ω) (hs : s ∈ Ico (0 : ℝ) 1)
    (hM₀ : ∀ x ∈ R \ O, exp (m x) ≤ (1 + s) / (1 - s)) :
    ∀ x ∈ R, exp (m x) ≤ tiltConst s k₁ k₂ ω T := by
  intro x hx
  set K := 2 * k₁ + 2 with hK
  have hK0 : 0 < K := by linarith
  have hs' : 0 < (1 + s) / (1 - s) := div_pos (by linarith [hs.1]) (by linarith [hs.2])
  set φ : (Fin 2 → ℝ) → ℝ := fun x => r x - log (weight K (x 0)) with hφ
  have hosc : ∀ y ∈ R, φ y ≤ φ x + (ω + log 2) := by
    intro y hy
    have h1 : 1 / K ≤ weight K (y 0) := by
      have := Real.exp_le_one_iff.2 (show -(K * y 0) ≤ 0 by
        have := mul_nonneg hK0.le (hRt y hy).1; linarith)
      rw [weight]; gcongr; linarith
    have h2 : weight K (x 0) ≤ 2 * (1 / K) := by
      have := Real.exp_pos (-(K * x 0))
      rw [weight, mul_one_div]; gcongr; linarith
    have h3 := Real.log_le_log (by positivity) h1
    have h4 := Real.log_le_log (weight_facts hK0 (hRt x hx).1).2.1 h2
    rw [Real.log_mul two_ne_zero (by positivity)] at h4
    have := hω y hy x hx
    simp only [hφ]; linarith
  have h := weighted_max_core hR hO hOR hP hRt hRP he₂ hrc hr hrP hmc hm hmP heq hk hK rfl hk₁ hφ
    (B := 2 * k₂) ?_ (M₀ := log ((1 + s) / (1 - s))) (fun y hy => ?_) hosc x hx
  · refine h.trans (le_of_eq ?_)
    rw [Real.exp_log hs', tiltConst, add_sub_cancel_left, Real.exp_add, Real.exp_log two_pos]
    have : 2 * k₂ / (K / 4 * exp (-(K * T))) =
        (2 * exp ((k₁ + 1) * T)) ^ 2 * (k₂ / (k₁ + 1)) := by
      have h1 : exp (-(K * T)) = (exp ((k₁ + 1) * T) ^ 2)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; rw [hK]; push_cast; ring
      have h2 : k₁ + 1 ≠ 0 := by linarith
      rw [h1, show K = 2 * (k₁ + 1) by rw [hK]; ring]
      have := (Real.exp_pos ((k₁ + 1) * T)).ne'
      field_simp; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [show 2 * exp ((k₁ + 1) * T) * √(k₂ / (k₁ + 1)) = 2 * √(k₂ / (k₁ + 1)) * exp ((k₁ + 1) * T)
      by ring]
    ring
  · intro y hy
    obtain ⟨h1, h2⟩ := D_phi hO hK0 (fun x hx => (hRt x (hOR hx)).1) hr hφ he₁ y hy
    rw [h1, h2]
    have h3 := hk₂ y hy
    have h4 : 0 ≤ weightLog K (y 0) := div_nonneg (by positivity)
      (weight_facts hK0 (hRt y (hOR hy)).1).1.le
    nlinarith [mul_nonneg hK0.le h4, sq_nonneg (D e₁ r y - 3 / 8 * weightLog K (y 0)),
      sq_nonneg (weightLog K (y 0))]
  · rw [← Real.log_exp (m y)]
    exact Real.log_le_log (Real.exp_pos _) (hM₀ y hy)

end MaxPrinciple

/-! ## The region between two spacelike curves -/

section Region

/-- The null vector `∂_u`, for `u = t - x`, `v = t + x`, that is `t = (u + v) / 2`, `x = (v - u) / 2`.
Points of the plane are `![t, x]`. -/
noncomputable def nullU : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]

/-- The null vector `∂_v`. -/
noncomputable def nullV : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- The closed region `0 ≤ t ≤ f x` (Lemma 3.3), in the universal covering. -/
def region (f : ℝ → ℝ) : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ f (x 1)}

/-- The open region `0 < t < f x`. -/
def openRegion (f : ℝ → ℝ) : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ x 0 < f (x 1)}

/-- The tilt `m = ln (τ_u / τ_v)` of a function `τ` on the set `R` (one-sided derivatives on the
boundary of `R`). -/
noncomputable def tilt (R : Set (Fin 2 → ℝ)) (τ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  log (fderivWithin ℝ τ R x nullU / fderivWithin ℝ τ R x nullV)

/-- `g` has period `P` in the space direction on `R`. -/
def PeriodicOn (R : Set (Fin 2 → ℝ)) (P : ℝ) (g : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ x ∈ R, ∀ k : ℤ, g (x + trans (k * P)) = g x

variable {f : ℝ → ℝ} {P : ℝ}

lemma openRegion_subset : openRegion f ⊆ region f := fun _ hx => ⟨hx.1.le, hx.2.le⟩

lemma isClosed_region (hf : Continuous f) : IsClosed (region f) :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le (continuous_apply 0) (hf.comp (continuous_apply 1)))

lemma isOpen_openRegion (hf : Continuous f) : IsOpen (openRegion f) := by
  have h1 : IsOpen {x : Fin 2 → ℝ | 0 < x 0} := isOpen_lt continuous_const (continuous_apply 0)
  have h2 : IsOpen {x : Fin 2 → ℝ | x 0 < f (x 1)} :=
    isOpen_lt (continuous_apply 0) (hf.comp (continuous_apply 1))
  exact h1.inter h2

lemma region_mem_nhds (hf : Continuous f) {x : Fin 2 → ℝ} (hx : x ∈ openRegion f) :
    region f ∈ 𝓝 x := mem_of_superset ((isOpen_openRegion hf).mem_nhds hx) openRegion_subset

/-- Through every point of the region there is a past cone with vertex on the upper face, contained
in the region: the region has the unique differential property up to the boundary. -/
lemma uniqueDiffOn_region (hf0 : ∀ s, 0 < f s) (hf1 : ∀ s s', |f s - f s'| ≤ |s - s'|) :
    UniqueDiffOn ℝ (region f) := by
  intro z hz
  set a := z 1
  let C : Set (Fin 2 → ℝ) := {y | 0 ≤ y 0 ∧ y 1 - a ≤ f a - y 0 ∧ a - y 1 ≤ f a - y 0}
  have hCR : C ⊆ region f := fun y hy => ⟨hy.1, by
    have h1 : |y 1 - a| ≤ f a - y 0 := abs_le.2 ⟨by linarith [hy.2.2], hy.2.1⟩
    have h2 := (abs_le.1 ((hf1 (y 1) a).trans h1)).1
    linarith⟩
  have hzC : z ∈ C := ⟨hz.1, by simpa [a] using hz.2, by simpa [a] using hz.2⟩
  have hconv : Convex ℝ C := by
    intro x hx y hy p q hp hq hpq
    obtain rfl : q = 1 - p := by linarith
    obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨h4, h5, h6⟩ := hy
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left h2 hp, mul_le_mul_of_nonneg_left h5 hq]
    · nlinarith [mul_le_mul_of_nonneg_left h3 hp, mul_le_mul_of_nonneg_left h6 hq]
  have hint : (interior C).Nonempty := by
    refine ⟨![f a / 2, a], mem_interior.2 ⟨{y | 0 < y 0 ∧ y 1 - a < f a - y 0 ∧
      a - y 1 < f a - y 0}, fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩, ?_, ?_⟩⟩
    · have h1 : IsOpen {y : Fin 2 → ℝ | 0 < y 0} := isOpen_lt (by fun_prop) (by fun_prop)
      have h2 : IsOpen {y : Fin 2 → ℝ | y 1 - a < f a - y 0} := isOpen_lt (by fun_prop) (by fun_prop)
      have h3 : IsOpen {y : Fin 2 → ℝ | a - y 1 < f a - y 0} := isOpen_lt (by fun_prop) (by fun_prop)
      exact h1.inter (h2.inter h3)
    · have := hf0 a
      refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  exact (uniqueDiffWithinAt_convex hconv hint (subset_closure hzC)).mono hCR

lemma trans_mem (hper : ∀ s, ∀ k : ℤ, f (s + k * P) = f s) {x : Fin 2 → ℝ} (hx : x ∈ region f)
    (k : ℤ) : x + trans (k * P) ∈ region f := by
  simpa [region, trans, hper] using hx

lemma fderivWithin_trans (hper : ∀ s, ∀ k : ℤ, f (s + k * P) = f s) {g : (Fin 2 → ℝ) → ℝ}
    (hg : PeriodicOn (region f) P g) {x : Fin 2 → ℝ} (hx : x ∈ region f) (k : ℤ) :
    fderivWithin ℝ g (region f) (x + trans (k * P)) = fderivWithin ℝ g (region f) x := by
  have h1 : trans (k * P) +ᵥ region f = region f := by
    ext y
    rw [mem_vadd_set_iff_neg_vadd_mem]
    have := hper (y 1 + -(k * P)) k
    simp only [neg_add_cancel_right] at this
    simp [region, trans, this, add_comm]
  have h2 := fderivWithin_comp_add_right (𝕜 := ℝ) (f := g) (s := region f) (x := x) (trans (k * P))
  rw [h1] at h2
  rw [← h2]
  exact fderivWithin_congr (fun y hy => hg y hy k) (hg x hx k)

/-- **The tilt bound in dimension `1 + 1`** (Lemma 3.4 and Lemma 3.5, as used in Theorem 3.6).
The region is `0 ≤ t ≤ f x` with `f` differentiable, of period `P`, `0 < f ≤ T` and `|f'| ≤ s < 1`.
The density `ρ` is positive and periodic, continuous up to the boundary and `C²` inside. The function `τ`
is periodic, `C¹` up to the boundary and `C³` inside, constant on each of the two faces, with
`τ_u, τ_v > 0`, and solves `∂_u (ρ / τ_u) + ∂_v (ρ / τ_v) = 0` inside. Then `e ^ |m| ≤ tiltConst`, a
constant that depends only on `s`, `T` and `ln ρ`. -/
theorem region_tilt_bound {T s k₁ k₂ ω : ℝ} (hP : 0 < P) (hs : s ∈ Ico (0 : ℝ) 1)
    (hfd : Differentiable ℝ f) (hf' : ∀ a, |deriv f a| ≤ s) (hf0 : ∀ a, f a ∈ Ioc 0 T)
    (hfP : Function.Periodic f P)
    {ρ τ : (Fin 2 → ℝ) → ℝ} (hρc : ContinuousOn ρ (region f)) (hρ2 : ContDiffOn ℝ 2 ρ (openRegion f))
    (hρ0 : ∀ x ∈ region f, 0 < ρ x) (hρP : PeriodicOn (region f) P ρ)
    (hk₁ : ∀ x ∈ openRegion f, |D nullU (fun y => log (ρ y)) x| ≤ k₁ ∧
      |D nullV (fun y => log (ρ y)) x| ≤ k₁)
    (hk₂ : ∀ x ∈ openRegion f, -k₂ ≤ D nullU (D nullU fun y => log (ρ y)) x ∧
      -k₂ ≤ D nullV (D nullV fun y => log (ρ y)) x)
    (hω : ∀ x ∈ region f, ∀ y ∈ region f, ρ x ≤ exp ω * ρ y)
    (hτ1 : ContDiffOn ℝ 1 τ (region f)) (hτ3 : ContDiffOn ℝ 3 τ (openRegion f))
    (hτP : PeriodicOn (region f) P τ)
    (hτu : ∀ x ∈ region f, 0 < fderivWithin ℝ τ (region f) x nullU)
    (hτv : ∀ x ∈ region f, 0 < fderivWithin ℝ τ (region f) x nullV)
    {c₀ c₁ : ℝ} (hbot : ∀ x ∈ region f, x 0 = 0 → τ x = c₀)
    (htop : ∀ x ∈ region f, x 0 = f (x 1) → τ x = c₁)
    (heq : ∀ x ∈ openRegion f,
      D nullU (fun y => ρ y / D nullU τ y) x + D nullV (fun y => ρ y / D nullV τ y) x = 0) :
    ∀ x ∈ region f, exp |tilt (region f) τ x| ≤ tiltConst s k₁ k₂ ω T := by
  have hfc := hfd.continuous
  have hR := isClosed_region hfc
  have hO := isOpen_openRegion hfc
  have hOR := openRegion_subset (f := f)
  have hper : ∀ a, ∀ k : ℤ, f (a + k * P) = f a := fun a k => hfP.int_mul k a
  have hlip : ∀ a b, |f a - f b| ≤ |a - b| := fun a b => by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := univ) (C := s)
      (fun x _ => hfd x) (fun x _ => hf' x) convex_univ (mem_univ b) (mem_univ a)
    simp only [Real.norm_eq_abs] at h
    exact h.trans (by nlinarith [abs_nonneg (a - b), hs.2])
  have hU := uniqueDiffOn_region (fun a => (hf0 a).1) hlip
  have hRt : ∀ x ∈ region f, x 0 ∈ Icc 0 T := fun x hx => ⟨hx.1, hx.2.trans (hf0 _).2⟩
  have hRP : ∀ x ∈ region f, ∀ k : ℤ, x + trans (k * P) ∈ region f := fun x hx k =>
    trans_mem hper hx k
  set m := tilt (region f) τ with hm
  set r : (Fin 2 → ℝ) → ℝ := fun y => log (ρ y) with hr
  have hDW : ∀ x ∈ openRegion f, ∀ e, fderivWithin ℝ τ (region f) x e = D e τ x := fun x hx e => by
    rw [fderivWithin_of_mem_nhds (region_mem_nhds hfc hx), D]
  have hmO : EqOn m (fun x => log (D nullU τ x / D nullV τ x)) (openRegion f) := fun x hx => by
    simp only [hm, tilt, hDW x hx]
  have hdc := hτ1.continuousOn_fderivWithin hU le_rfl
  have hmc : ContinuousOn m (region f) := by
    refine ContinuousOn.log ?_ fun x hx => (div_pos (hτu x hx) (hτv x hx)).ne'
    exact (hdc.clm_apply continuousOn_const).div (hdc.clm_apply continuousOn_const)
      fun x hx => (hτv x hx).ne'
  have hrc : ContinuousOn r (region f) := hρc.log fun x hx => (hρ0 x hx).ne'
  have hr2 : ContDiffOn ℝ 2 r (openRegion f) := hρ2.log fun x hx => (hρ0 x (hOR hx)).ne'
  have hmP : ∀ x ∈ region f, ∀ k : ℤ, m (x + trans (k * P)) = m x := fun x hx k => by
    simp only [hm, tilt, fderivWithin_trans hper hτP hx k]
  have hrP : ∀ x ∈ region f, ∀ k : ℤ, r (x + trans (k * P)) = r x := fun x hx k => by
    simp only [hr, hρP x hx k]
  obtain ⟨hm2, hmeq⟩ := closed_tilt_equation hO hρ2 (fun x hx => hρ0 x (hOR hx)) hτ3
    (fun x hx => by rw [← hDW x hx]; exact hτu x (hOR hx))
    (fun x hx => by rw [← hDW x hx]; exact hτv x (hOR hx)) heq rfl rfl
  have hm2' : ContDiffOn ℝ 2 m (openRegion f) := hm2.congr hmO
  have hmeq' : ∀ x ∈ openRegion f,
      exp (-m x) * (D nullU (D nullU m) x - D nullU m x ^ 2 + D nullU r x * D nullU m x -
        D nullU (D nullU r) x) +
      exp (m x) * (D nullV (D nullV m) x + D nullV m x ^ 2 + D nullV r x * D nullV m x +
        D nullV (D nullV r) x) = 0 := by
    intro x hx
    have h1 : ∀ e, EqOn (D e m) (D e fun x => log (D nullU τ x / D nullV τ x)) (openRegion f) :=
      fun e y hy => D_congr hO hmO hy
    rw [D_congr hO (h1 _) hx, D_congr hO (h1 _) hx, h1 _ hx, h1 _ hx, hmO hx]
    exact hmeq x hx
  -- the boundary values
  have h1s : 0 < 1 - s := by linarith [hs.2]
  have hbd : ∀ x ∈ region f \ openRegion f, exp (m x) ≤ (1 + s) / (1 - s) ∧
      exp (-m x) ≤ (1 + s) / (1 - s) := by
    intro x hx
    have hxR := hx.1
    have hu := hτu x hxR
    have hv := hτv x hxR
    set L := fderivWithin ℝ τ (region f) x with hL
    have hd : HasFDerivWithinAt τ L (region f) x :=
      (hτ1.differentiableOn one_ne_zero x hxR).hasFDerivWithinAt
    -- a slope `b` of the boundary, `|b| ≤ s`, with `L (b, 1) = 0`
    have hb : ∃ b, |b| ≤ s ∧ L ![b, 1] = 0 := by
      have key : ∀ g : ℝ → ℝ, ∀ b, HasDerivAt g b (x 1) → g (x 1) = x 0 →
          (∀ a, ![g a, a] ∈ region f) → (∃ c, ∀ a, τ ![g a, a] = c) → L ![b, 1] = 0 := by
        intro g b hg hgx hgR hgc
        obtain ⟨c, hc⟩ := hgc
        have hx' : ![g (x 1), x 1] = x := by ext i; fin_cases i <;> simp [hgx]
        have h1 : HasDerivAt (fun a => ![g a, a]) ![b, 1] (x 1) := by
          rw [hasDerivAt_pi]
          intro i
          fin_cases i
          · simpa using hg
          · simpa using hasDerivAt_id' (x 1)
        have h2 : HasFDerivWithinAt τ L (region f) ((fun a => ![g a, a]) (x 1)) := by
          simpa only [hx'] using hd
        have h3 := h2.comp_hasDerivAt (x 1) h1 (Eventually.of_forall hgR)
        have h4 : (τ ∘ fun a => ![g a, a]) = fun _ => c := funext hc
        rw [h4] at h3
        exact h3.unique (hasDerivAt_const _ _)
      by_cases h0 : x 0 = 0
      · refine ⟨0, by simpa using hs.1, key (fun _ => 0) 0 (hasDerivAt_const _ _) h0.symm ?_ ?_⟩
        · exact fun a => ⟨by simp, by simpa using (hf0 a).1.le⟩
        · exact ⟨c₀, fun a => hbot _ ⟨by simp, by simpa using (hf0 a).1.le⟩ (by simp)⟩
      · have h1 : x 0 = f (x 1) := by
          by_contra h
          exact hx.2 ⟨lt_of_le_of_ne hxR.1 (Ne.symm h0), lt_of_le_of_ne hxR.2 h⟩
        refine ⟨deriv f (x 1), hf' _, key f _ (hfd _).hasDerivAt h1.symm ?_ ?_⟩
        · exact fun a => ⟨by simpa using (hf0 a).1.le, by simp⟩
        · exact ⟨c₁, fun a => htop _ ⟨by simpa using (hf0 a).1.le, by simp⟩ (by simp)⟩
    obtain ⟨b, hbs, hb0⟩ := hb
    have h5 : (![b, 1] : Fin 2 → ℝ) = (b - 1) • nullU + (b + 1) • nullV := by
      ext i; fin_cases i <;> simp [nullU, nullV] <;> ring
    rw [h5, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hb0
    obtain ⟨hb1, hb2⟩ := abs_le.1 hbs
    have he : exp (m x) = L nullU / L nullV := by
      rw [hm, tilt, Real.exp_log (div_pos hu hv)]
    have he' : exp (-m x) = L nullV / L nullU := by rw [Real.exp_neg, he, inv_div]
    rw [he, he', div_le_div_iff₀ hv h1s, div_le_div_iff₀ hu h1s]
    constructor <;> nlinarith
  have hωr : ∀ x ∈ region f, ∀ y ∈ region f, r x ≤ r y + ω := fun x hx y hy => by
    have := Real.log_le_log (hρ0 x hx) (hω x hx y hy)
    rw [Real.log_mul (Real.exp_pos _).ne' (hρ0 y hy).ne', Real.log_exp] at this
    simp only [hr]; linarith
  intro x hx
  have hk : 0 ≤ k₁ := by
    have : ![f 0 / 2, 0] ∈ openRegion f := by
      have := (hf0 0).1
      constructor <;> simp <;> linarith
    exact (abs_nonneg _).trans (hk₁ _ this).1
  have hpos := weighted_max_explicit hR hO hOR hP hRt hRP (e₁ := nullU) (e₂ := nullV) (by simp [nullU])
    (by simp [nullV]) hrc hr2 hrP hmc hm2' hmP hmeq' hk (fun x hx => (hk₁ x hx).2)
    (fun x hx => (hk₂ x hx).1) hωr hs (fun x hx => (hbd x hx).1) x hx
  have hnD : ∀ e, D e (fun y => -m y) = fun y => -D e m y := fun e => funext fun y => D_neg
  have hneg := weighted_max_explicit hR hO hOR hP hRt hRP (e₁ := nullV) (e₂ := nullU) (by simp [nullV])
    (by simp [nullU]) hrc hr2 hrP hmc.neg hm2'.neg (m := fun y => -m y)
    (fun x hx k => by rw [hmP x hx k])
    (fun x hx => by
      simp only [hnD, neg_neg, D_neg]
      linear_combination -hmeq' x hx) hk (fun x hx => (hk₁ x hx).1)
    (fun x hx => (hk₂ x hx).2) hωr hs (fun x hx => (hbd x hx).2) x hx
  rcases abs_choice (m x) with h | h <;> rw [h]
  · exact hpos
  · exact hneg

end Region

/-! ## The slab of `Duality.lean` -/

section Slab

/-- The weak equation of `IsTemporalSolution` holds pointwise in the open slab when the current is
of class `C²` there. (The converse is `weak_of_classical`.) -/
theorem classical_of_weak {d : ℕ} {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hρ : IsDensity ρ)
    (hu : IsTemporalSolution ρ u)
    (hX2 : ContDiffOn ℝ 2 (current ρ u) {x : Fin (d + 1) → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}) :
    ∀ x : Fin (d + 1) → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 →
      ∑ i, fderiv ℝ (current ρ u) x (Pi.single i 1) i = 0 := by
  set O : Set (Fin (d + 1) → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1} with hO
  have hOo : IsOpen O := isOpen_openSlab
  let X := current ρ u
  have hXc : ContinuousOn X (slab d) := continuousOn_current hρ.continuousOn hu.smooth hu.timelike
  set h : (Fin (d + 1) → ℝ) → ℝ := fun x => ∑ i, fderiv ℝ X x (Pi.single i 1) i with hh
  have hh1 : ContDiffOn ℝ 1 h O := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ X) O := hX2.fderiv_of_isOpen hOo (by norm_num)
    refine ContDiffOn.sum fun i _ => ?_
    have h2 : ContDiffOn ℝ 1 (fun x => fderiv ℝ X x (Pi.single i 1)) O :=
      h1.clm_apply contDiffOn_const
    exact contDiffOn_pi.1 h2 i
  have hXP : ∀ x ∈ slab d, ∀ k : Fin d → ℤ, X (x + shift k) = X x := fun x hx k => by
    simp only [X, current, hρ.periodic _ hx, grad_periodic hu.periodic hx]
  have hOs : ∀ x ∈ O, ∀ k : Fin d → ℤ, x + shift k ∈ O := fun x hx k => by
    simpa [hO, shift] using hx
  have hhP : ∀ x ∈ O, ∀ k : Fin d → ℤ, h (x + shift k) = h x := by
    intro x hx k
    have h1 : fderiv ℝ X (x + shift k) = fderiv ℝ X x := by
      rw [← fderiv_comp_add_right]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hOo.mem_nhds hx] with y hy
      exact hXP y ⟨hy.1.le, hy.2.le⟩ k
    simp only [hh, h1]
  -- it is enough to treat the points of the box
  suffices hbox : ∀ x ∈ box d, x ∈ O → h x = 0 by
    intro x hx
    obtain ⟨k, hk⟩ := exists_shift_mem_box (x := x) ⟨hx.1.le, hx.2.le⟩
    have := hbox _ hk (hOs x hx k)
    rwa [hhP x hx k] at this
  intro z hzb hzO
  -- a cut-off in time
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) (z 0) hzO
  let θ : ContDiffBump (z 0) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hθs : tsupport θ ⊆ Ioo 0 1 := by
    rw [θ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by simp only [θ]; linarith)).trans hball
  set φ : (Fin (d + 1) → ℝ) → ℝ := fun x => θ (x 0) * h x with hφd
  have hφ0' : ∀ x : Fin (d + 1) → ℝ, x 0 ∉ Ioo (0 : ℝ) 1 → φ x = 0 := fun x hx => by
    have : θ (x 0) = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hθs h')
    simp [hφd, this]
  have hφ : ContDiff ℝ 1 φ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · have h1 : ContDiff ℝ 1 fun x : Fin (d + 1) → ℝ => θ (x 0) :=
        θ.contDiff.comp (by fun_prop : ContDiff ℝ 1 fun x : Fin (d + 1) → ℝ => x 0)
      exact h1.contDiffAt.mul (hh1.contDiffAt (hOo.mem_nhds hx))
    · have h1 : IsOpen {x : Fin (d + 1) → ℝ | x 0 ∉ tsupport θ} :=
        (isClosed_tsupport θ).isOpen_compl.preimage
          (by fun_prop : Continuous fun x : Fin (d + 1) → ℝ => x 0)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h1.mem_nhds (fun h' => hx (hθs h'))] with y hy
      simp [hφd, image_eq_zero_of_notMem_tsupport hy]
  have hφp : Periodic φ := fun x hx k => by
    by_cases hxO : x ∈ O
    · have : (x + shift k) 0 = x 0 := by simp [shift]
      simp only [hφd, this, hhP x hxO k]
    · rw [hφ0' x hxO, hφ0' _ (by simpa [hO, shift] using hxO)]
  have hφ0 : ∀ x : Fin (d + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0 := fun x hx => by
    refine hφ0' x ?_
    rcases hx with hx | hx <;> simp [hx]
  have hweak := hu.weak_eq φ hφ.contDiffOn hφp hφ0
  -- the divergence theorem for `φ X`
  let f' : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) := fun x =>
    φ x • fderiv ℝ X x + (fderiv ℝ φ x).smulRight (X x)
  have hsum : ∀ x : Fin (d + 1) → ℝ,
      ∑ i, f' x (Pi.single i 1) i = φ x * h x + fderiv ℝ φ x (X x) := by
    intro x
    have h1 : ∑ i, f' x (Pi.single i 1) i = φ x * h x +
        ∑ i, fderiv ℝ φ x (Pi.single i 1) * X x i := by
      rw [hh, Finset.mul_sum, ← Finset.sum_add_distrib]
      rfl
    rw [h1]
    congr 1
    conv_rhs => rw [← Finset.univ_sum_single (X x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (X x i) : Fin (d + 1) → ℝ) = X x i • Pi.single i (1 : ℝ) by
      rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]
  have hφh : Continuous fun x => φ x * h x := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ O
    · exact hφ.continuous.continuousAt.mul (hh1.continuousOn.continuousAt (hOo.mem_nhds hx))
    · have h1 : IsOpen {x : Fin (d + 1) → ℝ | x 0 ∉ tsupport θ} :=
        (isClosed_tsupport θ).isOpen_compl.preimage
          (by fun_prop : Continuous fun x : Fin (d + 1) → ℝ => x 0)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [h1.mem_nhds (fun h' => hx (hθs h'))] with y hy
      simp [hφd, image_eq_zero_of_notMem_tsupport hy]
  have hi1 : IntegrableOn (fun x => φ x * h x) (box d) :=
    hφh.continuousOn.integrableOn_compact isCompact_box
  have hi2 : IntegrableOn (fun x => fderiv ℝ φ x (X x)) (box d) :=
    (((hφ.continuous_fderiv one_ne_zero).continuousOn.clm_apply hXc).mono
      box_subset_slab).integrableOn_compact isCompact_box
  have key := integral_divergence_of_hasFDerivAt_off_countable (0 : Fin (d + 1) → ℝ) 1 zero_le_one
    (fun x => φ x • X x) f' ∅ countable_empty
    ((hφ.continuous.continuousOn.smul hXc).mono box_subset_slab) (by
      intro x hx
      have hx0 : x ∈ O := hx.1 0 (mem_univ _)
      exact (hφ.differentiable one_ne_zero x).hasFDerivAt.smul
        ((hX2.contDiffAt (hOo.mem_nhds hx0)).differentiableAt (by norm_num)).hasFDerivAt)
    (by simp only [hsum]; exact hi1.add hi2)
  have hdiv0 : ∫ x in Icc (0 : Fin (d + 1) → ℝ) 1, ∑ i, f' x (Pi.single i 1) i = 0 := by
    rw [key]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine sub_eq_zero.2 (setIntegral_congr_fun measurableSet_Icc fun x hx => ?_)
    revert x
    refine Fin.cases ?_ (fun j => ?_) i
    · intro x _
      have e0 := hφ0 (Fin.insertNth 0 ((0 : Fin (d + 1) → ℝ) 0) x) (Or.inl (by simp))
      have e1 := hφ0 (Fin.insertNth 0 ((1 : Fin (d + 1) → ℝ) 0) x) (Or.inr (by simp))
      simp only [e0, e1, zero_smul]
    · intro x hx
      have hz : (Fin.insertNth j.succ ((0 : Fin (d + 1) → ℝ) j.succ) x : Fin (d + 1) → ℝ) ∈
          slab d := by
        have h3 : j.succ.succAbove (⟨0, j.pos⟩ : Fin d) = 0 := by
          ext; simp [Fin.succAbove, Fin.lt_def]
        have h4 : (Fin.insertNth j.succ ((0 : Fin (d + 1) → ℝ) j.succ) x : Fin (d + 1) → ℝ) 0 =
            x ⟨0, j.pos⟩ := by
          conv_lhs => rw [← h3]
          exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) _ _ _ _
        change (_ : ℝ) ∈ Icc (0 : ℝ) 1
        rw [h4]
        exact ⟨hx.1 _, hx.2 _⟩
      have h5 : (Fin.insertNth j.succ ((1 : Fin (d + 1) → ℝ) j.succ) x : Fin (d + 1) → ℝ) =
          Fin.insertNth j.succ ((0 : Fin (d + 1) → ℝ) j.succ) x + shift (Pi.single j 1) := by
        funext i
        refine Fin.succAboveCases j.succ ?_ (fun k => ?_) i
        · simp [shift]
        · have h7 : shift (Pi.single j (1 : ℤ)) (j.succ.succAbove k) = 0 := by
            have hne : j.succ.succAbove k ≠ j.succ := Fin.succAbove_ne _ _
            generalize j.succ.succAbove k = l at hne
            revert hne
            refine Fin.cases (fun _ => by simp [shift]) (fun m hm => ?_) l
            have : m ≠ j := fun h => hm (by rw [h])
            simp [shift, this]
          rw [Pi.add_apply, h7]
          simp
      simp only [h5, hφp _ hz, hXP _ hz]
  have hint : ∫ x in box d, φ x * h x = 0 := by
    have h1 : ∫ x in box d, (φ x * h x + fderiv ℝ φ x (X x)) = 0 := by
      rw [← hdiv0]; exact setIntegral_congr_fun measurableSet_Icc fun x _ => (hsum x).symm
    rw [integral_add hi1 hi2] at h1
    have h2 : ∫ x in box d, fderiv ℝ φ x (X x) = 0 := by
      rw [← hweak]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      simp only [X, ((hφ.differentiable one_ne_zero x).fderivWithin
        (uniqueDiffOn_slab x (box_subset_slab hx)))]
    linarith
  have hnn : ∀ x, 0 ≤ φ x * h x := fun x => by
    simp only [hφd, mul_assoc]
    exact mul_nonneg θ.nonneg (mul_self_nonneg _)
  have h0 := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn) hi1).1 hint
  have hcl : EqOn (fun x => φ x * h x) (fun _ => 0) (box d) := by
    refine Measure.eqOn_of_ae_eq (μ := volume) h0 hφh.continuousOn continuousOn_const ?_
    have hc : closure (interior (box d)) = box d := by
      have hcv : Convex ℝ (box d) := convex_Icc _ _
      suffices hne : (interior (box d)).Nonempty by
        rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne,
          isCompact_box.isClosed.closure_eq]
      refine ⟨fun _ => 1 / 2, ?_⟩
      rw [mem_interior]
      refine ⟨univ.pi fun _ => Ioo 0 1, fun x hx => ⟨fun i => (hx i trivial).1.le,
        fun i => (hx i trivial).2.le⟩, isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo, ?_⟩
      intro i _; constructor <;> norm_num
    rw [hc]
  have h2 := hcl hzb
  simp only [hφd] at h2
  have h3 : θ (z 0) = 1 := θ.one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, dist_self]; exact θ.rIn_pos.le)
  rw [h3, one_mul] at h2
  exact mul_self_eq_zero.1 h2

lemma region_one : region (fun _ => 1) = slab 1 := by
  ext x; simp [region, slab]

lemma openRegion_one : openRegion (fun _ => 1) = {x : Fin 2 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} := by
  ext x; simp [openRegion]

lemma periodicOn_of_periodic {g : (Fin 2 → ℝ) → ℝ} (hg : Periodic (d := 1) g) :
    PeriodicOn (slab 1) 1 g := fun x hx k => by
  have : shift (d := 1) (fun _ => k) = trans (k * 1) := by
    ext i; fin_cases i <;> simp [shift, trans]
  rw [← this]; exact hg x hx _

/-- The null derivatives in terms of the components of `grad`. -/
lemma fderivWithin_null (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    fderivWithin ℝ u (slab 1) x nullU = ((grad (d := 1) u x).1 - (grad (d := 1) u x).2 0) / 2 ∧
    fderivWithin ℝ u (slab 1) x nullV = ((grad (d := 1) u x).1 + (grad (d := 1) u x).2 0) / 2 := by
  constructor <;> rw [fderivWithin_eq_pair (d := 1)] <;>
    simp [pair, split, nullU, nullV, PiLp.inner_apply] <;> ring

lemma norm_space (w : EuclideanSpace ℝ (Fin 1)) : ‖w‖ = |w 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- For a timelike differential, both null derivatives are positive. -/
lemma null_pos {u : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (h : Timelike (grad (d := 1) u x)) :
    0 < fderivWithin ℝ u (slab 1) x nullU ∧ 0 < fderivWithin ℝ u (slab 1) x nullV := by
  rw [(fderivWithin_null u x).1, (fderivWithin_null u x).2]
  have := abs_lt.1 (by simpa [Timelike, norm_space] using h)
  constructor <;> linarith [this.1, this.2]

/-- The Euler-Lagrange equation in null coordinates, from the equation of `IsTemporalSolution`. -/
theorem null_equation {ρ u : (Fin 2 → ℝ) → ℝ} (hρ : IsDensity (d := 1) ρ)
    (hu : IsTemporalSolution (d := 1) ρ u)
    (hρ2 : ContDiffOn ℝ 2 ρ {x : Fin 2 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1})
    (hu3 : ContDiffOn ℝ 3 u {x : Fin 2 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}) :
    ∀ x : Fin 2 → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 →
      D nullU (fun y => ρ y / D nullU u y) x + D nullV (fun y => ρ y / D nullV u y) x = 0 := by
  set O : Set (Fin 2 → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1} with hO
  have hOo : IsOpen O := isOpen_openSlab (d := 1)
  have hs : ∀ x ∈ O, x ∈ slab 1 := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hDW : ∀ x ∈ O, ∀ e, fderivWithin ℝ u (slab 1) x e = D e u x := fun x hx e => by
    rw [fderivWithin_of_mem_nhds (slab_mem_nhds hx), D]
  have hp : ∀ x ∈ O, 0 < D nullU u x ∧ 0 < D nullV u x := fun x hx => by
    rw [← hDW x hx, ← hDW x hx]; exact null_pos (hu.timelike x (hs x hx))
  set G₁ : (Fin 2 → ℝ) → ℝ := fun y => ρ y / D nullU u y with hG₁
  set G₂ : (Fin 2 → ℝ) → ℝ := fun y => ρ y / D nullV u y with hG₂
  have c1 : ContDiffOn ℝ 2 G₁ O :=
    hρ2.div (contDiffOn_D (n := 2) hOo hu3 nullU) fun x hx => (hp x hx).1.ne'
  have c2 : ContDiffOn ℝ 2 G₂ O :=
    hρ2.div (contDiffOn_D (n := 2) hOo hu3 nullV) fun x hx => (hp x hx).2.ne'
  let Z : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![(G₁ x + G₂ x) / 4, (G₂ x - G₁ x) / 4]
  have hXZ : EqOn (current (d := 1) ρ u) Z O := by
    intro x hx
    obtain ⟨h1, h2⟩ := hp x hx
    have h3 := (fderivWithin_null u x).1
    have h4 := (fderivWithin_null u x).2
    rw [hDW x hx] at h3 h4
    have h5 : q (grad (d := 1) u x) = 4 * (D nullU u x * D nullV u x) := by
      rw [h3, h4, q, norm_space, sq_abs]; ring
    have h6 : (grad (d := 1) u x).1 = D nullU u x + D nullV u x := by rw [h3, h4]; ring
    have h7 : (grad (d := 1) u x).2 0 = D nullV u x - D nullU u x := by rw [h3, h4]; ring
    ext i
    fin_cases i
    · simp only [current, A, sharp, unsplit, h5, h6, Z, hG₁, hG₂, Pi.smul_apply, smul_eq_mul,
        Prod.smul_mk]
      simp
      field_simp
      ring
    · simp only [current, A, sharp, unsplit, h5, Z, hG₁, hG₂, Pi.smul_apply, smul_eq_mul,
        Prod.smul_mk]
      simp [h7]
      field_simp
      ring
  have cZ : ContDiffOn ℝ 2 Z O := by
    refine contDiffOn_pi.2 fun i => ?_
    fin_cases i
    · exact (c1.add c2).div_const 4
    · exact (c2.sub c1).div_const 4
  intro x hx
  have h := classical_of_weak hρ hu (cZ.congr hXZ) x hx
  rw [(hXZ.eventuallyEq_of_mem (hOo.mem_nhds hx)).fderiv_eq] at h
  have d1 : HasFDerivAt G₁ _ x :=
    ((c1.contDiffAt (hOo.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have d2 : HasFDerivAt G₂ _ x :=
    ((c2.contDiffAt (hOo.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hZ : HasFDerivAt Z (ContinuousLinearMap.pi ![(4 : ℝ)⁻¹ • (fderiv ℝ G₁ x + fderiv ℝ G₂ x),
      (4 : ℝ)⁻¹ • (fderiv ℝ G₂ x - fderiv ℝ G₁ x)]) x := by
    refine hasFDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact ((d1.add d2).const_smul (4 : ℝ)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp; ring)
    · exact ((d2.sub d1).const_smul (4 : ℝ)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp; ring)
  rw [hZ.fderiv, Fin.sum_univ_two] at h
  have eU : nullU = (1 / 2 : ℝ) • Pi.single 0 1 - (1 / 2 : ℝ) • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [nullU]
  have eV : nullV = (1 / 2 : ℝ) • Pi.single 0 1 + (1 / 2 : ℝ) • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [nullV]
  have hD : D nullU G₁ x + D nullV G₂ x = 2 * (4⁻¹ * (fderiv ℝ G₁ x (Pi.single 0 1) +
      fderiv ℝ G₂ x (Pi.single 0 1)) + 4⁻¹ * (fderiv ℝ G₂ x (Pi.single 1 1) -
      fderiv ℝ G₁ x (Pi.single 1 1))) := by
    rw [D, D, eU, eV]; simp only [map_sub, map_add, map_smul, smul_eq_mul]; ring
  rw [hD]
  simp at h
  linear_combination 2 * h

/-- **The a priori tilt bound for the entropic time of the slab `[0, 1] × ℝ / ℤ`.**
Let `u` be a temporal solution for the density `ρ`: by `slab_calibration` it is the unique maximizer
of `∫ F(dσ) ρ`. Assume that `ρ` is `C²` and `u` is `C³` in the open slab. Let `|∂_u ln ρ|, |∂_v ln ρ| ≤ k₁`
and `∂_u² ln ρ, ∂_v² ln ρ ≥ -k₂` in the open slab, and `ρ x ≤ e^ω ρ y` for all `x`, `y`. With
`Λ = 2 e^ω max (1, 2 √(k₂ / (k₁ + 1)) e^(k₁ + 1))`, the tilt `m = ln (u_u / u_v)` satisfies
`e^|m| ≤ Λ`, that is `|∂_x u| ≤ (Λ - 1) / (Λ + 1) · ∂_t u`, up to the faces. -/
theorem slab_tilt_bound {ρ u : (Fin 2 → ℝ) → ℝ} (hρ : IsDensity (d := 1) ρ)
    (hu : IsTemporalSolution (d := 1) ρ u)
    (hρ2 : ContDiffOn ℝ 2 ρ {x : Fin 2 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1})
    (hu3 : ContDiffOn ℝ 3 u {x : Fin 2 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1})
    {k₁ k₂ ω : ℝ}
    (hk₁ : ∀ x : Fin 2 → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 → |D nullU (fun y => log (ρ y)) x| ≤ k₁ ∧
      |D nullV (fun y => log (ρ y)) x| ≤ k₁)
    (hk₂ : ∀ x : Fin 2 → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 →
      -k₂ ≤ D nullU (D nullU fun y => log (ρ y)) x ∧ -k₂ ≤ D nullV (D nullV fun y => log (ρ y)) x)
    (hω : ∀ x ∈ slab 1, ∀ y ∈ slab 1, ρ x ≤ exp ω * ρ y) :
    1 < tiltConst 0 k₁ k₂ ω 1 ∧ ∀ x ∈ slab 1,
      exp |tilt (slab 1) u x| ≤ tiltConst 0 k₁ k₂ ω 1 ∧
      ‖(grad (d := 1) u x).2‖ ≤
        (tiltConst 0 k₁ k₂ ω 1 - 1) / (tiltConst 0 k₁ k₂ ω 1 + 1) * (grad (d := 1) u x).1 := by
  have h1 : 1 < tiltConst 0 k₁ k₂ ω 1 := by
    have h0 : (0 : Fin 2 → ℝ) ∈ slab 1 := by simp [slab]
    have h2 : 1 ≤ exp ω := by
      have := hω 0 h0 0 h0
      have h3 := hρ.pos 0 h0
      by_contra! h
      nlinarith
    have h3 : (1 : ℝ) ≤ max ((1 + 0) / (1 - 0)) (2 * √(k₂ / (k₁ + 1)) * exp ((k₁ + 1) * 1)) :=
      le_trans (by norm_num) (le_max_left _ _)
    rw [tiltConst]
    nlinarith
  refine ⟨h1, fun x hx => ?_⟩
  have hb : exp |tilt (slab 1) u x| ≤ tiltConst 0 k₁ k₂ ω 1 := by
    have := region_tilt_bound (f := fun _ => 1) (P := 1) (T := 1) (s := 0) (k₁ := k₁) (k₂ := k₂)
      (ω := ω) (ρ := ρ) (τ := u) (c₀ := 0) (c₁ := 1) one_pos ⟨le_rfl, one_pos⟩
      (differentiable_const _) (by simp) (by simp) (fun _ => rfl)
    rw [region_one, openRegion_one] at this
    exact this hρ.continuousOn hρ2 hρ.pos (periodicOn_of_periodic hρ.periodic) hk₁ hk₂ hω hu.smooth
      hu3 (periodicOn_of_periodic hu.periodic) (fun x hx => (null_pos (hu.timelike x hx)).1)
      (fun x hx => (null_pos (hu.timelike x hx)).2) (fun x _ h => hu.bottom x h)
      (fun x _ h => hu.top x h) (null_equation hρ hu hρ2 hu3) x hx
  refine ⟨hb, ?_⟩
  obtain ⟨p1, p2⟩ := null_pos (hu.timelike x hx)
  have e1 := (Real.exp_le_exp.2 (le_abs_self (tilt (slab 1) u x))).trans hb
  have e2 := (Real.exp_le_exp.2 (neg_le_abs (tilt (slab 1) u x))).trans hb
  rw [Real.exp_neg] at e2
  rw [tilt, Real.exp_log (div_pos p1 p2)] at e1 e2
  rw [inv_div, div_le_iff₀ p1] at e2
  rw [div_le_iff₀ p2] at e1
  rw [(fderivWithin_null u x).1, (fderivWithin_null u x).2] at e1 e2
  rw [norm_space, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  rcases abs_choice ((grad (d := 1) u x).2 0) with h | h <;> rw [h] <;> linarith

/-- **The tilt bound for a maximizer.** The same bound, with the variational characterization of the
entropic time in place of the equation. Let `u` be of class `C¹` up to the faces and `C³` inside, with
future timelike differential, equal to `0` and `1` on the faces. If `u` maximizes `∫ F(dσ) ρ` among the
competitors of `Duality.lean`, then it is the only maximizer among the
`C¹` competitors, and the angle of `du` is bounded by the
constant of `slab_tilt_bound`, which depends only on `ρ`. -/
theorem maximizer_tilt_bound {ρ u : (Fin 2 → ℝ) → ℝ} (hρ : IsDensity (d := 1) ρ)
    (hu1 : ContDiffOn ℝ 1 u (slab 1)) (huP : Periodic (d := 1) u)
    (hut : ∀ x ∈ slab 1, Timelike (grad (d := 1) u x))
    (hu0 : ∀ x : Fin 2 → ℝ, x 0 = 0 → u x = 0) (hu1' : ∀ x : Fin 2 → ℝ, x 0 = 1 → u x = 1)
    (hmax : ∀ σ, IsCompetitor (d := 1) σ →
      entropy (mass (d := 1) ρ) (grad (d := 1) σ) ≤ entropy (mass (d := 1) ρ) (grad (d := 1) u))
    (hρ2 : ContDiffOn ℝ 2 ρ {x : Fin 2 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1})
    (hu3 : ContDiffOn ℝ 3 u {x : Fin 2 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1})
    {k₁ k₂ ω : ℝ}
    (hk₁ : ∀ x : Fin 2 → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 → |D nullU (fun y => log (ρ y)) x| ≤ k₁ ∧
      |D nullV (fun y => log (ρ y)) x| ≤ k₁)
    (hk₂ : ∀ x : Fin 2 → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 →
      -k₂ ≤ D nullU (D nullU fun y => log (ρ y)) x ∧ -k₂ ≤ D nullV (D nullV fun y => log (ρ y)) x)
    (hω : ∀ x ∈ slab 1, ∀ y ∈ slab 1, ρ x ≤ exp ω * ρ y) :
    (∀ σ, IsCompetitor (d := 1) σ → entropy (mass (d := 1) ρ) (grad (d := 1) σ) =
      entropy (mass (d := 1) ρ) (grad (d := 1) u) → EqOn σ u (slab 1)) ∧
    1 < tiltConst 0 k₁ k₂ ω 1 ∧ ∀ x ∈ slab 1, ‖(grad (d := 1) u x).2‖ ≤
        (tiltConst 0 k₁ k₂ ω 1 - 1) / (tiltConst 0 k₁ k₂ ω 1 + 1) * (grad (d := 1) u x).1 := by
  have hu : IsTemporalSolution (d := 1) ρ u := ⟨hu1, huP, hut, hu0, hu1',
    (maximizer_iff_weak_equation hρ hu1 huP hut hu0 hu1').1 hmax⟩
  obtain ⟨h1, h2⟩ := slab_tilt_bound hρ hu hρ2 hu3 hk₁ hk₂ hω
  exact ⟨fun σ hσ h => (((slab_calibration hρ hu).2.2 σ hσ).2.2).1 h, h1, fun x hx => (h2 x hx).2⟩

/-- A continuous periodic function on the slab is bounded. -/
lemma exists_abs_le {g : (Fin 2 → ℝ) → ℝ} (hg : ContinuousOn g (slab 1)) (hP : Periodic (d := 1) g) :
    ∃ C, ∀ x ∈ slab 1, |g x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_box (d := 1)).exists_bound_of_continuousOn (hg.mono box_subset_slab)
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := exists_shift_mem_box (d := 1) hx
  rw [← hP x hx k]
  exact hC _ hk

/-- **The tilt bound without constants.** For a density of class `C²` up to the faces there is
`κ < 1` such that every temporal solution `u` (of class `C³` inside) has `|∂_x u| ≤ κ ∂_t u` on the
closed slab. For one density this also follows from compactness; the content is `slab_tilt_bound`, and the
uniform version over densities is `uniform_over_densities` in `TiltUniform.lean`. -/
theorem exists_uniform_angle_bound {ρ : (Fin 2 → ℝ) → ℝ} (hρ : IsDensity (d := 1) ρ)
    (hρ2 : ContDiffOn ℝ 2 ρ (slab 1)) :
    ∃ κ ∈ Ico (0 : ℝ) 1, ∀ u : (Fin 2 → ℝ) → ℝ, IsTemporalSolution (d := 1) ρ u →
      ContDiffOn ℝ 3 u {x : Fin 2 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} →
      ∀ x ∈ slab 1, ‖(grad (d := 1) u x).2‖ ≤ κ * (grad (d := 1) u x).1 := by
  set O : Set (Fin 2 → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1} with hO
  have hOo : IsOpen O := isOpen_openSlab (d := 1)
  have hs : ∀ x ∈ O, x ∈ slab 1 := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hU : UniqueDiffOn ℝ (slab 1) := uniqueDiffOn_slab
  have hW : ∀ (g : (Fin 2 → ℝ) → ℝ), ∀ x ∈ O, ∀ e, D e g x = fderivWithin ℝ g (slab 1) x e :=
    fun g x hx e => by rw [fderivWithin_of_mem_nhds (slab_mem_nhds hx), D]
  set r : (Fin 2 → ℝ) → ℝ := fun y => log (ρ y) with hr
  have cr : ContDiffOn ℝ 2 r (slab 1) := hρ2.log fun x hx => (hρ.pos x hx).ne'
  have pr : Periodic (d := 1) r := fun x hx k => by simp only [hr, hρ.periodic x hx k]
  have h1 : ∀ e, ContDiffOn ℝ 1 (fun x => fderivWithin ℝ r (slab 1) x e) (slab 1) := fun e =>
    (cr.fderivWithin hU (by norm_num)).clm_apply contDiffOn_const
  have p1 : ∀ e, Periodic (d := 1) (fun x => fderivWithin ℝ r (slab 1) x e) := fun e x hx k => by
    simp only [fderivWithin_periodic pr hx k]
  have h2 : ∀ e, ContinuousOn (fun x => fderivWithin ℝ (fun x => fderivWithin ℝ r (slab 1) x e)
      (slab 1) x e) (slab 1) := fun e =>
    ((h1 e).continuousOn_fderivWithin hU le_rfl).clm_apply continuousOn_const
  have p2 : ∀ e, Periodic (d := 1) (fun x => fderivWithin ℝ (fun x => fderivWithin ℝ r (slab 1) x e)
      (slab 1) x e) := fun e x hx k => by
    simp only [fderivWithin_periodic (p1 e) hx k]
  obtain ⟨C₀, hC₀⟩ := exists_abs_le cr.continuousOn pr
  obtain ⟨C₁, hC₁⟩ := exists_abs_le (h1 nullU).continuousOn (p1 nullU)
  obtain ⟨C₂, hC₂⟩ := exists_abs_le (h1 nullV).continuousOn (p1 nullV)
  obtain ⟨C₃, hC₃⟩ := exists_abs_le (h2 nullU) (p2 nullU)
  obtain ⟨C₄, hC₄⟩ := exists_abs_le (h2 nullV) (p2 nullV)
  have hDD : ∀ e, ∀ x ∈ O, D e (D e r) x =
      fderivWithin ℝ (fun x => fderivWithin ℝ r (slab 1) x e) (slab 1) x e := fun e x hx => by
    rw [D_congr hOo (fun y hy => hW r y hy e) hx, hW _ x hx]
  have key := fun u hu hu3 => slab_tilt_bound (ρ := ρ) (u := u) (k₁ := max C₁ C₂) (k₂ := max C₃ C₄)
    (ω := 2 * C₀) hρ hu (hρ2.mono hs) hu3
    (fun x hx => ⟨by rw [hW r x hx]; exact (hC₁ x (hs x hx)).trans (le_max_left _ _),
      by rw [hW r x hx]; exact (hC₂ x (hs x hx)).trans (le_max_right _ _)⟩)
    (fun x hx => ⟨by
        rw [hDD _ x hx]
        linarith [(abs_le.1 (hC₃ x (hs x hx))).1, le_max_left C₃ C₄], by
        rw [hDD _ x hx]
        linarith [(abs_le.1 (hC₄ x (hs x hx))).1, le_max_right C₃ C₄]⟩)
    (fun x hx y hy => by
      rw [← Real.log_le_log_iff (hρ.pos x hx) (mul_pos (Real.exp_pos _) (hρ.pos y hy)),
        Real.log_mul (Real.exp_pos _).ne' (hρ.pos y hy).ne', Real.log_exp]
      have := (abs_le.1 (hC₀ x hx)).2
      have := (abs_le.1 (hC₀ y hy)).1
      simp only [hr] at *
      linarith)
  set Λ := tiltConst 0 (max C₁ C₂) (max C₃ C₄) (2 * C₀) 1
  by_cases hΛ : 1 < Λ
  · refine ⟨(Λ - 1) / (Λ + 1), ⟨div_nonneg (by linarith) (by linarith), ?_⟩,
      fun u hu hu3 x hx => ((key u hu hu3).2 x hx).2⟩
    rw [div_lt_one (by linarith)]; linarith
  · exact ⟨0, ⟨le_rfl, one_pos⟩, fun u hu hu3 => absurd (key u hu hu3).1 hΛ⟩

end Slab
end EntropicTime.Tilt
