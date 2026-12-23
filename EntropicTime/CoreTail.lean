module

public import EntropicTime.Profile

/-! The discontinuous local solution in dimension `D ≥ 5`. -/

@[expose] public section

open Real MeasureTheory Set Filter Topology Finset
open scoped ContDiff

namespace Oscillating

/-- Minkowski space of dimension `k + 2` in light-cone coordinates `(u, v, z)`, with the metric
`2 du dv - |dz|²`. -/
abbrev Pt (k : ℕ) : Type := ℝ × ℝ × EuclideanSpace ℝ (Fin k)

variable {k : ℕ}

/-- The three kinds of coordinate directions. -/
def eU : Pt k := (1, 0, 0)
def eV : Pt k := (0, 1, 0)
noncomputable def eZ (i : Fin k) : Pt k := (0, 0, EuclideanSpace.single i 1)

/-- The quadratic form `q(df) = 2 ∂ᵤf ∂ᵥf - |∂_z f|²` of the inverse metric on the gradient. -/
noncomputable def q (f : Pt k → ℝ) (x : Pt k) : ℝ :=
  2 * lineDeriv ℝ f x eU * lineDeriv ℝ f x eV - ∑ i, lineDeriv ℝ f x (eZ i) ^ 2

/-- The divergence of `G (df)♯`, where `(df)♯ = (∂ᵥf, ∂ᵤf, -∂_z f)`. -/
noncomputable def divFlux (G f : Pt k → ℝ) (x : Pt k) : ℝ :=
  lineDeriv ℝ (fun y => G y * lineDeriv ℝ f y eV) x eU +
    lineDeriv ℝ (fun y => G y * lineDeriv ℝ f y eU) x eV -
    ∑ i, lineDeriv ℝ (fun y => G y * lineDeriv ℝ f y (eZ i)) x (eZ i)

/-- The region `v > 0`, `z ≠ 0`. -/
def Reg (k : ℕ) : Set (Pt k) := {x | 0 < x.2.1 ∧ x.2.2 ≠ 0}

/-- `s = |z|²`, the phase and the two functions. -/
noncomputable def sq (x : Pt k) : ℝ := ‖x.2.2‖ ^ 2
noncomputable def phase (V : ℝ) (x : Pt k) : ℝ := log (sq x) / 2 - V * log x.2.1
noncomputable def fsol (b : ℝ → ℝ) (V : ℝ) (x : Pt k) : ℝ := x.1 - sq x / x.2.1 * b (phase V x)
noncomputable def Gsol (H : ℝ → ℝ) (V : ℝ) (x : Pt k) : ℝ := x.2.1 ^ 2 / sq x * H (phase V x)

lemma sq_eq_sum (x : Pt k) : sq x = ∑ i, x.2.2 i ^ 2 := by
  rw [sq, EuclideanSpace.norm_sq_eq]; simp

lemma sq_pos {x : Pt k} (hx : x ∈ Reg k) : 0 < sq x := by
  have := norm_pos_iff.2 hx.2
  unfold sq; positivity

lemma isOpen_Reg : IsOpen (Reg k) := by
  have h1 : Continuous fun x : Pt k => x.2.1 := by fun_prop
  have h2 : Continuous fun x : Pt k => x.2.2 := by fun_prop
  exact (isOpen_lt (continuous_const (y := (0 : ℝ))) h1).inter
    (isOpen_ne_fun h2 (continuous_const (y := (0 : EuclideanSpace ℝ (Fin k)))))

lemma line_mem {x : Pt k} (hx : x ∈ Reg k) (e : Pt k) : ∀ᶠ t : ℝ in 𝓝 0, x + t • e ∈ Reg k := by
  have h : Continuous fun t : ℝ => x + t • e := by fun_prop
  refine h.continuousAt.eventually (isOpen_Reg.mem_nhds ?_)
  simpa using hx

lemma lineDeriv_congr_Reg {F F' : Pt k → ℝ} (h : ∀ y ∈ Reg k, F y = F' y) {x : Pt k}
    (hx : x ∈ Reg k) (e : Pt k) : lineDeriv ℝ F x e = lineDeriv ℝ F' x e :=
  Filter.EventuallyEq.deriv_eq ((line_mem hx e).mono fun _ ht => h _ ht)

/-- `|z|²` along the line of direction `zᵢ`. -/
lemma sq_line (x : Pt k) (i : Fin k) (t : ℝ) :
    sq (x + t • eZ i) = sq x + 2 * t * x.2.2 i + t ^ 2 := by
  have e : (x + t • eZ i).2.2 = x.2.2 + t • EuclideanSpace.single i (1 : ℝ) := rfl
  rw [sq, e, norm_add_sq_real, norm_smul, inner_smul_right, EuclideanSpace.inner_single_right]
  simp [sq]
  ring

lemma poly_line (s c : ℝ) : HasDerivAt (fun t : ℝ => s + 2 * t * c + t ^ 2) (2 * c) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t * c) (2 * c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const c
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    exact (hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)
  exact ((h1.const_add s).fun_add h2).congr_deriv (by ring)

lemma deriv_poly {Ψ : ℝ → ℝ} {s c D : ℝ} (hΨ : HasDerivAt Ψ D s) :
    HasDerivAt (fun t : ℝ => Ψ (s + 2 * t * c + t ^ 2)) (D * (2 * c)) 0 := by
  have h1 := poly_line s c
  generalize hg : (fun t : ℝ => s + 2 * t * c + t ^ 2) = g at h1
  have h2 : g 0 = s := by rw [← hg]; ring
  have h0 : HasDerivAt Ψ D (g 0) := by rw [h2]; exact hΨ
  have h3 := HasDerivAt.comp (0 : ℝ) h0 h1
  have h4 : (fun t : ℝ => Ψ (s + 2 * t * c + t ^ 2)) = Ψ ∘ g := by rw [← hg]; rfl
  rw [h4]
  exact h3

lemma deriv_poly_mul {Ψ : ℝ → ℝ} {s c D : ℝ} (hΨ : HasDerivAt Ψ D s) :
    HasDerivAt (fun t : ℝ => (c + t) * Ψ (s + 2 * t * c + t ^ 2)) (Ψ s + c * (D * (2 * c))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => c + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
  exact (h1.fun_mul (deriv_poly (c := c) hΨ)).congr_deriv (by simp)

/-- The derivative along the `zᵢ` line of a function of `|z|²`. -/
lemma lineDeriv_eZ {F : Pt k → ℝ} {Ψ : ℝ → ℝ} {x : Pt k} {i : Fin k}
    (hF : ∀ t : ℝ, F (x + t • eZ i) = Ψ (sq x + 2 * t * x.2.2 i + t ^ 2))
    {D : ℝ} (hΨ : HasDerivAt Ψ D (sq x)) : lineDeriv ℝ F x (eZ i) = D * (2 * x.2.2 i) := by
  have h := (deriv_poly (c := x.2.2 i) hΨ).deriv
  rw [← funext hF] at h
  exact h

/-- The same for `zᵢ` times a function of `|z|²`. -/
lemma lineDeriv_eZ_mul {F : Pt k → ℝ} {Ψ : ℝ → ℝ} {x : Pt k} {i : Fin k}
    (hF : ∀ t : ℝ, F (x + t • eZ i) = (x.2.2 i + t) * Ψ (sq x + 2 * t * x.2.2 i + t ^ 2))
    {D : ℝ} (hΨ : HasDerivAt Ψ D (sq x)) :
    lineDeriv ℝ F x (eZ i) = Ψ (sq x) + x.2.2 i * (D * (2 * x.2.2 i)) := by
  have h := (deriv_poly_mul (c := x.2.2 i) hΨ).deriv
  rw [← funext hF] at h
  exact h

/-- The derivative along the `v` line. -/
lemma lineDeriv_eV {F : Pt k → ℝ} {Φ : ℝ → ℝ} {x : Pt k}
    (hF : ∀ᶠ v in 𝓝 x.2.1, F (x.1, v, x.2.2) = Φ v)
    {D : ℝ} (hΦ : HasDerivAt Φ D x.2.1) : lineDeriv ℝ F x eV = D := by
  have e : ∀ t : ℝ, x + t • (eV : Pt k) = (x.1, x.2.1 + t, x.2.2) := fun t => by
    ext <;> simp [eV]
  have h1 : HasDerivAt (fun t : ℝ => Φ (x.2.1 + t)) D 0 := by
    have : HasDerivAt Φ D (x.2.1 + 0) := by simpa using hΦ
    simpa using this.comp_const_add x.2.1 0
  refine (h1.congr_of_eventuallyEq ?_).deriv
  have h2 : Tendsto (fun t : ℝ => x.2.1 + t) (𝓝 0) (𝓝 x.2.1) := by
    have : Continuous fun t : ℝ => x.2.1 + t := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [h2.eventually hF] with t ht
  rw [e]; exact ht

section computations
variable {b H : ℝ → ℝ} {V : ℝ} {x : Pt k}

lemma phase_v {v s : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v => log s / 2 - V * log v) (-(V / v)) v := by
  have := ((hasDerivAt_log hv.ne').const_mul V).const_sub (log s / 2)
  exact this.congr_deriv (by ring)

lemma phase_s {v s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => log s / 2 - V * log v) (1 / (2 * s)) s := by
  have := ((hasDerivAt_log hs.ne').div_const 2).sub_const (V * log v)
  exact this.congr_deriv (by field_simp)

/-- A profile composed with the phase, as a function of `s`. -/
lemma comp_phase_s {g : ℝ → ℝ} {g' v s p : ℝ} (hs : 0 < s) (hp : log s / 2 - V * log v = p)
    (hg : HasDerivAt g g' p) :
    HasDerivAt (fun s => g (log s / 2 - V * log v)) (g' * (1 / (2 * s))) s := by
  subst hp
  exact HasDerivAt.comp s hg (phase_s hs)

/-- `∂ᵤ f = 1`. -/
lemma fsol_U (x : Pt k) : lineDeriv ℝ (fsol b V) x eU = 1 := by
  have h : (fun t : ℝ => fsol b V (x + t • eU)) = fun t => fsol b V x + t := by
    ext t
    simp [fsol, phase, sq, eU]
    ring
  rw [lineDeriv, h]
  simp

/-- `∂ᵥ f = (|z|²/v²) (b + V b')`. -/
lemma fsol_V (hb : Differentiable ℝ b) (hx : x ∈ Reg k) : lineDeriv ℝ (fsol b V) x eV =
    sq x / x.2.1 ^ 2 * (b (phase V x) + V * deriv b (phase V x)) := by
  have hv := hx.1
  refine lineDeriv_eV (Φ := fun v => x.1 - sq x / v * b (log (sq x) / 2 - V * log v))
    (Eventually.of_forall fun v => rfl) ?_
  have h1 : HasDerivAt (fun v => sq x / v) (-(sq x / x.2.1 ^ 2)) x.2.1 := by
    refine ((hasDerivAt_const x.2.1 (sq x)).fun_div (hasDerivAt_id _) hv.ne').congr_deriv ?_
    simp; ring
  have h2 := (hb (phase V x)).hasDerivAt.comp x.2.1 (phase_v (V := V) (s := sq x) hv)
  refine ((h1.mul h2).const_sub x.1).congr_deriv ?_
  simp only [Function.comp, phase]
  field_simp
  ring

/-- `∂_{zᵢ} f = -(zᵢ/v) (2 b + b')`. -/
lemma fsol_Z (hb : Differentiable ℝ b) (hx : x ∈ Reg k) (i : Fin k) :
    lineDeriv ℝ (fsol b V) x (eZ i) =
      -(x.2.2 i / x.2.1 * (2 * b (phase V x) + deriv b (phase V x))) := by
  have hv := hx.1
  have hs := sq_pos hx
  have h2 : HasDerivAt (fun s => x.1 - s / x.2.1 * b (log s / 2 - V * log x.2.1))
      (-(1 / x.2.1 * b (phase V x) + sq x / x.2.1 * (deriv b (phase V x) * (1 / (2 * sq x)))))
      (sq x) := by
    have h3 := comp_phase_s (V := V) (v := x.2.1) hs rfl (hb (phase V x)).hasDerivAt
    have h4 : HasDerivAt (fun s : ℝ => s / x.2.1) (1 / x.2.1) (sq x) :=
      (hasDerivAt_id (sq x)).div_const x.2.1
    exact (h4.fun_mul h3).const_sub x.1
  have h5 : ∀ t : ℝ, fsol b V (x + t • eZ i) =
      (fun s => x.1 - s / x.2.1 * b (log s / 2 - V * log x.2.1))
        (sq x + 2 * t * x.2.2 i + t ^ 2) := by
    intro t
    simp only [fsol, phase, sq_line]
    simp [eZ]
  rw [lineDeriv_eZ h5 h2]
  field_simp

/-- **The gradient of `f` is bounded in the invariant sense.** -/
lemma q_fsol (hb : Differentiable ℝ b) (hx : x ∈ Reg k) : q (fsol b V) x =
    sq x / x.2.1 ^ 2 * (2 * (b (phase V x) + V * deriv b (phase V x)) -
      (2 * b (phase V x) + deriv b (phase V x)) ^ 2) := by
  have hv := hx.1
  rw [q, fsol_U, fsol_V hb hx, Finset.sum_congr rfl fun i _ => by rw [fsol_Z hb hx i]]
  have : ∑ i, (-(x.2.2 i / x.2.1 * (2 * b (phase V x) + deriv b (phase V x)))) ^ 2 =
      sq x / x.2.1 ^ 2 * (2 * b (phase V x) + deriv b (phase V x)) ^ 2 := by
    rw [sq_eq_sum, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  ring

/-- **The divergence vanishes.** -/
lemma divFlux_eq_zero (hb : Differentiable ℝ b) (hH : Differentiable ℝ H)
    (hODE : ∀ t, HasDerivAt (fun t => (2 * b t + deriv b t - V) * H t)
      (-((2 + ((k : ℝ) - 2) * (2 * b t + deriv b t)) * H t)) t)
    (hx : x ∈ Reg k) : divFlux (Gsol H V) (fsol b V) x = 0 := by
  have hv := hx.1
  have hs := sq_pos hx
  set p := phase V x with hp
  -- the `u` term
  have hU : lineDeriv ℝ (fun y => Gsol H V y * lineDeriv ℝ (fsol b V) y eV) x eU = 0 := by
    rw [lineDeriv_congr_Reg (F' := fun y => Gsol H V y * (sq y / y.2.1 ^ 2 *
      (b (phase V y) + V * deriv b (phase V y)))) (fun y hy => by rw [fsol_V hb hy]) hx]
    rw [lineDeriv]
    simp [Gsol, phase, sq, eU]
  -- the `v` term
  have hV : lineDeriv ℝ (fun y => Gsol H V y * lineDeriv ℝ (fsol b V) y eU) x eV =
      x.2.1 / sq x * (2 * H p - V * deriv H p) := by
    simp only [fsol_U, mul_one]
    refine lineDeriv_eV (Φ := fun v => v ^ 2 / sq x * H (log (sq x) / 2 - V * log v))
      (Eventually.of_forall fun v => rfl) ?_
    have h2 := (hH p).hasDerivAt.comp x.2.1 (phase_v (V := V) (s := sq x) hv)
    refine (((hasDerivAt_pow 2 x.2.1).div_const (sq x)).mul h2).congr_deriv ?_
    simp only [Function.comp, hp, phase]
    field_simp
    ring
  -- the `z` terms; `W = (2 b + b') H`
  set W : ℝ → ℝ := fun t => (2 * b t + deriv b t) * H t with hW
  have hW' : HasDerivAt W (-((2 + ((k : ℝ) - 2) * (2 * b p + deriv b p)) * H p) +
      V * deriv H p) p := by
    have := (hODE p).add ((hH p).hasDerivAt.const_mul V)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [hW, Pi.add_apply]
    ring
  set W1 := -((2 + ((k : ℝ) - 2) * (2 * b p + deriv b p)) * H p) + V * deriv H p with hW1
  have hZ : ∀ i, lineDeriv ℝ (fun y => Gsol H V y * lineDeriv ℝ (fsol b V) y (eZ i)) x (eZ i) =
      -(x.2.1 / sq x * W p + x.2.2 i ^ 2 * (x.2.1 / sq x ^ 2 * (W1 - 2 * W p))) := by
    intro i
    rw [lineDeriv_congr_Reg (F' := fun y => -(y.2.2 i * (y.2.1 / sq y * W (phase V y))))
      (fun y hy => by
        have h1 := hy.1.ne'
        have h2 := (sq_pos hy).ne'
        rw [fsol_Z hb hy i, Gsol]
        simp only [hW]
        field_simp) hx]
    have h2 : HasDerivAt (fun s => -(x.2.1 / s * W (log s / 2 - V * log x.2.1)))
        (-(-(x.2.1 / sq x ^ 2) * W p + x.2.1 / sq x * (W1 * (1 / (2 * sq x))))) (sq x) := by
      have h3 := comp_phase_s (V := V) (v := x.2.1) hs rfl hW'
      have h4 : HasDerivAt (fun s => x.2.1 / s) (-(x.2.1 / sq x ^ 2)) (sq x) := by
        refine ((hasDerivAt_const (sq x) x.2.1).fun_div (hasDerivAt_id _) hs.ne').congr_deriv ?_
        simp; ring
      exact (h4.mul h3).neg
    rw [lineDeriv_eZ_mul (fun t => by simp only [phase, sq_line]; simp [eZ]) h2]
    rw [show log (sq x) / 2 - V * log x.2.1 = p from rfl]
    field_simp
    ring
  rw [divFlux, hU, hV, Finset.sum_congr rfl fun i _ => hZ i, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← sq_eq_sum x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  simp only [hW1, hW]
  field_simp
  ring

end computations

/-- A function depends smoothly on the point of the region. -/
lemma contDiffOn_sq : ContDiffOn ℝ ∞ (sq : Pt k → ℝ) (Reg k) := by
  unfold sq
  have : ContDiff ℝ ∞ fun x : Pt k => x.2.2 := by fun_prop
  exact (this.norm_sq ℝ).contDiffOn

lemma contDiffOn_phase (V : ℝ) : ContDiffOn ℝ ∞ (phase V : Pt k → ℝ) (Reg k) := by
  unfold phase
  have h1 : ContDiffOn ℝ ∞ (fun x : Pt k => x.2.1) (Reg k) := by
    have : ContDiff ℝ ∞ fun x : Pt k => x.2.1 := by fun_prop
    exact this.contDiffOn
  exact ((contDiffOn_sq.log fun x hx => (sq_pos hx).ne').div_const 2).sub
    (contDiffOn_const.mul (h1.log fun x hx => hx.1.ne'))

/-- **A one-sided local solution without limit at a null line, in every dimension `D ≥ 5`.**

In Minkowski space of dimension `D = k + 2 ≥ 5`, with light-cone coordinates `(u, v, z)`, there are
smooth functions `f` and `G > 0` on the region `{v > 0, z ≠ 0}` such that

* the gradient of `f` is future timelike and `div (G (df)♯) = 0`: `f` solves the equation of
  the entropic time for the density `ρ = G q(df)`;
* this density is bounded above and below by positive constants;
* `f` is bounded near the null line `{v = 0, z = 0}` inside `{|z|² ≤ v}`, but it has no limit
  there at any point `(u₀, 0, 0)`.

It is the oscillating tail of the discontinuous examples of the article, on the side `v > 0` only. Outside
`{|z|² ≤ v}` it is not bounded, and nothing is said here about its extension across the null line, the faces,
or maximality: the complete example is `EntropicTime.Threshold.threshold_b`. The light-cone coordinates are
those of the metric `2 du dv - |dz|²`, whereas `MinkRanks.lean` uses `u = t + x`, `v = t - x`. -/
theorem oscillating_tail_solution (hk : 3 ≤ k) :
    ∃ (f G : Pt k → ℝ) (c C : ℝ), 0 < c ∧
      ContDiffOn ℝ ∞ f (Reg k) ∧ ContDiffOn ℝ ∞ G (Reg k) ∧
      (∀ x ∈ Reg k, 0 < G x ∧ 0 < lineDeriv ℝ f x eU ∧ 0 < lineDeriv ℝ f x eV ∧ 0 < q f x) ∧
      (∀ x ∈ Reg k, divFlux G f x = 0) ∧
      (∀ x ∈ Reg k, G x * q f x ∈ Set.Icc c C) ∧
      (∀ x ∈ Reg k, ‖x.2.2‖ ^ 2 ≤ x.2.1 → |f x - x.1| ≤ 1) ∧
      ∀ u₀ : ℝ, ¬ ∃ l, Tendsto f (𝓝[Reg k ∩ {x | ‖x.2.2‖ ^ 2 ≤ x.2.1}] ((u₀, 0, 0) : Pt k)) (𝓝 l) := by
  have hκ : (1 : ℝ) ≤ (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨b, H, V, hbs, hHs, -, -, hb, hV, ⟨c, hc, C, hH⟩, hT, hq, hODE⟩ := exists_profile hκ
  have hbd := hbs.differentiable (by simp)
  have hHd := hHs.differentiable (by simp)
  have hfs : ContDiffOn ℝ ∞ (fsol b V : Pt k → ℝ) (Reg k) := by
    unfold fsol
    have h1 : ContDiffOn ℝ ∞ (fun x : Pt k => x.2.1) (Reg k) := by
      have : ContDiff ℝ ∞ fun x : Pt k => x.2.1 := by fun_prop
      exact this.contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun x : Pt k => x.1) (Reg k) := by
      have : ContDiff ℝ ∞ fun x : Pt k => x.1 := by fun_prop
      exact this.contDiffOn
    exact h2.sub ((contDiffOn_sq.div h1 fun x hx => hx.1.ne').mul
      (hbs.comp_contDiffOn (contDiffOn_phase V)))
  have hGs : ContDiffOn ℝ ∞ (Gsol H V : Pt k → ℝ) (Reg k) := by
    unfold Gsol
    have h1 : ContDiffOn ℝ ∞ (fun x : Pt k => x.2.1) (Reg k) := by
      have : ContDiff ℝ ∞ fun x : Pt k => x.2.1 := by fun_prop
      exact this.contDiffOn
    exact ((h1.pow 2).div contDiffOn_sq fun x hx => (sq_pos hx).ne').mul
      (hHs.comp_contDiffOn (contDiffOn_phase V))
  refine ⟨fsol b V, Gsol H V, c * (1 / 10), C * 50, by positivity, hfs, hGs, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hv := hx.1
    have hs := sq_pos hx
    have h1 : 0 < H (phase V x) := hc.trans_le (hH _).1
    refine ⟨by unfold Gsol; positivity, by rw [fsol_U]; norm_num, ?_, ?_⟩
    · rw [fsol_V hbd hx]
      have := hT (phase V x)
      positivity
    · rw [q_fsol hbd hx]
      have := (hq (phase V x)).1
      have h2 : 0 < sq x / x.2.1 ^ 2 := by positivity
      exact mul_pos h2 (by linarith)
  · intro x hx
    exact divFlux_eq_zero hbd hHd hODE hx
  · intro x hx
    have hv := hx.1.ne'
    have hs := (sq_pos hx).ne'
    rw [q_fsol hbd hx, Gsol]
    have e : x.2.1 ^ 2 / sq x * H (phase V x) * (sq x / x.2.1 ^ 2 *
        (2 * (b (phase V x) + V * deriv b (phase V x)) -
          (2 * b (phase V x) + deriv b (phase V x)) ^ 2)) = H (phase V x) *
        (2 * (b (phase V x) + V * deriv b (phase V x)) -
          (2 * b (phase V x) + deriv b (phase V x)) ^ 2) := by field_simp
    rw [e]
    have h1 := hH (phase V x)
    have h2 := hq (phase V x)
    exact ⟨mul_le_mul h1.1 h2.1 (by norm_num) (hc.le.trans h1.1),
      mul_le_mul h1.2 h2.2 (le_trans (by norm_num) h2.1) (hc.le.trans (h1.1.trans h1.2))⟩
  · intro x hx hxv
    have hs := sq_pos hx
    have h1 := hb (phase V x)
    have h2 : sq x / x.2.1 ≤ 1 := (div_le_one hx.1).2 hxv
    have h3 : 0 ≤ sq x / x.2.1 := (div_pos hs hx.1).le
    have e : fsol b V x - x.1 = -(sq x / x.2.1 * b (phase V x)) := by unfold fsol; ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg h3 (by linarith [h1.1]))]
    calc _ ≤ 1 * b (phase V x) := by gcongr; linarith [h1.1]
      _ ≤ 1 := by linarith [h1.2]
  · rintro u₀ ⟨l, hl⟩
    have i₀ : Fin k := ⟨0, by omega⟩
    set e₀ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i₀ 1 with he0
    have hen : ‖e₀‖ = 1 := by simp [he0]
    -- two curves towards the same point: `v = |z|²` and `v = |z|`
    let γ : ℕ → ℝ → Pt k := fun n t => (u₀, t ^ n, t • e₀)
    have hsqγ : ∀ n t, sq (γ n t) = t ^ 2 := fun n t => by
      simp [γ, sq, norm_smul, hen]
    have hγ : ∀ n ∈ ({1, 2} : Set ℕ), Tendsto (γ n) (𝓝[>] 0)
        (𝓝[Reg k ∩ {x | ‖x.2.2‖ ^ 2 ≤ x.2.1}] ((u₀, 0, 0) : Pt k)) := by
      intro n hn
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous (γ n) := by fun_prop
        have := hc.tendsto 0
        have h0 : γ n 0 = (u₀, 0, 0) := by
          have : (0 : ℝ) ^ n = 0 := by
            rcases hn with rfl | rfl <;> norm_num
          simp [γ, this]
        rw [h0] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
        refine ⟨⟨pow_pos ht.1 n, ?_⟩, ?_⟩
        · have h7 : ‖t • e₀‖ ≠ 0 := by rw [norm_smul, hen]; simpa using ht.1.ne'
          exact norm_ne_zero_iff.1 h7
        · have h1 := hsqγ n t
          unfold sq at h1
          change ‖(γ n t).2.2‖ ^ 2 ≤ t ^ n
          rw [h1]
          rcases hn with rfl | rfl
          · nlinarith [ht.1, ht.2]
          · exact le_rfl
    have h1 := hl.comp (hγ 1 (by simp))
    have h2 := hl.comp (hγ 2 (by simp))
    -- along `v = |z|` the limit is `u₀`
    have hl1 : u₀ ≤ l := by
      have h3 : Tendsto (fun t : ℝ => u₀ - t) (𝓝[>] 0) (𝓝 u₀) := by
        have : Continuous fun t : ℝ => u₀ - t := by fun_prop
        have := this.tendsto 0
        rw [sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto h3 h1 ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have h4 := hb (phase V (γ 1 t))
      have h5 : fsol b V (γ 1 t) = u₀ - t * b (phase V (γ 1 t)) := by
        unfold fsol
        rw [hsqγ]
        have : (γ 1 t).2.1 = t := by simp [γ]
        rw [this]
        have := ht.1.ne'
        change u₀ - _ = _
        field_simp
      simp only [Function.comp, h5]
      nlinarith [ht.1, h4.1, h4.2]
    -- along `v = |z|²` it stays below `u₀ - 1/20`
    have hl2 : l ≤ u₀ - 1 / 20 := by
      refine le_of_tendsto h2 ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have h4 := hb (phase V (γ 2 t))
      have h5 : fsol b V (γ 2 t) = u₀ - b (phase V (γ 2 t)) := by
        unfold fsol
        rw [hsqγ]
        have : (γ 2 t).2.1 = t ^ 2 := rfl
        rw [this, div_self (pow_ne_zero 2 ht.1.ne'), one_mul]
      simp only [Function.comp, h5]
      linarith [h4.1]
    linarith

end Oscillating
