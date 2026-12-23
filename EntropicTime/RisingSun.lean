module

public import Mathlib

/-!
# The weighted rising sun lemma with atoms

This file proves Lemma Lemma 8.6 ("Rising sun") of the article, on one vertical fiber.

*Setting.* On a fiber, the time function is a monotone function `s : ℝ → ℝ`, right-continuous on
`(a, b)`, equal to `0` for `t ≤ a` and to `1` for `t ≥ b` (`IsFiber`). Its distributional
derivative `ν = nu hs` is a probability on `[a, b]`; it may have atoms, at `a` and `b` included.
A weight `ζ` (`IsWeight`) is non-decreasing on `[a, b]`, vanishes at `a`, is positive on `(a, b)`,
at most `Z`, and Lipschitz with constant `ell`. One puts

* `V l t = sup {s (t + r ζ t) - l r : 0 ≤ r ≤ r₁}` and `E l = {t ∈ (a, b) : V l t > s t}`;
* `η = ζ ν`, `ηˢ` its singular part, and `g = ζ f`, with `f` the density of `ν`.

*Results.* `rising_sun` is the inequality
`∫ J dηˢ + ∫_{E l} g J dt ≤ exp (C Z / l) · l · ∫_{E ((1-δ) l)} J dt`, and `g_le_of_notMem_E` says
that `g ≤ l` almost everywhere off `E l`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RisingSun

/-! ### Setting -/

/-- The restriction of the time function to one vertical fiber `(a, b)`: a non-decreasing function
on the line, right-continuous on `(a, b)`, equal to `0` for `t ≤ a` and to `1` for `t ≥ b`.
Jumps are allowed everywhere, and in particular at the ends `a` and `b`. -/
structure IsFiber (a b : ℝ) (s : ℝ → ℝ) : Prop where
  lt : a < b
  mono : Monotone s
  rightCont : ∀ t ∈ Ioo a b, ContinuousWithinAt s (Ici t) t
  eq_zero : ∀ t ≤ a, s t = 0
  eq_one : ∀ t, b ≤ t → s t = 1

/-- The properties of an admissible weight that concern one fiber: `ζ` is non-decreasing on
`[a, b]`, vanishes at `a`, is positive on `(a, b)`, is bounded by `Z` (`Z = exp K₁` in the article)
and is Lipschitz with constant `ell`. The other condition of the article (the shifts
`t ↦ t + r ζ` preserve the causal order between fibers) is not used in this lemma. -/
structure IsWeight (a b ell Z : ℝ) (ζ : ℝ → ℝ) : Prop where
  mono : MonotoneOn ζ (Icc a b)
  zero : ζ a = 0
  pos : ∀ t ∈ Ioo a b, 0 < ζ t
  le : ∀ t ∈ Icc a b, ζ t ≤ Z
  lip : ∀ t ∈ Icc a b, ∀ v ∈ Icc a b, t ≤ v → ζ v - ζ t ≤ ell * (v - t)

variable {a b ell Z r₁ : ℝ} {s ζ : ℝ → ℝ}

/-- The distributional derivative `ν` of `s` on the line: the Stieltjes measure of the
right-continuous representative of `s`. The atoms at `a` and at `b` are included. -/
noncomputable def nu (hs : IsFiber a b s) : Measure ℝ := hs.mono.stieltjesFunction.measure

/-- The weighted measure `η = ζ ν`. -/
noncomputable def eta (hs : IsFiber a b s) (ζ : ℝ → ℝ) : Measure ℝ :=
  (nu hs).withDensity fun t => ENNReal.ofReal (ζ t)

/-- The weighted slope `g = ζ f`, where `f` is the density of the absolutely continuous part
of `ν` with respect to Lebesgue measure. See `g_ae_eq` and `rnDeriv_eta`: almost everywhere
`g = ζ s'`, and `g` is the density of the absolutely continuous part of `η`. -/
noncomputable def g (hs : IsFiber a b s) (ζ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ζ t * ((nu hs).rnDeriv volume t).toReal

/-- `V l t` is the supremum over `0 ≤ r ≤ r₁` of `s (t + r ζ t) - l r`. -/
noncomputable def V (s ζ : ℝ → ℝ) (r₁ l t : ℝ) : ℝ :=
  ⨆ r : Icc (0 : ℝ) r₁, (s (t + r * ζ t) - l * r)

/-- The set `E l` of the points of the fiber where `V l > s`. -/
def E (a b : ℝ) (s ζ : ℝ → ℝ) (r₁ l : ℝ) : Set ℝ := {t ∈ Ioo a b | s t < V s ζ r₁ l t}

/-- `t ∈ E l` if and only if `s (t + r ζ t) - s t > l r` for some `r ∈ (0, r₁]`. -/
lemma mem_E_iff (hs : IsFiber a b s) (hr : 0 < r₁) {l t : ℝ} (hl : 0 < l) :
    t ∈ E a b s ζ r₁ l ↔ t ∈ Ioo a b ∧ ∃ r ∈ Ioc 0 r₁, l * r < s (t + r * ζ t) - s t := by
  have hne : Nonempty (Icc (0 : ℝ) r₁) := ⟨⟨0, le_rfl, hr.le⟩⟩
  have hs1 : ∀ x, s x ≤ 1 := fun x => by
    rw [← hs.eq_one (max x b) (le_max_right _ _)]; exact hs.mono (le_max_left _ _)
  have hb : BddAbove (range fun r : Icc (0 : ℝ) r₁ => s (t + r * ζ t) - l * r) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨r, rfl⟩
    have := hs1 (t + r * ζ t)
    have := mul_nonneg hl.le r.2.1
    dsimp only; linarith
  refine and_congr_right fun _ => ?_
  rw [V, lt_ciSup_iff hb]
  constructor
  · rintro ⟨⟨r, hr0, hr1⟩, h⟩
    rcases hr0.eq_or_lt with rfl | h0
    · simp at h
    · exact ⟨r, ⟨h0, hr1⟩, by dsimp only at h; linarith⟩
  · rintro ⟨r, hr', h⟩
    exact ⟨⟨r, hr'.1.le, hr'.2⟩, by dsimp only; linarith⟩

/-! ### The measure `ν` -/

lemma stieltjes_eq (hs : IsFiber a b s) {t : ℝ} (ht : t ≠ a) :
    hs.mono.stieltjesFunction t = s t := by
  rw [Monotone.stieltjesFunction_eq]
  apply rightLim_eq_of_tendsto
  rcases lt_or_gt_of_ne ht with h | h
  · rw [hs.eq_zero t h.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h] with x hx using (hs.eq_zero x hx.2.le).symm
  · rcases lt_or_ge t b with h' | h'
    · exact (hs.rightCont t ⟨h, h'⟩).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    · rw [hs.eq_one t h']
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hs.eq_one x (h'.trans (le_of_lt hx))).symm

/-- `ν((t, v]) = s v - s t` for `a < t`. -/
lemma nu_Ioc (hs : IsFiber a b s) {t v : ℝ} (ht : a < t) (htv : t ≤ v) :
    nu hs (Ioc t v) = ENNReal.ofReal (s v - s t) := by
  rw [nu, StieltjesFunction.measure_Ioc, stieltjes_eq hs ht.ne',
    stieltjes_eq hs (ht.trans_le htv).ne']

lemma tendsto_top (hs : IsFiber a b s) : Tendsto hs.mono.stieltjesFunction atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop b] with x hx
  rw [stieltjes_eq hs (hs.lt.trans_le hx).ne', hs.eq_one x hx]

lemma tendsto_bot (hs : IsFiber a b s) : Tendsto hs.mono.stieltjesFunction atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot a] with x hx
  rw [stieltjes_eq hs hx.ne, hs.eq_zero x hx.le]

/-- `ν` is a probability. -/
lemma nu_univ (hs : IsFiber a b s) : nu hs univ = 1 := by
  rw [nu, StieltjesFunction.measure_univ _ (tendsto_bot hs) (tendsto_top hs)]; simp

/-- The atom of `ν` at the lower end is the trace defect `s(a⁺)`. -/
lemma nu_singleton_left (hs : IsFiber a b s) :
    nu hs {a} = ENNReal.ofReal (Function.rightLim s a) := by
  rw [nu, StieltjesFunction.measure_singleton, Monotone.stieltjesFunction_eq,
    leftLim_eq_of_tendsto (y := 0), sub_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [stieltjes_eq hs (ne_of_lt hx), hs.eq_zero x (le_of_lt hx)]

/-- The atom of `ν` at the upper end is the trace defect `1 - s(b⁻)`. -/
lemma nu_singleton_right (hs : IsFiber a b s) :
    nu hs {b} = ENNReal.ofReal (1 - Function.leftLim s b) := by
  rw [nu, StieltjesFunction.measure_singleton, stieltjes_eq hs hs.lt.ne', hs.eq_one b le_rfl,
    leftLim_eq_of_tendsto (y := Function.leftLim s b)]
  refine (hs.mono.tendsto_leftLim b).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hs.lt] with x hx
  rw [stieltjes_eq hs hx.1.ne']

/-- `ν` is carried by `[a, b]`. -/
lemma nu_compl (hs : IsFiber a b s) : nu hs (Icc a b)ᶜ = 0 := by
  have h1 : nu hs (Iio a) = 0 := by
    rw [nu, StieltjesFunction.measure_Iio _ (tendsto_bot hs), leftLim_eq_of_tendsto (y := 0)]
    · simp
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [stieltjes_eq hs (ne_of_lt hx), hs.eq_zero x (le_of_lt hx)]
  have h2 : nu hs (Ioi b) = 0 := by
    rw [nu, StieltjesFunction.measure_Ioi _ (tendsto_top hs), stieltjes_eq hs hs.lt.ne',
      hs.eq_one b le_rfl]
    simp
  refine measure_mono_null (t := Iio a ∪ Ioi b) ?_ (measure_union_null h1 h2)
  intro x hx
  by_contra h
  simp only [mem_union, mem_Iio, mem_Ioi, not_or, not_lt] at h
  exact hx h

lemma ae_nu (hs : IsFiber a b s) : ∀ᵐ t ∂(nu hs), t ∈ Icc a b := nu_compl hs

instance (hs : IsFiber a b s) : IsProbabilityMeasure (nu hs) := ⟨nu_univ hs⟩

/-! ### The measure `η` -/

lemma IsWeight.nonneg (hζ : IsWeight a b ell Z ζ) {t : ℝ} (ht : t ∈ Icc a b) : 0 ≤ ζ t := by
  rw [← hζ.zero]; exact hζ.mono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

lemma IsWeight.ell_pos (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) : 0 < ell := by
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [hs.lt], by linarith [hs.lt]⟩
  have h1 := hζ.lip a ⟨le_rfl, hs.lt.le⟩ _ ⟨hm.1.le, hm.2.le⟩ hm.1.le
  have h2 := hζ.pos _ hm
  rw [hζ.zero, sub_zero] at h1
  by_contra h
  have := mul_nonneg (not_lt.1 h |> neg_nonneg.2) (sub_nonneg.2 hm.1.le)
  linarith

/-- The weight extended by constants outside `[a, b]`; it is continuous. -/
noncomputable def ext (a b : ℝ) (ζ : ℝ → ℝ) (t : ℝ) : ℝ := ζ (max a (min b t))

lemma ext_eq {t : ℝ} (ht : t ∈ Icc a b) : ext a b ζ t = ζ t := by
  rw [ext, min_eq_right ht.2, max_eq_right ht.1]

lemma measurable_ext (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) :
    Measurable (ext a b ζ) := by
  apply Monotone.measurable
  intro x y hxy
  exact hζ.mono ⟨le_max_left _ _, max_le hs.lt.le (min_le_left _ _)⟩
    ⟨le_max_left _ _, max_le hs.lt.le (min_le_left _ _)⟩
    (max_le_max le_rfl (min_le_min le_rfl hxy))

lemma eta_eq_ext (hs : IsFiber a b s) (ζ : ℝ → ℝ) :
    eta hs ζ = (nu hs).withDensity fun t => ENNReal.ofReal (ext a b ζ t) := by
  apply withDensity_congr_ae
  filter_upwards [ae_nu hs] with t ht
  rw [ext_eq ht]

lemma eta_le (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {t v : ℝ} (ht : a ≤ t)
    (hv : v ∈ Icc a b) : eta hs ζ (Ioc t v) ≤ ENNReal.ofReal (ζ v) * nu hs (Ioc t v) := by
  rw [eta, withDensity_apply _ measurableSet_Ioc, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun x hx => ?_
  exact ENNReal.ofReal_le_ofReal (hζ.mono ⟨ht.trans hx.1.le, hx.2.trans hv.2⟩ hv hx.2)

lemma le_eta (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {t v : ℝ} (ht : a ≤ t)
    (hv : v ≤ b) : ENNReal.ofReal (ζ t) * nu hs (Ioc t v) ≤ eta hs ζ (Ioc t v) := by
  rw [eta, withDensity_apply _ measurableSet_Ioc, ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
  exact ENNReal.ofReal_le_ofReal
    (hζ.mono ⟨ht, hx.1.le.trans (hx.2.trans hv)⟩ ⟨ht.trans hx.1.le, hx.2.trans hv⟩ hx.1.le)

lemma eta_compl (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) :
    eta hs ζ (Ioc a b)ᶜ = 0 := by
  rw [eta, withDensity_apply _ measurableSet_Ioc.compl]
  refine (setLIntegral_congr_fun_ae measurableSet_Ioc.compl (g := fun _ => 0) ?_).trans (by simp)
  filter_upwards [ae_nu hs] with t ht h
  have : t = a := by
    by_contra h'
    exact h ⟨lt_of_le_of_ne ht.1 (Ne.symm h'), ht.2⟩
  rw [this, hζ.zero, ENNReal.ofReal_zero]

lemma eta_ne_top (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) (A : Set ℝ) :
    eta hs ζ A ≠ ⊤ := by
  have h : eta hs ζ univ ≤ ENNReal.ofReal (ζ b) := by
    rw [← union_compl_self (Ioc a b)]
    refine (measure_union_le _ _).trans ?_
    rw [eta_compl hs hζ, add_zero]
    refine (eta_le hs hζ le_rfl ⟨hs.lt.le, le_rfl⟩).trans ?_
    exact mul_le_of_le_one_right' prob_le_one
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono (subset_univ A)).trans h)

/-- The distribution function `H t = η((a, t])`. -/
noncomputable def H (hs : IsFiber a b s) (ζ : ℝ → ℝ) (t : ℝ) : ℝ := (eta hs ζ (Ioc a t)).toReal

lemma eta_Ioc (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {t v : ℝ} (ht : a ≤ t)
    (htv : t ≤ v) : eta hs ζ (Ioc t v) = ENNReal.ofReal (H hs ζ v - H hs ζ t) := by
  have h : eta hs ζ (Ioc a v) = eta hs ζ (Ioc a t) + eta hs ζ (Ioc t v) := by
    rw [← Ioc_union_Ioc_eq_Ioc ht htv, measure_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc]
  rw [H, H, h, ENNReal.toReal_add (eta_ne_top hs hζ _) (eta_ne_top hs hζ _), add_sub_cancel_left,
    ENNReal.ofReal_toReal (eta_ne_top hs hζ _)]

lemma H_sub_eq (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {t v : ℝ} (ht : a ≤ t)
    (htv : t ≤ v) : H hs ζ v - H hs ζ t = (eta hs ζ (Ioc t v)).toReal := by
  rw [eta_Ioc hs hζ ht htv, ENNReal.toReal_ofReal]
  exact sub_nonneg.2 (ENNReal.toReal_mono (eta_ne_top hs hζ _)
    (measure_mono (Ioc_subset_Ioc_right htv)))

lemma H_a (hs : IsFiber a b s) (ζ : ℝ → ℝ) : H hs ζ a = 0 := by simp [H]

lemma H_sub_nonneg (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {t v : ℝ} (ht : a ≤ t)
    (htv : t ≤ v) : 0 ≤ H hs ζ v - H hs ζ t := by
  rw [H_sub_eq hs hζ ht htv]; positivity

/-- `η((t, v]) ≤ ζ v`, for `a ≤ t ≤ v ≤ b`. -/
lemma H_sub_le_weight (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {t v : ℝ} (ht : a ≤ t)
    (htv : t ≤ v) (hv : v ≤ b) : H hs ζ v - H hs ζ t ≤ ζ v := by
  rw [H_sub_eq hs hζ ht htv]
  apply ENNReal.toReal_le_of_le_ofReal (hζ.nonneg ⟨ht.trans htv, hv⟩)
  exact (eta_le hs hζ ht ⟨ht.trans htv, hv⟩).trans (mul_le_of_le_one_right' prob_le_one)

/-- `η((t, v]) ≤ ζ v (s v - s t)`, for `a < t ≤ v ≤ b`. -/
lemma H_sub_le (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {t v : ℝ} (ht : a < t)
    (htv : t ≤ v) (hv : v ≤ b) : H hs ζ v - H hs ζ t ≤ ζ v * (s v - s t) := by
  have h0 := hζ.nonneg (t := v) ⟨ht.le.trans htv, hv⟩
  rw [H_sub_eq hs hζ ht.le htv]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg h0 (sub_nonneg.2 (hs.mono htv)))
  rw [ENNReal.ofReal_mul h0, ← nu_Ioc hs ht htv]
  exact eta_le hs hζ ht.le ⟨ht.le.trans htv, hv⟩

/-- `ζ t (s v - s t) ≤ η((t, v])`, for `a < t ≤ v ≤ b`. -/
lemma le_H_sub (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {t v : ℝ} (ht : a < t)
    (htv : t ≤ v) (hv : v ≤ b) : ζ t * (s v - s t) ≤ H hs ζ v - H hs ζ t := by
  have h0 := hζ.nonneg (t := t) ⟨ht.le, htv.trans hv⟩
  rw [H_sub_eq hs hζ ht.le htv]
  apply (ENNReal.ofReal_le_iff_le_toReal (eta_ne_top hs hζ _)).1
  rw [ENNReal.ofReal_mul h0, ← nu_Ioc hs ht htv]
  exact le_eta hs hζ ht.le hv

/-! ### The set `O` of the points in the shade -/

/-- The set of the points `t ∈ (a, b)` with `G v > G t` for some `v ∈ (t, b]`, where
`G t = η((a, t]) - l (t - a)`. -/
def O (hs : IsFiber a b s) (ζ : ℝ → ℝ) (l : ℝ) : Set ℝ :=
  {t ∈ Ioo a b | ∃ v ∈ Ioc t b, l * (v - t) < H hs ζ v - H hs ζ t}

lemma E_subset_O (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) (hr : 0 < r₁) {l : ℝ}
    (hl : 0 < l) : E a b s ζ r₁ l ⊆ O hs ζ l := by
  intro t ht
  obtain ⟨ht, r, hr', h⟩ := (mem_E_iff hs hr hl).1 ht
  have hz := hζ.pos t ht
  have hrz := mul_pos hr'.1 hz
  have hv : t < min (t + r * ζ t) b := lt_min (by linarith) ht.2
  refine ⟨ht, _, ⟨hv, min_le_right _ _⟩, ?_⟩
  have h1 : s (min (t + r * ζ t) b) = s (t + r * ζ t) := by
    rcases le_total (t + r * ζ t) b with h' | h'
    · rw [min_eq_left h']
    · rw [min_eq_right h', hs.eq_one b le_rfl, hs.eq_one _ h']
  refine lt_of_lt_of_le ?_ (le_H_sub hs hζ ht.1 hv.le (min_le_right _ _))
  rw [h1]
  have h2 := min_le_left (t + r * ζ t) b
  calc l * (min (t + r * ζ t) b - t) ≤ l * (r * ζ t) := by gcongr; linarith
    _ = ζ t * (l * r) := by ring
    _ < _ := by gcongr

lemma O_subset_E (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) (hr : 0 < r₁) {l δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hl : max (ell / δ) (2 / r₁) < l) :
    O hs ζ l ⊆ E a b s ζ r₁ ((1 - δ) * l) := by
  have hl1 : ell < δ * l := by
    have := (le_max_left _ _).trans_lt hl; rwa [div_lt_iff₀ hδ, mul_comm] at this
  have hl2 : 2 < l * r₁ := by
    have := (le_max_right _ _).trans_lt hl; rwa [div_lt_iff₀ hr] at this
  have hl0 : 0 < l := by
    have : (0 : ℝ) < 2 / r₁ := by positivity
    exact this.trans ((le_max_right _ _).trans_lt hl)
  rintro t ⟨ht, v, hv, h⟩
  have hz := hζ.pos t ht
  have hvm : v ∈ Icc a b := ⟨ht.1.le.trans hv.1.le, hv.2⟩
  have h1 := H_sub_le hs hζ ht.1 hv.1.le hv.2
  have h2 := hζ.lip t ⟨ht.1.le, ht.2.le⟩ v hvm hv.1.le
  have hsv : s v ≤ 1 := by rw [← hs.eq_one b le_rfl]; exact hs.mono hv.2
  have hst : 0 ≤ s t := by rw [← hs.eq_zero a le_rfl]; exact hs.mono ht.1.le
  have hd : 0 ≤ s v - s t := sub_nonneg.2 (hs.mono hv.1.le)
  have hvt : 0 < v - t := sub_pos.2 hv.1
  have hell := hζ.ell_pos hs
  have h3 : ζ v * (s v - s t) ≤ ζ t * (s v - s t) + ell * (v - t) := by
    have e1 : ζ v * (s v - s t) ≤ (ζ t + ell * (v - t)) * (s v - s t) := by gcongr; linarith
    have e2 : ell * (v - t) * (s v - s t) ≤ ell * (v - t) :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    nlinarith
  -- the main strict inequality, multiplied by `ζ t`
  have h4 : (1 - δ) * l * (v - t) < ζ t * (s v - s t) := by
    have : ell * (v - t) < δ * l * (v - t) := by gcongr
    nlinarith
  have h5 : (1 - δ) * l * ((v - t) / ζ t) < s v - s t := by
    rw [← mul_div_assoc, div_lt_iff₀ hz]; linarith
  have hrv : 0 < (v - t) / ζ t := by positivity
  refine (mem_E_iff hs hr (by nlinarith)).2 ⟨ht, (v - t) / ζ t, ⟨hrv, ?_⟩, ?_⟩
  · by_contra hc
    push Not at hc
    have : 1 / 2 * l * r₁ ≤ (1 - δ) * l * ((v - t) / ζ t) := by
      have : 1 / 2 ≤ 1 - δ := by linarith
      gcongr
    linarith
  · rw [div_mul_cancel₀ _ hz.ne', add_sub_cancel]; exact h5

/-- `G` is right-continuous at `t ∈ [a, b)`, in the form used below. -/
lemma tendsto_H (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {t : ℝ} (ht : t ∈ Ico a b) :
    Tendsto (H hs ζ) (𝓝[>] t) (𝓝 (H hs ζ t)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hev : ∀ᶠ v in 𝓝[>] t, v ∈ Ioo t b := Ioo_mem_nhdsGT ht.2
  rcases ht.1.eq_or_lt with rfl | hat
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 0)
      (h := fun v => ell * (v - a)) tendsto_const_nhds ?_ ?_ ?_
    · have : Tendsto (fun v => ell * (v - a)) (𝓝 a) (𝓝 (ell * (a - a))) := by
        apply Continuous.tendsto; fun_prop
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with v hv using H_sub_nonneg hs hζ le_rfl hv.1.le
    · filter_upwards [hev] with v hv
      have h1 := H_sub_le_weight hs hζ le_rfl hv.1.le hv.2.le
      have h2 := hζ.lip a ⟨le_rfl, ht.2.le⟩ v ⟨hv.1.le, hv.2.le⟩ hv.1.le
      rw [hζ.zero] at h2; linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 0)
      (h := fun v => ζ b * (s v - s t)) tendsto_const_nhds ?_ ?_ ?_
    · have h := (hs.rightCont t ⟨hat, ht.2⟩).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      have := (h.sub_const (s t)).const_mul (ζ b)
      simpa using this
    · filter_upwards [hev] with v hv using H_sub_nonneg hs hζ ht.1 hv.1.le
    · filter_upwards [hev] with v hv
      refine (H_sub_le hs hζ hat hv.1.le hv.2.le).trans ?_
      have : ζ v ≤ ζ b := hζ.mono ⟨ht.1.trans hv.1.le, hv.2.le⟩ ⟨hs.lt.le, le_rfl⟩ hv.2.le
      have := sub_nonneg.2 (hs.mono hv.1.le)
      gcongr

lemma isOpen_O (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) (l : ℝ) :
    IsOpen (O hs ζ l) := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨ht, v, hv, h⟩
  rw [← nhdsLE_sup_nhdsGT, mem_sup]
  constructor
  · have hc : Tendsto (fun u => l * (v - u)) (𝓝[≤] t) (𝓝 (l * (v - t))) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      apply Continuous.tendsto; fun_prop
    filter_upwards [hc.eventually_lt_const h, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)] with u hu hut hu'
    refine ⟨hu', v, ⟨lt_of_le_of_lt hut hv.1, hv.2⟩, ?_⟩
    have := H_sub_nonneg hs hζ hu'.1.le hut
    linarith
  · have hc : Tendsto (fun u => l * (v - u) + H hs ζ u) (𝓝[>] t) (𝓝 (l * (v - t) + H hs ζ t)) := by
      refine Tendsto.add (Tendsto.mono_left ?_ nhdsWithin_le_nhds) (tendsto_H hs hζ ⟨ht.1.le, ht.2⟩)
      apply Continuous.tendsto; fun_prop
    filter_upwards [hc.eventually_lt_const (show _ < H hs ζ v by linarith),
      Ioo_mem_nhdsGT hv.1] with u hu hu'
    exact ⟨⟨ht.1.trans hu'.1, hu'.2.trans_le hv.2⟩, v, ⟨hu'.2, hv.2⟩, by linarith⟩

/-! ### Components of an open set of the line -/

/-- The components of a set `U`, coded by their ends. -/
def comps (U : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 < p.2 ∧ Ioo p.1 p.2 ⊆ U ∧ p.1 ∉ U ∧ p.2 ∉ U}

lemma comps_eq {U : Set ℝ} {p q : ℝ × ℝ} (hp : p ∈ comps U) (hq : q ∈ comps U)
    {x : ℝ} (hxp : x ∈ Ioc p.1 p.2) (hxq : x ∈ Ioc q.1 q.2) : p = q := by
  have h1 : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact absurd (hp.2.1 ⟨h, hxq.1.trans_le hxp.2⟩) hq.2.2.1
    · exact h
    · exact absurd (hq.2.1 ⟨h, hxp.1.trans_le hxq.2⟩) hp.2.2.1
  refine Prod.ext h1 ?_
  rcases lt_trichotomy p.2 q.2 with h | h | h
  · exact absurd (hq.2.1 ⟨h1 ▸ hp.1, h⟩) hp.2.2.2
  · exact h
  · exact absurd (hp.2.1 ⟨h1 ▸ hq.1, h⟩) hq.2.2.2

lemma comps_disjoint (U : Set ℝ) : (comps U).PairwiseDisjoint fun p => Ioc p.1 p.2 := by
  intro p hp q hq hpq
  rw [Function.onFun, Set.disjoint_left]
  exact fun x h1 h2 => hpq (comps_eq hp hq h1 h2)

lemma comps_countable (U : Set ℝ) : (comps U).Countable := by
  refine ((comps_disjoint U).mono fun p => Ioo_subset_Ioc_self).countable_of_isOpen
    (fun _ _ => isOpen_Ioo) fun p hp => nonempty_Ioo.2 hp.1

lemma exists_comp {U : Set ℝ} (hU : IsOpen U) {c d : ℝ} (hUc : U ⊆ Ioo c d) {t : ℝ}
    (ht : t ∈ U) : ∃ p ∈ comps U, t ∈ Ioo p.1 p.2 := by
  have htc := hUc ht
  have hcU : c ∉ U := fun h => (hUc h).1.false
  have hdU : d ∉ U := fun h => (hUc h).2.false
  have hA : IsCompact (Icc c t \ U) := isCompact_Icc.diff hU
  have hB : IsCompact (Icc t d \ U) := isCompact_Icc.diff hU
  obtain ⟨α, hα, hα'⟩ := hA.exists_isGreatest ⟨c, ⟨le_rfl, htc.1.le⟩, hcU⟩
  obtain ⟨β, hβ, hβ'⟩ := hB.exists_isLeast ⟨d, ⟨htc.2.le, le_rfl⟩, hdU⟩
  have h1 : α < t := lt_of_le_of_ne hα.1.2 fun h => hα.2 (h ▸ ht)
  have h2 : t < β := lt_of_le_of_ne hβ.1.1 fun h => hβ.2 (h ▸ ht)
  refine ⟨(α, β), ⟨h1.trans h2, fun x hx => ?_, hα.2, hβ.2⟩, h1, h2⟩
  by_contra hxU
  rcases le_total x t with h | h
  · exact absurd (hα' ⟨⟨hα.1.1.trans hx.1.le, h⟩, hxU⟩) (not_le.2 hx.1)
  · exact absurd (hβ' ⟨⟨h, hx.2.le.trans hβ.1.2⟩, hxU⟩) (not_le.2 hx.2)

lemma iUnion_comps {U : Set ℝ} (hU : IsOpen U) {c d : ℝ} (hUc : U ⊆ Ioo c d) :
    ⋃ p ∈ comps U, Ioo p.1 p.2 = U := by
  apply Subset.antisymm (iUnion₂_subset fun p hp => hp.2.1)
  intro t ht
  obtain ⟨p, hp, h⟩ := exists_comp hU hUc ht
  exact mem_biUnion hp h

/-! ### The components of `O` -/

/-- The union `O'` of the intervals `(α, β]`, for `(α, β)` a component of `O`. The right ends are
included, and with them the atoms of `η` that they may carry. -/
def O' (hs : IsFiber a b s) (ζ : ℝ → ℝ) (l : ℝ) : Set ℝ := ⋃ p ∈ comps (O hs ζ l), Ioc p.1 p.2

lemma O_subset_Ioo (hs : IsFiber a b s) (ζ : ℝ → ℝ) (l : ℝ) : O hs ζ l ⊆ Ioo a b := fun _ h => h.1

lemma comp_bounds (hs : IsFiber a b s) {l : ℝ} {p : ℝ × ℝ} (hp : p ∈ comps (O hs ζ l)) :
    a ≤ p.1 ∧ p.2 ≤ b := by
  have h := (hp.2.1.trans (O_subset_Ioo hs ζ l))
  have := (Ioo_subset_Ioo_iff hp.1).1 h
  exact this

lemma O_subset_O' (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) (l : ℝ) :
    O hs ζ l ⊆ O' hs ζ l := by
  intro t ht
  obtain ⟨p, hp, h⟩ := exists_comp (isOpen_O hs hζ l) (O_subset_Ioo hs ζ l) ht
  exact mem_biUnion hp (Ioo_subset_Ioc_self h)

lemma measurableSet_O' (hs : IsFiber a b s) (ζ : ℝ → ℝ) (l : ℝ) : MeasurableSet (O' hs ζ l) :=
  MeasurableSet.biUnion (comps_countable _) fun _ _ => measurableSet_Ioc

/-- A point `t ∈ [a, b]` outside `O` is not in the shade (this includes `t = a`, where the weight
vanishes, since `l > ell`). -/
lemma le_of_notMem_O (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {l : ℝ} (hl : ell < l)
    {t v : ℝ} (ht : a ≤ t) (htO : t ∉ O hs ζ l) (hv : v ∈ Icc t b) :
    H hs ζ v - H hs ζ t ≤ l * (v - t) := by
  rcases hv.1.eq_or_lt with rfl | htv
  · simp
  rcases ht.eq_or_lt with rfl | hat
  · have h1 := H_sub_le_weight hs hζ le_rfl hv.1 hv.2
    have h2 := hζ.lip a ⟨le_rfl, hs.lt.le⟩ v hv hv.1
    have h3 : ell * (v - a) ≤ l * (v - a) := by
      have := sub_nonneg.2 hv.1
      gcongr
    rw [hζ.zero] at h2; linarith
  · by_contra h
    exact htO ⟨⟨hat, htv.trans_le hv.2⟩, v, ⟨htv, hv.2⟩, not_le.1 h⟩

/-- On a component `(α, β)` of `O`, `G t ≤ G β`. -/
lemma G_le_right (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {l : ℝ} (hl : ell < l)
    {p : ℝ × ℝ} (hp : p ∈ comps (O hs ζ l)) {t : ℝ} (ht : t ∈ Ioo p.1 p.2) :
    l * (p.2 - t) ≤ H hs ζ p.2 - H hs ζ t := by
  have hl0 : 0 < l := (hζ.ell_pos hs).trans hl
  obtain ⟨hpa, hpb⟩ := comp_bounds hs hp
  have hat : a < t := hpa.trans_lt ht.1
  -- the last point of `[t, β]` where `G ≥ G t`
  set S := {u ∈ Icc t p.2 | l * (u - t) ≤ H hs ζ u - H hs ζ t} with hS
  have htS : t ∈ S := ⟨⟨le_rfl, ht.2.le⟩, by simp⟩
  have hSb : BddAbove S := ⟨p.2, fun u hu => hu.1.2⟩
  have hut : t ≤ sSup S := le_csSup hSb htS
  have hup : sSup S ≤ p.2 := csSup_le ⟨t, htS⟩ fun u hu => hu.1.2
  have huS : l * (sSup S - t) ≤ H hs ζ (sSup S) - H hs ζ t := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨u, hu, hu'⟩ := exists_lt_of_lt_csSup ⟨t, htS⟩
      (show sSup S - ε / l < sSup S by linarith [div_pos hε hl0])
    have h1 := H_sub_nonneg hs hζ (hat.le.trans hu.1.1) (le_csSup hSb hu)
    have h2 := hu.2
    have h3 : l * (sSup S - ε / l) ≤ l * u := by gcongr
    rw [mul_sub, mul_div_cancel₀ _ hl0.ne'] at h3
    nlinarith
  rcases hup.eq_or_lt with h | h
  · rw [h] at huS; exact huS
  · exfalso
    obtain ⟨_, v, hv, hv'⟩ := hp.2.1 ⟨ht.1.trans_le hut, h⟩
    rcases le_or_gt v p.2 with hvp | hvp
    · have : v ∈ S := ⟨⟨hut.trans hv.1.le, hvp⟩, by nlinarith⟩
      exact absurd (le_csSup hSb this) (not_le.2 hv.1)
    · have h1 := le_of_notMem_O hs hζ hl (hat.le.trans ht.2.le) hp.2.2.2 ⟨hvp.le, hv.2⟩
      have : p.2 ∈ S := ⟨⟨ht.2.le, le_rfl⟩, by nlinarith⟩
      exact absurd (le_csSup hSb this) (not_le.2 h)

/-- On a component, `η((α, β]) = l (β - α)`. -/
lemma H_comp (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {l : ℝ} (hl : ell < l)
    {p : ℝ × ℝ} (hp : p ∈ comps (O hs ζ l)) :
    H hs ζ p.2 - H hs ζ p.1 = l * (p.2 - p.1) := by
  obtain ⟨hpa, hpb⟩ := comp_bounds hs hp
  apply le_antisymm (le_of_notMem_O hs hζ hl hpa hp.2.2.1 ⟨hp.1.le, hpb⟩)
  have h1 : Tendsto (fun t => l * (p.2 - t)) (𝓝[>] p.1) (𝓝 (l * (p.2 - p.1))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    apply Continuous.tendsto; fun_prop
  have h2 := (tendsto_H hs hζ ⟨hpa, hp.1.trans_le hpb⟩).const_sub (H hs ζ p.2)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioo_mem_nhdsGT hp.1] with t ht using G_le_right hs hζ hl hp ht

/-- The components are short: `l (β - α) ≤ Z`. -/
lemma comp_length (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {l : ℝ} (hl : ell < l)
    {p : ℝ × ℝ} (hp : p ∈ comps (O hs ζ l)) : l * (p.2 - p.1) ≤ Z := by
  obtain ⟨hpa, hpb⟩ := comp_bounds hs hp
  rw [← H_comp hs hζ hl hp]
  exact (H_sub_le_weight hs hζ hpa hp.1.le hpb).trans (hζ.le _ ⟨hpa.trans hp.1.le, hpb⟩)

/-! ### Outside the components -/

/-- `η` has no atom outside `O'`. -/
lemma eta_singleton (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {l : ℝ} (hl : 0 < l)
    {v : ℝ} (hv : v ∈ Ioc a b) (hvO : v ∉ O' hs ζ l) : eta hs ζ {v} = 0 := by
  by_contra hne
  set c := (eta hs ζ {v}).toReal with hc
  have hc0 : 0 < c := ENNReal.toReal_pos hne (eta_ne_top hs hζ _)
  have key : ∀ t ∈ Ioo a v, v - c / l < t → t ∈ O hs ζ l := by
    intro t ht h
    refine ⟨⟨ht.1, ht.2.trans_le hv.2⟩, v, ⟨ht.2, hv.2⟩, ?_⟩
    have h1 : c ≤ H hs ζ v - H hs ζ t := by
      rw [H_sub_eq hs hζ ht.1.le ht.2.le]
      exact ENNReal.toReal_mono (eta_ne_top hs hζ _)
        (measure_mono (singleton_subset_iff.2 ⟨ht.2, le_rfl⟩))
    have h2 : l * (v - t) < l * (c / l) := by gcongr; linarith
    rw [mul_div_cancel₀ _ hl.ne'] at h2
    linarith
  obtain ⟨t, ht, ht'⟩ := exists_between
    (show max a (v - c / l) < v from max_lt hv.1 (by linarith [div_pos hc0 hl]))
  have hta := (le_max_left _ _).trans_lt ht
  have htc := (le_max_right _ _).trans_lt ht
  obtain ⟨p, hp, hpt⟩ := exists_comp (isOpen_O hs hζ l) (O_subset_Ioo hs ζ l)
    (key t ⟨hta, ht'⟩ htc)
  refine hvO (mem_biUnion hp ⟨hpt.1.trans ht', ?_⟩)
  by_contra h
  push Not at h
  exact hp.2.2.2 (key p.2 ⟨hta.trans hpt.2, h⟩ (htc.trans hpt.2))

/-- The part of `(a, b]` outside `O'`. -/
def P (hs : IsFiber a b s) (ζ : ℝ → ℝ) (l : ℝ) : Set ℝ := Ioc a b \ O' hs ζ l

lemma eta_P_Ioi (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {l : ℝ} (hl : ell < l)
    {c d t : ℝ} (ht : t ∈ P hs ζ l ∩ Ioo c d) :
    eta hs ζ (P hs ζ l ∩ Ioo c d ∩ Ici t) ≤ ENNReal.ofReal (l * (d - c)) := by
  have hl0 : 0 < l := (hζ.ell_pos hs).trans hl
  have htm : t ≤ min b d := le_min ht.1.1.2 ht.2.2.le
  have hsub : P hs ζ l ∩ Ioo c d ∩ Ici t ⊆ {t} ∪ Ioc t (min b d) := by
    rintro x ⟨⟨hx1, hx2⟩, hx3⟩
    rcases (mem_Ici.1 hx3).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, le_min hx1.1.2 hx2.2.le⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [eta_singleton hs hζ hl0 ht.1.1 ht.1.2, zero_add, eta_Ioc hs hζ ht.1.1.1.le htm]
  apply ENNReal.ofReal_le_ofReal
  refine (le_of_notMem_O hs hζ hl ht.1.1.1.le (fun h => ht.1.2 (O_subset_O' hs hζ l h))
    ⟨htm, min_le_left _ _⟩).trans ?_
  have := min_le_right b d
  have := ht.2.1
  gcongr

/-- `η(P ∩ W) ≤ l |W|` for every open interval `W`. -/
lemma eta_P_Ioo (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {l : ℝ} (hl : ell < l)
    (c d : ℝ) : eta hs ζ (P hs ζ l ∩ Ioo c d) ≤ ENNReal.ofReal (l * (d - c)) := by
  rcases (P hs ζ l ∩ Ioo c d).eq_empty_or_nonempty with h | hne
  · rw [h]; simp
  have hb : BddBelow (P hs ζ l ∩ Ioo c d) := ⟨a, fun x hx => hx.1.1.1.le⟩
  by_cases hi : sInf (P hs ζ l ∩ Ioo c d) ∈ P hs ζ l ∩ Ioo c d
  · refine le_trans (measure_mono fun x hx => ?_) (eta_P_Ioi hs hζ hl hi)
    exact ⟨hx, csInf_le hb hx⟩
  · obtain ⟨u, hu, hu', huS⟩ := exists_seq_tendsto_sInf hne hb
    have hcover : P hs ζ l ∩ Ioo c d = ⋃ n, (P hs ζ l ∩ Ioo c d ∩ Ici (u n)) := by
      ext x
      simp only [mem_iUnion]
      refine ⟨fun hx => ?_, fun ⟨_, hx⟩ => hx.1⟩
      have : sInf (P hs ζ l ∩ Ioo c d) < x :=
        lt_of_le_of_ne (csInf_le hb hx) fun h => hi (h ▸ hx)
      obtain ⟨n, hn⟩ := (hu'.eventually_lt_const this).exists
      exact ⟨n, hx, hn.le⟩
    have hmono : Monotone fun n => P hs ζ l ∩ Ioo c d ∩ Ici (u n) := fun m n hmn =>
      inter_subset_inter_right _ (Ici_subset_Ici.2 (hu hmn))
    rw [hcover, hmono.measure_iUnion]
    exact iSup_le fun n => eta_P_Ioi hs hζ hl (huS n)

/-- `η ≤ l dt` on `P`. -/
lemma eta_P_le (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {l : ℝ} (hl : ell < l)
    {A : Set ℝ} (hA : A ⊆ P hs ζ l) : eta hs ζ A ≤ ENNReal.ofReal l * volume A := by
  have hl0 : 0 < l := (hζ.ell_pos hs).trans hl
  rw [Set.measure_eq_iInf_isOpen A volume, ENNReal.mul_iInf_of_ne (by simpa using hl0) (by simp)]
  refine le_iInf fun U => ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa using hl0) (by simp)]
  refine le_iInf fun hAU => ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa using hl0) (by simp)]
  refine le_iInf fun hU => ?_
  set W := U ∩ Ioo a (b + 1) with hW
  have hWo : IsOpen W := hU.inter isOpen_Ioo
  have hWc : W ⊆ Ioo a (b + 1) := inter_subset_right
  have hAW : A ⊆ W := fun x hx => ⟨hAU hx, (hA hx).1.1, by linarith [(hA hx).1.2]⟩
  have hcnt := comps_countable W
  have hvol : volume W = ∑' p : comps W, volume (Ioo p.1.1 p.1.2) := by
    conv_lhs => rw [← iUnion_comps hWo hWc]
    exact measure_biUnion hcnt ((comps_disjoint W).mono fun p => Ioo_subset_Ioc_self)
      fun _ _ => measurableSet_Ioo
  calc eta hs ζ A ≤ eta hs ζ (⋃ p ∈ comps W, P hs ζ l ∩ Ioo p.1 p.2) := by
        apply measure_mono
        intro x hx
        obtain ⟨p, hp, h⟩ := exists_comp hWo hWc (hAW hx)
        exact mem_biUnion hp ⟨hA hx, h⟩
    _ ≤ ∑' p : comps W, eta hs ζ (P hs ζ l ∩ Ioo p.1.1 p.1.2) := measure_biUnion_le _ hcnt _
    _ ≤ ∑' p : comps W, ENNReal.ofReal l * volume (Ioo p.1.1 p.1.2) := by
        refine tsum_le_tsum fun p => ?_
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul hl0.le]
        exact eta_P_Ioo hs hζ hl _ _
    _ = ENNReal.ofReal l * volume W := by rw [ENNReal.tsum_mul_left, hvol]
    _ ≤ ENNReal.ofReal l * volume U := by gcongr; exact inter_subset_left

/-- The singular part of `η` is carried by `O'`. -/
lemma singularPart_compl_O' (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {l : ℝ}
    (hl : ell < l) : (eta hs ζ).singularPart volume (O' hs ζ l)ᶜ = 0 := by
  obtain ⟨N, hN, h1, h2⟩ := Measure.mutuallySingular_singularPart (eta hs ζ) volume
  have hle := Measure.singularPart_le (eta hs ζ) volume
  have h3 : eta hs ζ (P hs ζ l ∩ Nᶜ) = 0 := by
    have := eta_P_le hs hζ hl (A := P hs ζ l ∩ Nᶜ) inter_subset_left
    rw [measure_mono_null inter_subset_right h2, mul_zero] at this
    exact le_antisymm this bot_le
  refine measure_mono_null (t := (Ioc a b)ᶜ ∪ (N ∪ (P hs ζ l ∩ Nᶜ))) ?_ ?_
  · intro x hx
    by_cases h : x ∈ Ioc a b
    · by_cases h' : x ∈ N
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨⟨h, hx⟩, h'⟩)
    · exact Or.inl h
  · refine measure_union_null ?_ (measure_union_null h1 ?_)
    · exact le_antisymm ((hle _).trans (eta_compl hs hζ).le) bot_le
    · exact le_antisymm ((hle _).trans h3.le) bot_le

/-! ### The density `g` -/

lemma rnDeriv_nu_zero (hs : IsFiber a b s) :
    ∀ᵐ t, t ∉ Icc a b → (nu hs).rnDeriv volume t = 0 := by
  have h : ∫⁻ t in (Icc a b)ᶜ, (nu hs).rnDeriv volume t ∂volume = 0 :=
    le_antisymm ((Measure.setLIntegral_rnDeriv_le _).trans (nu_compl hs).le) bot_le
  rw [lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _),
    Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc.compl] at h
  exact h

/-- Almost everywhere, `g = ζ s'`. -/
theorem g_ae_eq (hs : IsFiber a b s) (ζ : ℝ → ℝ) :
    g hs ζ =ᵐ[volume] fun t => ζ t * deriv s t := by
  filter_upwards [hs.mono.ae_hasDerivAt] with t ht
  rw [g, ht.deriv, nu]

/-- `g` is the density of the absolutely continuous part of `η`. -/
theorem rnDeriv_eta (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) :
    (eta hs ζ).rnDeriv volume =ᵐ[volume] fun t => ENNReal.ofReal (g hs ζ t) := by
  rw [eta_eq_ext hs ζ]
  have h := Measure.rnDeriv_withDensity_left (μ := nu hs) (ν := volume)
    (f := fun t => ENNReal.ofReal (ext a b ζ t))
    (measurable_ext hs hζ).ennreal_ofReal.aemeasurable (by simp)
  filter_upwards [h, rnDeriv_nu_zero hs, Measure.rnDeriv_lt_top (nu hs) volume] with t h1 h2 h3
  rw [h1, g]
  by_cases ht : t ∈ Icc a b
  · rw [ext_eq ht, ENNReal.ofReal_mul (hζ.nonneg ht), ENNReal.ofReal_toReal h3.ne]
  · simp [h2 ht]

/-- **Last claim of the lemma**: for every `l > 0`, `g ≤ l` almost everywhere off `E l`
(on the whole line; no property of `ζ` is needed). -/
theorem g_le_of_notMem_E (hs : IsFiber a b s) (ζ : ℝ → ℝ) (hr : 0 < r₁) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ t, t ∉ E a b s ζ r₁ l → g hs ζ t ≤ l := by
  have hae : ∀ᵐ t : ℝ, t ≠ a ∧ t ≠ b := by
    have h1 : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff]
    have h2 : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff]
    exact h1.and h2
  filter_upwards [hs.mono.ae_hasDerivAt, rnDeriv_nu_zero hs, hae] with t ht h0 hne htE
  by_cases htI : t ∈ Icc a b
  swap
  · rw [g, h0 htI]; simpa using hl.le
  have hto : t ∈ Ioo a b := ⟨lt_of_le_of_ne htI.1 hne.1.symm, lt_of_le_of_ne htI.2 hne.2⟩
  by_contra hlt
  push Not at hlt
  -- derivative of `r ↦ s (t + r ζ t)` at `0`
  have hd : HasDerivAt (fun r => s (t + r * ζ t)) (g hs ζ t) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => t + r * ζ t) (ζ t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ζ t)).const_add t
    have h2 : HasDerivAt s ((nu hs).rnDeriv volume t).toReal (t + 0 * ζ t) := by
      simpa [nu] using ht
    have h3 := h2.comp (0 : ℝ) h1
    rw [g, mul_comm]; exact h3
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Ioi (0 : ℝ)) => (ne_of_gt hx : x ≠ 0)))
  obtain ⟨r, hr1, hr2⟩ :=
    ((hsl.eventually_const_lt hlt).and (Ioo_mem_nhdsGT hr)).exists
  refine htE ((mem_E_iff hs hr hl).2 ⟨hto, r, ⟨hr2.1, hr2.2.le⟩, ?_⟩)
  rw [slope_def_field, sub_zero, lt_div_iff₀ hr2.1] at hr1
  simpa using hr1

/-! ### The rising sun inequality -/

/-- The estimate on one component. -/
lemma comp_lintegral (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) {l : ℝ} (hl : ell < l)
    {C : ℝ} {J : ℝ → ℝ} (hJpos : ∀ t ∈ Icc a b, 0 < J t)
    (hJ : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, J t ≤ Real.exp (C * |t - t'|) * J t') (hC : 0 ≤ C)
    {p : ℝ × ℝ} (hp : p ∈ comps (O hs ζ l)) :
    ∫⁻ t in Ioc p.1 p.2, ENNReal.ofReal (J t) ∂(eta hs ζ) ≤
      ENNReal.ofReal (Real.exp (C * Z / l) * l) *
        ∫⁻ t in Ioo p.1 p.2, ENNReal.ofReal (J t) := by
  have hl0 : 0 < l := (hζ.ell_pos hs).trans hl
  obtain ⟨hpa, hpb⟩ := comp_bounds hs hp
  have hlen := comp_length hs hζ hl hp
  have hpp : 0 < p.2 - p.1 := sub_pos.2 hp.1
  set K := Real.exp (C * Z / l) with hK
  have hpt : ∀ t' ∈ Ioo p.1 p.2, ∫⁻ t in Ioc p.1 p.2, ENNReal.ofReal (J t) ∂(eta hs ζ) ≤
      ENNReal.ofReal (K * l * (p.2 - p.1)) * ENNReal.ofReal (J t') := by
    intro t' ht'
    have ht'm : t' ∈ Icc a b := ⟨hpa.trans ht'.1.le, ht'.2.le.trans hpb⟩
    have hJ0 : 0 ≤ J t' := (hJpos t' ht'm).le
    calc ∫⁻ t in Ioc p.1 p.2, ENNReal.ofReal (J t) ∂(eta hs ζ)
        ≤ ∫⁻ _ in Ioc p.1 p.2, ENNReal.ofReal (K * J t') ∂(eta hs ζ) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_
          refine (hJ t ⟨hpa.trans ht.1.le, ht.2.trans hpb⟩ t' ht'm).trans ?_
          gcongr
          rw [hK, mul_div_assoc]
          gcongr
          rw [le_div_iff₀ hl0]
          have : |t - t'| ≤ p.2 - p.1 :=
            abs_le.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩
          nlinarith
      _ = ENNReal.ofReal (K * J t') * ENNReal.ofReal (l * (p.2 - p.1)) := by
          rw [setLIntegral_const, eta_Ioc hs hζ hpa hp.1.le, H_comp hs hζ hl hp]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hd0 : ENNReal.ofReal (p.2 - p.1) ≠ 0 := by simpa using hp.1
  rw [← ENNReal.mul_le_mul_iff_left hd0 ENNReal.ofReal_ne_top]
  calc (∫⁻ t in Ioc p.1 p.2, ENNReal.ofReal (J t) ∂(eta hs ζ)) * ENNReal.ofReal (p.2 - p.1)
      = ∫⁻ _ in Ioo p.1 p.2, (∫⁻ t in Ioc p.1 p.2, ENNReal.ofReal (J t) ∂(eta hs ζ)) := by
        rw [setLIntegral_const, Real.volume_Ioo]
    _ ≤ ∫⁻ t' in Ioo p.1 p.2, ENNReal.ofReal (K * l * (p.2 - p.1)) * ENNReal.ofReal (J t') :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
        ring

/-- **Rising sun lemma** (Lemma 8.6), on one fiber. Let `s` be the time function on the fiber
`(a, b)`, `ζ` a weight with Lipschitz constant `ell` and bound `Z` (`Z = exp K₁` in the article),
and `J > 0` a density with `J t ≤ exp (C |t - t'|) J t'` on `[a, b]` (this is what
`|(log J)'| ≤ C` gives, see `rising_sun_of_deriv`). For `0 < δ ≤ 1/2` and `l > max (ell/δ, 2/r₁)`,
`∫ J dηˢ + ∫_{E l} g J dt ≤ exp (C Z / l) · l · ∫_{E ((1-δ) l)} J dt`.
Here `ηˢ` is the singular part of `η = ζ ν` on the whole line, atoms at the ends included.
The integrals are Lebesgue integrals of non-negative functions, with values in `[0, ∞]`. -/
theorem rising_sun (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) (hr : 0 < r₁)
    {C : ℝ} {J : ℝ → ℝ} (hJ0 : ∀ t ∈ Icc a b, 0 < J t)
    (hJ : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, J t ≤ Real.exp (C * |t - t'|) * J t')
    {δ l : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hl : max (ell / δ) (2 / r₁) < l) :
    ∫⁻ t, ENNReal.ofReal (J t) ∂((eta hs ζ).singularPart volume) +
        ∫⁻ t in E a b s ζ r₁ l, ENNReal.ofReal (g hs ζ t * J t) ≤
      ENNReal.ofReal (Real.exp (C * Z / l) * l) *
        ∫⁻ t in E a b s ζ r₁ ((1 - δ) * l), ENNReal.ofReal (J t) := by
  have hell := hζ.ell_pos hs
  have hl1 : ell < l := by
    have h1 : ell < δ * l := by
      have := (le_max_left _ _).trans_lt hl; rwa [div_lt_iff₀ hδ, mul_comm] at this
    nlinarith
  have hl0 : 0 < l := hell.trans hl1
  have hC : 0 ≤ C := by
    have ha : a ∈ Icc a b := ⟨le_rfl, hs.lt.le⟩
    have hb : b ∈ Icc a b := ⟨hs.lt.le, le_rfl⟩
    have h1 := hJ a ha b hb
    have h2 := hJ b hb a ha
    rw [abs_sub_comm] at h1
    have hd : 0 < |b - a| := abs_pos.2 (sub_pos.2 hs.lt).ne'
    by_contra hneg
    have h3 : Real.exp (C * |b - a|) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    have := hJ0 a ha
    have := hJ0 b hb
    nlinarith
  set ηs := (eta hs ζ).singularPart volume with hηs
  set J' : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (J t) with hJ'
  have hfin : IsFiniteMeasure (eta hs ζ) := ⟨(eta_ne_top hs hζ _).lt_top⟩
  -- the left side is at most the integral of `J` against `η` on `O'`
  have hsing : ∫⁻ t, J' t ∂ηs = ∫⁻ t in O' hs ζ l, J' t ∂ηs := by
    rw [Measure.restrict_eq_self_of_ae_mem]
    exact singularPart_compl_O' hs hζ hl1
  have hac : ∫⁻ t in E a b s ζ r₁ l, ENNReal.ofReal (g hs ζ t * J t) ≤
      ∫⁻ t in O' hs ζ l, J' t ∂(volume.withDensity ((eta hs ζ).rnDeriv volume)) := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
      (Measure.measurable_rnDeriv _ _) _ (measurableSet_O' hs ζ l)
      (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _))]
    refine (lintegral_mono_set
      ((E_subset_O hs hζ hr hl0).trans (O_subset_O' hs hζ l))).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_of_ae (rnDeriv_eta hs hζ), ae_restrict_mem
      (measurableSet_O' hs ζ l)] with t h1 htO
    rw [Pi.mul_apply, h1]
    obtain ⟨p, hp, htp⟩ := mem_iUnion₂.1 htO
    have hpb := comp_bounds hs hp
    rw [g, ENNReal.ofReal_mul (mul_nonneg (hζ.nonneg ⟨hpb.1.trans htp.1.le, htp.2.trans hpb.2⟩)
      ENNReal.toReal_nonneg)]
  have hdec : ∫⁻ t in O' hs ζ l, J' t ∂(eta hs ζ) = ∫⁻ t in O' hs ζ l, J' t ∂ηs +
      ∫⁻ t in O' hs ζ l, J' t ∂(volume.withDensity ((eta hs ζ).rnDeriv volume)) := by
    conv_lhs => rw [Measure.haveLebesgueDecomposition_add (eta hs ζ) volume]
    rw [Measure.restrict_add, lintegral_add_measure]
  have hcnt := comps_countable (O hs ζ l)
  calc ∫⁻ t, J' t ∂ηs + ∫⁻ t in E a b s ζ r₁ l, ENNReal.ofReal (g hs ζ t * J t)
      ≤ ∫⁻ t in O' hs ζ l, J' t ∂(eta hs ζ) := by rw [hsing, hdec]; gcongr
    _ = ∑' p : comps (O hs ζ l), ∫⁻ t in Ioc p.1.1 p.1.2, J' t ∂(eta hs ζ) :=
        lintegral_biUnion hcnt (fun _ _ => measurableSet_Ioc) (comps_disjoint _) _
    _ ≤ ∑' p : comps (O hs ζ l), ENNReal.ofReal (Real.exp (C * Z / l) * l) *
          ∫⁻ t in Ioo p.1.1 p.1.2, J' t :=
        tsum_le_tsum fun p => comp_lintegral hs hζ hl1 hJ0 hJ hC p.2
    _ = ENNReal.ofReal (Real.exp (C * Z / l) * l) * ∫⁻ t in O hs ζ l, J' t := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        conv_rhs => rw [← iUnion_comps (isOpen_O hs hζ l) (O_subset_Ioo hs ζ l)]
        exact (lintegral_biUnion hcnt (fun _ _ => measurableSet_Ioo)
          ((comps_disjoint _).mono fun p => Ioo_subset_Ioc_self) _).symm
    _ ≤ _ := by
        gcongr
        exact O_subset_E hs hζ hr hδ hδ' hl

/-- The right side of `rising_sun` is finite, so that the inequality is one between real
numbers. -/
theorem lintegral_E_lt_top (hs : IsFiber a b s) {C : ℝ} {J : ℝ → ℝ}
    (hJ : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, J t ≤ Real.exp (C * |t - t'|) * J t') (l : ℝ) :
    ∫⁻ t in E a b s ζ r₁ l, ENNReal.ofReal (J t) < ⊤ := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hs.lt.le⟩
  calc ∫⁻ t in E a b s ζ r₁ l, ENNReal.ofReal (J t)
      ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (J t) := lintegral_mono_set fun _ h => h.1
    _ ≤ ∫⁻ _ in Ioo a b, ENNReal.ofReal (Real.exp (|C| * (b - a)) * |J a|) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ENNReal.ofReal_le_ofReal ?_
        refine (hJ t ⟨ht.1.le, ht.2.le⟩ a ha).trans ?_
        have h1 : |t - a| ≤ b - a := by rw [abs_of_pos (sub_pos.2 ht.1)]; linarith [ht.2]
        have h2 : C * |t - a| ≤ |C| * (b - a) :=
          mul_le_mul (le_abs_self C) h1 (abs_nonneg _) (abs_nonneg _)
        calc _ ≤ Real.exp (C * |t - a|) * |J a| := by gcongr; exact le_abs_self _
          _ ≤ _ := by gcongr
    _ < ⊤ := by
        rw [setLIntegral_const, Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **Rising sun lemma** (Lemma 8.6), with the hypothesis on `J` in the form of the article:
`J > 0` is differentiable on `[a, b]` and `|(log J)'| = |J' / J| ≤ C`. -/
theorem rising_sun_of_deriv (hs : IsFiber a b s) (hζ : IsWeight a b ell Z ζ) (hr : 0 < r₁)
    {C : ℝ} {J J₁ : ℝ → ℝ} (hJ0 : ∀ t ∈ Icc a b, 0 < J t)
    (hJd : ∀ t ∈ Icc a b, HasDerivWithinAt J (J₁ t) (Icc a b) t)
    (hJC : ∀ t ∈ Icc a b, |J₁ t / J t| ≤ C)
    {δ l : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hl : max (ell / δ) (2 / r₁) < l) :
    ∫⁻ t, ENNReal.ofReal (J t) ∂((eta hs ζ).singularPart volume) +
        ∫⁻ t in E a b s ζ r₁ l, ENNReal.ofReal (g hs ζ t * J t) ≤
      ENNReal.ofReal (Real.exp (C * Z / l) * l) *
        ∫⁻ t in E a b s ζ r₁ ((1 - δ) * l), ENNReal.ofReal (J t) := by
  refine rising_sun hs hζ hr hJ0 (fun t ht t' ht' => ?_) hδ hδ' hl
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
    (f := fun x => Real.log (J x)) (fun x hx => (hJd x hx).log (hJ0 x hx).ne')
    (fun x hx => hJC x hx) ht' ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h1 := (le_abs_self _).trans h
  calc J t = Real.exp (Real.log (J t)) := (Real.exp_log (hJ0 t ht)).symm
    _ ≤ Real.exp (C * |t - t'| + Real.log (J t')) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log (hJ0 t' ht')]

/-! ### Sanity check: the hypotheses allow an atom at the upper end -/

/-- The function with a single jump, at the upper end `b = 1`, is allowed. -/
example : IsFiber 0 1 (fun t : ℝ => if t < 1 then 0 else 1) where
  lt := one_pos
  mono := by
    intro x y hxy
    dsimp only
    split_ifs <;> linarith
  rightCont := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds ht.2] with x hx
    exact (ite_eq_left hx).symm
  eq_zero := fun t ht => ite_eq_left (by linarith)
  eq_one := fun t ht => ite_eq_right (not_lt.2 ht)

/-- The weight `ζ t = t` on `(0, 1)`. -/
example : IsWeight 0 1 1 1 (fun t : ℝ => t) where
  mono := fun _ _ _ _ h => h
  zero := rfl
  pos := fun _ ht => ht.1
  le := fun _ ht => ht.2
  lip := fun _ _ _ _ _ => by linarith

end RisingSun
