module

public import Mathlib

/-!
# Absorption: a Gehring-type self-improvement with a gain of order `Λ^(-1/2)`

This file proves the abstract, measure-theoretic content of Lemma 8.7 ("Absorption") and of the
last two inequalities of Lemma 8.5.  A function `g > 0` (the weighted vertical slope `ζ f` of the
maximizer) and a function `F ≥ g` with superlevel sets `E_l = {F > l}` satisfy

* a *variation inequality* `∫_{E_l} (l/g - 2) ρ ≤ 0` for `l > 0`, with a density `m ≤ ρ ≤ M`;
* a *rising sun inequality* `∫_{E_l} g ≤ q₀ l |E_{(1-δ)l}|` for `l` above a threshold.

Both are hypotheses here; the article derives them from the geometry (Lemma 8.5, Lemma 8.6).
The conclusion is a bound for `∫ g^(1+e)` for `0 < e ≤ 1/(3 √Λ)`, `Λ = M/m`.

The proof is that of version 2 of the article: layer cake against `l^(p-1) dl`, truncation
`H = min(F, N)`, the variation inequality integrated with the weight `ρ` and combined pointwise with
Young's inequality, `N → ∞`.  The constant is `11`, and the exponents satisfy
`p² (1 + Λ) < (1 + √Λ)²`, which is (8.1).  Version 1 had the constant `25` and the condition
`2 - p² > (Λ - 1) 2^(p+1) (p-1)² / p`; both follow (`absorption_a_25`, `absorption_b_bvcond`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace Absorption

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The superlevel set `E_l = {F > l}`.  In the article `F = F_ζ` is the supremum over `0 < r ≤ r₁`
of the difference quotients `(s ∘ Φ_r^ζ - s) / r`; it may take the value `∞`. -/
def superlevel (F : Ω → ℝ≥0∞) (l : ℝ) : Set Ω := {z | ENNReal.ofReal l < F z}

/-- The variation inequality (8.5) of Lemma 8.5(b): for every `l > 0`,
`∫_{E_l} (l/g - 2) ρ dμ ≤ 0`, the integral being convergent.  (In the article it comes from the
first variation of the entropy; here it is a hypothesis.) -/
def VariationInequality (μ : Measure Ω) (ρ g : Ω → ℝ) (F : Ω → ℝ≥0∞) : Prop :=
  ∀ l : ℝ, 0 < l →
    IntegrableOn (fun z => (l / g z - 2) * ρ z) (superlevel F l) μ ∧
      ∫ z in superlevel F l, (l / g z - 2) * ρ z ∂μ ≤ 0

/-- The function `κ(Λ) = (1 + √Λ)² / (2 √Λ)` of the contrast `Λ = M / m`. -/
noncomputable def contrastFactor (Λ : ℝ) : ℝ := (1 + √Λ) ^ 2 / (2 * √Λ)

lemma measurableSet_superlevel {F : Ω → ℝ≥0∞} (hF : Measurable F) (l : ℝ) :
    MeasurableSet (superlevel F l) := measurableSet_lt measurable_const hF

/-! ### Pointwise inequalities -/

lemma young {s w H g p : ℝ} (hs : 0 < s) (hw : 0 ≤ w) (hg : 0 < g) (hp : 1 < p) :
    s * (w * H) + w * H ≤
      s * (p / (2 * (p + 1))) * (w * H * H / g) + (p + 1) / (2 * p) * ((1 + s) ^ 2 / s) * (g * w) := by
  have key : s * (p / (2 * (p + 1))) * (w * H * H / g)
      + (p + 1) / (2 * p) * ((1 + s) ^ 2 / s) * (g * w) - (s * (w * H) + w * H)
      = w * (s * p * H - (p + 1) * (1 + s) * g) ^ 2 / (2 * p * (p + 1) * s * g) := by
    field_simp
    ring
  have : 0 ≤ w * (s * p * H - (p + 1) * (1 + s) * g) ^ 2 / (2 * p * (p + 1) * s * g) := by
    have : 0 < p := by linarith
    positivity
  linarith

lemma factor_le {s x : ℝ} (hs : 0 < s) (hx : 0 < x) (h1 : 1 ≤ s * x) (h2 : s ≤ x) :
    (1 + s) ^ 2 / s ≤ (1 + x) ^ 2 / x := by
  rw [div_le_div_iff₀ hs hx]
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1)]

lemma pointwise {m M r H g p : ℝ} (hm : 0 < m) (h1 : m ≤ r) (h2 : r ≤ M) (hg : 0 < g)
    (hH : 0 ≤ H) (hp : 1 < p) :
    r / √(m * M) * H ^ p + H ^ p ≤
      p / (2 * (p + 1) * √(m * M)) * (H ^ (p + 1) * (r / g))
        + (p + 1) / p * contrastFactor (M / m) * (g * H ^ (p - 1)) := by
  have hr : 0 < r := hm.trans_le h1
  have hM : 0 < M := hr.trans_le h2
  have e1 : H ^ p = H ^ (p - 1) * H := by
    rw [← Real.rpow_add_one' hH (by linarith)]; ring_nf
  have e2 : H ^ (p + 1) = H ^ (p - 1) * H * H := by
    rw [Real.rpow_add_one' hH (by linarith), e1]
  have hw : 0 ≤ H ^ (p - 1) := Real.rpow_nonneg hH _
  rw [e1, e2]
  set w := H ^ (p - 1)
  set ν := √(m * M)
  have hν : 0 < ν := Real.sqrt_pos.2 (by positivity)
  have hν2 : ν * ν = m * M := Real.mul_self_sqrt (by positivity)
  have hx : √(M / m) = M / ν := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    nlinarith
  have hs : 0 < r / ν := by positivity
  have hf : (1 + r / ν) ^ 2 / (r / ν) ≤ (1 + √(M / m)) ^ 2 / √(M / m) := by
    rw [hx]
    refine factor_le hs (by positivity) ?_ (by gcongr)
    rw [div_mul_div_comm, hν2, le_div_iff₀ (by positivity)]
    nlinarith
  have := young (H := H) hs hw hg hp
  have h3 : (p + 1) / (2 * p) * ((1 + r / ν) ^ 2 / (r / ν)) * (g * w)
      ≤ (p + 1) / (2 * p) * ((1 + √(M / m)) ^ 2 / √(M / m)) * (g * w) := by
    have : 0 < p := by linarith
    gcongr
  have e3 : (p + 1) / p * contrastFactor (M / m) * (g * w)
      = (p + 1) / (2 * p) * ((1 + √(M / m)) ^ 2 / √(M / m)) * (g * w) := by
    unfold contrastFactor
    have : √(M / m) ≠ 0 := by rw [hx]; positivity
    field_simp
  have e4 : p / (2 * (p + 1) * ν) * (w * H * H * (r / g))
      = r / ν * (p / (2 * (p + 1))) * (w * H * H / g) := by
    field_simp
  rw [e3, e4]
  linarith

/-! ### The variation inequality integrated over the levels -/

lemma level_step {μ : Measure Ω} {ρ g H : Ω → ℝ} (hρ : Measurable ρ) (hg : Measurable g)
    (hH : Measurable H) (hH0 : ∀ z, 0 ≤ H z) {p : ℝ} (hp : 1 < p)
    (hv : ∀ l : ℝ, 0 < l → ∫⁻ z in {z | l < H z}, ENNReal.ofReal (l * (ρ z / g z)) ∂μ
      ≤ 2 * ∫⁻ z in {z | l < H z}, ENNReal.ofReal (ρ z) ∂μ) :
    ENNReal.ofReal p * ∫⁻ z, ENNReal.ofReal (ρ z / g z) * ENNReal.ofReal (H z ^ (p + 1)) ∂μ
      ≤ ENNReal.ofReal (2 * (p + 1)) *
        ∫⁻ z, ENNReal.ofReal (ρ z) * ENNReal.ofReal (H z ^ p) ∂μ := by
  have hm1 : Measurable fun z => ENNReal.ofReal (ρ z / g z) := (hρ.div hg).ennreal_ofReal
  have hm2 : Measurable fun z => ENNReal.ofReal (ρ z) := hρ.ennreal_ofReal
  have i1 : ∫⁻ z, ENNReal.ofReal (ρ z / g z) * ENNReal.ofReal (H z ^ (p + 1)) ∂μ
      = ∫⁻ z, ENNReal.ofReal (H z ^ (p + 1)) ∂(μ.withDensity fun z => ENNReal.ofReal (ρ z / g z)) :=
    (lintegral_withDensity_eq_lintegral_mul _ hm1 (hH.pow_const _).ennreal_ofReal).symm
  have i2 : ∫⁻ z, ENNReal.ofReal (ρ z) * ENNReal.ofReal (H z ^ p) ∂μ
      = ∫⁻ z, ENNReal.ofReal (H z ^ p) ∂(μ.withDensity fun z => ENNReal.ofReal (ρ z)) :=
    (lintegral_withDensity_eq_lintegral_mul _ hm2 (hH.pow_const _).ennreal_ofReal).symm
  rw [i1, i2, lintegral_rpow_eq_lintegral_meas_lt_mul _ (ae_of_all _ hH0) hH.aemeasurable
      (by linarith : 0 < p + 1), lintegral_rpow_eq_lintegral_meas_lt_mul _ (ae_of_all _ hH0)
      hH.aemeasurable (by linarith : 0 < p)]
  have hle : ∫⁻ t in Ioi (0 : ℝ), (μ.withDensity fun z => ENNReal.ofReal (ρ z / g z)) {a | t < H a}
        * ENNReal.ofReal (t ^ (p + 1 - 1))
      ≤ ∫⁻ t in Ioi (0 : ℝ), 2 * ((μ.withDensity fun z => ENNReal.ofReal (ρ z)) {a | t < H a}
        * ENNReal.ofReal (t ^ (p - 1))) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    have hms : MeasurableSet {a | t < H a} := measurableSet_lt measurable_const hH
    rw [withDensity_apply _ hms, withDensity_apply _ hms]
    have e : t ^ (p + 1 - 1) = t * t ^ (p - 1) := by
      rw [mul_comm, ← Real.rpow_add_one ht.ne']; ring_nf
    have h1 : (∫⁻ a in {a | t < H a}, ENNReal.ofReal (ρ a / g a) ∂μ) * ENNReal.ofReal t
        ≤ 2 * ∫⁻ z in {z | t < H z}, ENNReal.ofReal (ρ z) ∂μ := by
      refine le_trans (le_of_eq ?_) (hv t ht)
      rw [mul_comm, ← lintegral_const_mul _ hm1]
      simp_rw [ENNReal.ofReal_mul ht.le]
    calc _ = (∫⁻ a in {a | t < H a}, ENNReal.ofReal (ρ a / g a) ∂μ) * ENNReal.ofReal t
          * ENNReal.ofReal (t ^ (p - 1)) := by rw [e, ENNReal.ofReal_mul ht.le, mul_assoc]
      _ ≤ (2 * ∫⁻ z in {z | t < H z}, ENNReal.ofReal (ρ z) ∂μ) * ENNReal.ofReal (t ^ (p - 1)) :=
          mul_le_mul_left h1 _
      _ = _ := mul_assoc _ _ _
  refine (mul_le_mul_right (mul_le_mul_right hle _) _).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ (by simp), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [ENNReal.ofReal_ofNat]
  ring

/-- `∫ H^p ≤ ((p+1)/p) κ(Λ) ∫ g H^(p-1)` -/
lemma power_le {μ : Measure Ω} [IsFiniteMeasure μ] {ρ g H : Ω → ℝ} (hρ : Measurable ρ)
    (hg : Measurable g) (hH : Measurable H) (hH0 : ∀ z, 0 ≤ H z) {N : ℝ} (hHN : ∀ z, H z ≤ N)
    {m M p : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hb : ∀ᵐ z ∂μ, m ≤ ρ z ∧ ρ z ≤ M)
    (hg0 : ∀ᵐ z ∂μ, 0 < g z) (hp : 1 < p)
    (hv : ∀ l : ℝ, 0 < l → ∫⁻ z in {z | l < H z}, ENNReal.ofReal (l * (ρ z / g z)) ∂μ
      ≤ 2 * ∫⁻ z in {z | l < H z}, ENNReal.ofReal (ρ z) ∂μ) :
    ∫⁻ z, ENNReal.ofReal (H z ^ p) ∂μ ≤ ENNReal.ofReal ((p + 1) / p * contrastFactor (M / m)) *
      ∫⁻ z, ENNReal.ofReal (g z * H z ^ (p - 1)) ∂μ := by
  have hM : 0 < M := hm.trans_le hmM
  set ν := √(m * M)
  have hν : 0 < ν := Real.sqrt_pos.2 (by positivity)
  have hp0 : 0 < p := by linarith
  have hk : 0 ≤ contrastFactor (M / m) := by unfold contrastFactor; positivity
  set A := ∫⁻ z, ENNReal.ofReal (ρ z) * ENNReal.ofReal (H z ^ p) ∂μ with hA
  set B := ∫⁻ z, ENNReal.ofReal (ρ z / g z) * ENNReal.ofReal (H z ^ (p + 1)) ∂μ with hB
  have mHp : ∀ s : ℝ, Measurable fun z => ENNReal.ofReal (H z ^ s) :=
    fun s => (hH.pow_const _).ennreal_ofReal
  have hN : ∀ z, 0 ≤ N := fun z => (hH0 z).trans (hHN z)
  have hAfin : A ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal M * ENNReal.ofReal (N ^ p) ∂μ) ?_ ?_
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _)
    · refine lintegral_mono_ae (hb.mono fun z hz => ?_)
      have := hz.2; have := hHN z; have := hH0 z
      gcongr
  have hstep := level_step hρ hg hH hH0 hp hv
  have hint : ENNReal.ofReal (1 / ν) * A + ∫⁻ z, ENNReal.ofReal (H z ^ p) ∂μ ≤
      ENNReal.ofReal (p / (2 * (p + 1) * ν)) * B
        + ENNReal.ofReal ((p + 1) / p * contrastFactor (M / m)) *
          ∫⁻ z, ENNReal.ofReal (g z * H z ^ (p - 1)) ∂μ := by
    have mA : Measurable fun z => ENNReal.ofReal (ρ z) * ENNReal.ofReal (H z ^ p) :=
      hρ.ennreal_ofReal.mul (mHp _)
    have mB : Measurable fun z => ENNReal.ofReal (ρ z / g z) * ENNReal.ofReal (H z ^ (p + 1)) :=
      (hρ.div hg).ennreal_ofReal.mul (mHp _)
    have mC : Measurable fun z => ENNReal.ofReal (g z * H z ^ (p - 1)) :=
      (hg.mul (hH.pow_const _)).ennreal_ofReal
    rw [hA, hB, ← lintegral_const_mul _ mA, ← lintegral_const_mul _ mB,
      ← lintegral_const_mul _ mC, ← lintegral_add_right _ (mHp _),
      ← lintegral_add_left (mB.const_mul _)]
    refine lintegral_mono_ae ?_
    filter_upwards [hb, hg0] with z hz hgz
    have hρz : 0 < ρ z := hm.trans_le hz.1
    have := hH0 z
    have h1 : ∀ s : ℝ, 0 ≤ H z ^ s := fun s => Real.rpow_nonneg (hH0 z) s
    have h2 := h1 p; have h3 := h1 (p + 1); have h4 := h1 (p - 1)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := pointwise hm hz.1 hz.2 hgz (hH0 z) hp
    calc _ = ρ z / ν * H z ^ p + H z ^ p := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hBA : ENNReal.ofReal (p / (2 * (p + 1) * ν)) * B ≤ ENNReal.ofReal (1 / ν) * A := by
    have e1 : p / (2 * (p + 1) * ν) = 1 / (2 * (p + 1) * ν) * p := by ring
    have e2 : 1 / ν = 1 / (2 * (p + 1) * ν) * (2 * (p + 1)) := by field_simp
    rw [e1, e2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      mul_assoc (ENNReal.ofReal _) _ B, mul_assoc (ENNReal.ofReal _) _ A]
    exact mul_le_mul_right hstep _
  have hfin : ENNReal.ofReal (1 / ν) * A ≠ ∞ := ENNReal.mul_ne_top (by simp) hAfin
  exact (ENNReal.add_le_add_iff_left hfin).1 (hint.trans (add_le_add_left hBA _))

/-! ### The rising sun inequality integrated over the levels, on one fiber -/

lemma fiber_sun {T : Type*} [MeasurableSpace T] {ν : Measure T} {g H : T → ℝ} (hg : Measurable g)
    (hH : Measurable H) (hH0 : ∀ z, 0 ≤ H z) {L c δ p : ℝ} {K : ℝ≥0∞} (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hδ : δ < 1) (hp : 1 < p) (hK : ∫⁻ t, ENNReal.ofReal (g t) ∂ν ≤ K)
    (hs : ∀ l, L < l → ∫⁻ t in {t | l < H t}, ENNReal.ofReal (g t) ∂ν
      ≤ ENNReal.ofReal (c * l) * ν {t | (1 - δ) * l < H t}) :
    ∫⁻ t, ENNReal.ofReal (g t * H t ^ (p - 1)) ∂ν ≤ ENNReal.ofReal (L ^ (p - 1)) * K +
      ENNReal.ofReal ((p - 1) / p * (c * (1 - δ) ^ (-p))) * ∫⁻ t, ENNReal.ofReal (H t ^ p) ∂ν := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hd : 0 < 1 - δ := by linarith
  have hgm : Measurable fun t => ENNReal.ofReal (g t) := hg.ennreal_ofReal
  have i1 : ∫⁻ t, ENNReal.ofReal (g t * H t ^ (p - 1)) ∂ν
      = ∫⁻ t, ENNReal.ofReal (H t ^ (p - 1)) ∂(ν.withDensity fun t => ENNReal.ofReal (g t)) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hgm (hH.pow_const _).ennreal_ofReal]
    refine lintegral_congr fun t => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul' (Real.rpow_nonneg (hH0 t) _)]
  have i2 : ENNReal.ofReal (L ^ (p - 1)) = ENNReal.ofReal (p - 1) * ∫⁻ l in Ioi (0 : ℝ),
      (Measure.dirac () {_a : Unit | l < L}) * ENNReal.ofReal (l ^ (p - 1 - 1)) := by
    rw [← lintegral_rpow_eq_lintegral_meas_lt_mul (Measure.dirac ()) (f := fun _ => L)
      (ae_of_all _ fun _ => hL) aemeasurable_const hp1]
    simp
  have i3 : ENNReal.ofReal ((1 - δ) ^ (-p)) * ∫⁻ t, ENNReal.ofReal (H t ^ p) ∂ν
      = ENNReal.ofReal p * ∫⁻ l in Ioi (0 : ℝ),
        ν {t | l < H t / (1 - δ)} * ENNReal.ofReal (l ^ (p - 1)) := by
    rw [← lintegral_rpow_eq_lintegral_meas_lt_mul ν (f := fun t => H t / (1 - δ))
      (ae_of_all _ fun t => div_nonneg (hH0 t) hd.le) (hH.div_const _).aemeasurable hp0,
      ← lintegral_const_mul _ (hH.pow_const _).ennreal_ofReal]
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.ofReal_mul (by positivity), Real.div_rpow (hH0 t) hd.le, Real.rpow_neg hd.le]
    congr 1; ring
  rw [i1, lintegral_rpow_eq_lintegral_meas_lt_mul _ (ae_of_all _ hH0) hH.aemeasurable hp1, i2]
  have mK : Measurable fun l : ℝ => (Measure.dirac () {_a : Unit | l < L})
      * ENNReal.ofReal (l ^ (p - 1 - 1)) := by
    refine Measurable.mul ?_ (measurable_id.pow_const _).ennreal_ofReal
    refine Antitone.measurable fun a b hab => measure_mono fun _ h => lt_of_le_of_lt hab h
  have mS : Measurable fun l : ℝ => ν {t | l < H t / (1 - δ)} * ENNReal.ofReal (l ^ (p - 1)) := by
    refine Measurable.mul ?_ (measurable_id.pow_const _).ennreal_ofReal
    refine Antitone.measurable fun a b hab => measure_mono fun _ h => lt_of_le_of_lt hab h
  have hle : ∫⁻ l in Ioi (0 : ℝ), (ν.withDensity fun t => ENNReal.ofReal (g t)) {a | l < H a}
        * ENNReal.ofReal (l ^ (p - 1 - 1))
      ≤ ∫⁻ l in Ioi (0 : ℝ), (K * ((Measure.dirac () {_a : Unit | l < L})
          * ENNReal.ofReal (l ^ (p - 1 - 1)))
        + ENNReal.ofReal c * (ν {t | l < H t / (1 - δ)} * ENNReal.ofReal (l ^ (p - 1)))) := by
    refine lintegral_mono_ae ?_
    have hne : ∀ᵐ l ∂(volume.restrict (Ioi (0 : ℝ))), l ≠ L := by
      refine ae_restrict_of_ae ?_
      simp [ae_iff]
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with l hl hl0
    have hl0 : 0 < l := hl0
    rw [withDensity_apply _ (measurableSet_lt measurable_const hH)]
    rcases lt_or_gt_of_ne hl with h | h
    · refine le_trans ?_ le_self_add
      have : Measure.dirac () {_a : Unit | l < L} = 1 := by simp [h]
      rw [this, one_mul]
      exact mul_le_mul_left ((setLIntegral_le_lintegral _ _).trans hK) _
    · refine le_trans ?_ le_add_self
      have e : l ^ (p - 1) = l * l ^ (p - 1 - 1) := by
        rw [mul_comm, ← Real.rpow_add_one hl0.ne']; ring_nf
      have e2 : {t | l < H t / (1 - δ)} = {t | (1 - δ) * l < H t} := by
        ext t; simp only [mem_ofPred_eq]; rw [lt_div_iff₀ hd, mul_comm]
      refine (mul_le_mul_left (hs l h) _).trans (le_of_eq ?_)
      rw [e, e2, ENNReal.ofReal_mul hl0.le, ENNReal.ofReal_mul hc]
      ring
  refine (mul_le_mul_right hle _).trans (le_of_eq ?_)
  rw [lintegral_add_left (mK.const_mul _), lintegral_const_mul _ mK, lintegral_const_mul _ mS]
  have e : (p - 1) / p * (c * (1 - δ) ^ (-p)) = (p - 1) * c * (1 / p) * (1 - δ) ^ (-p) := by ring
  rw [e, ENNReal.ofReal_mul (by positivity), mul_assoc (ENNReal.ofReal _) _ (∫⁻ _, _ ∂ν), i3,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hp1.le]
  have : ENNReal.ofReal (1 / p) * ENNReal.ofReal p = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hp0.ne', ENNReal.ofReal_one]
  generalize (∫⁻ l in Ioi (0 : ℝ), ν {t | l < H t / (1 - δ)} * ENNReal.ofReal (l ^ (p - 1))) = X
  generalize (∫⁻ l in Ioi (0 : ℝ), (Measure.dirac () {_a : Unit | l < L})
      * ENNReal.ofReal (l ^ (p - 1 - 1))) = Y
  calc _ = ENNReal.ofReal (p - 1) * Y * K + ENNReal.ofReal (p - 1) * ENNReal.ofReal c * 1 * X := by
        ring
    _ = _ := by rw [← this]; ring

/-! ### Absorption and passage to the limit -/

lemma absorb {a c R : ℝ≥0∞} {k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r)
    (h1 : a ≤ ENNReal.ofReal k * c) (h2 : c ≤ R + ENNReal.ofReal r * a) (hc : c ≠ ∞)
    (hkr : r * k < 1) : c ≤ ENNReal.ofReal (1 / (1 - r * k)) * R := by
  have hpos : 0 < 1 / (1 - r * k) := by
    have : 0 < 1 - r * k := by linarith
    positivity
  by_cases hR : R = ∞
  · rw [hR, ENNReal.mul_top (by simpa using hpos)]; exact le_top
  have h3 : c ≤ R + ENNReal.ofReal (r * k) * c := by
    refine h2.trans (add_le_add_right ?_ _)
    rw [ENNReal.ofReal_mul hr, mul_assoc]
    exact mul_le_mul_right h1 _
  have h4 := ENNReal.toReal_mono (by finiteness) h3
  rw [ENNReal.toReal_add hR (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h4
  rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_toReal hR, ← ENNReal.ofReal_mul hpos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
  linarith

/-- The truncation `min (F, N)`. -/
noncomputable def trunc (F : Ω → ℝ≥0∞) (N : ℕ) (z : Ω) : ℝ := (min (F z) (ENNReal.ofReal N)).toReal

omit [MeasurableSpace Ω] in
lemma trunc_nonneg (F : Ω → ℝ≥0∞) (N : ℕ) (z : Ω) : 0 ≤ trunc F N z := ENNReal.toReal_nonneg

omit [MeasurableSpace Ω] in
lemma trunc_le (F : Ω → ℝ≥0∞) (N : ℕ) (z : Ω) : trunc F N z ≤ N := by
  have := ENNReal.toReal_mono (by simp) (min_le_right (F z) (ENNReal.ofReal N))
  simpa [trunc] using this

lemma measurable_trunc {F : Ω → ℝ≥0∞} (hF : Measurable F) (N : ℕ) : Measurable (trunc F N) :=
  (hF.min measurable_const).ennreal_toReal

omit [MeasurableSpace Ω] in
lemma lt_trunc {F : Ω → ℝ≥0∞} {N : ℕ} {l : ℝ} (hl : 0 ≤ l) (z : Ω) :
    l < trunc F N z ↔ ENNReal.ofReal l < F z ∧ l < N := by
  unfold trunc
  rw [← ENNReal.ofReal_lt_iff_lt_toReal hl (by simp), lt_min_iff,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl]

lemma le_of_trunc {μ : Measure Ω} {g : Ω → ℝ} {F : Ω → ℝ≥0∞} (hg : Measurable g)
    (hF : Measurable F) (hg0 : ∀ᵐ z ∂μ, 0 < g z) (hgF : ∀ᵐ z ∂μ, ENNReal.ofReal (g z) ≤ F z)
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞}
    (h : ∀ N : ℕ, ∫⁻ z, ENNReal.ofReal (g z * trunc F N z ^ (p - 1)) ∂μ ≤ C) :
    ∫⁻ z, ENNReal.ofReal (g z ^ p) ∂μ ≤ C := by
  have hm : ∀ N : ℕ, Measurable fun z => ENNReal.ofReal (g z * trunc F N z ^ (p - 1)) :=
    fun N => (hg.mul ((measurable_trunc hF N).pow_const _)).ennreal_ofReal
  calc ∫⁻ z, ENNReal.ofReal (g z ^ p) ∂μ
      ≤ ∫⁻ z, liminf (fun N : ℕ => ENNReal.ofReal (g z * trunc F N z ^ (p - 1))) atTop ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hg0, hgF] with z h0 h1
        refine le_liminf_of_le (by isBoundedDefault) ?_
        obtain ⟨n, hn⟩ := exists_nat_ge (g z)
        filter_upwards [eventually_ge_atTop n] with N hN
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : g z ≤ trunc F N z := by
          have h3 : ENNReal.ofReal (g z) ≤ min (F z) (ENNReal.ofReal N) :=
            le_min h1 (ENNReal.ofReal_le_ofReal (hn.trans (by exact_mod_cast hN)))
          have := ENNReal.toReal_mono (by simp) h3
          rwa [ENNReal.toReal_ofReal h0.le] at this
        have e : g z ^ p = g z * g z ^ (p - 1) := by
          rw [mul_comm, ← Real.rpow_add_one h0.ne']; ring_nf
        rw [e]
        have : 0 ≤ p - 1 := by linarith
        gcongr
    _ ≤ liminf (fun N : ℕ => ∫⁻ z, ENNReal.ofReal (g z * trunc F N z ^ (p - 1)) ∂μ) atTop :=
        lintegral_liminf_le hm
    _ ≤ C := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨N, hN⟩ := hb.exists
        exact hN.trans (h N)

/-- The variation inequality in a form without subtraction. -/
lemma variation_lintegral {μ : Measure Ω} [IsFiniteMeasure μ] {ρ g : Ω → ℝ} {F : Ω → ℝ≥0∞}
    (hρ : Measurable ρ) {m M : ℝ} (hm : 0 < m)
    (hb : ∀ᵐ z ∂μ, m ≤ ρ z ∧ ρ z ≤ M) (hg0 : ∀ᵐ z ∂μ, 0 < g z)
    (hv : VariationInequality μ ρ g F) {l : ℝ} (hl : 0 < l) :
    ∫⁻ z in superlevel F l, ENNReal.ofReal (l * (ρ z / g z)) ∂μ
      ≤ 2 * ∫⁻ z in superlevel F l, ENNReal.ofReal (ρ z) ∂μ := by
  obtain ⟨hi, hle⟩ := hv l hl
  have hbE := ae_restrict_of_ae (s := superlevel F l) hb
  have hgE := ae_restrict_of_ae (s := superlevel F l) hg0
  have hρi : IntegrableOn ρ (superlevel F l) μ := by
    refine Integrable.of_bound hρ.aestronglyMeasurable M ?_
    filter_upwards [hbE] with z hz
    rw [Real.norm_of_nonneg (hm.le.trans hz.1)]; exact hz.2
  have h2 : IntegrableOn (fun z => l * (ρ z / g z)) (superlevel F l) μ := by
    refine (hi.add (hρi.const_mul 2)).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]; ring
  have h3 : ∫ z in superlevel F l, l * (ρ z / g z) ∂μ ≤ 2 * ∫ z in superlevel F l, ρ z ∂μ := by
    have : ∫ z in superlevel F l, (l / g z - 2) * ρ z ∂μ
        = ∫ z in superlevel F l, l * (ρ z / g z) ∂μ - ∫ z in superlevel F l, 2 * ρ z ∂μ := by
      rw [← integral_sub h2 (hρi.const_mul 2)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only; ring
    rw [this, integral_const_mul 2] at hle
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal h2, ← ofReal_integral_eq_lintegral_ofReal hρi]
  · calc _ ≤ ENNReal.ofReal (2 * ∫ z in superlevel F l, ρ z ∂μ) := ENNReal.ofReal_le_ofReal h3
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; simp
  · filter_upwards [hbE] with z hz using hm.le.trans hz.1
  · filter_upwards [hbE, hgE] with z hz hgz
    have := hm.trans_le hz.1
    positivity

/-- Everything except the rising sun inequality. -/
lemma conclude {μ : Measure Ω} [IsFiniteMeasure μ] {ρ g : Ω → ℝ} {F : Ω → ℝ≥0∞}
    (hρ : Measurable ρ) (hg : Measurable g) (hF : Measurable F) (hgi : Integrable g μ)
    (hg0 : ∀ᵐ z ∂μ, 0 < g z) (hgF : ∀ᵐ z ∂μ, ENNReal.ofReal (g z) ≤ F z)
    {m M p q : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hb : ∀ᵐ z ∂μ, m ≤ ρ z ∧ ρ z ≤ M)
    (hv : VariationInequality μ ρ g F) (hp : 1 < p) (hq : 0 ≤ q)
    (hpq : q * (p ^ 2 - 1) * contrastFactor (M / m) < p ^ 2) {R : ℝ≥0∞}
    (hs : ∀ N : ℕ, ∫⁻ z, ENNReal.ofReal (g z * trunc F N z ^ (p - 1)) ∂μ ≤ R +
      ENNReal.ofReal ((p - 1) / p * q) * ∫⁻ z, ENNReal.ofReal (trunc F N z ^ p) ∂μ) :
    ∫⁻ z, ENNReal.ofReal (g z ^ p) ∂μ ≤
      ENNReal.ofReal (p ^ 2 / (p ^ 2 - q * (p ^ 2 - 1) * contrastFactor (M / m))) * R := by
  have hp0 : 0 < p := by linarith
  have hk : 0 ≤ contrastFactor (M / m) := by unfold contrastFactor; positivity
  have e : (p - 1) / p * q * ((p + 1) / p * contrastFactor (M / m))
      = q * (p ^ 2 - 1) * contrastFactor (M / m) / p ^ 2 := by field_simp; ring
  have hlt : (p - 1) / p * q * ((p + 1) / p * contrastFactor (M / m)) < 1 := by
    rw [e, div_lt_one (by positivity)]; exact hpq
  have e2 : p ^ 2 / (p ^ 2 - q * (p ^ 2 - 1) * contrastFactor (M / m))
      = 1 / (1 - (p - 1) / p * q * ((p + 1) / p * contrastFactor (M / m))) := by
    have : p ^ 2 - q * (p ^ 2 - 1) * contrastFactor (M / m) ≠ 0 := by linarith
    rw [e, ← div_div_div_cancel_right₀ (pow_pos hp0 2).ne' (p ^ 2), sub_div, div_self (by positivity)]
  rw [e2]
  refine le_of_trunc hg hF hg0 hgF hp fun N => ?_
  refine absorb (by positivity)
    (mul_nonneg (div_nonneg (by linarith) hp0.le) hq)
    (power_le hρ hg (measurable_trunc hF N) (trunc_nonneg F N) (trunc_le F N) hm hmM hb hg0 hp
      fun l hl => ?_) (hs N) ?_ hlt
  · by_cases hlN : l < N
    · have : {z | l < trunc F N z} = superlevel F l := by
        ext z; simp [lt_trunc hl.le, superlevel, hlN]
      rw [this]
      exact variation_lintegral hρ hm hb hg0 hv hl
    · have : {z | l < trunc F N z} = ∅ := by
        ext z; simp only [mem_ofPred_eq, lt_trunc hl.le, mem_empty_iff_false]; tauto
      simp [this]
  · have hfin : ∫⁻ z, ENNReal.ofReal (g z) * ENNReal.ofReal ((N : ℝ) ^ (p - 1)) ∂μ ≠ ∞ := by
      rw [lintegral_mul_const _ hg.ennreal_ofReal]
      refine ENNReal.mul_ne_top ?_ (by simp)
      exact hgi.lintegral_lt_top.ne
    refine ne_top_of_le_ne_top hfin (lintegral_mono fun z => ?_)
    rw [ENNReal.ofReal_mul' (Real.rpow_nonneg (trunc_nonneg F N z) _)]
    have := trunc_nonneg F N z; have := trunc_le F N z
    have : 0 ≤ p - 1 := by linarith
    gcongr

/-- the rising sun inequality for the truncation. -/
lemma sun_trunc {T : Type*} [MeasurableSpace T] {ν : Measure T} {g : T → ℝ} {F : T → ℝ≥0∞}
    {L c δ : ℝ} (hL : 0 ≤ L) (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hs : ∀ l, L < l → ∫⁻ t in superlevel F l, ENNReal.ofReal (g t) ∂ν
      ≤ ENNReal.ofReal (c * l) * ν (superlevel F ((1 - δ) * l))) (N : ℕ) (l : ℝ) (hl : L < l) :
    ∫⁻ t in {t | l < trunc F N t}, ENNReal.ofReal (g t) ∂ν
      ≤ ENNReal.ofReal (c * l) * ν {t | (1 - δ) * l < trunc F N t} := by
  have hl0 : 0 < l := hL.trans_lt hl
  by_cases hlN : l < N
  · have e1 : {z | l < trunc F N z} = superlevel F l := by
      ext z; simp [lt_trunc hl0.le, superlevel, hlN]
    have e2 : {z | (1 - δ) * l < trunc F N z} = superlevel F ((1 - δ) * l) := by
      have : (1 - δ) * l < N := lt_of_le_of_lt (by nlinarith) hlN
      ext z; simp [lt_trunc (mul_nonneg (by linarith : 0 ≤ 1 - δ) hl0.le), superlevel, this]
    rw [e1, e2]; exact hs l hl
  · have : {z | l < trunc F N z} = ∅ := by
      ext z; simp only [mem_ofPred_eq, lt_trunc hl0.le, mem_empty_iff_false]; tauto
    simp [this]

/-- General form for a measure which disintegrates along the first projection. -/
lemma absorption_disint {B T : Type*} [MeasurableSpace B] [MeasurableSpace T]
    {μ : Measure (B × T)} [IsFiniteMeasure μ] {β : Measure B} {κ : B → Measure T}
    (hdis : ∀ f : B × T → ℝ≥0∞, Measurable f → ∫⁻ z, f z ∂μ = ∫⁻ x, ∫⁻ t, f (x, t) ∂κ x ∂β)
    {ρ g : B × T → ℝ} {F : B × T → ℝ≥0∞}
    (hρ : Measurable ρ) (hg : Measurable g) (hF : Measurable F) (hgi : Integrable g μ)
    (hg0 : ∀ᵐ z ∂μ, 0 < g z) (hgF : ∀ᵐ z ∂μ, ENNReal.ofReal (g z) ≤ F z)
    {m M p c δ : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hb : ∀ᵐ z ∂μ, m ≤ ρ z ∧ ρ z ≤ M)
    (hv : VariationInequality μ ρ g F) (hp : 1 < p) (hc : 0 ≤ c) (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hpq : c * (1 - δ) ^ (-p) * (p ^ 2 - 1) * contrastFactor (M / m) < p ^ 2)
    {K : ℝ≥0∞} (hK : ∀ᵐ x ∂β, ∫⁻ t, ENNReal.ofReal (g (x, t)) ∂κ x ≤ K)
    {L : B → ℝ} (hLm : Measurable L) (hL : ∀ x, 0 ≤ L x)
    (hs : ∀ᵐ x ∂β, ∀ l, L x < l →
      ∫⁻ t in superlevel (fun t => F (x, t)) l, ENNReal.ofReal (g (x, t)) ∂κ x
        ≤ ENNReal.ofReal (c * l) * κ x (superlevel (fun t => F (x, t)) ((1 - δ) * l))) :
    ∫⁻ z, ENNReal.ofReal (g z ^ p) ∂μ ≤
      ENNReal.ofReal (p ^ 2 / (p ^ 2 - c * (1 - δ) ^ (-p) * (p ^ 2 - 1) * contrastFactor (M / m))) *
        (K * ∫⁻ x, ENNReal.ofReal (L x ^ (p - 1)) ∂β) := by
  have hq : 0 ≤ c * (1 - δ) ^ (-p) := mul_nonneg hc (Real.rpow_nonneg (by linarith) _)
  refine conclude hρ hg hF hgi hg0 hgF hm hmM hb hv hp hq hpq fun N => ?_
  have hH := measurable_trunc hF N
  have mL : Measurable fun x => ENNReal.ofReal (L x ^ (p - 1)) := (hLm.pow_const _).ennreal_ofReal
  have m1 : Measurable fun z => ENNReal.ofReal (g z * trunc F N z ^ (p - 1)) :=
    (hg.mul (hH.pow_const _)).ennreal_ofReal
  have m2 : Measurable fun z => ENNReal.ofReal (trunc F N z ^ p) := (hH.pow_const _).ennreal_ofReal
  rw [hdis _ m1, hdis _ m2]
  have : ∫⁻ x, ∫⁻ t, ENNReal.ofReal (g (x, t) * trunc F N (x, t) ^ (p - 1)) ∂κ x ∂β ≤
      ∫⁻ x, (ENNReal.ofReal (L x ^ (p - 1)) * K + ENNReal.ofReal ((p - 1) / p *
        (c * (1 - δ) ^ (-p))) * ∫⁻ t, ENNReal.ofReal (trunc F N (x, t) ^ p) ∂κ x) ∂β := by
    refine lintegral_mono_ae ?_
    filter_upwards [hK, hs] with x hKx hsx
    exact fiber_sun (hg.comp measurable_prodMk_left) (hH.comp measurable_prodMk_left)
      (fun t => trunc_nonneg F N (x, t)) (hL x) hc hδ hp hKx
      fun l hl => sun_trunc (hL x) hδ0 hδ hsx N l hl
  refine this.trans (le_of_eq ?_)
  rw [lintegral_add_left (mL.mul_const _), lintegral_mul_const _ mL, mul_comm K,
    lintegral_const_mul' _ _ (by simp)]

/-! ### The explicit constants -/

lemma explicit_q {e : ℝ} (h0 : 0 < e) (h1 : e ≤ 1 / 3) :
    Real.exp (1 / 150) * (1 - 1 / 50) ^ (-(1 + e)) ≤ 1.035 := by
  have h2 : Real.exp (1 / 150) ≤ 150 / 149 := by
    have := Real.one_sub_le_exp_neg (1 / 150)
    rw [Real.exp_neg] at this
    have h3 := Real.exp_pos (1 / 150)
    have h4 : (149 / 150 : ℝ) ≤ (Real.exp (1 / 150))⁻¹ := by linarith
    calc Real.exp (1 / 150) = ((Real.exp (1 / 150))⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (149 / 150 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
      _ = _ := by norm_num
  have h3 : ((1 : ℝ) - 1 / 50) ^ (-(1 + e)) ≤ 50 / 49 * (1 + 1 / 147) := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
      show ((1 : ℝ) - 1 / 50)⁻¹ = 1 + 1 / 49 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    have := rpow_one_add_le_one_add_mul_self (s := 1 / 49) (by norm_num) h0.le (by linarith)
    have h4 : (1 + 1 / 49 : ℝ) ^ e ≤ 1 + 1 / 147 := by linarith
    calc _ ≤ (1 + 1 / 49 : ℝ) * (1 + 1 / 147) := by gcongr
      _ = _ := by norm_num
  calc _ ≤ 150 / 149 * (50 / 49 * (1 + 1 / 147)) := by
        gcongr
    _ ≤ (1.035 : ℝ) := by norm_num

lemma exponent_le {Λ e : ℝ} (hΛ : 1 ≤ Λ) (h1 : e ≤ 1 / (3 * √Λ)) : e ≤ 1 / 3 := by
  have : 1 ≤ √Λ := Real.one_le_sqrt.2 hΛ
  exact h1.trans (by gcongr; linarith)

lemma explicit_contrast {Λ e : ℝ} (hΛ : 1 ≤ Λ) (h0 : 0 < e) (h1 : e ≤ 1 / (3 * √Λ)) :
    ((1 + e) ^ 2 - 1) * contrastFactor Λ ≤ (2 + e) * (3 * e + 1 / 3) / 2 := by
  have hx : 1 ≤ √Λ := Real.one_le_sqrt.2 hΛ
  unfold contrastFactor
  set x := √Λ
  have hx0 : 0 < x := by linarith
  have h2 : e * x ≤ 1 / 3 := by
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have h3 : e / x ≤ e := div_le_self h0.le hx
  have : ((1 + e) ^ 2 - 1) * ((1 + x) ^ 2 / (2 * x)) = (2 + e) * (e / x + 2 * e + e * x) / 2 := by
    field_simp; ring
  rw [this]
  gcongr
  linarith

lemma explicit_const {Λ e q : ℝ} (hΛ : 1 ≤ Λ) (h0 : 0 < e) (h1 : e ≤ 1 / (3 * √Λ))
    (hq : q ≤ 1.035) :
    q * ((1 + e) ^ 2 - 1) * contrastFactor Λ < (1 + e) ^ 2 ∧
      (1 + e) ^ 2 / ((1 + e) ^ 2 - q * ((1 + e) ^ 2 - 1) * contrastFactor Λ) ≤ 11 := by
  have h2 := explicit_contrast hΛ h0 h1
  have h3 := exponent_le hΛ h1
  have h4 : q * ((1 + e) ^ 2 - 1) * contrastFactor Λ ≤ 1.035 * ((2 + e) * (3 * e + 1 / 3) / 2) := by
    rw [mul_assoc]
    have : 0 ≤ contrastFactor Λ := by unfold contrastFactor; positivity
    have h5 : 0 ≤ ((1 + e) ^ 2 - 1) * contrastFactor Λ := mul_nonneg (by nlinarith) this
    gcongr
  have h5 : 11 * (1.035 * ((2 + e) * (3 * e + 1 / 3) / 2)) ≤ 10 * (1 + e) ^ 2 := by
    nlinarith [mul_nonneg h0.le (sub_nonneg.2 h3)]
  have h6 : 0 < (1 + e) ^ 2 := by positivity
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

/-! ### Statements: the consequences of the variation inequality -/

/-- **Variation inequality under density bounds** (Lemma 8.5(b), "if moreover" part, first
inequality).  If `m ≤ ρ ≤ M` and `Λ = M / m`, then
`∫_{E_l} (l/g - 2) ≤ (Λ - 1) ∫_{E_l} (2 - l/g)₊`, where the left integrand is integrable.
The variation inequality with the density `ρ` is the hypothesis `hv`. -/
theorem variation_density_bounds {μ : Measure Ω} [IsFiniteMeasure μ] {ρ g : Ω → ℝ}
    {F : Ω → ℝ≥0∞} (hg : Measurable g) {m M : ℝ} (hm : 0 < m)
    (hb : ∀ᵐ z ∂μ, m ≤ ρ z ∧ ρ z ≤ M) (hg0 : ∀ᵐ z ∂μ, 0 < g z)
    (hv : VariationInequality μ ρ g F) {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun z => l / g z - 2) (superlevel F l) μ ∧
      ∫ z in superlevel F l, (l / g z - 2) ∂μ
        ≤ (M / m - 1) * ∫ z in superlevel F l, max (2 - l / g z) 0 ∂μ := by
  obtain ⟨hi, hle⟩ := hv l hl
  have hbE := ae_restrict_of_ae (s := superlevel F l) hb
  have hgE := ae_restrict_of_ae (s := superlevel F l) hg0
  have hmeas : Measurable fun z => l / g z - 2 := (measurable_const.div hg).sub_const 2
  have hneg : IntegrableOn (fun z => max (2 - l / g z) 0) (superlevel F l) μ := by
    refine Integrable.of_bound ((measurable_const.sub (measurable_const.div hg)).max
      measurable_const).aestronglyMeasurable 2 ?_
    filter_upwards [hgE] with z hz
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    have : 0 ≤ l / g z := by positivity
    exact max_le (by linarith) (by norm_num)
  have h1 : IntegrableOn (fun z => l / g z - 2) (superlevel F l) μ := by
    refine Integrable.mono' (hi.norm.const_mul (1 / m)) hmeas.aestronglyMeasurable ?_
    filter_upwards [hbE] with z hz
    rw [norm_mul, Real.norm_of_nonneg (hm.le.trans hz.1)]
    calc ‖l / g z - 2‖ = 1 / m * (‖l / g z - 2‖ * m) := by field_simp
      _ ≤ _ := by have := hz.1; gcongr
  refine ⟨h1, ?_⟩
  have h2 : ∫ z in superlevel F l, (l / g z - 2) ∂μ ≤
      ∫ z in superlevel F l, (1 / m * ((l / g z - 2) * ρ z)
        + (M / m - 1) * max (2 - l / g z) 0) ∂μ := by
    refine integral_mono_ae h1 ((hi.const_mul _).add (hneg.const_mul _)) ?_
    filter_upwards [hbE] with z hz
    have e : 1 / m * ((l / g z - 2) * ρ z) = (l / g z - 2) * (ρ z / m) := by ring
    have a1 : 1 ≤ ρ z / m := (one_le_div hm).2 hz.1
    have a2 : ρ z / m ≤ M / m := by have := hz.2; gcongr
    rw [e]
    rcases le_total 0 (l / g z - 2) with h | h
    · rw [max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_left (by linarith)]; nlinarith
  rw [integral_add (hi.const_mul _) (hneg.const_mul _), integral_const_mul,
    integral_const_mul] at h2
  have : 1 / m * ∫ z in superlevel F l, (l / g z - 2) * ρ z ∂μ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  linarith

/-- **Volume of the superlevel sets** (Lemma 8.5(b), last inequality).  Under `m ≤ ρ ≤ M` and
the variation inequality, `|E_l| ≤ (1 + Λ) |{g > l/4}|` with `Λ = M / m`, for every `l > 0`. -/
theorem volume_superlevel_le {μ : Measure Ω} [IsFiniteMeasure μ] {ρ g : Ω → ℝ} {F : Ω → ℝ≥0∞}
    (hρ : Measurable ρ) (hg : Measurable g) (hF : Measurable F) {m M : ℝ} (hm : 0 < m)
    (hmM : m ≤ M) (hb : ∀ᵐ z ∂μ, m ≤ ρ z ∧ ρ z ≤ M) (hg0 : ∀ᵐ z ∂μ, 0 < g z)
    (hv : VariationInequality μ ρ g F) {l : ℝ} (hl : 0 < l) :
    μ (superlevel F l) ≤ ENNReal.ofReal (1 + M / m) * μ {z | l / 4 < g z} := by
  have hM : 0 < M := hm.trans_le hmM
  have h := variation_lintegral hρ hm hb hg0 hv hl
  set E := superlevel F l
  set G := {z | l / 4 < g z}
  have hE : MeasurableSet E := measurableSet_superlevel hF l
  have hG : MeasurableSet G := measurableSet_lt measurable_const hg
  set X := ∫⁻ z in E \ G, ENNReal.ofReal (ρ z) ∂μ with hX
  set Y := ∫⁻ z in E ∩ G, ENNReal.ofReal (ρ z) ∂μ with hY
  have hsplit : ∫⁻ z in E, ENNReal.ofReal (ρ z) ∂μ = Y + X :=
    (lintegral_inter_add_sdiff _ E hG).symm
  have hYle : Y ≤ ENNReal.ofReal M * μ (E ∩ G) := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae ((ae_restrict_of_ae hb).mono fun z hz => ENNReal.ofReal_le_ofReal hz.2)
  have hXle : X ≤ ENNReal.ofReal M * μ (E \ G) := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae ((ae_restrict_of_ae hb).mono fun z hz => ENNReal.ofReal_le_ofReal hz.2)
  have hXge : ENNReal.ofReal m * μ (E \ G) ≤ X := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae ((ae_restrict_of_ae hb).mono fun z hz => ENNReal.ofReal_le_ofReal hz.1)
  have hXfin : X ≠ ∞ := ne_top_of_le_ne_top (by finiteness) hXle
  have h4 : 4 * X ≤ ∫⁻ z in E \ G, ENNReal.ofReal (l * (ρ z / g z)) ∂μ := by
    rw [hX, ← lintegral_const_mul _ hρ.ennreal_ofReal]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hb, ae_restrict_of_ae hg0,
      ae_restrict_mem (hE.diff hG)] with z hz hgz hzE
    have h5 : g z ≤ l / 4 := not_lt.1 hzE.2
    have h6 : 0 < ρ z := hm.trans_le hz.1
    calc 4 * ENNReal.ofReal (ρ z) = ENNReal.ofReal (4 * ρ z) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; simp
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← mul_div_assoc, le_div_iff₀ hgz]
          nlinarith
  have h7 : 2 * X + 2 * X ≤ 2 * X + 2 * Y := by
    calc 2 * X + 2 * X = 4 * X := by ring
      _ ≤ _ := h4.trans (lintegral_mono_set sdiff_subset)
      _ ≤ _ := h
      _ = _ := by rw [hsplit]; ring
  have h8 : X ≤ Y :=
    (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1
      ((ENNReal.add_le_add_iff_left (by finiteness)).1 h7)
  have h9 : μ (E \ G) ≤ ENNReal.ofReal (M / m) * μ (E ∩ G) := by
    have h10 := hXge.trans (h8.trans hYle)
    calc μ (E \ G) = ENNReal.ofReal (1 / m) * (ENNReal.ofReal m * μ (E \ G)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hm.ne']; simp
      _ ≤ ENNReal.ofReal (1 / m) * (ENNReal.ofReal M * μ (E ∩ G)) := mul_le_mul_right h10 _
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  calc μ E = μ (E ∩ G) + μ (E \ G) := (measure_inter_add_sdiff E hG).symm
    _ ≤ μ (E ∩ G) + ENNReal.ofReal (M / m) * μ (E ∩ G) := by gcongr
    _ = ENNReal.ofReal (1 + M / m) * μ (E ∩ G) := by
        rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one]; ring
    _ ≤ _ := by gcongr; exact inter_subset_right

/-! ### Statements: absorption with a constant threshold -/

/-- **Absorption with a constant threshold, general constants.**  On a finite measure space let
`g > 0` be integrable, `F ≥ g`, `E_l = {F > l}`, and assume

* the variation inequality `∫_{E_l} (l/g - 2) ρ ≤ 0` for all `l > 0`, with `m ≤ ρ ≤ M`;
* the rising sun inequality `∫_{E_l} g ≤ q₀ l |E_{(1-δ)l}|` for all `l > L`.

If `q = q₀ (1-δ)^(-p)` satisfies `q (p² - 1) κ(M/m) < p²`, with `κ = contrastFactor`, then
`∫ g^p ≤ p² / (p² - q (p² - 1) κ(M/m)) · L^(p-1) ∫ g`. -/
theorem absorption_const {μ : Measure Ω} [IsFiniteMeasure μ] {ρ g : Ω → ℝ} {F : Ω → ℝ≥0∞}
    (hρ : Measurable ρ) (hg : Measurable g) (hF : Measurable F) (hgi : Integrable g μ)
    (hg0 : ∀ᵐ z ∂μ, 0 < g z) (hgF : ∀ᵐ z ∂μ, ENNReal.ofReal (g z) ≤ F z)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hb : ∀ᵐ z ∂μ, m ≤ ρ z ∧ ρ z ≤ M)
    (hv : VariationInequality μ ρ g F) {L q₀ δ : ℝ} (hL : 0 ≤ L) (hq₀ : 0 ≤ q₀) (hδ0 : 0 ≤ δ)
    (hδ : δ < 1)
    (hs : ∀ l, L < l → ∫⁻ z in superlevel F l, ENNReal.ofReal (g z) ∂μ
      ≤ ENNReal.ofReal (q₀ * l) * μ (superlevel F ((1 - δ) * l)))
    {p : ℝ} (hp : 1 < p)
    (hpq : q₀ * (1 - δ) ^ (-p) * (p ^ 2 - 1) * contrastFactor (M / m) < p ^ 2) :
    ∫⁻ z, ENNReal.ofReal (g z ^ p) ∂μ ≤
      ENNReal.ofReal (p ^ 2 / (p ^ 2 - q₀ * (1 - δ) ^ (-p) * (p ^ 2 - 1) * contrastFactor (M / m)))
        * (ENNReal.ofReal (L ^ (p - 1)) * ∫⁻ z, ENNReal.ofReal (g z) ∂μ) :=
  conclude hρ hg hF hgi hg0 hgF hm hmM hb hv hp
    (mul_nonneg hq₀ (Real.rpow_nonneg (by linarith) _)) hpq fun N =>
      fiber_sun hg (measurable_trunc hF N) (trunc_nonneg F N) hL hq₀ hδ hp le_rfl
        fun l hl => sun_trunc hL hδ0 hδ hs N l hl

/-- **Absorption with a constant threshold, explicit constants** (Lemma 8.7(a) on an abstract
finite measure space).  With `δ = 1/50` and `q₀ = e^(1/150)` in the rising sun inequality for
`l > L`, and `Λ = M / m`: for every `0 < e ≤ 1 / (3 √Λ)`,
`∫ g^(1+e) ≤ 11 L^e ∫ g`. -/
theorem absorption_const_explicit {μ : Measure Ω} [IsFiniteMeasure μ] {ρ g : Ω → ℝ}
    {F : Ω → ℝ≥0∞} (hρ : Measurable ρ) (hg : Measurable g) (hF : Measurable F)
    (hgi : Integrable g μ) (hg0 : ∀ᵐ z ∂μ, 0 < g z)
    (hgF : ∀ᵐ z ∂μ, ENNReal.ofReal (g z) ≤ F z)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hb : ∀ᵐ z ∂μ, m ≤ ρ z ∧ ρ z ≤ M)
    (hv : VariationInequality μ ρ g F) {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ l, L < l → ∫⁻ z in superlevel F l, ENNReal.ofReal (g z) ∂μ
      ≤ ENNReal.ofReal (Real.exp (1 / 150) * l) * μ (superlevel F ((1 - 1 / 50) * l)))
    {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / (3 * √(M / m))) :
    ∫⁻ z, ENNReal.ofReal (g z ^ (1 + e)) ∂μ ≤
      11 * ENNReal.ofReal (L ^ e) * ∫⁻ z, ENNReal.ofReal (g z) ∂μ := by
  have hΛ : 1 ≤ M / m := (one_le_div hm).2 hmM
  have hc := explicit_const hΛ he0 he (explicit_q he0 (exponent_le hΛ he))
  have h := absorption_const hρ hg hF hgi hg0 hgF hm hmM hb hv hL (Real.exp_pos _).le (by norm_num)
    (by norm_num) hs (by linarith : 1 < 1 + e) hc.1
  rw [add_sub_cancel_left] at h
  refine h.trans ?_
  rw [mul_assoc (11 : ℝ≥0∞)]
  refine mul_le_mul' ((ENNReal.ofReal_le_ofReal hc.2).trans (le_of_eq ?_)) le_rfl
  simp

/-! ### Statements: absorption over a base, with a variable threshold -/

/-- **Absorption over a base, general constants.**  Same as `absorption_const` for a measure
`β ⊗ₘ κ` on `B × T` (base measure `β`, fiber measures `κ x`), with a rising sun inequality on
almost every fiber above a measurable threshold `L x`, and a common bound `K` for the masses
`∫ g(x, t) dκ_x(t)`.  The conclusion is
`∫ g^p ≤ p² / (p² - q (p² - 1) κ(M/m)) · K ∫_B L_x^(p-1) dβ`. -/
theorem absorption_kernel {B T : Type*} [MeasurableSpace B] [MeasurableSpace T]
    {β : Measure B} [SFinite β] {κ : Kernel B T} [IsSFiniteKernel κ] [IsFiniteMeasure (β ⊗ₘ κ)]
    {ρ g : B × T → ℝ} {F : B × T → ℝ≥0∞}
    (hρ : Measurable ρ) (hg : Measurable g) (hF : Measurable F) (hgi : Integrable g (β ⊗ₘ κ))
    (hg0 : ∀ᵐ z ∂(β ⊗ₘ κ), 0 < g z) (hgF : ∀ᵐ z ∂(β ⊗ₘ κ), ENNReal.ofReal (g z) ≤ F z)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hb : ∀ᵐ z ∂(β ⊗ₘ κ), m ≤ ρ z ∧ ρ z ≤ M)
    (hv : VariationInequality (β ⊗ₘ κ) ρ g F)
    {K : ℝ≥0∞} (hK : ∀ᵐ x ∂β, ∫⁻ t, ENNReal.ofReal (g (x, t)) ∂κ x ≤ K)
    {L : B → ℝ} (hLm : Measurable L) (hL : ∀ x, 0 ≤ L x) {q₀ δ : ℝ} (hq₀ : 0 ≤ q₀) (hδ0 : 0 ≤ δ)
    (hδ : δ < 1)
    (hs : ∀ᵐ x ∂β, ∀ l, L x < l →
      ∫⁻ t in superlevel (fun t => F (x, t)) l, ENNReal.ofReal (g (x, t)) ∂κ x
        ≤ ENNReal.ofReal (q₀ * l) * κ x (superlevel (fun t => F (x, t)) ((1 - δ) * l)))
    {p : ℝ} (hp : 1 < p)
    (hpq : q₀ * (1 - δ) ^ (-p) * (p ^ 2 - 1) * contrastFactor (M / m) < p ^ 2) :
    ∫⁻ z, ENNReal.ofReal (g z ^ p) ∂(β ⊗ₘ κ) ≤
      ENNReal.ofReal (p ^ 2 / (p ^ 2 - q₀ * (1 - δ) ^ (-p) * (p ^ 2 - 1) * contrastFactor (M / m)))
        * (K * ∫⁻ x, ENNReal.ofReal (L x ^ (p - 1)) ∂β) :=
  absorption_disint (fun _ hf => Measure.lintegral_compProd hf) hρ hg hF hgi hg0 hgF hm hmM hb hv
    hp hq₀ hδ0 hδ hpq hK hLm hL hs

/-! ### Statements in the notation of the article: `d vol = J dt dx` on `B × ℝ` -/

/-- The measure `J(x, t) dt dβ(x)` on `B × ℝ` (the volume `d vol_g` of the article in the
coordinates `(t, x)`; the domain fibered over `B` is encoded by `J = 0` outside it). -/
noncomputable def vol {B : Type*} [MeasurableSpace B] (β : Measure B) (J : B × ℝ → ℝ) :
    Measure (B × ℝ) :=
  (β.prod volume).withDensity fun z => ENNReal.ofReal (J z)

/-- The rising sun inequality of Lemma 8.6 without its (nonnegative) singular term: for almost
every `x`, for every `δ ∈ (0, 1/2]` and every `l > max (ℓ_x / δ, 2 / r₁)`,
`∫ 1_{E_l}(t,x) g J dt ≤ e^(D/l) l ∫ 1_{E_{(1-δ)l}}(t,x) J dt`.
In the article `D = C_J e^{K₁}`, `ℓ_x` is the Lipschitz constant of the weight on the fiber. -/
def RisingSun {B : Type*} [MeasurableSpace B] (β : Measure B) (J g : B × ℝ → ℝ)
    (F : B × ℝ → ℝ≥0∞) (ℓ : B → ℝ) (r₁ D : ℝ) : Prop :=
  ∀ᵐ x ∂β, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ l : ℝ, max (ℓ x / δ) (2 / r₁) < l →
    ∫⁻ t in {t | ENNReal.ofReal l < F (x, t)}, ENNReal.ofReal (g (x, t) * J (x, t))
      ≤ ENNReal.ofReal (Real.exp (D / l) * l) *
        ∫⁻ t in {t | ENNReal.ofReal ((1 - δ) * l) < F (x, t)}, ENNReal.ofReal (J (x, t))

section Article

variable {B : Type*} [MeasurableSpace B] {β : Measure B}

lemma vol_disint [SFinite β] {J : B × ℝ → ℝ} (hJ : Measurable J) (f : B × ℝ → ℝ≥0∞)
    (hf : Measurable f) : ∫⁻ z, f z ∂(vol β J) =
      ∫⁻ x, ∫⁻ t, f (x, t) ∂(volume.withDensity fun t => ENNReal.ofReal (J (x, t))) ∂β := by
  rw [vol, lintegral_withDensity_eq_lintegral_mul _ hJ.ennreal_ofReal hf,
    lintegral_prod _ (hJ.ennreal_ofReal.mul hf).aemeasurable]
  refine lintegral_congr fun x => ?_
  have m1 : Measurable fun t => ENNReal.ofReal (J (x, t)) :=
    (hJ.comp measurable_prodMk_left).ennreal_ofReal
  have m2 : Measurable fun t => f (x, t) := hf.comp measurable_prodMk_left
  rw [lintegral_withDensity_eq_lintegral_mul _ m1 m2]
  rfl

lemma fiber_mass {J g : B × ℝ → ℝ} (hJ : Measurable J) (hJ0 : ∀ z, 0 ≤ J z) (hg : Measurable g)
    (x : B) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫⁻ t in S, ENNReal.ofReal (g (x, t)) ∂(volume.withDensity fun t => ENNReal.ofReal (J (x, t)))
      = ∫⁻ t in S, ENNReal.ofReal (g (x, t) * J (x, t)) := by
  have m1 : Measurable fun t => ENNReal.ofReal (J (x, t)) :=
    (hJ.comp measurable_prodMk_left).ennreal_ofReal
  have m2 : Measurable fun t => ENNReal.ofReal (g (x, t)) :=
    (hg.comp measurable_prodMk_left).ennreal_ofReal
  rw [restrict_withDensity hS, lintegral_withDensity_eq_lintegral_mul _ m1 m2]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul' (hJ0 _), mul_comm]

/-- Integrability of `g` from the bound on the fiber masses, when `β` is finite. -/
lemma integrable_of_mass [IsFiniteMeasure β] {J g : B × ℝ → ℝ} (hJ : Measurable J)
    (hJ0 : ∀ z, 0 ≤ J z) (hg : Measurable g) (hg0 : ∀ᵐ z ∂(vol β J), 0 < g z) {K : ℝ}
    (hK : ∀ᵐ x ∂β, ∫⁻ t, ENNReal.ofReal (g (x, t) * J (x, t)) ≤ ENNReal.ofReal K) :
    Integrable g (vol β J) := by
  refine ⟨hg.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (hg0.mono fun z hz => hz.le),
    vol_disint hJ _ hg.ennreal_ofReal]
  refine lt_of_le_of_lt (b := ∫⁻ _, ENNReal.ofReal K ∂β) (lintegral_mono_ae ?_) ?_
  · filter_upwards [hK] with x hx
    have := fiber_mass hJ hJ0 hg x MeasurableSet.univ
    simp only [Measure.restrict_univ] at this
    rw [this]; exact hx
  · rw [lintegral_const]; finiteness

/-- The common part of (a) and (b). -/
lemma absorption_product [IsFiniteMeasure β] {J ρ g : B × ℝ → ℝ} {F : B × ℝ → ℝ≥0∞}
    [IsFiniteMeasure (vol β J)] (hJ : Measurable J) (hJ0 : ∀ z, 0 ≤ J z)
    (hρ : Measurable ρ) (hg : Measurable g) (hF : Measurable F)
    (hg0 : ∀ᵐ z ∂(vol β J), 0 < g z) (hgF : ∀ᵐ z ∂(vol β J), ENNReal.ofReal (g z) ≤ F z)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hb : ∀ᵐ z ∂(vol β J), m ≤ ρ z ∧ ρ z ≤ M)
    (hv : VariationInequality (vol β J) ρ g F) {ℓ : B → ℝ} {r₁ D : ℝ} (hD : 0 ≤ D)
    (hs : RisingSun β J g F ℓ r₁ D) {K : ℝ}
    (hK : ∀ᵐ x ∂β, ∫⁻ t, ENNReal.ofReal (g (x, t) * J (x, t)) ≤ ENNReal.ofReal K)
    {L : B → ℝ} (hLm : Measurable L) {δ L₀ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hL₀ : 0 < L₀)
    (hL0 : ∀ x, L₀ ≤ L x) (hL : ∀ x, max (ℓ x / δ) (2 / r₁) ≤ L x) {p : ℝ} (hp : 1 < p)
    (hpq : Real.exp (D / L₀) * (1 - δ) ^ (-p) * (p ^ 2 - 1) * contrastFactor (M / m) < p ^ 2) :
    ∫⁻ z, ENNReal.ofReal (g z ^ p) ∂(vol β J) ≤
      ENNReal.ofReal (p ^ 2 / (p ^ 2 - Real.exp (D / L₀) * (1 - δ) ^ (-p) * (p ^ 2 - 1)
        * contrastFactor (M / m)))
        * (ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal (L x ^ (p - 1)) ∂β) := by
  refine absorption_disint (vol_disint hJ) hρ hg hF (integrable_of_mass hJ hJ0 hg hg0 hK) hg0 hgF
    hm hmM hb hv hp (Real.exp_pos _).le hδ0.le (by linarith) hpq ?_ hLm
    (fun x => hL₀.le.trans (hL0 x)) ?_
  · filter_upwards [hK] with x hx
    have := fiber_mass hJ hJ0 hg x MeasurableSet.univ
    simp only [Measure.restrict_univ] at this
    rw [this]; exact hx
  · filter_upwards [hs] with x hx l hl
    have hl0 : L₀ < l := (hL0 x).trans_lt hl
    have hFx : Measurable fun t => F (x, t) := hF.comp measurable_prodMk_left
    rw [fiber_mass hJ hJ0 hg x (measurableSet_superlevel hFx l),
      withDensity_apply _ (measurableSet_superlevel hFx _)]
    refine (hx δ hδ0 hδ l ((hL x).trans_lt hl)).trans ?_
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have : 0 < l := hL₀.trans hl0
    gcongr

/-- **Absorption, part (a)** (Lemma 8.7(a)).

On `B × ℝ` with `d vol = J dt dβ`, let `g = ζ f > 0` be the weighted vertical slope, `F ≥ g` the
function whose superlevel sets are the `E_l`, `ρ` a density with `m ≤ ρ ≤ M`, `Λ = M / m`.
Hypotheses replacing the geometry of the article:

* `hv` is the variation inequality (8.5) of Lemma 8.5(b);
* `hs` is the rising sun inequality (8.6) of Lemma 8.6 (`D = C_J e^{K₁}`);
* `hgF` is the last claim of Lemma 8.6;
* `hK` bounds the mass `∫ g J dt` of a fiber; in the article `K = e^{K₁} max J`.

The volume is finite in the article because `ρ ≥ m` is a probability density.  If `L` is a
measurable threshold with `L_x ≥ max (50 ℓ_x, 2 / r₁, 150 D)`, then for `0 < e ≤ 1 / (3 √Λ)`
`∫ g^(1+e) d vol ≤ 11 K ∫_B L_x^e dβ(x)`. -/
theorem absorption_a [SFinite β] {J ρ g : B × ℝ → ℝ} {F : B × ℝ → ℝ≥0∞}
    [IsFiniteMeasure (vol β J)] (hJ : Measurable J) (hJ0 : ∀ z, 0 ≤ J z)
    (hρ : Measurable ρ) (hg : Measurable g) (hF : Measurable F)
    (hg0 : ∀ᵐ z ∂(vol β J), 0 < g z) (hgF : ∀ᵐ z ∂(vol β J), ENNReal.ofReal (g z) ≤ F z)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hb : ∀ᵐ z ∂(vol β J), m ≤ ρ z ∧ ρ z ≤ M)
    (hv : VariationInequality (vol β J) ρ g F) {ℓ : B → ℝ} {r₁ D : ℝ} (hr₁ : 0 < r₁)
    (hD : 0 ≤ D) (hs : RisingSun β J g F ℓ r₁ D) {K : ℝ} (hK0 : 0 < K)
    (hK : ∀ᵐ x ∂β, ∫⁻ t, ENNReal.ofReal (g (x, t) * J (x, t)) ≤ ENNReal.ofReal K)
    {L : B → ℝ} (hLm : Measurable L) (hL : ∀ x, max (max (50 * ℓ x) (2 / r₁)) (150 * D) ≤ L x)
    {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / (3 * √(M / m))) :
    ∫⁻ z, ENNReal.ofReal (g z ^ (1 + e)) ∂(vol β J) ≤
      11 * ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal (L x ^ e) ∂β := by
  have hΛ : 1 ≤ M / m := (one_le_div hm).2 hmM
  have h1 : ∀ x, 50 * ℓ x ≤ L x := fun x => (le_max_left _ _).trans ((le_max_left _ _).trans (hL x))
  have h2 : ∀ x, 2 / r₁ ≤ L x := fun x => (le_max_right _ _).trans ((le_max_left _ _).trans (hL x))
  have h3 : ∀ x, 150 * D ≤ L x := fun x => (le_max_right _ _).trans (hL x)
  by_cases hI : ∫⁻ x, ENNReal.ofReal (L x ^ e) ∂β = ∞
  · rw [hI, ENNReal.mul_top (by simpa using hK0)]; exact le_top
  have h4 : 0 < 2 / r₁ := by positivity
  have hβ : IsFiniteMeasure β := by
    refine ⟨lt_top_iff_ne_top.2 fun htop => hI (top_le_iff.1 ?_)⟩
    calc ∞ = ∫⁻ _, ENNReal.ofReal ((2 / r₁) ^ e) ∂β := by
          rw [lintegral_const, htop, ENNReal.mul_top]
          simpa using Real.rpow_pos_of_pos h4 e
      _ ≤ _ := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by have := h2 x; gcongr)
  set L₀ := max (2 / r₁) (150 * D)
  have hL₀ : 0 < L₀ := h4.trans_le (le_max_left _ _)
  have hexp : Real.exp (D / L₀) ≤ Real.exp (1 / 150) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ hL₀ (by norm_num)]
    linarith [le_max_right (2 / r₁) (150 * D)]
  have hq : Real.exp (D / L₀) * (1 - 1 / 50) ^ (-(1 + e)) ≤ 1.035 :=
    (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (by norm_num) _)).trans
      (explicit_q he0 (exponent_le hΛ he))
  have hc := explicit_const hΛ he0 he hq
  have h := absorption_product hJ hJ0 hρ hg hF hg0 hgF hm hmM hb hv hD hs hK hLm
    (δ := 1 / 50) (by norm_num) (by norm_num) hL₀ (fun x => max_le (h2 x) (h3 x))
    (fun x => max_le (by have := h1 x; linarith) (h2 x)) (by linarith : 1 < 1 + e) hc.1
  rw [add_sub_cancel_left] at h
  refine h.trans ?_
  rw [mul_assoc (11 : ℝ≥0∞)]
  refine mul_le_mul' ((ENNReal.ofReal_le_ofReal hc.2).trans (le_of_eq ?_)) le_rfl
  simp

/-- Lemma 8.7(a) with the constant `25` of version 1 of the article: a consequence of
`absorption_a`, under the same hypotheses. -/
theorem absorption_a_25 [SFinite β] {J ρ g : B × ℝ → ℝ} {F : B × ℝ → ℝ≥0∞}
    [IsFiniteMeasure (vol β J)] (hJ : Measurable J) (hJ0 : ∀ z, 0 ≤ J z)
    (hρ : Measurable ρ) (hg : Measurable g) (hF : Measurable F)
    (hg0 : ∀ᵐ z ∂(vol β J), 0 < g z) (hgF : ∀ᵐ z ∂(vol β J), ENNReal.ofReal (g z) ≤ F z)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hb : ∀ᵐ z ∂(vol β J), m ≤ ρ z ∧ ρ z ≤ M)
    (hv : VariationInequality (vol β J) ρ g F) {ℓ : B → ℝ} {r₁ D : ℝ} (hr₁ : 0 < r₁)
    (hD : 0 ≤ D) (hs : RisingSun β J g F ℓ r₁ D) {K : ℝ} (hK0 : 0 < K)
    (hK : ∀ᵐ x ∂β, ∫⁻ t, ENNReal.ofReal (g (x, t) * J (x, t)) ≤ ENNReal.ofReal K)
    {L : B → ℝ} (hLm : Measurable L) (hL : ∀ x, max (max (50 * ℓ x) (2 / r₁)) (150 * D) ≤ L x)
    {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / (3 * √(M / m))) :
    ∫⁻ z, ENNReal.ofReal (g z ^ (1 + e)) ∂(vol β J) ≤
      25 * ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal (L x ^ e) ∂β := by
  refine (absorption_a hJ hJ0 hρ hg hF hg0 hgF hm hmM hb hv hr₁ hD hs hK0 hK hLm hL he0 he).trans ?_
  gcongr
  norm_num

/-- The limiting condition (`q = 1`) in closed form. -/
lemma condition_iff {Λ p : ℝ} (hΛ : 1 ≤ Λ) :
    (p ^ 2 - 1) * contrastFactor Λ < p ^ 2 ↔ p ^ 2 * (1 + Λ) < (1 + √Λ) ^ 2 := by
  have hx : 0 < √Λ := Real.sqrt_pos.2 (by linarith)
  have hx2 : √Λ ^ 2 = Λ := Real.sq_sqrt (by linarith)
  unfold contrastFactor
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **Absorption, part (b)** (Lemma 8.7(b)).
Same setting and hypotheses as in `absorption_a`, `β` finite and `∫_B ℓ_x^(p-1) dβ < ∞`.  If
`1 < p` and `p² (1 + Λ) < (1 + √Λ)²`, that is `p < (1 + √Λ) / √(1 + Λ)`, then `g ∈ L^p(vol)`.
It is the condition (8.1). The condition of version 1 of the article implies it, see
`condition_of_bvcond`. -/
theorem absorption_b [IsFiniteMeasure β] {J ρ g : B × ℝ → ℝ} {F : B × ℝ → ℝ≥0∞}
    [IsFiniteMeasure (vol β J)] (hJ : Measurable J) (hJ0 : ∀ z, 0 ≤ J z)
    (hρ : Measurable ρ) (hg : Measurable g) (hF : Measurable F)
    (hg0 : ∀ᵐ z ∂(vol β J), 0 < g z) (hgF : ∀ᵐ z ∂(vol β J), ENNReal.ofReal (g z) ≤ F z)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hb : ∀ᵐ z ∂(vol β J), m ≤ ρ z ∧ ρ z ≤ M)
    (hv : VariationInequality (vol β J) ρ g F) {ℓ : B → ℝ} (hℓm : Measurable ℓ)
    (hℓ0 : ∀ x, 0 ≤ ℓ x) {r₁ D : ℝ} (hr₁ : 0 < r₁)
    (hD : 0 ≤ D) (hs : RisingSun β J g F ℓ r₁ D) {K : ℝ}
    (hK : ∀ᵐ x ∂β, ∫⁻ t, ENNReal.ofReal (g (x, t) * J (x, t)) ≤ ENNReal.ofReal K)
    {p : ℝ} (hp : 1 < p) (hcond : p ^ 2 * (1 + M / m) < (1 + √(M / m)) ^ 2)
    (hℓ : ∫⁻ x, ENNReal.ofReal (ℓ x ^ (p - 1)) ∂β < ∞) :
    MemLp g (ENNReal.ofReal p) (vol β J) := by
  have hΛ : 1 ≤ M / m := (one_le_div hm).2 hmM
  have hp2 : p ≤ 2 := by
    have hx2 : √(M / m) ^ 2 = M / m := Real.sq_sqrt (by linarith)
    by_contra! h
    nlinarith [sq_nonneg (√(M / m) - 1), mul_pos (sub_pos.2 h) (sub_pos.2 h)]
  have hc := (condition_iff hΛ).2 hcond
  -- choice of `δ`
  have hcont : Tendsto (fun δ : ℝ => Real.exp (D * δ) * (1 - δ) ^ (-p) * (p ^ 2 - 1)
      * contrastFactor (M / m)) (𝓝[>] 0) (𝓝 ((p ^ 2 - 1) * contrastFactor (M / m))) := by
    have h1 : ContinuousAt (fun δ : ℝ => Real.exp (D * δ) * (1 - δ) ^ (-p) * (p ^ 2 - 1)
        * contrastFactor (M / m)) 0 := by
      have : ContinuousAt (fun δ : ℝ => (1 - δ) ^ (-p)) 0 :=
        ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
      have h2 : ContinuousAt (fun δ : ℝ => Real.exp (D * δ)) 0 := by fun_prop
      exact ((h2.mul this).mul continuousAt_const).mul continuousAt_const
    have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2
  obtain ⟨δ, hδq, hδ0, hδ⟩ := ((hcont.eventually (gt_mem_nhds hc)).and
    (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  -- choice of the threshold
  set L₀ := 1 / δ + 2 / r₁ with hL₀def
  have hd : 0 < 1 / δ := by positivity
  have hr : 0 < 2 / r₁ := by positivity
  have hL₀ : 0 < L₀ := by positivity
  have hdiv : ∀ x, 0 ≤ ℓ x / δ := fun x => div_nonneg (hℓ0 x) hδ0.le
  have hexp : Real.exp (D / L₀) ≤ Real.exp (D * δ) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_iff₀ hL₀]
    have : 1 ≤ δ * L₀ := by
      rw [hL₀def, mul_add, mul_one_div_cancel hδ0.ne']
      have : 0 < δ * (2 / r₁) := by positivity
      linarith
    nlinarith
  have hk : 0 ≤ contrastFactor (M / m) := by unfold contrastFactor; positivity
  have hpq : Real.exp (D / L₀) * (1 - δ) ^ (-p) * (p ^ 2 - 1) * contrastFactor (M / m)
      < p ^ 2 := by
    refine lt_of_le_of_lt ?_ hδq
    have : 0 ≤ (1 - δ) ^ (-p) := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ p ^ 2 - 1 := by nlinarith
    gcongr
  have h := absorption_product hJ hJ0 hρ hg hF hg0 hgF hm hmM hb hv hD hs hK
    (L := fun x => ℓ x / δ + L₀) ((hℓm.div_const _).add_const _) hδ0 hδ hL₀
    (fun x => by linarith [hdiv x])
    (fun x => max_le (by linarith) (by linarith [hdiv x])) hp hpq
  have hLfin : ∫⁻ x, ENNReal.ofReal ((ℓ x / δ + L₀) ^ (p - 1)) ∂β < ∞ := by
    have hle : ∀ x, ENNReal.ofReal ((ℓ x / δ + L₀) ^ (p - 1)) ≤
        ENNReal.ofReal ((1 / δ) ^ (p - 1)) * ENNReal.ofReal (ℓ x ^ (p - 1))
          + ENNReal.ofReal (L₀ ^ (p - 1)) := fun x => by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hd.le (hℓ0 x),
        ← ENNReal.ofReal_add (Real.rpow_nonneg (mul_nonneg hd.le (hℓ0 x)) _) (by positivity),
        one_div_mul_eq_div]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_add_le_add_rpow (hdiv x) hL₀.le (by linarith) (by linarith))
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp), lintegral_const]
    finiteness
  have hfin : ∫⁻ z, ENNReal.ofReal (g z ^ p) ∂(vol β J) < ∞ :=
    h.trans_lt (by finiteness)
  have hp0 : 0 < p := by linarith
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hp0) (by simp)
      hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) hfin
  filter_upwards [hg0] with z hz
  rw [Real.eNorm_eq_ofReal hz.le, ENNReal.ofReal_rpow_of_pos hz]

/-- The condition of version 1 of the article, `2 - p² > (Λ - 1) 2^(p+1) (p-1)² / p`, implies the
condition used in `absorption_b`. -/
theorem condition_of_bvcond {Λ p : ℝ} (hΛ : 1 ≤ Λ) (hp : 1 < p)
    (h : (Λ - 1) * (2 ^ (p + 1) * (p - 1) ^ 2 / p) < 2 - p ^ 2) :
    p ^ 2 * (1 + Λ) < (1 + √Λ) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hx1 : 1 ≤ √Λ := Real.one_le_sqrt.2 hΛ
  have hx2 : √Λ ^ 2 = Λ := Real.sq_sqrt (by linarith)
  have h1 : (p + 1) ^ 2 / p ≤ 2 ^ (p + 1) := by
    have e1 : (2 : ℝ) ^ (p + 1) = 4 * Real.exp (Real.log 2 * (p - 1)) := by
      rw [← Real.rpow_def_of_pos (by norm_num), show p + 1 = (p - 1) + 2 by ring,
        Real.rpow_add (by norm_num)]
      norm_num; ring
    have h2 := Real.add_one_le_exp (Real.log 2 * (p - 1))
    have h3 : 0.69 * (p - 1) ≤ Real.log 2 * (p - 1) := by
      have := Real.log_two_gt_d9
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [e1, div_le_iff₀ hp0]
    have h4 : 0.69 * (p - 1) + 1 ≤ Real.exp (Real.log 2 * (p - 1)) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h4 hp0.le]
  have h2 : (Λ - 1) * ((p + 1) ^ 2 / p * (p - 1) ^ 2 / p) < 2 - p ^ 2 := by
    refine lt_of_le_of_lt ?_ h
    have : 0 ≤ Λ - 1 := by linarith
    gcongr
  set x := √Λ
  set y := (p ^ 2 - 1) / p ^ 2 with hy
  have hy0 : 0 < y := div_pos (by nlinarith) (by positivity)
  have e2 : (p + 1) ^ 2 / p * (p - 1) ^ 2 / p = p ^ 2 * y ^ 2 := by rw [hy]; field_simp; ring
  have e3 : p ^ 2 * y = p ^ 2 - 1 := by rw [hy]; field_simp
  rw [e2, ← hx2] at h2
  have h3 : (x ^ 2 - 1) * y ^ 2 + 2 * y < 1 := by
    by_contra! h4
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg p)]
  have h4 : (x + 1) * y < 1 := by
    by_contra! h5
    nlinarith [mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 hx1) hy0.le) zero_le_one)
      (sub_nonneg.2 h5)]
  have h5 : (1 + x) ^ 2 * y < 2 * x := by nlinarith
  have h6 := mul_lt_mul_of_pos_left h5 (pow_pos hp0 2)
  rw [← hx2]
  nlinarith

/-- The exponents reached by `absorption_b` for a large contrast: for every `κ < 1`,
`p = 1 + κ / √Λ` is admissible as soon as `√Λ ≥ 2 / (1 - κ)`.  (The condition of version 1 of the
article gave `κ < 1/2`.) -/
theorem condition_large_contrast {Λ κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hΛ : 2 / (1 - κ) ≤ √Λ) : (1 + κ / √Λ) ^ 2 * (1 + Λ) < (1 + √Λ) ^ 2 := by
  have h1 : 2 ≤ √Λ * (1 - κ) := (div_le_iff₀ (by linarith)).1 hΛ
  have hx : 0 < √Λ := lt_of_lt_of_le (div_pos two_pos (by linarith)) hΛ
  have hx2 : √Λ ^ 2 = Λ := Real.sq_sqrt (Real.sqrt_pos.1 hx).le
  set x := √Λ
  have h2 : κ / x < 1 := (div_lt_one hx).2 (by nlinarith)
  have h3 : 0 < κ / x := by positivity
  have e : (1 + κ / x) ^ 2 * (1 + Λ) = (1 + κ / x) ^ 2 + (x + κ) ^ 2 := by
    rw [← hx2]; field_simp
  rw [e]
  nlinarith

/-- Lemma 8.7(b) with the condition of version 1 of the article. -/
theorem absorption_b_bvcond [IsFiniteMeasure β] {J ρ g : B × ℝ → ℝ} {F : B × ℝ → ℝ≥0∞}
    [IsFiniteMeasure (vol β J)] (hJ : Measurable J) (hJ0 : ∀ z, 0 ≤ J z)
    (hρ : Measurable ρ) (hg : Measurable g) (hF : Measurable F)
    (hg0 : ∀ᵐ z ∂(vol β J), 0 < g z) (hgF : ∀ᵐ z ∂(vol β J), ENNReal.ofReal (g z) ≤ F z)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hb : ∀ᵐ z ∂(vol β J), m ≤ ρ z ∧ ρ z ≤ M)
    (hv : VariationInequality (vol β J) ρ g F) {ℓ : B → ℝ} (hℓm : Measurable ℓ)
    (hℓ0 : ∀ x, 0 ≤ ℓ x) {r₁ D : ℝ} (hr₁ : 0 < r₁)
    (hD : 0 ≤ D) (hs : RisingSun β J g F ℓ r₁ D) {K : ℝ}
    (hK : ∀ᵐ x ∂β, ∫⁻ t, ENNReal.ofReal (g (x, t) * J (x, t)) ≤ ENNReal.ofReal K)
    {p : ℝ} (hp : 1 < p)
    (hcond : (M / m - 1) * (2 ^ (p + 1) * (p - 1) ^ 2 / p) < 2 - p ^ 2)
    (hℓ : ∫⁻ x, ENNReal.ofReal (ℓ x ^ (p - 1)) ∂β < ∞) :
    MemLp g (ENNReal.ofReal p) (vol β J) :=
  absorption_b hJ hJ0 hρ hg hF hg0 hgF hm hmM hb hv hℓm hℓ0 hr₁ hD hs hK hp
    (condition_of_bvcond ((one_le_div hm).2 hmM) hp hcond) hℓ

end Article

end Absorption
