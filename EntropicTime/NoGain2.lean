module

public import Mathlib
public import EntropicTime.NoGain

/-!
# Sharpness of the threshold and of the gain (Theorem 8.22): the examples

The three cases of the theorem, with the staircases of the article, on the flat slab `[0, 1] × ℝ / ℤ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace EntropicTime.Laminate

open Moments

/-! ### The staircases of cases (a) and (b) -/

/-- The parameter of the staircase at the step `n`. -/
noncomputable def par (n₀ : ℝ) (n : ℕ) : ℝ := 1 + n / n₀

/-- The largest density at the step `n`. -/
noncomputable def upD (n₀ s : ℝ) (n : ℕ) : ℝ := 4 * par n₀ n ^ s

/-- The smallest density at the step `n`. -/
noncomputable def loD (n₀ s : ℝ) (n : ℕ) : ℝ := 1 / (4 * par n₀ n ^ s)

/-- The exponential of the moment, absent for the exponent `s = 0`. -/
noncomputable def expo (α s y : ℝ) : ℝ := if s = 0 then 0 else Real.exp (α * y ^ (1 / s))

/-- The set of the admissible weights: `ρ ≤ 4` if `s₁ = 0` and `ρ ≥ 1/4` if `s₂ = 0`. -/
def bandE (s₁ s₂ : ℝ) : Set ℝ := {w | 0 < w ∧ (s₁ = 0 → w ≤ 1) ∧ (s₂ = 0 → 1 / 16 ≤ w)}

lemma expo_nonneg (α s y : ℝ) : 0 ≤ expo α s y := by
  unfold expo; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

lemma expo_mono {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) : MonotoneOn (expo α s) (Ici 0) := by
  intro x hx y hy hxy
  unfold expo; split_ifs
  · exact le_rfl
  · have hx0 : 0 ≤ x := hx
    gcongr

lemma measurable_expo (α s : ℝ) : Measurable (expo α s) := by
  unfold expo; split_ifs
  · exact measurable_const
  · fun_prop

lemma abs_mul_log_le {y : ℝ} (hy : 0 < y) : |y * Real.log y| ≤ y ^ 2 + 1 := by
  have h1 := Real.log_le_sub_one_of_pos hy
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hy)
  rw [Real.log_inv] at h2
  have h3 : y * y⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
  refine abs_le.2 ⟨?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h2 hy.le, sq_nonneg y]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hy.le]

lemma summable_expo {A n₀ : ℝ} (hn : 1 ≤ n₀) (hA : 2 * A ≤ n₀) :
    Summable fun n : ℕ => (2⁻¹ : ℝ) ^ n * Real.exp (A * par n₀ n) := by
  have h1 : ∀ n : ℕ, (2⁻¹ : ℝ) ^ n * Real.exp (A * par n₀ n) =
      Real.exp A * (2⁻¹ * Real.exp (A / n₀)) ^ n := fun n => by
    rw [mul_pow, ← Real.exp_nat_mul, par, mul_add, mul_one, Real.exp_add]
    have : A * (n / n₀) = n * (A / n₀) := by ring
    rw [this]; ring
  simp only [h1]
  refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
  have h2 : A / n₀ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  have h3 : Real.exp (1 / 2) ^ 2 < 4 := by
    rw [← Real.exp_nat_mul]; norm_num
    linarith [Real.exp_one_lt_d9]
  have h4 : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2)]
  linarith [Real.exp_le_exp.2 h2]

section power

variable {α s₁ s₂ n₀ : ℝ}

lemma one_le_par (hn : 1 ≤ n₀) (n : ℕ) : 1 ≤ par n₀ n := by
  have : 0 ≤ (n : ℝ) / n₀ := by positivity
  unfold par; linarith

lemma rpow_expo {s : ℝ} (hn : 1 ≤ n₀) (n : ℕ) :
    expo α s (upD n₀ s n) ≤ Real.exp ((α * 4 ^ (1 / s)) * par n₀ n) := by
  have hp : 0 < par n₀ n := one_pos.trans_le (one_le_par hn n)
  unfold expo; split_ifs with h
  · exact (Real.exp_pos _).le
  · refine (congrArg Real.exp ?_).le
    rw [upD, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp.le,
      mul_one_div_cancel h, Real.rpow_one]
    ring

lemma sqrt_ratio (hn : 1 ≤ n₀) (n : ℕ) :
    √(loD n₀ s₂ n / upD n₀ s₁ n) = 1 / 4 * par n₀ n ^ (-((s₁ + s₂) / 2)) := by
  have hp : 0 < par n₀ n := one_pos.trans_le (one_le_par hn n)
  have h1 : loD n₀ s₂ n / upD n₀ s₁ n = (1 / 4 * par n₀ n ^ (-((s₁ + s₂) / 2))) ^ 2 := by
    have h2 : (par n₀ n ^ (-((s₁ + s₂) / 2))) ^ 2 = (par n₀ n ^ s₁ * par n₀ n ^ s₂)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_add hp, ← Real.rpow_neg hp.le]
      congr 1; push_cast; ring
    rw [mul_pow, h2, loD, upD]; field_simp
  rw [h1, Real.sqrt_sq (by positivity)]

lemma sqrt_prod (hn : 1 ≤ n₀) (n : ℕ) :
    √(upD n₀ s₁ n * loD n₀ s₂ n) = par n₀ n ^ ((s₁ - s₂) / 2) := by
  have hp : 0 < par n₀ n := one_pos.trans_le (one_le_par hn n)
  have h1 : upD n₀ s₁ n * loD n₀ s₂ n = (par n₀ n ^ ((s₁ - s₂) / 2)) ^ 2 := by
    have h2 : (par n₀ n ^ ((s₁ - s₂) / 2)) ^ 2 = par n₀ n ^ s₁ / par n₀ n ^ s₂ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_sub hp]
      congr 1; push_cast; ring
    rw [h2, loD, upD]; field_simp
  rw [h1, Real.sqrt_sq (by positivity)]

lemma step_lt (hs₂ : 0 ≤ s₂) (hn : 1 ≤ n₀) (hn1 : s₁ ≤ n₀) (n : ℕ) :
    par n₀ (n + 1) ^ ((s₁ - s₂) / 2) < 2 * par n₀ n ^ ((s₁ - s₂) / 2) := by
  have hp := one_le_par hn n
  have hp0 : 0 < par n₀ n := by linarith
  have hq : par n₀ (n + 1) = par n₀ n + 1 / n₀ := by unfold par; push_cast; ring
  have hn0 : 0 < n₀ := by linarith
  have h1n : 0 < 1 / n₀ := by positivity
  have hpp : 0 < par n₀ n ^ ((s₁ - s₂) / 2) := by positivity
  rcases le_total ((s₁ - s₂) / 2) 0 with h | h
  · have : par n₀ (n + 1) ^ ((s₁ - s₂) / 2) ≤ par n₀ n ^ ((s₁ - s₂) / 2) :=
      Real.rpow_le_rpow_of_nonpos hp0 (by rw [hq]; linarith) h
    linarith
  · have h2 : par n₀ (n + 1) ≤ par n₀ n * Real.exp (1 / n₀) := by
      rw [hq]
      have := Real.add_one_le_exp (1 / n₀)
      nlinarith
    have h3 : (1 / n₀) * ((s₁ - s₂) / 2) ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hn0]; linarith
    have h4 : Real.exp (1 / 2) < 2 := by
      have h5 : Real.exp (1 / 2) ^ 2 < 4 := by
        rw [← Real.exp_nat_mul]; norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    calc par n₀ (n + 1) ^ ((s₁ - s₂) / 2) ≤ (par n₀ n * Real.exp (1 / n₀)) ^ ((s₁ - s₂) / 2) := by
          refine Real.rpow_le_rpow ?_ h2 h
          rw [hq]; positivity
      _ = par n₀ n ^ ((s₁ - s₂) / 2) * Real.exp ((1 / n₀) * ((s₁ - s₂) / 2)) := by
          rw [Real.mul_rpow hp0.le (Real.exp_pos _).le, ← Real.exp_mul]
      _ ≤ par n₀ n ^ ((s₁ - s₂) / 2) * Real.exp (1 / 2) := by gcongr
      _ < _ := by nlinarith

lemma measurableSet_bandE (s₁ s₂ : ℝ) : MeasurableSet (bandE s₁ s₂) := by
  have h1 : MeasurableSet {w : ℝ | s₁ = 0 → w ≤ 1} := by
    by_cases h : s₁ = 0
    · simp only [h, forall_const]; exact measurableSet_Iic
    · simp [h]
  have h2 : MeasurableSet {w : ℝ | s₂ = 0 → 1 / 16 ≤ w} := by
    by_cases h : s₂ = 0
    · simp only [h, forall_const]; exact measurableSet_Ici
    · simp [h]
  exact (measurableSet_Ioi (a := (0 : ℝ))).inter (h1.inter h2)

/-- The staircases of cases (a) and (b) are spreading staircases. -/
lemma spread_power (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hn : 2 ≤ n₀) (hn1 : s₁ ≤ n₀)
    (hn2 : 2 * (α * 4 ^ (1 / s₁)) ≤ n₀) (hn3 : 2 * (α * 4 ^ (1 / s₂)) ≤ n₀) :
    Spread (upD n₀ s₁) (loD n₀ s₂)
      (fun n => expo α s₁ (upD n₀ s₁ n) + expo α s₂ (upD n₀ s₂ n) + upD n₀ s₁ n ^ 2)
      (fun y => expo α s₁ y + expo α s₂ (1 / y) + y ^ 2) (bandE s₁ s₂) := by
  have hn' : 1 ≤ n₀ := by linarith
  have hp : ∀ n, 1 ≤ par n₀ n := one_le_par hn'
  have hp1 : ∀ n, 1 ≤ par n₀ n ^ s₁ := fun n => Real.one_le_rpow (hp n) hs₁
  have hp2 : ∀ n, 1 ≤ par n₀ n ^ s₂ := fun n => Real.one_le_rpow (hp n) hs₂
  have hu : ∀ n, 4 ≤ upD n₀ s₁ n := fun n => by unfold upD; linarith [hp1 n]
  have hv0 : ∀ n, 0 < loD n₀ s₂ n := fun n => by have := hp2 n; unfold loD; positivity
  have hv : ∀ n, loD n₀ s₂ n ≤ 1 / 4 := fun n => by
    unfold loD
    have := hp2 n
    refine one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hinv : ∀ n, 1 / loD n₀ s₂ n = upD n₀ s₂ n := fun n => by unfold loD upD; rw [one_div_one_div]
  have hs1 : s₁ = 0 → ∀ n, upD n₀ s₁ n = 4 := fun h n => by rw [upD, h, Real.rpow_zero, mul_one]
  have hs2 : s₂ = 0 → ∀ n, loD n₀ s₂ n = 1 / 4 := fun h n => by rw [loD, h, Real.rpow_zero, mul_one]
  refine ⟨hv0, fun n => by linarith [hu n, hv n], fun n => ?_, fun n => ?_, ?_, fun n => ?_, fun n => ?_,
    fun n x h1 h2 => ?_, measurableSet_bandE _ _, ?_, fun y => ?_, fun a b ha => ?_, fun n y hy => ?_, ?_,
    fun y hy => ?_⟩
  · rw [sqrt_ratio hn']
    have : par n₀ n ^ (-((s₁ + s₂) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hp n) (by linarith)
    linarith
  · rw [sqrt_prod hn', sqrt_prod hn']; exact step_lt hs₂ hn' hn1 n
  · simp [upD, loD, par]
  · refine ⟨by have := hv0 n; positivity, fun _ => by linarith [hv n], fun h => ?_⟩
    rw [hs2 h]; norm_num
  · refine ⟨by linarith [hu n], fun h => ?_, fun _ => by linarith [hu n]⟩
    rw [hs1 h]; norm_num
  · have o1 : IsOpen {w : ℝ | s₁ = 0 → w < 1} := by
      by_cases h : s₁ = 0
      · simp only [h, forall_const]; exact isOpen_Iio
      · simp [h]
    have o2 : IsOpen {w : ℝ | s₂ = 0 → 1 / 16 < w} := by
      by_cases h : s₂ = 0
      · simp only [h, forall_const]; exact isOpen_Ioi
      · simp [h]
    have hopen : IsOpen (Ioi (0 : ℝ) ∩ ({w : ℝ | s₁ = 0 → w < 1} ∩ {w : ℝ | s₂ = 0 → 1 / 16 < w})) :=
      isOpen_Ioi.inter (o1.inter o2)
    have hsub : Ioi (0 : ℝ) ∩ ({w : ℝ | s₁ = 0 → w < 1} ∩ {w : ℝ | s₂ = 0 → 1 / 16 < w}) ⊆
        bandE s₁ s₂ := fun w hw => ⟨hw.1, fun h => (hw.2.1 h).le, fun h => (hw.2.2 h).le⟩
    refine mem_interior.2 ⟨_, hsub, hopen,
      mem_Ioi.2 (by linarith [hv0 n]), fun h => ?_, fun h => ?_⟩
    · rw [hs1 h] at h2; linarith
    · rw [hs2 h] at h1; linarith
  · exact (((measurable_expo α s₁).add ((measurable_expo α s₂).comp (measurable_const.div measurable_id))).add
      (measurable_id.pow_const 2))
  · have := expo_nonneg α s₁ y; have := expo_nonneg α s₂ (1 / y); positivity
  · refine ⟨expo α s₁ b + expo α s₂ (1 / a) + b ^ 2, fun y hy => ?_⟩
    have hy0 : 0 < y := ha.trans_le hy.1
    have h1 := expo_mono hα.le hs₁ (mem_Ici.2 hy0.le) (mem_Ici.2 (hy0.le.trans hy.2)) hy.2
    have h2 := expo_mono hα.le hs₂ (mem_Ici.2 (one_div_pos.2 hy0).le) (mem_Ici.2 (one_div_pos.2 ha).le)
      (one_div_le_one_div_of_le ha hy.1)
    have h3 : y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hy0.le hy.2 2
    linarith
  · have hy0 : 0 < y := (hv0 n).trans_le hy.1
    have h1 := expo_mono hα.le hs₁ (mem_Ici.2 hy0.le) (mem_Ici.2 (hy0.le.trans hy.2)) hy.2
    have h2 := expo_mono hα.le hs₂ (mem_Ici.2 (one_div_pos.2 hy0).le)
      (mem_Ici.2 (one_div_pos.2 (hv0 n)).le) (one_div_le_one_div_of_le (hv0 n) hy.1)
    rw [hinv] at h2
    have h3 : y ^ 2 ≤ upD n₀ s₁ n ^ 2 := pow_le_pow_left₀ hy0.le hy.2 2
    linarith
  · have a1 : Summable fun n => (2⁻¹ : ℝ) ^ n * expo α s₁ (upD n₀ s₁ n) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (expo_nonneg _ _ _))
        (fun n => mul_le_mul_of_nonneg_left (rpow_expo hn' n) (by positivity))
        (summable_expo hn' hn2)
    have a2 : Summable fun n => (2⁻¹ : ℝ) ^ n * expo α s₂ (upD n₀ s₂ n) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (expo_nonneg _ _ _))
        (fun n => mul_le_mul_of_nonneg_left (rpow_expo hn' n) (by positivity))
        (summable_expo hn' hn3)
    have a3 : Summable fun n => (2⁻¹ : ℝ) ^ n * upD n₀ s₁ n ^ 2 := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        ((summable_expo (A := 1) hn' (by linarith)).mul_left (16 * (2 * s₁ / 1) ^ (2 * s₁)))
      have h1 := rpow_le_exp (s := 2 * s₁) (a := 1) (by linarith) one_pos
        (by linarith [hp n] : 0 ≤ par n₀ n)
      have h2 : upD n₀ s₁ n ^ 2 = 16 * par n₀ n ^ (2 * s₁) := by
        have : par n₀ n ^ (2 * s₁) = (par n₀ n ^ s₁) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hp n])]; congr 1; push_cast; ring
        rw [this, upD]; ring
      rw [h2]
      calc _ ≤ (2⁻¹ : ℝ) ^ n * (16 * ((2 * s₁ / 1) ^ (2 * s₁) * Real.exp (1 * par n₀ n))) := by gcongr
        _ = _ := by ring
    refine ((a1.add a2).add a3).congr fun n => ?_
    ring
  · have := expo_nonneg α s₁ y; have := expo_nonneg α s₂ (1 / y)
    linarith [abs_mul_log_le hy]

end power

/-! ### Cases (a) and (b) -/

/-- A choice of the index `n₀`. -/
noncomputable def startIdx (α s₁ s₂ : ℝ) : ℝ :=
  2 + s₁ + 2 * (α * 4 ^ (1 / s₁)) + 2 * (α * 4 ^ (1 / s₂))

/-- The common part of cases (a) and (b): if the loss `exp (-∑_{n < N} p_n ^ (-χ))` is compensated by `ω`,
there is an example with the moments and with `∫_U |du| ω(|du|) = ∞`. -/
theorem power_example {α s₁ s₂ : ℝ} (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) {ω : ℝ → ℝ}
    (hω : MonotoneOn ω (Ici 0)) (hω0 : ∀ y, 0 ≤ y → 0 ≤ ω y)
    (hbig : ∀ R : ℝ, ∃ N : ℕ, R ≤ Real.exp (-(∑ n ∈ Finset.range N,
      par (startIdx α s₁ s₂) n ^ (-((s₁ + s₂) / 2)))) * ω (2 ^ N / 2)) :
    ∃ (ρ u : (Fin (1 + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ), IsExample ρ u z ∧
      (∃ M, ExpMoment (volume.restrict (box 1)) ρ α s₁ M) ∧
      (∃ M, ExpMoment (volume.restrict (box 1)) (fun x => 1 / ρ x) α s₂ M) ∧
      ∀ U ∈ 𝓝 z, ∫⁻ x in U, ENNReal.ofReal
        (‖grad (d := 1) u x‖ * ω ‖grad (d := 1) u x‖) = ⊤ := by
  set n₀ := startIdx α s₁ s₂ with hn₀
  have p1 : 0 < α * 4 ^ (1 / s₁) := by positivity
  have p2 : 0 < α * 4 ^ (1 / s₂) := by positivity
  have hn : 2 ≤ n₀ := by rw [hn₀, startIdx]; linarith
  have hn' : 1 ≤ n₀ := by linarith
  have S := spread_power (n₀ := n₀) hα hs₁ hs₂ hn (by rw [hn₀, startIdx]; linarith)
    (by rw [hn₀, startIdx]; linarith) (by rw [hn₀, startIdx]; linarith)
  have hω' : Monotone fun y => ω (max y 0) := fun x y hxy =>
    hω (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max_right 0 hxy)
  obtain ⟨ρ, u, z, hE, hI, hΨ, hg⟩ := S.solution (ω := fun _ y => ω (max y 0)) (fun _ => hω')
    (fun _ y => hω0 _ (le_max_right _ _)) (fun _ R => by
      obtain ⟨N, hN⟩ := hbig R
      refine ⟨N, ?_⟩
      have e : 4 * ∑ n ∈ Finset.range N, √(loD n₀ s₂ n / upD n₀ s₁ n) =
          ∑ n ∈ Finset.range N, par n₀ n ^ (-((s₁ + s₂) / 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [sqrt_ratio hn']; ring
      rw [e, max_eq_left (by positivity)]
      exact hN)
  have hm1 : AEStronglyMeasurable ρ (volume.restrict (box 1)) := hE.measurable.aestronglyMeasurable
  have part : ∀ f : ℝ → ℝ, Measurable f → (∀ y, 0 < y → 0 ≤ f y ∧
      f y ≤ expo α s₁ y + expo α s₂ (1 / y) + y ^ 2) → IntegrableOn (fun x => f (ρ x)) (box 1) :=
    fun f hf hle => Integrable.mono' hΨ (hf.comp hE.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hle _ (hE.pos x)).1]; exact (hle _ (hE.pos x)).2)
  refine ⟨ρ, u, z, hE, ?_, ?_, fun U hU => ?_⟩
  · rcases hs₁.eq_or_lt with h | h
    · refine ⟨4, Or.inl ⟨h.symm, ae_of_all _ fun x => ?_⟩⟩
      linarith [(hI x).2.1 h.symm]
    · refine ⟨_, Or.inr ⟨h, ?_, le_rfl⟩⟩
      have := part (expo α s₁) (measurable_expo _ _) fun y hy =>
        ⟨expo_nonneg _ _ _, by linarith [expo_nonneg α s₂ (1 / y), sq_nonneg y]⟩
      simpa only [expo, ite_eq_right h.ne', IntegrableOn] using this
  · rcases hs₂.eq_or_lt with h | h
    · refine ⟨4, Or.inl ⟨h.symm, ae_of_all _ fun x => ?_⟩⟩
      have h1 := (hI x).2.2 h.symm
      rw [div_le_iff₀ (hE.pos x)]; linarith
    · refine ⟨_, Or.inr ⟨h, ?_, le_rfl⟩⟩
      have := part (fun y => expo α s₂ (1 / y))
        ((measurable_expo _ _).comp (measurable_const.div measurable_id)) fun y hy =>
        ⟨expo_nonneg _ _ _, by linarith [expo_nonneg α s₁ y, sq_nonneg y]⟩
      simpa only [expo, ite_eq_right h.ne', IntegrableOn] using this
  · have h1 := hg (fun y => y * ω (max y 0)) (fun x hx y hy hxy =>
      mul_le_mul hxy (hω' hxy) (hω0 _ (le_max_right _ _)) hy) (measurable_id.mul hω'.measurable)
      (Eventually.of_forall fun _ y _ => by linarith) U hU
    simpa only [max_eq_left (norm_nonneg _)] using h1

/-- **Theorem 8.22(b): beyond the threshold no gain is guaranteed.** Let `1/β + 1/γ > 2`
(`s₁ = 1/β`, `s₂ = 1/γ` in `[0, ∞)`), `α > 0`, and let `ω ≥ 0` be non-decreasing and unbounded on
`[0, ∞)`. There is a density `ρ` on the slab `[0, 1] × ℝ / ℤ` with `∫ (e^(α ρ^β) + e^(α ρ^(-γ))) < ∞`
(a bound replaces the moment when the exponent is infinite), whose entropic time `u` is continuous, in
`W^{1, 1}`, and satisfies `∫_U |du| ω(|du|) = ∞` for every neighborhood `U` of an interior point `z`. -/
theorem no_gain {α s₁ s₂ : ℝ} (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs : 2 < s₁ + s₂)
    {ω : ℝ → ℝ} (hω : MonotoneOn ω (Ici 0)) (hω0 : ∀ y, 0 ≤ y → 0 ≤ ω y)
    (hωt : ∀ R : ℝ, ∃ y, 0 ≤ y ∧ R ≤ ω y) :
    ∃ (ρ u : (Fin (1 + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ), IsExample ρ u z ∧
      (∃ M, ExpMoment (volume.restrict (box 1)) ρ α s₁ M) ∧
      (∃ M, ExpMoment (volume.restrict (box 1)) (fun x => 1 / ρ x) α s₂ M) ∧
      ∀ U ∈ 𝓝 z, ∫⁻ x in U, ENNReal.ofReal
        (‖grad (d := 1) u x‖ * ω ‖grad (d := 1) u x‖) = ⊤ := by
  refine power_example hα hs₁ hs₂ hω hω0 fun R => ?_
  set n₀ := startIdx α s₁ s₂ with hn₀
  set χ := (s₁ + s₂) / 2 with hχ
  have hχ1 : 1 < χ := by rw [hχ]; linarith
  have p1 : 0 < α * 4 ^ (1 / s₁) := by positivity
  have p2 : 0 < α * 4 ^ (1 / s₂) := by positivity
  have hn : 1 ≤ n₀ := by rw [hn₀, startIdx]; linarith
  have hn0 : 0 < n₀ := by linarith
  have hsum : Summable fun n : ℕ => par n₀ n ^ (-χ) := by
    have h1 := ((Real.summable_one_div_nat_add_rpow n₀ χ).2 hχ1).mul_left (n₀ ^ χ)
    refine h1.congr fun n => ?_
    have h2 : (0 : ℝ) < n + n₀ := by positivity
    rw [abs_of_pos h2, par, show 1 + (n : ℝ) / n₀ = (n + n₀) / n₀ by field_simp; ring,
      Real.rpow_neg (by positivity), Real.div_rpow h2.le hn0.le]
    field_simp
  set B := ∑' n : ℕ, par n₀ n ^ (-χ)
  obtain ⟨y, hy, hRy⟩ := hωt (Real.exp B * |R|)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * y) (one_lt_two (α := ℝ))
  refine ⟨N, ?_⟩
  have h1 : ∑ n ∈ Finset.range N, par n₀ n ^ (-χ) ≤ B :=
    hsum.sum_le_tsum _ fun n _ => Real.rpow_nonneg (zero_le_one.trans (one_le_par hn n)) _
  have h2 : Real.exp B * |R| ≤ ω (2 ^ N / 2) :=
    hRy.trans (hω hy (mem_Ici.2 (by positivity)) (by linarith))
  calc R ≤ |R| := le_abs_self R
    _ = Real.exp (-B) * (Real.exp B * |R|) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ _ := by gcongr

lemma quarter_le_log (N : ℕ) : (N : ℝ) / 4 ≤ Real.log (Real.exp 1 + 2 ^ N / 2) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 : Real.exp ((N : ℝ) / 4) ≤ (√2) ^ N := by
    have h2 : Real.exp (1 / 4) ≤ √2 := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Real.exp_nat_mul]
      have h3 : Real.exp ((2 : ℕ) * (1 / 4)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
        linarith [Real.exp_one_lt_d9]
      exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) two_ne_zero).1 h3
    calc _ = Real.exp (1 / 4) ^ N := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by gcongr
  have h2 : (√2 ^ N) ^ 2 = (2 : ℝ) ^ N := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have h3 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  nlinarith [sq_nonneg (√2 ^ N - 1)]

/-- **Theorem 8.22(a): the form of the gain is sharp.** Let `0 < χ = (1/β + 1/γ) / 2 ≤ 1`, `α > 0`. There
are a constant `C > 0`, that depends only on `α, β, γ`, and a density `ρ` on the slab `[0, 1] × ℝ / ℤ` with
`∫ (e^(α ρ^β) + e^(α ρ^(-γ))) < ∞`, whose entropic time `u` satisfies `∫_U |du| ω_C(|du|) = ∞` for every
neighborhood `U` of an interior point `z`, where `ω_C` is the function of the theorem `two_moments`, which
gives `∫ |du| ω_c(|du|) < ∞` for a smaller constant `c > 0`. -/
theorem gain_sharp {α s₁ s₂ : ℝ} (hα : 0 < α) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs0 : 0 < s₁ + s₂)
    (hs : s₁ + s₂ ≤ 2) : ∃ K : ℝ, 0 < K ∧
    ∃ (ρ u : (Fin (1 + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ), IsExample ρ u z ∧
      (∃ M, ExpMoment (volume.restrict (box 1)) ρ α s₁ M) ∧
      (∃ M, ExpMoment (volume.restrict (box 1)) (fun x => 1 / ρ x) α s₂ M) ∧
      ∀ U ∈ 𝓝 z, ∫⁻ x in U, ENNReal.ofReal
        (‖grad (d := 1) u x‖ * omega ((s₁ + s₂) / 2) K ‖grad (d := 1) u x‖) = ⊤ := by
  set n₀ := startIdx α s₁ s₂ with hn₀
  set χ := (s₁ + s₂) / 2 with hχ
  have hχ0 : 0 < χ := by positivity
  have hχ1 : χ ≤ 1 := by rw [hχ]; linarith
  have p1 : 0 < α * 4 ^ (1 / s₁) := by positivity
  have p2 : 0 < α * 4 ^ (1 / s₂) := by positivity
  have hn : 2 ≤ n₀ := by rw [hn₀, startIdx]; linarith
  have hn0 : 0 < n₀ := by linarith
  have hpar : ∀ n : ℕ, ((n : ℝ) + 1) / n₀ ≤ par n₀ n := fun n => by
    rw [par, add_div, add_comm]
    have : 1 / n₀ ≤ 1 := by rw [div_le_one hn0]; linarith
    linarith
  have hω0 : ∀ K y : ℝ, 0 ≤ y → 0 ≤ omega χ K y := fun K y hy => by
    have : 0 ≤ Real.log (Real.exp 1 + y) :=
      Real.log_nonneg (by linarith [Real.one_le_exp (zero_le_one (α := ℝ))])
    unfold omega; split_ifs <;> positivity
  rcases hχ1.eq_or_lt with h1 | h1
  · -- `χ = 1`
    refine ⟨2 * n₀ + 2, by positivity, power_example hα hs₁ hs₂
      (omega_mono (by positivity) hχ1) (hω0 _) fun R => ?_⟩
    rw [← hn₀, ← hχ, h1]
    obtain ⟨N, hN⟩ := exists_nat_ge (max R 17)
    refine ⟨N, ?_⟩
    have hN17 : (17 : ℝ) ≤ N := (le_max_right _ _).trans hN
    have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, par n₀ n ^ (-1 : ℝ) ≤ n₀ * Real.log (N + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have h2 : par n₀ N ^ (-1 : ℝ) ≤ n₀ * (1 / (N + 2)) := by
          rw [Real.rpow_neg_one, par, show 1 + (N : ℝ) / n₀ = (N + n₀) / n₀ by field_simp; ring,
            inv_div, mul_one_div]
          gcongr
        have h3 : 1 / ((N : ℝ) + 2) ≤ Real.log (N + 2) - Real.log (N + 1) := by
          have h4 := Real.log_le_sub_one_of_pos (show 0 < ((N : ℝ) + 1) / (N + 2) by positivity)
          rw [Real.log_div (by positivity) (by positivity)] at h4
          have h5 : ((N : ℝ) + 1) / (N + 2) - 1 = -(1 / (N + 2)) := by field_simp; ring
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hn0.le
        push_cast
        rw [show (N : ℝ) + 1 + 1 = N + 2 by ring]
        linarith
    have h2 : Real.exp (-(n₀ * Real.log (N + 1))) = ((N : ℝ) + 1) ^ (-n₀) := by
      rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
    have h3 : ((N : ℝ) + 1) ^ (n₀ + 1) ≤ omega 1 (2 * n₀ + 2) (2 ^ N / 2) := by
      rw [omega, ite_eq_left rfl]
      have h4 : (N : ℝ) + 1 ≤ ((N : ℝ) / 4) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith
      calc _ ≤ (((N : ℝ) / 4) ^ (2 : ℝ)) ^ (n₀ + 1) := by gcongr
        _ = ((N : ℝ) / 4) ^ (2 * n₀ + 2) := by
            rw [← Real.rpow_mul (by positivity)]; congr 1; ring
        _ ≤ _ := by gcongr; exact quarter_le_log N
    calc R ≤ (N : ℝ) + 1 := by linarith [(le_max_left _ _).trans hN]
      _ = ((N : ℝ) + 1) ^ (-n₀) * ((N : ℝ) + 1) ^ (n₀ + 1) := by
          rw [← Real.rpow_add (by positivity)]; simp
      _ ≤ Real.exp (-∑ n ∈ Finset.range N, par n₀ n ^ (-1 : ℝ)) * omega 1 (2 * n₀ + 2) (2 ^ N / 2) := by
          rw [← h2]
          gcongr
          exact hsum N
  · -- `χ < 1`
    set a := 1 - χ with ha
    have ha0 : 0 < a := by rw [ha]; linarith
    set Q := n₀ ^ χ / a with hQ
    have hQ0 : 0 < Q := by positivity
    refine ⟨(Q + 1) * 4 ^ a, by positivity, power_example hα hs₁ hs₂
      (omega_mono (by positivity) hχ1) (hω0 _) fun R => ?_⟩
    rw [← hn₀, ← hχ]
    have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, par n₀ n ^ (-χ) ≤ Q * (N : ℝ) ^ a := by
      intro N
      induction N with
      | zero => simp [Real.zero_rpow ha0.ne']
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have h2 : par n₀ N ^ (-χ) ≤ n₀ ^ χ * ((N : ℝ) + 1) ^ (-χ) := by
          calc _ ≤ (((N : ℝ) + 1) / n₀) ^ (-χ) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) (hpar N) (by linarith)
            _ = _ := by
                rw [Real.div_rpow hN1.le hn0.le, Real.rpow_neg hn0.le]; field_simp
        have h3 : a * ((N : ℝ) + 1) ^ (-χ) ≤ ((N : ℝ) + 1) ^ a - (N : ℝ) ^ a := by
          have h4 := rpow_one_add_le_one_add_mul_self (s := -(1 / ((N : ℝ) + 1))) (p := a) (by
            have : 1 / ((N : ℝ) + 1) ≤ 1 := by
              rw [div_le_one hN1]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
            linarith) ha0.le (by linarith)
          have h5 : 1 + -(1 / ((N : ℝ) + 1)) = N / (N + 1) := by field_simp; ring
          rw [h5, Real.div_rpow (by positivity) hN1.le] at h4
          have h6 : 0 < ((N : ℝ) + 1) ^ a := by positivity
          have h7 := mul_le_mul_of_nonneg_right h4 h6.le
          rw [div_mul_cancel₀ _ h6.ne'] at h7
          have h8 : ((N : ℝ) + 1) ^ (-χ) = ((N : ℝ) + 1) ^ a / (N + 1) := by
            rw [ha, Real.rpow_sub hN1, Real.rpow_one, Real.rpow_neg hN1.le]; field_simp
          rw [h8]
          have h9 : (1 + a * -(1 / ((N : ℝ) + 1))) * ((N : ℝ) + 1) ^ a =
              ((N : ℝ) + 1) ^ a - a * (((N : ℝ) + 1) ^ a / (N + 1)) := by ring
          linarith
        have h4 : n₀ ^ χ * ((N : ℝ) + 1) ^ (-χ) ≤ Q * (((N : ℝ) + 1) ^ a - (N : ℝ) ^ a) := by
          calc _ = Q * (a * ((N : ℝ) + 1) ^ (-χ)) := by rw [hQ]; field_simp
            _ ≤ _ := by gcongr
        push_cast
        linarith
    obtain ⟨N, hN⟩ := exists_nat_ge (|R| ^ (1 / a))
    refine ⟨N, ?_⟩
    have h2 : |R| ≤ (N : ℝ) ^ a := by
      have h3 := Real.rpow_le_rpow (by positivity) hN ha0.le
      rwa [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel ha0.ne', Real.rpow_one] at h3
    have h3 : Real.exp ((Q + 1) * (N : ℝ) ^ a) ≤ omega χ ((Q + 1) * 4 ^ a) (2 ^ N / 2) := by
      rw [omega, ite_eq_right h1.ne]
      refine Real.exp_le_exp.2 ?_
      calc (Q + 1) * (N : ℝ) ^ a = (Q + 1) * 4 ^ a * ((N : ℝ) / 4) ^ a := by
            rw [Real.div_rpow (by positivity) (by norm_num)]; field_simp
        _ ≤ _ := by gcongr; exact quarter_le_log N
    calc R ≤ |R| := le_abs_self R
      _ ≤ (N : ℝ) ^ a := h2
      _ ≤ Real.exp ((N : ℝ) ^ a) := by linarith [Real.add_one_le_exp ((N : ℝ) ^ a)]
      _ = Real.exp (-(Q * (N : ℝ) ^ a)) * Real.exp ((Q + 1) * (N : ℝ) ^ a) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
          have := hsum N
          gcongr

/-! ### Case (c): one bound and any moment -/

/-- A sequence that tends to infinity as slowly as prescribed. -/
lemma exists_slow (Φ : ℝ → ℝ) : ∃ u : ℕ → ℝ, u 0 = 4 ∧ (∀ n, u n ≤ u (n + 1)) ∧
    (∀ n, u (n + 1) ≤ 2 * u n) ∧ Tendsto u atTop atTop ∧ ∀ n, Φ (u n) ≤ |Φ 4| + √2 ^ n := by
  classical
  let u : ℕ → ℝ := fun n => Nat.rec 4 (fun n x => if Φ (2 * x) ≤ √2 ^ (n + 1) then 2 * x else x) n
  have hs : ∀ n, u (n + 1) = if Φ (2 * u n) ≤ √2 ^ (n + 1) then 2 * u n else u n := fun n => rfl
  have h4 : ∀ n, 4 ≤ u n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [hs]; split_ifs <;> linarith
  have h1 : ∀ n, u n ≤ u (n + 1) := fun n => by rw [hs]; split_ifs <;> linarith [h4 n]
  have h2 : ∀ n, u (n + 1) ≤ 2 * u n := fun n => by rw [hs]; split_ifs <;> linarith [h4 n]
  have hs2 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hmono : Monotone u := monotone_nat_of_le_succ h1
  refine ⟨u, rfl, h1, h2, ?_, fun n => ?_⟩
  · -- doubling happens after every index
    have key : ∀ n, ∃ m, 2 * u n ≤ u m := by
      intro n
      by_contra hc
      push Not at hc
      have hconst : ∀ k, u (n + k) = u n := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          have h3 := hc (n + k + 1)
          have h5 := hs (n + k)
          split_ifs at h5 with h6
          · rw [ih] at h5; linarith
          · rw [← add_assoc, h5, ih]
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Φ (2 * u n)) hs2
      have h5 := hs (n + k)
      rw [hconst k, ite_eq_left (hk.le.trans (pow_le_pow_right₀ hs2.le (by omega)))] at h5
      have := hconst (k + 1)
      rw [← add_assoc, h5] at this
      linarith [h4 n]
    have key2 : ∀ k : ℕ, ∃ m, (2 : ℝ) ^ k ≤ u m := by
      intro k
      induction k with
      | zero => exact ⟨0, by norm_num; linarith [h4 0]⟩
      | succ k ih =>
        obtain ⟨m, hm⟩ := ih
        obtain ⟨m', hm'⟩ := key m
        exact ⟨m', by rw [pow_succ]; linarith⟩
    refine tendsto_atTop_atTop_of_monotone hmono fun R => ?_
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (one_lt_two (α := ℝ))
    obtain ⟨m, hm⟩ := key2 k
    exact ⟨m, hk.le.trans hm⟩
  · induction n with
    | zero =>
      have h5 : Φ (u 0) ≤ |Φ 4| := le_abs_self (Φ 4)
      rw [pow_zero]; linarith
    | succ n ih =>
      rw [hs]
      split_ifs with h
      · exact h.trans (by linarith [abs_nonneg (Φ 4)])
      · exact ih.trans (by
          have := pow_le_pow_right₀ hs2.le (Nat.le_succ n)
          simpa using this)

/-- When the ratios tend to zero, every positive power compensates the loss. -/
lemma exists_big {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ N : ℕ, R ≤ Real.exp (-(4 * ∑ n ∈ Finset.range N, t n)) * (2 ^ N / 2) ^ δ := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := ht.cesaro
  have h2 : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, t i < δ * Real.log 2 / 8 :=
    h1.eventually (gt_mem_nhds (by positivity : (0:ℝ) < δ * Real.log 2 / 8))
  have h3 : ∀ᶠ n : ℕ in atTop, (|R| + δ * Real.log 2) / (δ * Real.log 2 / 2) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨N, ⟨h2, h3⟩, hN⟩ := ((h2.and h3).and (eventually_gt_atTop 0)).exists
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨N, ?_⟩
  rw [inv_mul_lt_iff₀ hN0] at h2
  rw [div_le_iff₀ (by positivity)] at h3
  have e : ((2 : ℝ) ^ N / 2) ^ δ = Real.exp ((N * Real.log 2 - Real.log 2) * δ) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) two_ne_zero, Real.log_pow]
  rw [e, ← Real.exp_add]
  calc R ≤ |R| := le_abs_self R
    _ ≤ Real.exp |R| := by linarith [Real.add_one_le_exp |R|]
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

lemma summable_slow {Φ : ℝ → ℝ} {u : ℕ → ℝ} {K : ℝ} (h0 : ∀ n, 0 ≤ Φ (u n))
    (h : ∀ n, Φ (u n) ≤ K + √2 ^ n) : Summable fun n => (2⁻¹ : ℝ) ^ n * Φ (u n) := by
  have h1 : Summable fun n : ℕ => (2⁻¹ : ℝ) ^ n * (K + √2 ^ n) := by
    have a1 : Summable fun n : ℕ => (2⁻¹ : ℝ) ^ n := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have a2 : Summable fun n : ℕ => (2⁻¹ * √2 : ℝ) ^ n := by
      refine summable_geometric_of_lt_one (by positivity) ?_
      have : √2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
      linarith
    refine ((a1.mul_right K).add a2).congr fun n => ?_
    rw [mul_pow]; ring
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (h0 n))
    (fun n => mul_le_mul_of_nonneg_left (h n) (by positivity)) h1

/-- The common conclusion of the two parts of (c). -/
lemma Spread.power_solution {u v Θ : ℕ → ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ} (S : Spread u v Θ Ψ I)
    (ht : Tendsto (fun n => √(v n / u n)) atTop (𝓝 0)) :
    ∃ (ρ τ : (Fin (1 + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ), IsExample ρ τ z ∧ (∀ x, ρ x / 4 ∈ I) ∧
      IntegrableOn (fun x => Ψ (ρ x)) (box 1) ∧ ∀ ε : ℝ, 0 < ε → ∀ U ∈ 𝓝 z,
        ∫⁻ x in U, ENNReal.ofReal (‖grad (d := 1) τ x‖ ^ (1 + ε)) = ⊤ := by
  have hd : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  obtain ⟨ρ, τ, z, hE, hI, hΨ, hg⟩ := S.solution (ω := fun j y => max y 0 ^ (1 / ((j : ℝ) + 1)))
    (fun j x y hxy => Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 hxy) (hd j).le)
    (fun j y => Real.rpow_nonneg (le_max_right _ _) _) (fun j R => by
      obtain ⟨N, hN⟩ := exists_big ht (hd j) R
      refine ⟨N, ?_⟩
      rw [max_eq_left (by positivity)]; exact hN)
  refine ⟨ρ, τ, z, hE, hI, hΨ, fun ε hε U hU => ?_⟩
  refine hg (fun y => y ^ (1 + ε)) (fun a ha b _ hab => Real.rpow_le_rpow ha hab (by linarith))
    (by fun_prop) ?_ U hU
  have h1 : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) < ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
  filter_upwards [h1] with j hj y hy
  rw [max_eq_left hy.le]
  calc y * y ^ (1 / ((j : ℝ) + 1)) = y ^ (1 + 1 / ((j : ℝ) + 1)) := by
        rw [Real.rpow_add hy, Real.rpow_one]
    _ ≤ _ := su_rpow_le hy (by linarith) (by have := hd j; linarith)

/-- **Theorem 8.22(c), lower bound.** Let `Ψ ≥ 0` be non-decreasing on `[0, ∞)`, however large. There
is a density `ρ ≥ 1/4` on the slab `[0, 1] × ℝ / ℤ` with `∫ Ψ(ρ) < ∞`, whose entropic time `u` satisfies
`∫_U |du| ^ (1 + ε) = ∞` for every `ε > 0` and every neighborhood `U` of an interior point `z`. (On the
cylinder of the article, of volume `1/4`, the bound is `ρ ≥ 1`; the article states `ρ ≥ 3/4`.) -/
theorem no_gain_lower {Ψ : ℝ → ℝ} (hΨ : MonotoneOn Ψ (Ici 0)) (hΨ0 : ∀ y, 0 ≤ y → 0 ≤ Ψ y) :
    ∃ (ρ u : (Fin (1 + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ), IsExample ρ u z ∧ (∀ x, 1 / 4 ≤ ρ x) ∧
      IntegrableOn (fun x => Ψ (ρ x)) (box 1) ∧ ∀ ε : ℝ, 0 < ε → ∀ U ∈ 𝓝 z,
        ∫⁻ x in U, ENNReal.ofReal (‖grad (d := 1) u x‖ ^ (1 + ε)) = ⊤ := by
  have hΨ' : Monotone fun y => Ψ (max y 0) := fun x y hxy =>
    hΨ (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max_right 0 hxy)
  have hΨ0' : ∀ y, 0 ≤ Ψ (max y 0) := fun y => hΨ0 _ (le_max_right _ _)
  set Φ : ℝ → ℝ := fun y => Ψ (max y 0) + y ^ 2 with hΦ
  have hΦ0 : ∀ y, 0 ≤ Φ y := fun y => add_nonneg (hΨ0' y) (sq_nonneg y)
  have hΦm : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Φ x ≤ Φ y := fun hx hxy =>
    add_le_add (hΨ' hxy) (pow_le_pow_left₀ hx hxy 2)
  obtain ⟨u, hu0, hu1, hu2, hut, huΦ⟩ := exists_slow Φ
  have hu4 : ∀ n, 4 ≤ u n := fun n => hu0 ▸ (monotone_nat_of_le_succ hu1 (Nat.zero_le n))
  have hr : ∀ n, √(1 / 4 / u n) = 1 / 2 * √(u n)⁻¹ := fun n => by
    rw [show 1 / 4 / u n = (1 / 2) ^ 2 * (u n)⁻¹ by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have S : Spread u (fun _ => 1 / 4) (fun n => Φ (u n)) Φ (Ici (1 / 16)) := by
    refine ⟨fun _ => by norm_num, fun n => by linarith [hu4 n], fun n => ?_, fun n => ?_, by
      simp only [hu0]; norm_num, fun n => mem_Ici.2 (by norm_num), fun n => mem_Ici.2 (by linarith [hu4 n]),
      fun n x h _ => ?_, measurableSet_Ici, hΨ'.measurable.add (measurable_id.pow_const 2), hΦ0,
      fun a b ha => ⟨Φ b, fun y hy => hΦm (ha.le.trans hy.1) hy.2⟩,
      fun n y hy => hΦm (by linarith [hy.1]) hy.2, summable_slow (fun n => hΦ0 _) huΦ, fun y hy => ?_⟩
    · refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ (by linarith [hu4 n])]; linarith [hu4 n]
    · have h1 := hu2 n; have h2 := hu4 n
      calc √(u (n + 1) * (1 / 4)) < √(4 * (u n * (1 / 4))) :=
            Real.sqrt_lt_sqrt (by linarith [hu4 (n + 1)]) (by linarith)
        _ = 2 * √(u n * (1 / 4)) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · rw [interior_Ici, mem_Ioi]; linarith
    · linarith [abs_mul_log_le hy, hΨ0' y]
  have ht : Tendsto (fun n => √((fun _ : ℕ => (1 / 4 : ℝ)) n / u n)) atTop (𝓝 0) := by
    simp only [hr]
    have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp hut)
    rw [Real.sqrt_zero] at this
    simpa only [mul_zero, Function.comp_def] using this.const_mul (1 / 2)
  obtain ⟨ρ, τ, z, hE, hI, hi, hg⟩ := S.power_solution ht
  refine ⟨ρ, τ, z, hE, fun x => by have := mem_Ici.1 (hI x); linarith, ?_, hg⟩
  have hm : Measurable fun x => Ψ (max (ρ x) 0) := hΨ'.measurable.comp hE.measurable
  have h1 : IntegrableOn (fun x => Ψ (max (ρ x) 0)) (box 1) :=
    Integrable.mono' hi hm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hΨ0' _)]; simp only [hΦ]; linarith [sq_nonneg (ρ x)])
  simpa only [max_eq_left (hE.pos _).le] using h1

/-- **Theorem 8.22(c), upper bound.** Let `Ψ ≥ 0` be non-decreasing on `[0, ∞)`, however large. There
is a density `ρ ≤ 4` on the slab `[0, 1] × ℝ / ℤ` with `∫ Ψ(1 / ρ) < ∞`, whose entropic time `u` satisfies
`∫_U |du| ^ (1 + ε) = ∞` for every `ε > 0` and every neighborhood `U` of an interior point `z`. (On the
cylinder of the article, of volume `1/4`, the bound is `ρ ≤ 16`; the article states `ρ ≤ 20`.) -/
theorem no_gain_upper {Ψ : ℝ → ℝ} (hΨ : MonotoneOn Ψ (Ici 0)) (hΨ0 : ∀ y, 0 ≤ y → 0 ≤ Ψ y) :
    ∃ (ρ u : (Fin (1 + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ), IsExample ρ u z ∧ (∀ x, ρ x ≤ 4) ∧
      IntegrableOn (fun x => Ψ (1 / ρ x)) (box 1) ∧ ∀ ε : ℝ, 0 < ε → ∀ U ∈ 𝓝 z,
        ∫⁻ x in U, ENNReal.ofReal (‖grad (d := 1) u x‖ ^ (1 + ε)) = ⊤ := by
  have hΨ' : Monotone fun y => Ψ (max y 0) := fun x y hxy =>
    hΨ (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max_right 0 hxy)
  have hΨ0' : ∀ y, 0 ≤ Ψ (max y 0) := fun y => hΨ0 _ (le_max_right _ _)
  set Φ : ℝ → ℝ := fun y => Ψ (max y 0) + 16 with hΦ
  have hΦ0 : ∀ y, 0 ≤ Φ y := fun y => add_nonneg (hΨ0' y) (by norm_num)
  obtain ⟨w, hw0, hw1, hw2, hwt, hwΦ⟩ := exists_slow Φ
  have hw4 : ∀ n, 4 ≤ w n := fun n => hw0 ▸ (monotone_nat_of_le_succ hw1 (Nat.zero_le n))
  have hwp : ∀ n, 0 < w n := fun n => by linarith [hw4 n]
  have hwi : ∀ n, 1 / w n ≤ 1 / 4 := fun n => one_div_le_one_div_of_le (by norm_num) (hw4 n)
  have hr : ∀ n, √(1 / w n / 4) = 1 / 2 * √(w n)⁻¹ := fun n => by
    rw [show 1 / w n / 4 = (1 / 2) ^ 2 * (w n)⁻¹ by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have S : Spread (fun _ => 4) (fun n => 1 / w n) (fun n => Φ (w n))
      (fun y => Ψ (max (1 / y) 0) + y ^ 2) (Ioc 0 1) := by
    refine ⟨fun n => one_div_pos.2 (hwp n), fun n => by linarith [hwi n], fun n => ?_, fun n => ?_, by
      simp only [hw0]; norm_num, fun n => ⟨by have := hwp n; positivity, by linarith [hwi n]⟩,
      fun n => ⟨by norm_num, by norm_num⟩, fun n x h h' => ?_, measurableSet_Ioc,
      (hΨ'.measurable.comp (measurable_const.div measurable_id)).add (measurable_id.pow_const 2),
      fun y => add_nonneg (hΨ0' _) (sq_nonneg y), fun a b ha => ⟨Ψ (max (1 / a) 0) + b ^ 2, fun y hy =>
        add_le_add (hΨ' (one_div_le_one_div_of_le ha hy.1)) (pow_le_pow_left₀ (ha.le.trans hy.1) hy.2 2)⟩,
      fun n y hy => ?_, summable_slow (fun n => hΦ0 _) hwΦ, fun y hy => ?_⟩
    · refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      linarith [hwi n]
    · have h1 := hw1 n; have h2 := hwp n; have h3 := hwp (n + 1)
      have h4 : 1 / w (n + 1) ≤ 1 / w n := one_div_le_one_div_of_le h2 h1
      have h5 : 0 < 1 / w n := one_div_pos.2 h2
      calc √(4 * (1 / w (n + 1))) ≤ √(4 * (1 / w n)) := Real.sqrt_le_sqrt (by linarith)
        _ < 2 * √(4 * (1 / w n)) := by
            have : 0 < √(4 * (1 / w n)) := Real.sqrt_pos.2 (by positivity)
            linarith
    · rw [interior_Ioc]
      exact ⟨lt_trans (by have := hwp n; positivity) h, by linarith⟩
    · have hy0 : 0 < y := (one_div_pos.2 (hwp n)).trans_le hy.1
      refine add_le_add (hΨ' ?_) (by nlinarith [hy.2])
      rw [div_le_iff₀ hy0]
      have := (div_le_iff₀ (hwp n)).1 hy.1
      linarith
    · linarith [abs_mul_log_le hy, hΨ0' (1 / y)]
  have ht : Tendsto (fun n => √((1 / w n) / (fun _ : ℕ => (4 : ℝ)) n)) atTop (𝓝 0) := by
    simp only [hr]
    have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp hwt)
    rw [Real.sqrt_zero] at this
    simpa only [mul_zero, Function.comp_def] using this.const_mul (1 / 2)
  obtain ⟨ρ, τ, z, hE, hI, hi, hg⟩ := S.power_solution ht
  refine ⟨ρ, τ, z, hE, fun x => by have := (hI x).2; linarith, ?_, hg⟩
  have hm : Measurable fun x => Ψ (max (1 / ρ x) 0) :=
    hΨ'.measurable.comp (measurable_const.div hE.measurable)
  have h1 : IntegrableOn (fun x => Ψ (max (1 / ρ x) 0)) (box 1) :=
    Integrable.mono' hi hm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hΨ0' _)]
      have h2 := sq_nonneg (ρ x)
      linarith)
  simpa only [max_eq_left (one_div_pos.2 (hE.pos _)).le] using h1

end EntropicTime.Laminate
