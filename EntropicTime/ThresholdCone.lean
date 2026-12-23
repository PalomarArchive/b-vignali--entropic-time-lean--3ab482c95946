module

public import Mathlib
public import EntropicTime.ThresholdGrad

/-!
# The gradient is timelike, with uniform bounds (Lemma 11.9)
-/

@[expose] public section

open Real Set Filter Topology
open scoped ContDiff

namespace EntropicTime.Threshold

/-! ### The core profile: elementary bounds -/

lemma one_le_sqrt' (y : ℝ) : 1 ≤ √(1 + y ^ 2) := by
  rw [Real.one_le_sqrt]; nlinarith [sq_nonneg y]

lemma le_sqrt' {y : ℝ} (_hy : 0 ≤ y) : y ≤ √(1 + y ^ 2) :=
  Real.le_sqrt_of_sq_le (by linarith)

lemma sqrt_le' {y : ℝ} (hy : 0 ≤ y) : √(1 + y ^ 2) ≤ 1 + y := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

lemma e0_mem {y : ℝ} (hy : 0 ≤ y) : 0 ≤ e0 y ∧ e0 y ≤ 1 / 8 ∧ e0 y ≤ y / 8 := by
  have h1 := one_le_sqrt' y; have h2 := le_sqrt' hy; have h3 := sqrt_le' hy
  unfold e0
  exact ⟨by linarith, by linarith, by linarith⟩

lemma e1_mem {y : ℝ} (hy : 0 ≤ y) : 0 ≤ e1 y ∧ e1 y ≤ 1 / 8 := by
  have h1 := sqrt_pos' y; have h2 := le_sqrt' hy
  have h3 : y / √(1 + y ^ 2) ≤ 1 := (div_le_one h1).2 h2
  have h4 : 0 ≤ y / √(1 + y ^ 2) := by positivity
  unfold e1
  exact ⟨by linarith, by linarith⟩

lemma w0_mem (y : ℝ) : 0 ≤ w0 y ∧ w0 y ≤ 1 / 8 := by
  have h1 := one_le_sqrt' y
  have h3 : 1 / √(1 + y ^ 2) ≤ 1 := (div_le_one (by linarith)).2 h1
  have h4 : 0 ≤ 1 / √(1 + y ^ 2) := by positivity
  unfold w0
  exact ⟨by linarith, by linarith⟩

lemma w0_eq' (y : ℝ) : w0 y = y ^ 2 / (√(1 + y ^ 2) * (√(1 + y ^ 2) + 1)) / 8 := by
  have h1 := one_le_sqrt' y; have h2 := sq_sqrt' y
  unfold w0
  generalize √(1 + y ^ 2) = r at *
  have h3 : r ≠ 0 := by positivity
  have h4 : r + 1 ≠ 0 := by positivity
  field_simp
  nlinarith

lemma w0_le (y : ℝ) : w0 y ≤ y ^ 2 := by
  have h1 := one_le_sqrt' y
  rw [w0_eq', div_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_self_nonneg y, mul_nonneg (sq_nonneg y) (show 0 ≤ √(1 + y ^ 2) *
    (√(1 + y ^ 2) + 1) - 1 by nlinarith)]

lemma w0_ge_one {y : ℝ} (hy : 1 ≤ y) : 1 / 32 ≤ w0 y := by
  have h2 : 4 / 3 ≤ √(1 + y ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h3 : 1 / √(1 + y ^ 2) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  unfold w0; linarith

lemma w0_ge {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ 1) : y ^ 2 / 32 ≤ w0 y := by
  have h1 := one_le_sqrt' y
  have h2 : √(1 + y ^ 2) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  rw [w0_eq', div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
  have h3 : √(1 + y ^ 2) * (√(1 + y ^ 2) + 1) * 8 ≤ 32 := by nlinarith
  exact mul_le_mul_of_nonneg_left h3 (sq_nonneg y)

namespace Prof
variable {k : ℕ} (P : Prof k)

lemma A_small {i j l : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) (hl : l ≤ 2) (u v s : ℝ) :
    |P.A i j l u v s| ≤ 1 / 10 ^ 8 := P.ha_small i hi j hj l hl u v s

lemma A_nonneg (u v s : ℝ) : 0 ≤ P.A 0 0 0 u v s := by
  have := P.hε; have h1 := P.ha_nonneg u; have h2 := P.ha_nonneg v; have h3 := P.ha_nonneg s
  unfold A; positivity

lemma A_zero_u {i j l : ℕ} {u v s : ℝ} (h : 1 / 8 ≤ |u|) : P.A i j l u v s = 0 := by
  simp [A, P.ha_zero i u h]
lemma A_zero_v {i j l : ℕ} {u v s : ℝ} (h : 1 / 8 ≤ |v|) : P.A i j l u v s = 0 := by
  simp [A, P.ha_zero j v h]
lemma A_zero_s {i j l : ℕ} {u v s : ℝ} (h : 1 / 8 ≤ |s|) : P.A i j l u v s = 0 := by
  simp [A, P.ha_zero l s h]

lemma p0_mem (u v s : ℝ) : |P.p0 u v s - 1| ≤ 1 / 10 ^ 8 := by
  have := P.A_small (i := 1) (j := 0) (l := 0) (by norm_num) (by norm_num) (by norm_num) u v s
  have e : P.p0 u v s - 1 = P.A 1 0 0 u v s / 8 := by unfold p0; ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have := abs_nonneg (P.A 1 0 0 u v s)
  linarith

section Point
variable {u v s : ℝ}

lemma S_pos (hv : 0 < v) (hs : 0 < s) : 0 < S v s := by unfold S; positivity
lemma S_mul_v (hv : 0 < v) : S v s * v = 2 * s := by unfold S; field_simp
lemma al_pos (hv : 0 < v) (hs : 0 < s) : 0 < al v s := by unfold al; positivity
lemma al_mul_S (hv : 0 < v) (hs : 0 < s) : al v s * S v s = 2 * v := by unfold al S; field_simp
lemma y_nonneg (hv : 0 < v) (hs : 0 < s) : 0 ≤ P.y u v s := by
  have := P.A_nonneg u v s
  unfold y; positivity
lemma y_mul_S (hv : 0 < v) (hs : 0 < s) : P.y u v s * S v s = P.A 0 0 0 u v s := by
  unfold y S; field_simp

/-- The value of `β` at `y` times `S` is small. -/
lemma β_mul_S (hv : 0 < v) (hs : 0 < s) :
    0 ≤ P.β (P.y u v s) * S v s ∧ P.β (P.y u v s) * S v s ≤ P.A 0 0 0 u v s := by
  have hS := S_pos hv hs
  have hy := P.y_nonneg (u := u) hv hs
  have h1 := P.hβ_mem (P.y u v s)
  refine ⟨mul_nonneg h1.1 hS.le, ?_⟩
  by_cases h : P.y u v s ≤ 1
  · rw [(P.hβ_zero _ (abs_le.2 ⟨by linarith, h⟩)).1, zero_mul]; exact P.A_nonneg u v s
  · push Not at h
    rw [← P.y_mul_S (u := u) hv hs]
    exact mul_le_mul_of_nonneg_right (by linarith [h1.2]) hS.le

end Point

section Layer
variable {y p t : ℝ}

lemma pb_mem (hp : |p - 1| ≤ 1 / 10 ^ 8) : 1 / 21 ≤ p * P.b t ∧ p * P.b t ≤ 1 / 9 := by
  have h1 := P.hb_mem t
  have h2 := abs_le.1 hp
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

lemma β1_small (hy : 0 ≤ y) : 0 ≤ P.β1 y ∧ P.β1 y ≤ 1 / 10 ^ 8 := by
  by_cases h : y ≤ 1
  · rw [(P.hβ_zero _ (abs_le.2 ⟨by linarith, h⟩)).2.1]; norm_num
  · push Not at h
    have h1 := P.hβ_slow y (by linarith)
    have h2 : 0 ≤ P.β1 y := by
      by_contra hc
      push Not at hc
      nlinarith [h1.1]
    exact ⟨h2, by nlinarith [h1.2]⟩

lemma eh_mem (hy : 0 ≤ y) (hp : |p - 1| ≤ 1 / 10 ^ 8) :
    0 ≤ P.eh y p t ∧ P.eh y p t ≤ 1 / 8 ∧ P.eh y p t ≤ y / 8 := by
  have h1 := P.hβ_mem y; have h2 := e0_mem hy; have h3 := P.pb_mem (t := t) hp
  unfold eh
  rw [mul_assoc]
  generalize p * P.b t = q at *
  refine ⟨?_, ?_, ?_⟩
  · have := mul_nonneg (sub_nonneg.2 h1.2) h2.1
    have := mul_nonneg h1.1 (show 0 ≤ q by linarith)
    linarith
  · nlinarith [h1.1, h1.2, h2.2.1, h3.2]
  · by_cases h : y ≤ 1
    · rw [(P.hβ_zero _ (abs_le.2 ⟨by linarith, h⟩)).1]; linarith [h2.2.2]
    · push Not at h
      nlinarith [h1.1, h1.2, h2.2.2, h3.2]

lemma ehy_small (hy : 0 ≤ y) (hp : |p - 1| ≤ 1 / 10 ^ 8) : |P.ehy y p t| ≤ 1 / 4 := by
  have h1 := P.hβ_mem y; have h2 := e0_mem hy; have h3 := P.pb_mem (t := t) hp
  have h4 := P.β1_small hy; have h5 := e1_mem hy
  unfold ehy
  generalize p * P.b t = q at *
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h1.2) h5.1, mul_nonneg h1.1 h5.1,
    mul_nonneg h4.1 h2.1, mul_nonneg h4.1 (show 0 ≤ q by linarith)]

/-- The main parts of `v ∂ᵥ f` and `s ∂ₛ f`. -/
noncomputable def Th (y p t : ℝ) : ℝ := P.Eh y p t + P.β y * p * (P.V * P.b1 t)
noncomputable def ch (y p t : ℝ) : ℝ := P.Eh y p t + P.β y * p * (P.b1 t / 2)

lemma cb_le (t : ℝ) : P.b t + P.b1 t / 2 ≤ 1 / 9 := by
  have h1 := P.hb_mem t; have h2 := P.hq t; have h3 := P.hV
  by_contra hc
  push Not at hc
  have h4 : 1 / 50 < P.b1 t := by linarith [h1.2]
  nlinarith [sq_nonneg (P.b t + P.b1 t / 2), h1.2, h3.2]

/-- A pure inequality: the combination of two timelike pieces and of a small one. -/
lemma combine {β w p Tb cb x : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hw : 1 / 32 ≤ w) (hw' : w ≤ 1 / 8)
    (hp : |p - 1| ≤ 1 / 10 ^ 8) (hTb : Tb ∈ Icc (1 / 20 : ℝ) 100)
    (hc : 4 * cb ^ 2 ≤ 2 * Tb - 1 / 10) (hx : |x| ≤ 1 / 10 ^ 8) :
    4 * ((1 - β) * w + β * p * cb + x) ^ 2 ≤
        (2 - 1 / 1500) * ((1 - β) * w + β * p * Tb + x) ∧
      1 / 40 ≤ (1 - β) * w + β * p * Tb + x ∧ (1 - β) * w + β * p * Tb + x ≤ 101 := by
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨hT1, hT2⟩ := hTb
  have hc2 : 4 * cb ^ 2 ≤ (2 - 1 / 1000) * Tb := by linarith
  set c := (1 - β) * w + β * p * cb with hcdef
  set T := (1 - β) * w + β * p * Tb with hTdef
  have hpT1 : 1 / 21 ≤ p * Tb := by nlinarith
  have hpT2 : p * Tb ≤ 100 + 1 / 10 ^ 6 := by nlinarith
  have hTl : 1 / 33 ≤ T := by
    rw [hTdef, mul_assoc]; nlinarith
  have hTu : T ≤ 100 + 1 / 10 ^ 6 := by
    rw [hTdef, mul_assoc]; nlinarith
  -- Jensen
  have hJ : c ^ 2 ≤ (1 - β) * w ^ 2 + β * (p * cb) ^ 2 := by
    have : (1 - β) * w ^ 2 + β * (p * cb) ^ 2 - c ^ 2 = β * (1 - β) * (w - p * cb) ^ 2 := by
      rw [hcdef]; ring
    have h2 : 0 ≤ β * (1 - β) * (w - p * cb) ^ 2 :=
      mul_nonneg (mul_nonneg hβ0 (by linarith)) (sq_nonneg _)
    linarith
  have hw2 : 4 * w ^ 2 ≤ (2 - 1 / 1100) * w := by nlinarith
  have hpc : 4 * (p * cb) ^ 2 ≤ (2 - 1 / 1100) * (p * Tb) := by
    have h1 : 4 * (p * cb) ^ 2 = p * (p * (4 * cb ^ 2)) := by ring
    have hp0 : 0 < p := by linarith
    have h2 : p * (4 * cb ^ 2) ≤ p * ((2 - 1 / 1000) * Tb) := mul_le_mul_of_nonneg_left hc2 hp0.le
    have h3 : p * (p * (4 * cb ^ 2)) ≤ p * (p * ((2 - 1 / 1000) * Tb)) :=
      mul_le_mul_of_nonneg_left h2 hp0.le
    have h4 : p * (p * ((2 - 1 / 1000) * Tb)) = (p * (2 - 1 / 1000)) * (p * Tb) := by ring
    rw [h1]
    refine h3.trans (h4.le.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hc3 : 4 * c ^ 2 ≤ (2 - 1 / 1100) * T := by
    have h1 := mul_le_mul_of_nonneg_left hw2 (show 0 ≤ 1 - β by linarith)
    have h2 := mul_le_mul_of_nonneg_left hpc hβ0
    have h3 : (2 - 1 / 1100) * T = (1 - β) * ((2 - 1 / 1100) * w) +
      β * ((2 - 1 / 1100) * (p * Tb)) := by rw [hTdef]; ring
    rw [h3]; linarith
  have hcb : |c| ≤ 10 := by
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_left (by norm_num)]
    nlinarith
  have hcx : |c * x| ≤ 10 * (1 / 10 ^ 8) := by
    rw [abs_mul]; exact mul_le_mul hcb hx (abs_nonneg _) (by norm_num)
  have hcx' := (abs_le.1 hcx).2
  have hxx : x ^ 2 ≤ 1 / 10 ^ 8 := by nlinarith
  refine ⟨?_, by linarith, by linarith⟩
  have : 4 * (c + x) ^ 2 = 4 * c ^ 2 + 8 * (c * x) + 4 * x ^ 2 := by ring
  rw [this]
  linarith

lemma layer (hy : 0 ≤ y) (hp : |p - 1| ≤ 1 / 10 ^ 8) :
    4 * P.ch y p t ^ 2 ≤ (2 - 1 / 1500) * P.Th y p t ∧ 0 ≤ P.Th y p t ∧ P.Th y p t ≤ 101 ∧
      P.ch y p t ≤ 63 / 500 ∧ (y ≤ 1 → P.Th y p t = w0 y ∧ P.ch y p t = w0 y) ∧
      (1 ≤ y → 1 / 40 ≤ P.Th y p t) := by
  have h1 := P.hβ_mem y
  by_cases h : y ≤ 1
  · have hz := P.hβ_zero _ (abs_le.2 ⟨by linarith, h⟩)
    have h2 := w0_mem y
    have e1 : P.Th y p t = w0 y := by simp [Th, Eh, hz.1, hz.2.1]
    have e2 : P.ch y p t = w0 y := by simp [ch, Eh, hz.1, hz.2.1]
    rw [e1, e2]
    refine ⟨by nlinarith, h2.1, by linarith, by linarith, fun _ => ⟨rfl, rfl⟩, fun hy1 => ?_⟩
    linarith [w0_ge_one hy1]
  · push Not at h
    have h2 := e0_mem hy; have h3 := P.pb_mem (t := t) hp; have h4 := P.hβ_slow y (by linarith)
    have hx : |y * P.β1 y * (e0 y - p * P.b t)| ≤ 1 / 10 ^ 8 := by
      rw [abs_mul, abs_of_nonneg h4.1]
      have : |e0 y - p * P.b t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      calc _ ≤ 1 / 10 ^ 8 * 1 := mul_le_mul h4.2 this (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    have e1 : P.Th y p t = (1 - P.β y) * w0 y + P.β y * p * (P.b t + P.V * P.b1 t) +
        y * P.β1 y * (e0 y - p * P.b t) := by unfold Th Eh; ring
    have e2 : P.ch y p t = (1 - P.β y) * w0 y + P.β y * p * (P.b t + P.b1 t / 2) +
        y * P.β1 y * (e0 y - p * P.b t) := by unfold ch Eh; ring
    have key := combine h1 (w0_ge_one h.le) (w0_mem y).2 hp (P.hT t) (P.hq t) hx
    rw [e1, e2]
    refine ⟨key.1, by linarith [key.2.1], key.2.2, ?_, fun h' => absurd h' (not_le.2 h),
      fun _ => key.2.1⟩
    have hcb := P.cb_le t
    have hp' := abs_le.1 hp
    have h5 : p * (P.b t + P.b1 t / 2) ≤ 1 / 8 := by
      by_cases hs : 0 ≤ P.b t + P.b1 t / 2
      · nlinarith
      · push Not at hs; nlinarith
    have hx' := (abs_le.1 hx).2
    have hw := (w0_mem y).2
    have h6 : P.β y * p * (P.b t + P.b1 t / 2) ≤ P.β y * (1 / 8) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h5 h1.1
    have h7 : (1 - P.β y) * w0 y ≤ (1 - P.β y) * (1 / 8) :=
      mul_le_mul_of_nonneg_left hw (by linarith [h1.2])
    linarith

end Layer

omit P in
lemma small3 {q b a : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (h2 : 0 ≤ b) (h3 : b ≤ 1)
    (ha : |a| ≤ 1 / 10 ^ 8) : |q * b * a / 8| ≤ 1 * 1 * (1 / 10 ^ 8) := by
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h2,
    abs_of_pos (show (0 : ℝ) < 8 by norm_num), div_le_iff₀ (by norm_num)]
  have h4 : q * b ≤ 1 := by nlinarith
  have h5 := abs_nonneg a
  have h6 := mul_nonneg h0 h2
  nlinarith

section Point
variable {u v s : ℝ}

/-- `T` and `c`: the main parts of `v ∂ᵥ f / S` and of `-s ∂ₛ f / S`. -/
noncomputable def T (u v s : ℝ) : ℝ := (1 - P.β (al v s)) * P.Th (P.y u v s) (P.p0 u v s) (P.ta v s)
  + 2 * (al v s * P.β1 (al v s) * P.eh (P.y u v s) (P.p0 u v s) (P.ta v s))
noncomputable def c (u v s : ℝ) : ℝ := (1 - P.β (al v s)) * P.ch (P.y u v s) (P.p0 u v s) (P.ta v s)
  + al v s * P.β1 (al v s) * P.eh (P.y u v s) (P.p0 u v s) (P.ta v s)

lemma x2_mem (hv : 0 < v) (hs : 0 < s) :
    0 ≤ al v s * P.β1 (al v s) * P.eh (P.y u v s) (P.p0 u v s) (P.ta v s) ∧
    al v s * P.β1 (al v s) * P.eh (P.y u v s) (P.p0 u v s) (P.ta v s) ≤
      1 / 10 ^ 8 * P.eh (P.y u v s) (P.p0 u v s) (P.ta v s) ∧
    al v s * P.β1 (al v s) * P.eh (P.y u v s) (P.p0 u v s) (P.ta v s) ≤ 1 / 10 ^ 8 := by
  have h1 := P.hβ_slow _ (al_pos hv hs)
  have h2 := P.eh_mem (t := P.ta v s) (P.y_nonneg (u := u) hv hs) (P.p0_mem u v s)
  have h3 := mul_le_mul_of_nonneg_right h1.2 h2.1
  exact ⟨mul_nonneg h1.1 h2.1, h3, h3.trans (by nlinarith [h2.2.1])⟩

lemma T_c (hv : 0 < v) (hs : 0 < s) :
    4 * P.c u v s ^ 2 ≤ (2 - 1 / 2000) * P.T u v s ∧ 0 ≤ P.T u v s ∧ P.T u v s ≤ 102 ∧
      P.c u v s ≤ 127 / 1000 := by
  have h1 := P.layer (t := P.ta v s) (P.y_nonneg (u := u) hv hs) (P.p0_mem u v s)
  have h2 := P.x2_mem (u := u) hv hs
  have h3 := P.hβ_mem (al v s)
  unfold T c
  generalize P.ch (P.y u v s) (P.p0 u v s) (P.ta v s) = ch at *
  generalize P.Th (P.y u v s) (P.p0 u v s) (P.ta v s) = Th at *
  generalize al v s * P.β1 (al v s) * P.eh (P.y u v s) (P.p0 u v s) (P.ta v s) = x at *
  obtain ⟨g1, g2, g3, g4, -, -⟩ := h1
  set χ := 1 - P.β (al v s) with hχ
  have hχ0 : 0 ≤ χ := by rw [hχ]; linarith [h3.2]
  have hχ1 : χ ≤ 1 := by rw [hχ]; linarith [h3.1]
  obtain ⟨x0, -, x1⟩ := h2
  have hχT : χ * Th ≤ Th := by nlinarith
  refine ⟨?_, by positivity, by linarith, ?_⟩
  · have e : 4 * (χ * ch + x) ^ 2 ≤ (1 + 1 / 10 ^ 4) * (4 * (χ * ch) ^ 2) +
        4 * (10 ^ 4 + 1) * x ^ 2 := by nlinarith [sq_nonneg (χ * ch / 10 ^ 2 - 10 ^ 2 * x)]
    have h5 : (χ * ch) ^ 2 ≤ χ * ch ^ 2 := by
      have : χ * ch ^ 2 - (χ * ch) ^ 2 = χ * (1 - χ) * ch ^ 2 := by ring
      have h6 : 0 ≤ χ * (1 - χ) * ch ^ 2 :=
        mul_nonneg (mul_nonneg hχ0 (by linarith)) (sq_nonneg _)
      linarith
    have h7 : χ * (4 * ch ^ 2) ≤ χ * ((2 - 1 / 1500) * Th) := mul_le_mul_of_nonneg_left g1 hχ0
    have h8 : x ^ 2 ≤ 1 / 10 ^ 8 * x := by nlinarith
    have h9 : 0 ≤ χ * Th := mul_nonneg hχ0 g2
    nlinarith
  · nlinarith

/-- The remainders in `v ∂ᵥ f` and `s ∂ₛ f` are small. -/
lemma FU_mem (hv : 0 < v) (hs : 0 < s) : |P.FU u v s - 1| ≤ 1 / 10 ^ 7 := by
  have h1 := P.p0_mem u v s
  have h2 := P.ehy_small (t := P.ta v s) (P.y_nonneg (u := u) hv hs) (P.p0_mem u v s)
  have h3 := P.hβ_mem (al v s)
  have h4 := P.β_mul_S (u := u) hv hs
  have h5 := P.A_small (i := 1) (j := 0) (l := 0) (by norm_num) (by norm_num) (by norm_num) u v s
  have h6 := P.A_small (i := 2) (j := 0) (l := 0) (by norm_num) (by norm_num) (by norm_num) u v s
  have h7 := P.A_small (i := 0) (j := 0) (l := 0) (by norm_num) (by norm_num) (by norm_num) u v s
  have h8 := P.hb_mem (P.ta v s)
  unfold FU
  generalize P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) = e at *
  generalize P.β (P.y u v s) * S v s = q at *
  have a1 : |e * P.A 1 0 0 u v s| ≤ 1 / 4 * (1 / 10 ^ 8) := by
    rw [abs_mul]; exact mul_le_mul h2 h5 (abs_nonneg _) (by norm_num)
  have a2 : |q * P.b (P.ta v s) * P.A 2 0 0 u v s / 8| ≤ 1 * 1 * (1 / 10 ^ 8) := by
    exact small3 h4.1 (by linarith [le_abs_self (P.A 0 0 0 u v s)]) (by linarith [h8.1])
        (by linarith [h8.2]) h6
  have a3 : |e * P.A 1 0 0 u v s + q * P.b (P.ta v s) * P.A 2 0 0 u v s / 8| ≤ 2 / 10 ^ 8 :=
    (abs_add_le _ _).trans (by linarith)
  have a4 : |(1 - P.β (al v s)) * (e * P.A 1 0 0 u v s +
      q * P.b (P.ta v s) * P.A 2 0 0 u v s / 8)| ≤ 2 / 10 ^ 8 := by
    rw [abs_mul, abs_of_nonneg (by linarith [h3.2])]
    nlinarith [h3.1, h3.2, abs_nonneg (e * P.A 1 0 0 u v s +
      q * P.b (P.ta v s) * P.A 2 0 0 u v s / 8)]
  have b1 := abs_le.1 h1; have b2 := abs_le.1 a4
  rw [abs_le]
  constructor <;> linarith

lemma FN_eq (hv : 0 < v) (hs : 0 < s) :
    ∃ θ : ℝ, |θ| ≤ 1 / 10 ^ 7 ∧ P.FN u v s = v * (1 + θ) + S v s * P.T u v s := by
  have h2 := P.ehy_small (t := P.ta v s) (P.y_nonneg (u := u) hv hs) (P.p0_mem u v s)
  have h3 := P.hβ_mem (al v s)
  have h4 := P.β_mul_S (u := u) hv hs
  have h5 := P.A_small (i := 0) (j := 1) (l := 0) (by norm_num) (by norm_num) (by norm_num) u v s
  have h6 := P.A_small (i := 1) (j := 1) (l := 0) (by norm_num) (by norm_num) (by norm_num) u v s
  have h7 := P.A_small (i := 0) (j := 0) (l := 0) (by norm_num) (by norm_num) (by norm_num) u v s
  have h8 := P.hb_mem (P.ta v s)
  refine ⟨P.A 0 1 0 u v s / 8 - (1 - P.β (al v s)) *
    (P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * P.A 0 1 0 u v s +
      P.β (P.y u v s) * S v s * P.b (P.ta v s) * P.A 1 1 0 u v s / 8), ?_, ?_⟩
  · generalize P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) = e at *
    generalize P.β (P.y u v s) * S v s = q at *
    have a1 : |e * P.A 0 1 0 u v s| ≤ 1 / 4 * (1 / 10 ^ 8) := by
      rw [abs_mul]; exact mul_le_mul h2 h5 (abs_nonneg _) (by norm_num)
    have a2 : |q * P.b (P.ta v s) * P.A 1 1 0 u v s / 8| ≤ 1 * 1 * (1 / 10 ^ 8) := by
      exact small3 h4.1 (by linarith [le_abs_self (P.A 0 0 0 u v s)]) (by linarith [h8.1])
        (by linarith [h8.2]) h6
    have a3 : |e * P.A 0 1 0 u v s + q * P.b (P.ta v s) * P.A 1 1 0 u v s / 8| ≤ 2 / 10 ^ 8 :=
      (abs_add_le _ _).trans (by linarith)
    have a4 : |(1 - P.β (al v s)) * (e * P.A 0 1 0 u v s +
        q * P.b (P.ta v s) * P.A 1 1 0 u v s / 8)| ≤ 2 / 10 ^ 8 := by
      rw [abs_mul, abs_of_nonneg (by linarith [h3.2])]
      nlinarith [h3.1, h3.2, abs_nonneg (e * P.A 0 1 0 u v s +
        q * P.b (P.ta v s) * P.A 1 1 0 u v s / 8)]
    have b1 := abs_le.1 h5; have b2 := abs_le.1 a4
    rw [abs_le]
    constructor <;> linarith
  · have e := al_mul_S hv hs
    unfold FN Mm T Th
    generalize al v s * P.β1 (al v s) = z
    generalize P.β (al v s) = χ
    linear_combination (-(1 - χ) * P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) *
      P.A 0 1 0 u v s / 2) * e

lemma FD_eq (hv : 0 < v) (hs : 0 < s) :
    ∃ θ : ℝ, |θ| ≤ 1 / 10 ^ 7 * s ∧ |θ| ≤ 1 / 10 ^ 7 ∧ |θ| ≤ 1 / 10 ^ 7 * S v s ∧
      P.FD u v s = θ - S v s * P.c u v s := by
  have h2 := P.ehy_small (t := P.ta v s) (P.y_nonneg (u := u) hv hs) (P.p0_mem u v s)
  have h3 := P.hβ_mem (al v s)
  have h4 := P.β_mul_S (u := u) hv hs
  have h5 := P.A_small (i := 0) (j := 0) (l := 1) (by norm_num) (by norm_num) (by norm_num) u v s
  have h6 := P.A_small (i := 1) (j := 0) (l := 1) (by norm_num) (by norm_num) (by norm_num) u v s
  have h7 := P.A_small (i := 0) (j := 0) (l := 0) (by norm_num) (by norm_num) (by norm_num) u v s
  have h8 := P.hb_mem (P.ta v s)
  set θ := P.A 0 0 1 u v s / 8 - (1 - P.β (al v s)) *
    (P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * P.A 0 0 1 u v s +
      P.β (P.y u v s) * S v s * P.b (P.ta v s) * P.A 1 0 1 u v s / 8) with hθ
  have hθb : |θ| ≤ 1 / 10 ^ 7 := by
    rw [hθ]
    generalize P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) = e at *
    generalize P.β (P.y u v s) * S v s = q at *
    have a1 : |e * P.A 0 0 1 u v s| ≤ 1 / 4 * (1 / 10 ^ 8) := by
      rw [abs_mul]; exact mul_le_mul h2 h5 (abs_nonneg _) (by norm_num)
    have a2 : |q * P.b (P.ta v s) * P.A 1 0 1 u v s / 8| ≤ 1 * 1 * (1 / 10 ^ 8) := by
      exact small3 h4.1 (by linarith [le_abs_self (P.A 0 0 0 u v s)]) (by linarith [h8.1])
        (by linarith [h8.2]) h6
    have a3 : |e * P.A 0 0 1 u v s + q * P.b (P.ta v s) * P.A 1 0 1 u v s / 8| ≤ 2 / 10 ^ 8 :=
      (abs_add_le _ _).trans (by linarith)
    have a4 : |(1 - P.β (al v s)) * (e * P.A 0 0 1 u v s +
        q * P.b (P.ta v s) * P.A 1 0 1 u v s / 8)| ≤ 2 / 10 ^ 8 := by
      rw [abs_mul, abs_of_nonneg (by linarith [h3.2])]
      nlinarith [h3.1, h3.2, abs_nonneg (e * P.A 0 0 1 u v s +
        q * P.b (P.ta v s) * P.A 1 0 1 u v s / 8)]
    have b1 := abs_le.1 h5; have b2 := abs_le.1 a4
    rw [abs_le]
    constructor <;> linarith
  have hz : |θ * s| = |θ| * s := by rw [abs_mul, abs_of_pos hs]
  refine ⟨θ * s, ?_, ?_, ?_, ?_⟩
  · rw [hz]; exact mul_le_mul_of_nonneg_right hθb hs.le
  · by_cases h : 1 / 8 ≤ |s|
    · have : θ = 0 := by rw [hθ, P.A_zero_s h, P.A_zero_s h]; ring
      rw [this]; norm_num
    · push Not at h
      rw [abs_of_pos hs] at h
      rw [hz]; nlinarith [abs_nonneg θ]
  · by_cases h : 1 / 8 ≤ |v|
    · have : θ = 0 := by rw [hθ, P.A_zero_v h, P.A_zero_v h]; ring
      rw [this]; simp; exact (S_pos hv hs).le
    · push Not at h
      rw [abs_of_pos hv] at h
      have e := S_mul_v (s := s) hv
      have hS := S_pos hv hs
      rw [hz]
      have : s ≤ S v s := by nlinarith
      exact mul_le_mul hθb this hs.le (by norm_num)
  · have e := S_mul_v (s := s) hv
    rw [hθ]
    unfold FD Pp c ch
    generalize al v s * P.β1 (al v s) = z
    generalize P.β (al v s) = χ
    linear_combination (-(1 - χ) * P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) *
      P.A 0 0 1 u v s / 2) * e

/-- `s q(df)`, where `q(df) = 4 ∂ᵤf ∂ᵥf - 4 s (∂ₛf)²` is the square of the gradient. -/
noncomputable def sq (u v s : ℝ) : ℝ := 2 * S v s * P.FU u v s * P.FN u v s - 4 * P.FD u v s ^ 2

/-- **The gradient is uniformly timelike**, compared with `∂ᵥ f`. -/
theorem cone (hv : 0 < v) (hs : 0 < s) :
    v / 2 ≤ P.FN u v s ∧ s ≤ S v s * P.FN u v s ∧ S v s * P.FN u v s ≤ 10 ^ 4 * P.sq u v s ∧
      P.sq u v s ≤ 3 * (S v s * P.FN u v s) ∧ S v s / 2 ≤ S v s * P.FU u v s + 2 * P.FD u v s ∧
      s + S v s ^ 2 * P.T u v s ≤ S v s * P.FN u v s ∧
      S v s * P.FN u v s ≤ 3 * s + S v s ^ 2 * P.T u v s := by
  obtain ⟨θ, hθ, hN⟩ := P.FN_eq (u := u) hv hs
  obtain ⟨θ', h1, h2, h3, hD⟩ := P.FD_eq (u := u) hv hs
  have hU := abs_le.1 (P.FU_mem (u := u) hv hs)
  obtain ⟨g1, g2, g3, g4⟩ := P.T_c (u := u) hv hs
  have hS := S_pos hv hs
  have e := S_mul_v (s := s) hv
  have hθ' := abs_le.1 hθ
  have k1 := abs_le.1 h1; have k2 := abs_le.1 h2; have k3 := abs_le.1 h3
  unfold sq
  rw [hN, hD]
  generalize P.T u v s = T at *
  generalize P.c u v s = c at *
  generalize P.FU u v s = U at *
  generalize S v s = S at *
  have hST : 0 ≤ S * T := mul_nonneg hS.le g2
  have hSST : 0 ≤ S ^ 2 * T := mul_nonneg (sq_nonneg _) g2
  have e2 : S * (v * (1 + θ) + S * T) = 2 * s * (1 + θ) + S ^ 2 * T := by
    linear_combination (1 + θ) * e
  have a1 : 0 ≤ s * θ + s * (1 / 10 ^ 7) := by nlinarith
  have a2 : 0 ≤ s * (1 / 10 ^ 7) - s * θ := by nlinarith
  have hc : (S * c) ^ 2 * 4 ≤ (2 - 1 / 2000) * (S ^ 2 * T) := by
    have := mul_le_mul_of_nonneg_left g1 (sq_nonneg S)
    nlinarith
  have ht : θ' ^ 2 ≤ 1 / 10 ^ 14 * s := by
    have h4 : |θ'| * |θ'| ≤ 1 / 10 ^ 7 * (1 / 10 ^ 7 * s) :=
      mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
    rw [abs_mul_abs_self] at h4
    nlinarith
  have hD2 : 4 * (θ' - S * c) ^ 2 ≤ (1 + 1 / 10 ^ 4) * (4 * (S * c) ^ 2) +
      4 * (10 ^ 4 + 1) * θ' ^ 2 := by nlinarith [sq_nonneg (S * c / 10 ^ 2 + 10 ^ 2 * θ')]
  have hU2 : 2 * S * U * (v * (1 + θ) + S * T) = 2 * U * (2 * s * (1 + θ) + S ^ 2 * T) := by
    rw [← e2]; ring
  have hw0 : 0 ≤ 2 * s * (1 + θ) + S ^ 2 * T := by linarith
  have hU3 : 2 * (1 - 1 / 10 ^ 7) * (2 * s * (1 + θ) + S ^ 2 * T) ≤
      2 * U * (2 * s * (1 + θ) + S ^ 2 * T) := mul_le_mul_of_nonneg_right (by linarith) hw0
  have hU4 : 2 * U * (2 * s * (1 + θ) + S ^ 2 * T) ≤
      2 * (1 + 1 / 10 ^ 7) * (2 * s * (1 + θ) + S ^ 2 * T) :=
    mul_le_mul_of_nonneg_right (by linarith) hw0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_nonneg hv.le (show 0 ≤ θ + 1 / 10 ^ 7 by linarith)
    linarith
  · rw [e2]; linarith
  · rw [hU2, e2]; linarith
  · have := sq_nonneg (θ' - S * c)
    rw [hU2, e2]; linarith
  · have := mul_nonneg hS.le (show 0 ≤ U - 2 * c - 7 / 10 by linarith)
    linarith
  · rw [e2]; linarith
  · rw [e2]; linarith

end Point
end Prof
end EntropicTime.Threshold
