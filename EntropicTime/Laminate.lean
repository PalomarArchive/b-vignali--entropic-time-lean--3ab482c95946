module

public import Mathlib

/-!
# Staircase laminates in the calibrated cone

A pair `(s, y)` of functions of the null coordinates `(u, v)` of the Minkowski plane is *calibrated*
when its Jacobian matrix lies in the quadric
`𝒦 = {s_u, s_v, y_u > 0 > y_v, s_u y_v + s_v y_u = 0}`: then `s` is an entropic time for the density
`4 w / w₀`, where `w = - s_u y_v = s_v y_u` is the weight, and `y` is a stream function of its
current (Lemma 8.14, Lemma 8.15 of the article). This file contains the algebra of
Theorem 8.12: laminates of finite order, the staircase, its exponent (Lemma 8.16), the divergence
of its moment of the critical order `p₀ = (√Λ + 1) / (√Λ - 1)`, and the staircase with a moving center
(Lemma 8.25). The realization of these laminates by exact solutions is in `LamReal.lean`, and the
theorem on the entropic time in `Sharp.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.Laminate

/-- The plane, with coordinates `(u, v)` at the source and `(s, y)` at the target. -/
abbrev Plane := ℝ × ℝ

/-- The `2 × 2` matrices, as linear maps of the plane. -/
abbrev Mat := Plane →L[ℝ] Plane

/-- The matrix with rows `(a, b)` and `(c, d)`. -/
noncomputable def mat (a b c d : ℝ) : Mat :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The entry `s_u`. -/
def su (Z : Mat) : ℝ := (Z (1, 0)).1
/-- The entry `s_v`. -/
def sv (Z : Mat) : ℝ := (Z (0, 1)).1
/-- The entry `y_u`. -/
def yu (Z : Mat) : ℝ := (Z (1, 0)).2
/-- The entry `y_v`. -/
def yv (Z : Mat) : ℝ := (Z (0, 1)).2

/-- The calibration constraint `s_u y_v + s_v y_u` (`-F(Z)` in the article). -/
def calib (Z : Mat) : ℝ := su Z * yv Z + sv Z * yu Z

/-- The weight `w(Z) = - s_u y_v`; the density is proportional to it. -/
def weight (Z : Mat) : ℝ := -(su Z * yv Z)

/-- The set `𝒦_I` of calibrated matrices with weight in `I`: `s_u, s_v, y_u > 0 > y_v`,
`s_u y_v + s_v y_u = 0` and `w ∈ I`. -/
def KSet (I : Set ℝ) : Set Mat :=
  {Z | 0 < su Z ∧ 0 < sv Z ∧ 0 < yu Z ∧ yv Z < 0 ∧ calib Z = 0 ∧ weight Z ∈ I}

/-- The matrix `Z(a, b, q)`, with rows `(a, b)` and `q (a, -b)`. -/
noncomputable def calMat (a b q : ℝ) : Mat := mat a b (q * a) (-(q * b))

@[simp] lemma mat_apply (a b c d : ℝ) (x : Plane) :
    mat a b c d x = (a * x.1 + b * x.2, c * x.1 + d * x.2) := by simp [mat]
@[simp] lemma su_mat (a b c d : ℝ) : su (mat a b c d) = a := by simp [su]
@[simp] lemma sv_mat (a b c d : ℝ) : sv (mat a b c d) = b := by simp [sv]
@[simp] lemma yu_mat (a b c d : ℝ) : yu (mat a b c d) = c := by simp [yu]
@[simp] lemma yv_mat (a b c d : ℝ) : yv (mat a b c d) = d := by simp [yv]

lemma mat_eta (Z : Mat) : mat (su Z) (sv Z) (yu Z) (yv Z) = Z := by
  ext <;> simp [su, sv, yu, yv]

@[ext] lemma Mat.ext' {Z W : Mat} (h1 : su Z = su W) (h2 : sv Z = sv W) (h3 : yu Z = yu W)
    (h4 : yv Z = yv W) : Z = W := by rw [← mat_eta Z, ← mat_eta W, h1, h2, h3, h4]

@[simp] lemma su_add (Z W : Mat) : su (Z + W) = su Z + su W := by simp [su]
@[simp] lemma sv_add (Z W : Mat) : sv (Z + W) = sv Z + sv W := by simp [sv]
@[simp] lemma yu_add (Z W : Mat) : yu (Z + W) = yu Z + yu W := by simp [yu]
@[simp] lemma yv_add (Z W : Mat) : yv (Z + W) = yv Z + yv W := by simp [yv]
@[simp] lemma su_smul (c : ℝ) (Z : Mat) : su (c • Z) = c * su Z := by simp [su]
@[simp] lemma sv_smul (c : ℝ) (Z : Mat) : sv (c • Z) = c * sv Z := by simp [sv]
@[simp] lemma yu_smul (c : ℝ) (Z : Mat) : yu (c • Z) = c * yu Z := by simp [yu]
@[simp] lemma yv_smul (c : ℝ) (Z : Mat) : yv (c • Z) = c * yv Z := by simp [yv]
@[simp] lemma su_sub (Z W : Mat) : su (Z - W) = su Z - su W := by simp [su]
@[simp] lemma sv_sub (Z W : Mat) : sv (Z - W) = sv Z - sv W := by simp [sv]
@[simp] lemma yu_sub (Z W : Mat) : yu (Z - W) = yu Z - yu W := by simp [yu]
@[simp] lemma yv_sub (Z W : Mat) : yv (Z - W) = yv Z - yv W := by simp [yv]
@[simp] lemma su_smulRight (n : Plane →L[ℝ] ℝ) (r : Plane) :
    su (n.smulRight r) = n (1, 0) * r.1 := by simp [su]
@[simp] lemma sv_smulRight (n : Plane →L[ℝ] ℝ) (r : Plane) :
    sv (n.smulRight r) = n (0, 1) * r.1 := by simp [sv]
@[simp] lemma yu_smulRight (n : Plane →L[ℝ] ℝ) (r : Plane) :
    yu (n.smulRight r) = n (1, 0) * r.2 := by simp [yu]
@[simp] lemma yv_smulRight (n : Plane →L[ℝ] ℝ) (r : Plane) :
    yv (n.smulRight r) = n (0, 1) * r.2 := by simp [yv]

@[fun_prop] lemma continuous_su : Continuous su := by unfold su; fun_prop
@[fun_prop] lemma continuous_sv : Continuous sv := by unfold sv; fun_prop
@[fun_prop] lemma continuous_yu : Continuous yu := by unfold yu; fun_prop
@[fun_prop] lemma continuous_yv : Continuous yv := by unfold yv; fun_prop
@[fun_prop] lemma continuous_calib : Continuous calib := by unfold calib; fun_prop
@[fun_prop] lemma continuous_weight : Continuous weight := by unfold weight; fun_prop

lemma KSet_mono {I J : Set ℝ} (h : I ⊆ J) : KSet I ⊆ KSet J :=
  fun _ hZ => ⟨hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, h hZ.2.2.2.2.2⟩

lemma weight_pos {I : Set ℝ} {Z : Mat} (h : Z ∈ KSet I) : 0 < weight Z := by
  unfold weight; nlinarith [mul_pos h.1 (neg_pos.2 h.2.2.2.1)]

lemma weight_calMat (a b q : ℝ) : weight (calMat a b q) = q * a * b := by
  simp [weight, calMat]; ring

lemma calMat_mem {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) {I : Set ℝ}
    (h : q * a * b ∈ I) : calMat a b q ∈ KSet I := by
  refine ⟨by simpa [calMat], by simpa [calMat], by simpa [calMat] using mul_pos hq ha,
    by simpa [calMat] using mul_pos hq hb, by simp [calib, calMat]; ring, ?_⟩
  rwa [weight_calMat]

/-! ### Laminates of finite order -/

/-- The matrix `D` has rank at most one: `D = r ⊗ n`. -/
def IsRankOne (D : Mat) : Prop := ∃ (n : Plane →L[ℝ] ℝ) (r : Plane), D = n.smulRight r

/-- `IsLaminate S T A ν`: the probability `ν` on the matrices is a *laminate of finite order* with
barycenter `A`, obtained from the Dirac mass at `A` by finitely many splittings
`B ↦ θ B₁ + (1 - θ) B₂` along segments of rank one; the matrices that are split belong to `S`, and the
atoms of `ν` belong to `T`. For `S = T = univ` these are all the laminates of finite order. -/
inductive IsLaminate (S T : Set Mat) : Mat → Measure Mat → Prop
  | dirac {A : Mat} (hA : A ∈ T) : IsLaminate S T A (Measure.dirac A)
  | split {A B C : Mat} {ν₁ ν₂ : Measure Mat} {θ : ℝ} (hA : A ∈ S) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
      (hbar : A = θ • B + (1 - θ) • C) (hrank : IsRankOne (C - B))
      (hB : IsLaminate S T B ν₁) (hC : IsLaminate S T C ν₂) :
      IsLaminate S T A (ENNReal.ofReal θ • ν₁ + ENNReal.ofReal (1 - θ) • ν₂)

lemma IsLaminate.mono {S S' T T' : Set Mat} (hS : S ⊆ S') (hT : T ⊆ T') {A : Mat} {ν : Measure Mat}
    (h : IsLaminate S T A ν) : IsLaminate S' T' A ν := by
  induction h with
  | dirac hA => exact .dirac (hT hA)
  | split hA h0 h1 hb hr _ _ ih1 ih2 => exact .split (hS hA) h0 h1 hb hr ih1 ih2

lemma IsLaminate.isProbabilityMeasure {S T : Set Mat} {A : Mat} {ν : Measure Mat}
    (h : IsLaminate S T A ν) : IsProbabilityMeasure ν := by
  induction h with
  | dirac hA => infer_instance
  | @split A B C ν₁ ν₂ θ hA h0 h1 hb hr _ _ ih1 ih2 =>
    refine ⟨?_⟩
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h0 (by linarith)]; simp

/-- A laminate is supported in the set where its atoms are required to be. -/
lemma IsLaminate.ae_mem {S T : Set Mat} {A : Mat} {ν : Measure Mat} (h : IsLaminate S T A ν) :
    ∀ᵐ Z ∂ν, Z ∈ T := by
  induction h with
  | dirac hA => rw [ae_dirac_eq]; exact hA
  | split hA h0 h1 hb hr _ _ ih1 ih2 =>
    exact ae_add_measure_iff.2 ⟨Measure.ae_smul_measure ih1 _, Measure.ae_smul_measure ih2 _⟩

/-- Every function is integrable for a laminate of finite order. -/
lemma IsLaminate.integrable {E : Type*} [NormedAddCommGroup E] {S T : Set Mat} {A : Mat}
    {ν : Measure Mat} (h : IsLaminate S T A ν) (f : Mat → E) : Integrable f ν := by
  induction h with
  | dirac hA => exact integrable_dirac (by simp)
  | split hA h0 h1 hb hr _ _ ih1 ih2 =>
    exact (ih1.smul_measure ENNReal.ofReal_ne_top).add_measure
      (ih2.smul_measure ENNReal.ofReal_ne_top)

/-! ### Staircases -/

/-- The masses that remain on the staircase after `j` steps from step `n`. -/
noncomputable def stairWeight (α β : ℕ → ℝ) (n j : ℕ) : ℝ := ∏ i ∈ Finset.range j, α (n + i) * β (n + i)

/-- The measure obtained from `P n` by `N` steps: at each step `P i` is split into the terminal atom
`R i`, of mass `1 - α i`, and `Q i`, of mass `α i`; and `Q i` is split into `P (i + 1)`, of mass `β i`,
and the terminal atom `T i`, of mass `1 - β i`. -/
noncomputable def stair (P R T : ℕ → Mat) (α β : ℕ → ℝ) : ℕ → ℕ → Measure Mat
  | 0, n => Measure.dirac (P n)
  | N + 1, n => ENNReal.ofReal (1 - α n) • Measure.dirac (R n) +
      ENNReal.ofReal (1 - (1 - α n)) • (ENNReal.ofReal (β n) • stair P R T α β N (n + 1) +
        ENNReal.ofReal (1 - β n) • Measure.dirac (T n))

lemma isLaminate_stair {S S' : Set Mat} {P Q R T : ℕ → Mat} {α β : ℕ → ℝ}
    (hP : ∀ n, P n ∈ S) (hP' : ∀ n, P n ∈ S') (hQ : ∀ n, Q n ∈ S) (hR : ∀ n, R n ∈ S')
    (hT : ∀ n, T n ∈ S')
    (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1)
    (h1 : ∀ n, P n = (1 - α n) • R n + (1 - (1 - α n)) • Q n) (r1 : ∀ n, IsRankOne (Q n - R n))
    (h2 : ∀ n, Q n = β n • P (n + 1) + (1 - β n) • T n) (r2 : ∀ n, IsRankOne (T n - P (n + 1)))
    (N n : ℕ) : IsLaminate S S' (P n) (stair P R T α β N n) := by
  induction N generalizing n with
  | zero => exact .dirac (hP' n)
  | succ N ih =>
    exact .split (hP n) (by linarith [(hα n).2]) (by linarith [(hα n).1]) (h1 n) (r1 n)
      (.dirac (hR n)) (.split (hQ n) (hβ n).1 (hβ n).2 (h2 n) (r2 n) (ih (n + 1)) (.dirac (hT n)))

/-- The staircase as a sum of its atoms. -/
lemma stair_eq (P R T : ℕ → Mat) {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1) (N n : ℕ) : stair P R T α β N n =
      ∑ j ∈ Finset.range N, (ENNReal.ofReal (stairWeight α β n j * (1 - α (n + j))) •
          Measure.dirac (R (n + j)) + ENNReal.ofReal (stairWeight α β n j * α (n + j) *
            (1 - β (n + j))) • Measure.dirac (T (n + j)))
        + ENNReal.ofReal (stairWeight α β n N) • Measure.dirac (P (n + N)) := by
  have hw : ∀ n j, 0 ≤ stairWeight α β n j := fun n j =>
    Finset.prod_nonneg fun i _ => mul_nonneg (hα _).1 (hβ _).1
  induction N generalizing n with
  | zero => simp [stair, stairWeight]
  | succ N ih =>
    have hs : ∀ j, stairWeight α β n (j + 1) = α n * β n * stairWeight α β (n + 1) j := by
      intro j
      rw [stairWeight, Finset.prod_range_succ', mul_comm]
      simp only [add_zero, stairWeight]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show n + (i + 1) = n + 1 + i by ring]
    have h0 : stairWeight α β n 0 = 1 := by simp [stairWeight]
    have e : ∀ j, n + 1 + j = n + (j + 1) := fun j => by ring
    rw [stair, ih, Finset.sum_range_succ', h0]
    simp only [hs, e, add_zero, one_mul, sub_sub_cancel]
    simp only [smul_add, Finset.smul_sum, smul_smul]
    have ha := (hα n).1
    have hb := (hβ n).1
    have hb' : 0 ≤ 1 - β n := by linarith [(hβ n).2]
    have e1 : ∀ x : ℝ, ENNReal.ofReal (α n * β n * x) =
        ENNReal.ofReal (α n) * (ENNReal.ofReal (β n) * ENNReal.ofReal x) := fun x => by
      rw [mul_assoc, ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    simp only [mul_assoc (α n * β n), e1, ENNReal.ofReal_mul ha]
    abel

/-- A lower bound for the integral against a staircase, from its terminal atoms `T`. -/
lemma le_lintegral_stair (P R T : ℕ → Mat) {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1) (N : ℕ) (f : Mat → ℝ) (hf : ∀ n, 0 ≤ f (T n)) :
    ENNReal.ofReal (∑ j ∈ Finset.range N, stairWeight α β 0 j * α j * (1 - β j) * f (T j)) ≤
      ∫⁻ Z, ENNReal.ofReal (f Z) ∂(stair P R T α β N 0) := by
  have hw : ∀ n j, 0 ≤ stairWeight α β n j := fun n j =>
    Finset.prod_nonneg fun i _ => mul_nonneg (hα _).1 (hβ _).1
  have h0 : ∀ j, 0 ≤ stairWeight α β 0 j * α j * (1 - β j) := fun j =>
    mul_nonneg (mul_nonneg (hw _ _) (hα _).1) (by linarith [(hβ j).2])
  rw [stair_eq P R T hα hβ, lintegral_add_measure, lintegral_finsetSum_measure,
    ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (h0 j) (hf j)]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) le_self_add
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac, zero_add, ENNReal.ofReal_mul (h0 j)]
  exact le_add_self

/-! ### The staircase of Theorem 8.12 -/

/-- The fraction `θ₁ = (k - 1) / (λ k - 1)`. -/
noncomputable def θ₁ (k l : ℝ) : ℝ := (k - 1) / (l * k - 1)
/-- The fraction `θ₂ = (k - λ) / (k - 1)`. -/
noncomputable def θ₂ (k l : ℝ) : ℝ := (k - l) / (k - 1)
/-- The mass factor of one step, `θ_k(λ) = θ₁ θ₂ = (k - λ) / (k λ - 1)`. -/
noncomputable def θ (k l : ℝ) : ℝ := (k - l) / (k * l - 1)

lemma θ₁_mul_θ₂ {k l : ℝ} (hk : 1 < k) : θ₁ k l * θ₂ k l = θ k l := by
  have : k - 1 ≠ 0 := by linarith
  unfold θ₁ θ₂ θ
  rw [mul_comm l k, div_mul_div_comm, mul_comm (k * l - 1), mul_div_mul_left _ _ this]

/-- The staircase with ratio `k`, step `l`, base point `Z(a, b, q)` and `N` steps; all its weights lie
in `[w₀ / k, w₀ k]`, `w₀ = q a b`. -/
noncomputable def staircase (a b q k l : ℝ) (N : ℕ) : Measure Mat :=
  stair (fun i => calMat (a * l ^ i) b (q * (l ^ i)⁻¹)) (fun i => calMat (a * l ^ i / k) b (q * (l ^ i)⁻¹))
    (fun i => calMat (a * l ^ (i + 1)) b (q * k * (l ^ (i + 1))⁻¹)) (fun _ => θ₁ k l)
    (fun _ => θ₂ k l) N 0

lemma rankOne_first (a a' b q : ℝ) : IsRankOne (calMat a' b q - calMat a b q) :=
  ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, (a' - a, q * (a' - a)), by
    refine Mat.ext' ?_ ?_ ?_ ?_ <;> simp [calMat]; ring⟩

lemma rankOne_second (a b q q' : ℝ) : IsRankOne (calMat a b q' - calMat a b q) :=
  ⟨a • ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ, (0, q' - q), by
    refine Mat.ext' ?_ ?_ ?_ ?_ <;> simp [calMat] <;> ring⟩

/-- `θ₁, θ₂ ∈ [0, 1]`. -/
lemma θ_mem {k l : ℝ} (hl : 1 < l) (hlk : l < k) :
    θ₁ k l ∈ Icc (0 : ℝ) 1 ∧ θ₂ k l ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 < k - 1 := by linarith
  have h2 : 0 < l * k - 1 := by nlinarith
  refine ⟨⟨by unfold θ₁; positivity, (div_le_one h2).2 (by nlinarith)⟩,
    ⟨div_nonneg (by linarith) h1.le, (div_le_one h1).2 (by linarith)⟩⟩

/-- **The staircase is a laminate of finite order** with barycenter `Z(a, b, q)`, all of whose
atoms lie in `𝒦_{[w₀ / k, w₀ k]}`, `w₀ = q a b`; the matrices that are split have weights in the open
interval. -/
theorem isLaminate_staircase {a b q k l : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (hl : 1 < l)
    (hlk : l < k) (N : ℕ) : IsLaminate (KSet (Ioo (q * a * b / k) (q * a * b * k)))
      (KSet (Icc (q * a * b / k) (q * a * b * k))) (calMat a b q) (staircase a b q k l N) := by
  have hl0 : 0 < l := by linarith
  have hk : 0 < k := by linarith
  have h1 : 0 < k - 1 := by linarith
  have h2 : 0 < l * k - 1 := by nlinarith
  have hw : 0 < q * a * b := by positivity
  have key : ∀ t : ℝ, 1 / k ≤ t → t ≤ k → q * a * b * t ∈ Icc (q * a * b / k) (q * a * b * k) :=
    fun t h h' => ⟨by rw [div_eq_mul_one_div]; gcongr, by gcongr⟩
  have key' : ∀ t : ℝ, 1 / k < t → t < k → q * a * b * t ∈ Ioo (q * a * b / k) (q * a * b * k) :=
    fun t h h' => ⟨by rw [div_eq_mul_one_div]; gcongr, by gcongr⟩
  have hk1 : 1 / k < 1 := (div_lt_one hk).2 (by linarith)
  have := isLaminate_stair (S := KSet (Ioo (q * a * b / k) (q * a * b * k)))
    (S' := KSet (Icc (q * a * b / k) (q * a * b * k)))
    (P := fun i => calMat (a * l ^ i) b (q * (l ^ i)⁻¹))
    (R := fun i => calMat (a * l ^ i / k) b (q * (l ^ i)⁻¹))
    (Q := fun i => calMat (a * l ^ (i + 1)) b (q * (l ^ i)⁻¹))
    (T := fun i => calMat (a * l ^ (i + 1)) b (q * k * (l ^ (i + 1))⁻¹))
    (α := fun _ => θ₁ k l) (β := fun _ => θ₂ k l)
    (fun n => calMat_mem (by positivity) hb (by positivity) (by
      convert key' 1 hk1 (by linarith) using 1; field_simp))
    (fun n => calMat_mem (by positivity) hb (by positivity) (by
      convert key 1 hk1.le (by linarith) using 1; field_simp))
    (fun n => calMat_mem (by positivity) hb (by positivity) (by
      convert key' l (by linarith) (by linarith) using 1; field_simp; ring))
    (fun n => calMat_mem (by positivity) hb (by positivity) (by
      convert key (1 / k) le_rfl (by linarith) using 1; field_simp))
    (fun n => calMat_mem (by positivity) hb (by positivity) (by
      convert key k (by linarith) le_rfl using 1; field_simp))
    (fun _ => (θ_mem hl hlk).1) (fun _ => (θ_mem hl hlk).2)
    (fun n => ?_) (fun n => rankOne_first _ _ _ _) (fun n => ?_) (fun n => rankOne_second _ _ _ _) N 0
  · simpa [staircase] using this
  · have e : (1 - θ₁ k l) / k + θ₁ k l * l = 1 := by
      have : θ₁ k l * (l * k - 1) = k - 1 := div_mul_cancel₀ _ h2.ne'
      field_simp; linear_combination this
    refine Mat.ext' ?_ ?_ ?_ ?_ <;> simp only [calMat, su_add, sv_add, yu_add, yv_add, su_smul,
      sv_smul, yu_smul, yv_smul, su_mat, sv_mat, yu_mat, yv_mat]
    · linear_combination (-(a * l ^ n)) * e
    · ring
    · linear_combination (-(q * (l ^ n)⁻¹ * a * l ^ n)) * e
    · ring
  · have e : θ₂ k l / l + (1 - θ₂ k l) * k / l = 1 := by
      have : θ₂ k l * (k - 1) = k - l := div_mul_cancel₀ _ h1.ne'
      field_simp; linear_combination -this
    have e' : (l ^ (n + 1))⁻¹ = (l ^ n)⁻¹ * l⁻¹ := by rw [pow_succ, mul_inv]
    refine Mat.ext' ?_ ?_ ?_ ?_ <;> simp only [calMat, su_add, sv_add, yu_add, yv_add, su_smul,
      sv_smul, yu_smul, yv_smul, su_mat, sv_mat, yu_mat, yv_mat, e']
    · ring
    · ring
    · linear_combination (-(q * (l ^ n)⁻¹ * a * l ^ (n + 1))) * e
    · linear_combination (q * (l ^ n)⁻¹ * b) * e

/-! ### The exponent: Lemma 8.16 -/

/-- The critical exponent `p_k = (k + 1) / (k - 1)` of the ratio `k`. -/
noncomputable def critExp (k : ℝ) : ℝ := (k + 1) / (k - 1)

/-- `H_k(λ) = ln θ_k(λ) + p_k ln λ`. -/
noncomputable def Hfun (k l : ℝ) : ℝ := Real.log (θ k l) + critExp k * Real.log l

lemma θ_pos {k l : ℝ} (hl : 1 ≤ l) (hlk : l < k) : 0 < θ k l :=
  div_pos (by linarith) (by nlinarith)

/-- The derivative of `H_k` in closed form: `H_k'(λ) = - p_k k (λ - 1)² / (λ (k - λ) (k λ - 1))`. -/
lemma hasDerivAt_Hfun {k l : ℝ} (hk : 1 < k) (hl : 1 / k < l) (hlk : l < k) :
    HasDerivAt (Hfun k) (-(critExp k * k * (l - 1) ^ 2 / (l * (k - l) * (k * l - 1)))) l := by
  have hk0 : 0 < k := by linarith
  have h0 : 0 < l := lt_trans (by positivity) hl
  have h1 : 0 < k * l - 1 := by rw [div_lt_iff₀ hk0] at hl; linarith
  have h2 : 0 < k - l := by linarith
  have h3 : k - 1 ≠ 0 := by linarith
  have d1 : HasDerivAt (θ k) ((-1 * (k * l - 1) - (k - l) * k) / (k * l - 1) ^ 2) l := by
    have a : HasDerivAt (fun l : ℝ => k - l) (-1) l := by simpa using (hasDerivAt_id l).const_sub k
    have b : HasDerivAt (fun l : ℝ => k * l - 1) k l := by
      simpa using ((hasDerivAt_id l).const_mul k).sub_const 1
    exact a.div b h1.ne'
  have d2 := (d1.log (div_pos h2 h1).ne').add ((Real.hasDerivAt_log h0.ne').const_mul (critExp k))
  refine HasDerivAt.congr_deriv (f := Hfun k) d2 ?_
  unfold θ critExp
  field_simp
  ring

lemma Hfun_one {k : ℝ} (hk : 1 < k) : Hfun k 1 = 0 := by
  have : k - 1 ≠ 0 := by linarith
  simp [Hfun, θ, div_self this]

/-- If `g` is continuous at `x`, the function `(y - x) g(y)` has the derivative `g(x)` at `x`. -/
lemma hasDerivAt_sub_mul {g : ℝ → ℝ} {x : ℝ} (hg : ContinuousAt g x) :
    HasDerivAt (fun y => (y - x) * g y) (g x) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have : y - x ≠ 0 := sub_ne_zero.2 hy
  simp [slope_def_field, this]

/-- The bound `|H_k(1 + h)| ≤ C h³`, uniform for `k` in a compact subset of `(1, ∞)`. -/
theorem abs_Hfun_le {k₁ k₂ : ℝ} (hk₁ : 1 < k₁) {k h : ℝ} (h1 : k₁ ≤ k) (h2 : k ≤ k₂) (h0 : 0 ≤ h)
    (hh : h ≤ (k₁ - 1) / 2) :
    |Hfun k (1 + h)| ≤ 2 * k₂ * (k₂ + 1) / (k₁ - 1) ^ 3 * h ^ 3 := by
  have hk : 1 < k := by linarith
  have hd : 0 < k₁ - 1 := by linarith
  have hk0 : 0 < k := by linarith
  set C := 2 * k₂ * (k₂ + 1) / (k₁ - 1) ^ 3 with hC
  have hk' : 1 / k < 1 := (div_lt_one hk0).2 hk
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Icc 1 (1 + h))
    (f := Hfun k) (C := C * h ^ 2)
    (f' := fun l => -(critExp k * k * (l - 1) ^ 2 / (l * (k - l) * (k * l - 1))))
    (fun l hl => (hasDerivAt_Hfun hk (by linarith [hl.1]) (by linarith [hl.2])).hasDerivWithinAt)
    (fun l hl => ?_) (convex_Icc _ _) (x := 1) (y := 1 + h) ⟨le_rfl, by linarith⟩
    ⟨by linarith, le_rfl⟩
  · rw [Hfun_one hk, sub_zero, add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h0] at key
    calc _ ≤ _ := key
      _ = _ := by ring
  · have a1 : (k₁ - 1) / 2 ≤ k - l := by linarith [hl.2]
    have a2 : k₁ - 1 ≤ k * l - 1 := by nlinarith [hl.1]
    have a3 : 0 ≤ l - 1 := by linarith [hl.1]
    have a4 : l - 1 ≤ h := by linarith [hl.2]
    have h9 : 0 ≤ k₂ + 1 := by linarith
    have hp : critExp k ≤ (k₂ + 1) / (k₁ - 1) := by unfold critExp; gcongr
    have hp0 : 0 ≤ critExp k := div_nonneg (by linarith) (by linarith)
    have a5 : 0 < l * (k - l) * (k * l - 1) := by
      have : 0 < k - l := by linarith
      have : 0 < k * l - 1 := by linarith
      have : 0 < l := by linarith
      positivity
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc critExp k * k * (l - 1) ^ 2 / (l * (k - l) * (k * l - 1))
        ≤ (k₂ + 1) / (k₁ - 1) * k₂ * h ^ 2 / (1 * ((k₁ - 1) / 2) * (k₁ - 1)) := by
          have : 0 ≤ (k₂ + 1) / (k₁ - 1) := hp0.trans hp
          have : 0 < k - l := by linarith
          have : 0 ≤ k₂ := by linarith
          have : 0 < l := by linarith
          gcongr
          exact hl.1
      _ = C * h ^ 2 := by rw [hC]; field_simp

/-- **Lemma 8.16.** `H_k(1) = H_k'(1) = H_k''(1) = 0`, `H_k'''(1) = - 2 k (k + 1) / (k - 1)³`, and
`- ln θ_k(λ) / ln λ → p_k` as `λ ↓ 1`. (The uniform bound `|H_k(1 + h)| ≤ C h³` is `abs_Hfun_le`.) -/
theorem Hfun_derivatives {k : ℝ} (hk : 1 < k) :
    Hfun k 1 = 0 ∧ deriv (Hfun k) 1 = 0 ∧ iteratedDeriv 2 (Hfun k) 1 = 0 ∧
      iteratedDeriv 3 (Hfun k) 1 = -2 * k * (k + 1) / (k - 1) ^ 3 ∧
      Tendsto (fun l => -Real.log (θ k l) / Real.log l) (𝓝[>] 1) (𝓝 (critExp k)) := by
  have hk0 : 0 < k := by linarith
  have hk1 : k - 1 ≠ 0 := by linarith
  have hk' : 1 / k < 1 := (div_lt_one hk0).2 hk
  set G : ℝ → ℝ := fun l => -(critExp k * k / (l * (k - l) * (k * l - 1))) with hG
  have hnear : ∀ᶠ l in 𝓝 (1 : ℝ), 1 / k < l ∧ l < k := (lt_mem_nhds hk').and (gt_mem_nhds hk)
  have hD : ∀ᶠ l in 𝓝 (1 : ℝ), deriv (Hfun k) l = (l - 1) ^ 2 * G l := by
    filter_upwards [hnear] with l hl
    rw [(hasDerivAt_Hfun hk hl.1 hl.2).deriv, hG]; ring
  have hden : ∀ l, 1 / k < l ∧ l < k → l * (k - l) * (k * l - 1) ≠ 0 := by
    intro l hl
    have h1 : 0 < k * l - 1 := by have := hl.1; rw [div_lt_iff₀ hk0] at this; linarith
    have h2 : 0 < k - l := by linarith [hl.2]
    have h3 : 0 < l := lt_trans (by positivity) hl.1
    positivity
  have hGs : ∀ l, 1 / k < l ∧ l < k → ContDiffAt ℝ 2 G l := by
    intro l hl
    exact (contDiffAt_const.div
      (by fun_prop : ContDiffAt ℝ 2 (fun l : ℝ => l * (k - l) * (k * l - 1)) l) (hden l hl)).neg
  have hD2 : ∀ᶠ l in 𝓝 (1 : ℝ), deriv (deriv (Hfun k)) l =
      (l - 1) * (2 * G l + (l - 1) * deriv G l) := by
    filter_upwards [hD.eventually_nhds, hnear] with l hl hl'
    rw [Filter.EventuallyEq.deriv_eq hl]
    have h1 : HasDerivAt (fun l : ℝ => (l - 1) ^ 2) (2 * (l - 1)) l := by
      simpa using ((hasDerivAt_id l).sub_const 1).fun_pow 2
    have h2 := (((hGs l hl').differentiableAt (by norm_num)).hasDerivAt)
    rw [(h1.fun_mul h2).deriv]; ring
  have h1' := (hasDerivAt_Hfun hk hk' hk)
  have h2' : HasDerivAt (Hfun k) 0 1 := by simpa using h1'
  have hG1 : 2 * G 1 = -2 * k * (k + 1) / (k - 1) ^ 3 := by
    rw [hG]; simp only [critExp, one_mul, mul_one]; field_simp
  refine ⟨Hfun_one hk, h2'.deriv, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hD2.self_of_nhds]; ring
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hD2]
    have hc : ContinuousAt (fun l => 2 * G l + (l - 1) * deriv G l) 1 := by
      have a := (hGs 1 ⟨hk', hk⟩).continuousAt
      have b : ContinuousAt (deriv G) 1 := by
        have := ((hGs 1 ⟨hk', hk⟩).fderiv_right (m := 1) (by norm_num)).continuousAt
        have h : deriv G = fun x => fderiv ℝ G x 1 := by ext x; simp
        rw [h]; exact this.clm_apply continuousAt_const
      fun_prop
    rw [(hasDerivAt_sub_mul hc).deriv, ← hG1]; ring
  · have hlog : Tendsto (slope Real.log 1) (𝓝[>] 1) (𝓝 1) := by
      have := (hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_log one_ne_zero))
      simpa using this.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
    have hH : Tendsto (slope (Hfun k) 1) (𝓝[>] 1) (𝓝 0) :=
      (hasDerivAt_iff_tendsto_slope.1 h2').mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
    have := (hH.div hlog one_ne_zero).const_sub (critExp k)
    rw [zero_div, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    have hl : 1 < l := hl
    have h3 : l - 1 ≠ 0 := by linarith
    have h4 : Real.log l ≠ 0 := (Real.log_pos hl).ne'
    simp only [Pi.div_apply, slope_def_field, Hfun_one hk, Real.log_one, sub_zero]
    unfold Hfun
    field_simp
    ring

/-- **The moment of critical order of the staircases.** Let `Λ > 1` and
`p₀ = (√Λ + 1) / (√Λ - 1)`. For small `h`, a staircase with step `1 + h` is supported in
`𝒦_I`, `I = [w₀ / √Λ, w₀ √Λ]`, and the moment of order `p₀` of its entry `s_u` is at
least `c h⁻²`. (The article takes the ratio `√Λ - h²` instead of `√Λ`, to have room for the
approximation of the atoms; here the terminal atoms are realized exactly.) -/
theorem staircase_moment {Λ a b q : ℝ} (hΛ : 1 < Λ) (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    ∃ c > 0, ∃ h₁ > 0, ∀ h : ℝ, 0 < h → h ≤ h₁ → ∃ N : ℕ,
      IsLaminate (KSet (Ioo (q * a * b / √Λ) (q * a * b * √Λ)))
        (KSet (Icc (q * a * b / √Λ) (q * a * b * √Λ))) (calMat a b q)
        (staircase a b q (√Λ) (1 + h) N) ∧
      ENNReal.ofReal (c / h ^ 2) ≤
        ∫⁻ Z, ENNReal.ofReal (su Z ^ critExp (√Λ)) ∂(staircase a b q (√Λ) (1 + h) N) := by
  set k := √Λ
  have hk : 1 < k := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hΛ
  have hk1 : 0 < k - 1 := by linarith
  set C := 2 * k * (k + 1) / (k - 1) ^ 3
  have hC : 0 ≤ C := by positivity
  set p := critExp k with hp
  have hp0 : 0 < p := div_pos (by linarith) hk1
  refine ⟨a ^ p * Real.exp (-C) / k ^ 2, by positivity, (k - 1) / 2, by positivity,
    fun h h0 hh => ?_⟩
  have hl : 1 < 1 + h := by linarith
  have hlk : 1 + h < k := by linarith
  refine ⟨⌈(h ^ 3)⁻¹⌉₊, isLaminate_staircase ha hb hq hl hlk _, ?_⟩
  set l := 1 + h with hl'
  obtain ⟨t1, t2⟩ := θ_mem hl hlk
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_lintegral_stair _ _ _ (fun _ => t1) (fun _ => t2) _
    (fun Z => su Z ^ p) fun n => ?_)
  swap
  · simp only [calMat, su_mat]; positivity
  have hθ := θ_pos hl.le hlk
  have hlk1 : 0 < l * k - 1 := by nlinarith
  have hterm : ∀ j ∈ Finset.range ⌈(h ^ 3)⁻¹⌉₊, a ^ p * Real.exp (-C) / k ^ 2 * h ≤
      stairWeight (fun _ => θ₁ k l) (fun _ => θ₂ k l) 0 j * θ₁ k l * (1 - θ₂ k l) *
        su (calMat (a * l ^ (j + 1)) b (q * k * (l ^ (j + 1))⁻¹)) ^ p := by
    intro j hj
    have hj : (j : ℝ) < (h ^ 3)⁻¹ := Nat.lt_ceil.1 (Finset.mem_range.1 hj)
    simp only [calMat, su_mat, stairWeight, θ₁_mul_θ₂ hk, Finset.prod_const, Finset.card_range]
    have e1 : θ₁ k l * (1 - θ₂ k l) = h / (l * k - 1) := by
      unfold θ₁ θ₂
      have := hk1.ne'
      field_simp
      rw [hl']; ring
    have e2 : h / k ^ 2 ≤ h / (l * k - 1) := by
      gcongr; nlinarith
    have e3 : (a * l ^ (j + 1)) ^ p = a ^ p * (l ^ p) ^ j * l ^ p := by
      rw [Real.mul_rpow ha.le (by positivity), pow_succ, Real.mul_rpow (by positivity)
        (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity), mul_comm (j : ℝ) p]
      ring
    have e4 : 1 ≤ l ^ p := Real.one_le_rpow hl.le hp0.le
    have e5 : Real.exp (-C) ≤ (θ k l * l ^ p) ^ j := by
      have : θ k l * l ^ p = Real.exp (Hfun k l) := by
        rw [Hfun, Real.exp_add, Real.exp_log hθ, mul_comm (critExp k), Real.rpow_def_of_pos
          (by linarith)]
      rw [this, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h6 := (abs_le.1 (abs_Hfun_le hk le_rfl le_rfl h0.le hh)).1
      have h7 : (j : ℝ) * h ^ 3 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hj.le (by positivity : 0 ≤ h ^ 3)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have h8 : (j : ℝ) * (-(C * h ^ 3)) ≤ j * Hfun k l :=
        mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg j)
      nlinarith
    calc a ^ p * Real.exp (-C) / k ^ 2 * h = a ^ p * Real.exp (-C) * (h / k ^ 2) * 1 := by ring
      _ ≤ a ^ p * (θ k l * l ^ p) ^ j * (h / (l * k - 1)) * l ^ p := by gcongr
      _ = _ := by rw [e3, mul_pow, ← e1]; ring
  refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ _ hterm)
  rw [Finset.card_range, nsmul_eq_mul]
  have : (h ^ 3)⁻¹ ≤ (⌈(h ^ 3)⁻¹⌉₊ : ℝ) := Nat.le_ceil _
  calc a ^ p * Real.exp (-C) / k ^ 2 / h ^ 2
      = (h ^ 3)⁻¹ * (a ^ p * Real.exp (-C) / k ^ 2 * h) := by field_simp
    _ ≤ _ := by gcongr

/-- The moment of critical order is unbounded over the laminates of finite order with a given
barycenter `Z(a, b, q)` supported in `𝒦_{[w₀ / √Λ, w₀ √Λ]}`. -/
theorem exists_laminate_moment {Λ a b q : ℝ} (hΛ : 1 < Λ) (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (M : ℝ) : ∃ ν : Measure Mat,
      IsLaminate (KSet (Ioo (q * a * b / √Λ) (q * a * b * √Λ)))
        (KSet (Icc (q * a * b / √Λ) (q * a * b * √Λ))) (calMat a b q) ν ∧
      ENNReal.ofReal M ≤ ∫⁻ Z, ENNReal.ofReal (su Z ^ ((√Λ + 1) / (√Λ - 1))) ∂ν := by
  obtain ⟨c, hc, h₁, hh₁, H⟩ := staircase_moment hΛ ha hb hq
  set M' := max M 1
  have hM' : 0 < M' := lt_max_of_lt_right one_pos
  set h := min h₁ (√(c / M'))
  have h0 : 0 < h := lt_min hh₁ (Real.sqrt_pos.2 (by positivity))
  obtain ⟨N, h1, h2⟩ := H h h0 (min_le_left _ _)
  refine ⟨_, h1, le_trans (ENNReal.ofReal_le_ofReal ?_) h2⟩
  rw [le_div_iff₀ (by positivity)]
  have h3 : h ^ 2 ≤ c / M' := by
    calc h ^ 2 ≤ √(c / M') ^ 2 := by gcongr; exact min_le_right _ _
      _ = _ := Real.sq_sqrt (by positivity)
  have h4 : M' * h ^ 2 ≤ c := by
    calc _ ≤ M' * (c / M') := by gcongr
      _ = c := by field_simp
  nlinarith [le_max_left M 1, sq_nonneg h]

/-! ### Staircases with a moving center: Lemma 8.25 -/

lemma exp_neg_four_mul_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 4) :
    Real.exp (-(4 * x)) ≤ (1 - x) * (1 - 2 * x) := by
  have h := Real.sum_le_exp_of_nonneg (x := 4 * x) (by linarith) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have h2 : 0 < (1 - x) * (1 - 2 * x) := mul_pos (by linarith) (by linarith)
  have h3 : 1 ≤ (1 - x) * (1 - 2 * x) * Real.exp (4 * x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h h2.le)
    have h4 : 0 ≤ x * ((1 - 4 * x) * (1 + 2 * x + 8 / 3 * x ^ 2 - 16 / 3 * x ^ 3)) := by
      have : 0 ≤ 1 + 2 * x + 8 / 3 * x ^ 2 - 16 / 3 * x ^ 3 := by
        nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (by linarith : 0 ≤ 1 / 4 - x)]
      exact mul_nonneg h0 (mul_nonneg (by linarith) this)
    nlinarith
  calc Real.exp (-(4 * x)) = Real.exp (-(4 * x)) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-(4 * x)) * ((1 - x) * (1 - 2 * x) * Real.exp (4 * x)) := by gcongr
    _ = (1 - x) * (1 - 2 * x) * (Real.exp (-(4 * x)) * Real.exp (4 * x)) := by ring
    _ = _ := by rw [← Real.exp_add]; simp

/-- **Lemma 8.25: a staircase whose extreme weights spread.** Let `u n > v n > 0`,
`w n = √(u n v n)`, `ϑ n = √(v n / u n) ≤ 1/4`, and
`w (n + 1) < 2 w n`. For every `N` there is a laminate of finite order in `𝒦` with barycenter
`Z(a, b, w 0 / (a b))`, with the atoms `Z(ϑ n A n, b, ·)` of weight `v n` and `Z(2 A n, b, ·)` of weight
`u n`, `n < N`, `A n = 2 ^ n a`, of total mass at most `2 ^ (-n)`, and the atom `Z(A N, b, ·)`, of
weight `w N` and of mass between `2 ^ (-N) exp (- 4 ∑_{n < N} ϑ n)` and `2 ^ (-N)`.
The terminal weights lie in `I`, and the weights of the split matrices, which are `w n` and `2 w n`, in the
interior of `I`, where `I` is any set with `v n, u n ∈ I` and `(v n, u n) ⊆ int I`. (In the article
`I = (0, ∞)`, see `movingStaircase`; the sequences start at an index `n₀`, are monotone, and `a = b = 1`; the monotonicity
serves only to see that the atoms are distinct, and is not needed here.) -/
theorem movingStaircase_in {u v : ℕ → ℝ} (hv : ∀ n, 0 < v n) (huv : ∀ n, v n < u n)
    (hϑ : ∀ n, √(v n / u n) ≤ 1 / 4) (hw : ∀ n, √(u (n + 1) * v (n + 1)) < 2 * √(u n * v n))
    {I : Set ℝ} (hvI : ∀ n, v n ∈ I) (huI : ∀ n, u n ∈ I)
    (hint : ∀ n x, v n < x → x < u n → x ∈ interior I)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ∃ (m m' : ℕ → ℝ) (M : ℝ), (∀ n, 0 ≤ m n ∧ 0 ≤ m' n ∧ m n + m' n ≤ (2⁻¹ : ℝ) ^ n) ∧
      (2⁻¹ : ℝ) ^ N * Real.exp (-(4 * ∑ n ∈ Finset.range N, √(v n / u n))) ≤ M ∧
      M ≤ (2⁻¹ : ℝ) ^ N ∧
      IsLaminate (KSet (interior I)) (KSet I) (calMat a b (√(u 0 * v 0) / (a * b)))
        (∑ n ∈ Finset.range N,
          (ENNReal.ofReal (m n) • Measure.dirac
              (calMat (√(v n / u n) * (2 ^ n * a)) b (√(u n * v n) / (2 ^ n * a * b))) +
            ENNReal.ofReal (m' n) • Measure.dirac
              (calMat (2 ^ (n + 1) * a) b (u n / (2 ^ (n + 1) * a * b)))) +
          ENNReal.ofReal M • Measure.dirac
            (calMat (2 ^ N * a) b (√(u N * v N) / (2 ^ N * a * b)))) := by
  have hu0 : ∀ n, 0 < u n := fun n => (hv n).trans (huv n)
  set w : ℕ → ℝ := fun n => √(u n * v n) with hwd
  set t : ℕ → ℝ := fun n => √(v n / u n) with htd
  have hw0 : ∀ n, 0 < w n := fun n => Real.sqrt_pos.2 (mul_pos (hu0 n) (hv n))
  have ht0 : ∀ n, 0 < t n := fun n => Real.sqrt_pos.2 (div_pos (hv n) (hu0 n))
  have ht1 : ∀ n, t n ≤ 1 / 4 := hϑ
  have htu : ∀ n, t n * u n = w n := by
    intro n
    have h1 : t n * t n = v n / u n := Real.mul_self_sqrt (div_pos (hv n) (hu0 n)).le
    have h2 := (hu0 n).ne'
    refine ((Real.sqrt_eq_iff_mul_self_eq (mul_pos (hu0 n) (hv n)).le
      (mul_pos (ht0 n) (hu0 n)).le).2 ?_).symm
    calc u n * v n = (t n * t n) * u n ^ 2 := by rw [h1]; field_simp
      _ = t n * u n * (t n * u n) := by ring
  have hwu : ∀ n, 4 * w n ≤ u n := fun n => by rw [← htu n]; nlinarith [ht1 n, hu0 n]
  have hww : ∀ n, w (n + 1) < 2 * w n := hw
  have hd1 : ∀ n, 0 < 2 - t n := fun n => by linarith [ht1 n]
  have hd2 : ∀ n, 0 < u n - w (n + 1) := fun n => by linarith [hww n, hwu n, hw0 n]
  set α : ℕ → ℝ := fun n => (1 - t n) / (2 - t n) with hαd
  set β : ℕ → ℝ := fun n => (u n - 2 * w n) / (u n - w (n + 1)) with hβd
  have hα : ∀ n, α n ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨div_nonneg (by linarith [ht1 n]) (hd1 n).le, (div_le_one (hd1 n)).2 (by linarith)⟩
  have hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨div_nonneg (by linarith [hwu n, hw0 n]) (hd2 n).le, (div_le_one (hd2 n)).2 (by linarith [hww n])⟩
  have htv : ∀ n, t n * w n = v n := by
    intro n
    have h1 : t n * t n = v n / u n := Real.mul_self_sqrt (div_pos (hv n) (hu0 n)).le
    have h2 := (hu0 n).ne'
    rw [← htu n, ← mul_assoc, h1]; field_simp
  have hwI : ∀ n, w n ∈ interior I := fun n => hint n _
    (by rw [← htv n]; nlinarith [ht1 n, hw0 n]) (by linarith [hwu n, hw0 n])
  have h2wI : ∀ n, 2 * w n ∈ interior I := fun n => hint n _
    (by rw [← htv n]; nlinarith [ht1 n, hw0 n]) (by linarith [hwu n, hw0 n])
  have hK : ∀ {A q x : ℝ} {J : Set ℝ}, 0 < A → 0 < q → x ∈ J → q * A * b = x →
      calMat A b q ∈ KSet J := fun hA hq hx e => calMat_mem hA hb hq (e ▸ hx)
  have hαe : ∀ n, α n * (2 - t n) = 1 - t n := fun n => div_mul_cancel₀ _ (hd1 n).ne'
  have hβe : ∀ n, β n * (u n - w (n + 1)) = u n - 2 * w n := fun n => div_mul_cancel₀ _ (hd2 n).ne'
  have hs := isLaminate_stair (S := KSet (interior I)) (S' := KSet I)
    (P := fun n => calMat (2 ^ n * a) b (w n / (2 ^ n * a * b)))
    (R := fun n => calMat (t n * (2 ^ n * a)) b (w n / (2 ^ n * a * b)))
    (Q := fun n => calMat (2 ^ (n + 1) * a) b (w n / (2 ^ n * a * b)))
    (T := fun n => calMat (2 ^ (n + 1) * a) b (u n / (2 ^ (n + 1) * a * b)))
    (α := α) (β := β)
    (fun n => hK (by positivity) (by have := hw0 n; positivity) (hwI n) (by field_simp))
    (fun n => hK (by positivity) (by have := hw0 n; positivity) (interior_subset (hwI n))
      (by field_simp))
    (fun n => hK (by positivity) (by have := hw0 n; positivity) (h2wI n)
      (by rw [pow_succ]; field_simp))
    (fun n => hK (by have := ht0 n; positivity) (by have := hw0 n; positivity) (hvI n)
      (by rw [← htv n]; field_simp))
    (fun n => hK (by positivity) (by have := hu0 n; positivity) (huI n) (by field_simp))
    hα hβ (fun n => ?_) (fun n => rankOne_first _ _ _ _) (fun n => ?_)
    (fun n => rankOne_second _ _ _ _) N 0
  rotate_left
  · have e := hαe n
    refine Mat.ext' ?_ ?_ ?_ ?_ <;> simp only [calMat, su_add, sv_add, yu_add, yv_add, su_smul,
      sv_smul, yu_smul, yv_smul, su_mat, sv_mat, yu_mat, yv_mat]
    · linear_combination (-(2 ^ n * a)) * e
    · ring
    · linear_combination (-(w n / (2 ^ n * a * b) * (2 ^ n * a))) * e
    · ring
  · have e := hβe n
    have e2 : w n / (2 ^ n * a * b) = 2 * w n / (2 ^ (n + 1) * a * b) := by
      rw [pow_succ]; field_simp
    refine Mat.ext' ?_ ?_ ?_ ?_ <;> simp only [calMat, su_add, sv_add, yu_add, yv_add, su_smul,
      sv_smul, yu_smul, yv_smul, su_mat, sv_mat, yu_mat, yv_mat, e2, div_eq_mul_inv]
    · ring
    · ring
    · linear_combination ((2 ^ (n + 1) * a * b)⁻¹ * (2 ^ (n + 1) * a)) * e
    · linear_combination (-(2 ^ (n + 1) * a * b)⁻¹ * b) * e
  have hαβ : ∀ n, Real.exp (-(4 * t n)) ≤ 2 * (α n * β n) := by
    intro n
    refine (exp_neg_four_mul_le (ht0 n).le (ht1 n)).trans ?_
    have h1 : (1 - t n) / 2 ≤ α n := by
      have := ht0 n
      have : 0 ≤ 1 - t n := by linarith [ht1 n]
      simp only [hαd]
      have := hd1 n
      gcongr
      linarith
    have h2 : 1 - 2 * t n ≤ β n := by
      simp only [hβd]
      rw [le_div_iff₀ (hd2 n)]
      nlinarith [htu n, hw0 (n + 1), ht1 n]
    have h3 : 0 ≤ 1 - 2 * t n := by linarith [ht1 n]
    nlinarith [mul_le_mul h1 h2 h3 (hα n).1]
  have hαβ' : ∀ n, α n * β n ≤ 2⁻¹ := by
    intro n
    have h1 : α n ≤ 2⁻¹ := by
      simp only [hαd]; rw [div_le_iff₀ (hd1 n)]; linarith [ht0 n]
    nlinarith [(hβ n).2, (hβ n).1, (hα n).1]
  have hW0 : ∀ j, 0 ≤ stairWeight α β 0 j := fun j =>
    Finset.prod_nonneg fun i _ => mul_nonneg (hα _).1 (hβ _).1
  have hW1 : ∀ j, stairWeight α β 0 j ≤ (2⁻¹ : ℝ) ^ j := by
    intro j
    calc _ ≤ ∏ _i ∈ Finset.range j, (2⁻¹ : ℝ) := Finset.prod_le_prod₀
          (fun i _ => mul_nonneg (hα _).1 (hβ _).1) (fun i _ => hαβ' _)
      _ = _ := by simp
  refine ⟨fun n => stairWeight α β 0 n * (1 - α n),
    fun n => stairWeight α β 0 n * α n * (1 - β n), stairWeight α β 0 N, fun n => ⟨?_, ?_, ?_⟩, ?_,
    hW1 N, ?_⟩
  · exact mul_nonneg (hW0 n) (by linarith [(hα n).2])
  · exact mul_nonneg (mul_nonneg (hW0 n) (hα n).1) (by linarith [(hβ n).2])
  · refine le_trans ?_ (hW1 n)
    nlinarith [mul_nonneg (hW0 n) (mul_nonneg (hα n).1 (hβ n).1)]
  · have : (2⁻¹ : ℝ) ^ N * Real.exp (-(4 * ∑ n ∈ Finset.range N, t n)) =
        ∏ n ∈ Finset.range N, (2⁻¹ * Real.exp (-(4 * t n))) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_range,
        Finset.sum_neg_distrib, Finset.mul_sum]
    refine this.trans_le ?_
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [zero_add]
    linarith [hαβ i]
  · rw [stair_eq _ _ _ hα hβ] at hs
    simpa using hs

/-- **Lemma 8.25**, in `𝒦`: the case `I = (0, ∞)` of `movingStaircase_in`. Let `u n > v n > 0`,
`w n = √(u n v n)`, `ϑ n = √(v n / u n) ≤ 1/4`, and
`w (n + 1) < 2 w n`. For every `N` there is a laminate of finite order in `𝒦` with barycenter
`Z(a, b, w 0 / (a b))`, with the atoms `Z(ϑ n A n, b, ·)` of weight `v n` and `Z(2 A n, b, ·)` of weight
`u n`, `n < N`, `A n = 2 ^ n a`, of total mass at most `2 ^ (-n)`, and the atom `Z(A N, b, ·)`, of
weight `w N` and of mass between `2 ^ (-N) exp (- 4 ∑_{n < N} ϑ n)` and `2 ^ (-N)`.
(In the article the sequences start at an index `n₀`, are monotone, and `a = b = 1`; the monotonicity
serves only to see that the atoms are distinct, and is not needed here.) -/
theorem movingStaircase {u v : ℕ → ℝ} (hv : ∀ n, 0 < v n) (huv : ∀ n, v n < u n)
    (hϑ : ∀ n, √(v n / u n) ≤ 1 / 4) (hw : ∀ n, √(u (n + 1) * v (n + 1)) < 2 * √(u n * v n))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ∃ (m m' : ℕ → ℝ) (M : ℝ), (∀ n, 0 ≤ m n ∧ 0 ≤ m' n ∧ m n + m' n ≤ (2⁻¹ : ℝ) ^ n) ∧
      (2⁻¹ : ℝ) ^ N * Real.exp (-(4 * ∑ n ∈ Finset.range N, √(v n / u n))) ≤ M ∧
      M ≤ (2⁻¹ : ℝ) ^ N ∧
      IsLaminate (KSet (Ioi 0)) (KSet (Ioi 0)) (calMat a b (√(u 0 * v 0) / (a * b)))
        (∑ n ∈ Finset.range N,
          (ENNReal.ofReal (m n) • Measure.dirac
              (calMat (√(v n / u n) * (2 ^ n * a)) b (√(u n * v n) / (2 ^ n * a * b))) +
            ENNReal.ofReal (m' n) • Measure.dirac
              (calMat (2 ^ (n + 1) * a) b (u n / (2 ^ (n + 1) * a * b)))) +
          ENNReal.ofReal M • Measure.dirac
            (calMat (2 ^ N * a) b (√(u N * v N) / (2 ^ N * a * b)))) := by
  have h := movingStaircase_in hv huv hϑ hw (I := Ioi 0) hv (fun n => (hv n).trans (huv n))
    (fun n x hx _ => by rw [interior_Ioi]; exact (hv n).trans hx) ha hb N
  rwa [interior_Ioi] at h

end EntropicTime.Laminate
