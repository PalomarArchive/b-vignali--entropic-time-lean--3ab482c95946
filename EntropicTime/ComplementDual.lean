module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.ComplementUnique

/-!
# Complements: the dual problem over currents, with a singular part

The library treats the pointwise duality, and currents of the form `ρ A(du)` or given by trajectories. Here
the dual problem is stated for general currents
`J = b μ + Y λ`,
where `b` is a causal field integrable for `μ`, and `Y λ` is any other causal vector measure (polar form: `λ`
is a positive measure and `Y` a causal field integrable for `λ`). The boundary condition is that of the
article: `∫ dφ dJ = ∫ φ dπ₁ - ∫ φ dπ₀` for all `φ` of class `C¹` up to the faces, with `π₀`, `π₁`
arbitrary probabilities on the closed slab. The cost of `J` is `-∫ log |b| dμ = -entropy μ b`; the part `Y λ` is free. The
Lebesgue decomposition of a current gives this form with `λ` singular to `μ`; the statements do not need the
singularity.

* `IsCurrent.firstVar_le_one`: `∫ dσ(b) dμ ≤ 1` for every current and *every* isotone function `σ`, continuous
  or not (weak duality, first half of Theorem 7.10).
* `IsCurrent.entropy_le`: `entropy μ (dσ) ≤ -entropy μ b`, that is primal `≤` dual, and in case of equality
  `b = A(dσ)` almost everywhere (Theorem 7.10(iv)).
* `IsCurrent.unique`: if `A(du) μ` is itself a current from face to face (`IsFaceCurrent`), then it is the only optimal current: every optimal
  `J = b μ + Y λ` has `b = A(du)` `μ`-almost everywhere and `Y = 0` `λ`-almost everywhere: `S = 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.Complement
open EntropicTime.Sobolev

variable {d : ℕ}

/-- A current from face to face is a current. -/
lemma IsFaceCurrent.isCurrent {T K : Set (Fin (d + 1) → ℝ)} {μ lam : Measure (Fin (d + 1) → ℝ)}
    {b Y : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)} (h : IsFaceCurrent T K μ b lam Y) :
    IsCurrent T K μ b lam Y := by
  obtain ⟨p, r, i, j, h0, h1, h2⟩ := h.flux
  exact ⟨h.int_b, h.causal_b, h.int_Y, h.causal_Y, h.carried, p, r, i, j,
    h0.mono fun x hx => ⟨hx.ge, by rw [hx]; exact zero_le_one⟩,
    h1.mono fun x hx => ⟨by rw [hx]; exact zero_le_one, hx.le⟩, h2⟩

lemma abs_pair_le (p Y : ℝ × EuclideanSpace ℝ (Fin d)) : ‖pair p Y‖ ≤ 2 * ‖p‖ * ‖Y‖ := by
  have h1 := norm_inner_le_norm (𝕜 := ℝ) p.2 Y.2
  have h2 : ‖p.1 * Y.1‖ ≤ ‖p‖ * ‖Y‖ := by
    rw [norm_mul]; exact mul_le_mul (norm_fst_le p) (norm_fst_le Y) (norm_nonneg _) (norm_nonneg _)
  have h3 : ‖p.2‖ * ‖Y.2‖ ≤ ‖p‖ * ‖Y‖ :=
    mul_le_mul (norm_snd_le p) (norm_snd_le Y) (norm_nonneg _) (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  linarith

lemma aesm_pair {ν : Measure (Fin (d + 1) → ℝ)} {p Y : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)}
    (hp : AEStronglyMeasurable p ν) (hY : AEStronglyMeasurable Y ν) :
    AEStronglyMeasurable (fun x => pair (p x) (Y x)) ν :=
  (hp.fst.mul hY.fst).add (hp.snd.inner hY.snd)

/-- `dφ(Y)` is integrable, for `φ` of class `C¹`. -/
lemma integrable_pair_grad {K : Set (Fin (d + 1) → ℝ)} (hK : IsCompact K) (hKs : K ⊆ slab d)
    {ν : Measure (Fin (d + 1) → ℝ)} (hν : ∀ᵐ x ∂ν, x ∈ K)
    {Y : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)} (hY : Integrable Y ν)
    {φ : (Fin (d + 1) → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ (slab d)) :
    Integrable (fun x => pair (grad φ x) (Y x)) ν := by
  have hc := (continuousOn_grad hφ).mono hKs
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  have hm : AEStronglyMeasurable (grad φ) ν := by
    have := hc.aestronglyMeasurable (μ := ν) hK.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hν] at this
  have hP' := aesm_pair hm hY.1
  refine Integrable.mono' (g := fun x => 2 * M * ‖Y x‖) (hY.norm.const_mul (2 * M)) hP' ?_
  filter_upwards [hν] with x hx
  exact (abs_pair_le _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM x hx) zero_le_two) (norm_nonneg _))

/-- The differential of a smooth isotone function is non-negative on causal vectors, faces included. -/
lemma pair_grad_nonneg {w : (Fin (d + 1) → ℝ) → ℝ} (hw : IsGlobal w) (hs : ContDiff ℝ 1 w)
    {x : Fin (d + 1) → ℝ} (hx : x ∈ slab d) {Y : ℝ × EuclideanSpace ℝ (Fin d)} (hY : Causal Y) :
    0 ≤ pair (grad w x) Y := by
  have hd := hs.differentiable one_ne_zero x
  have h1 : pair (grad w x) Y = fderiv ℝ w x (unsplit Y) := by
    rw [← hd.fderivWithin (uniqueDiffOn_slab x hx), fderivWithin_eq_pair, split_unsplit]
  have hl : HasDerivAt (fun s : ℝ => x + s • unsplit Y) (unsplit Y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unsplit Y)).const_add x
  have h2 : HasDerivAt (fun s : ℝ => w (x + s • unsplit Y)) (fderiv ℝ w x (unsplit Y)) 0 := by
    have h3 : HasFDerivAt w (fderiv ℝ w x) (x + (0 : ℝ) • unsplit Y) := by simpa using hd.hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) hl
  rw [h1]
  refine h2.nonneg_of_monotone fun s t hst => hw.isotone _ _ ?_
  have h4 : x + t • unsplit Y - (x + s • unsplit Y) = (t - s) • unsplit Y := by rw [sub_smul]; abel
  rw [CausalLE, h4, split_smul, split_unsplit]
  simp only [Causal, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 hst), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hY (sub_nonneg.2 hst)

section
variable {T K : Set (Fin (d + 1) → ℝ)} {μ lam : Measure (Fin (d + 1) → ℝ)}
  {b Y : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)}
  (hT : ∀ k ∈ T, k 0 = 0) (hK : IsCompact K) (hKs : K ⊆ slab d) (hμK : ∀ᵐ x ∂μ, x ∈ K)
  (hμ : μ ≪ volume.restrict (openSlab d))
include hT hK hKs hμK hμ

/-- **The flux of a current through an isotone function is at most one** (weak duality): `∫ dσ(b) dμ ≤ 1` for
every current `b μ + Y λ` and every isotone function `σ`, continuous or not. The function is regularized by
convolution after an extension by `0` in the past and by `1` in the future. -/
theorem IsCurrent.firstVar_le_one (hJ : IsCurrent T K μ b lam Y) {σ : (Fin (d + 1) → ℝ) → ℝ}
    (hσ : IsIsotone σ) (hσT : Inv T σ) :
    ∫⁻ x, ENNReal.ofReal (pair (grad σ x) (b x)) ∂μ ≤ 1 := by
  set w := ext σ
  have hw : IsGlobal w := isGlobal_ext_of_isotone hσ
  have hwT : ∀ x, ∀ k ∈ T, w (x + k) = w x := fun x k hk => by
    have h0 : (x + k) 0 = x 0 := by simp [hT k hk]
    simp only [w, Sobolev.ext, h0]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact hσT x ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩ k hk
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεl : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε⟩
  have hg : ∀ n, IsGlobal (mol w (ε n)) := fun n => isGlobal_mol hw (hε n)
  have hsm : ∀ n, ContDiff ℝ 1 (mol w (ε n)) := fun n =>
    (hasCompactSupport_ker (hε n)).contDiff_convolution_left (n := 1) _ contDiff_ker hw.locallyIntegrable
  have hinv : ∀ n, Inv T (mol w (ε n)) := fun n x _ k hk => by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [add_sub_right_comm, hwT _ k hk]
  have hint : ∀ n, Integrable (fun x => pair (grad (mol w (ε n)) x) (b x)) μ := fun n =>
    integrable_pair_grad hK hKs hμK hJ.int_b (hsm n).contDiffOn
  have hle : ∀ n, ∫⁻ x, ENNReal.ofReal (pair (grad (mol w (ε n)) x) (b x)) ∂μ ≤ 1 := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (by
      filter_upwards [hμK, hJ.causal_b] with x h1 h2 using pair_grad_nonneg (hg n) (hsm n) (hKs h1) h2)]
    refine ENNReal.ofReal_le_one.2 ?_
    obtain ⟨π₀, π₁, i₀, i₁, -, -, hfl⟩ := hJ.flux
    have h1 := hfl _ (hsm n).contDiffOn (hinv n)
    have h2 : 0 ≤ ∫ x, pair (grad (mol w (ε n)) x) (Y x) ∂lam := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hJ.carried, hJ.causal_Y] with x h1 h2 using
        pair_grad_nonneg (hg n) (hsm n) (hKs h1) h2
    have h3 : 0 ≤ ∫ x, mol w (ε n) x ∂π₀ := integral_nonneg fun x => ((hg n).mem_Icc x).1
    have h4 : ∫ x, mol w (ε n) x ∂π₁ ≤ 1 := by
      have := integral_mono_of_nonneg (μ := π₁) (ae_of_all _ fun x => ((hg n).mem_Icc x).1)
        (integrable_const (1 : ℝ)) (ae_of_all _ fun x => ((hg n).mem_Icc x).2)
      simpa using this
    linarith
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => ENNReal.ofReal (pair (grad (mol w (ε n)) x) (b x))) atTop
      (𝓝 (ENNReal.ofReal (pair (grad σ x) (b x)))) := by
    filter_upwards [hμ.ae_le (ae_restrict_mem measurableSet_openSlab),
      hμ.ae_le (ae_restrict_of_ae (ae_differentiableAt_of_isotone hσ))] with x hx hxd
    refine ENNReal.tendsto_ofReal ?_
    have hwx : DifferentiableAt ℝ w x := (hxd hx).congr_of_eventuallyEq (ext_eventuallyEq σ hx)
    have h1 := (tendsto_fderiv_mol hw hwx (unsplit (b x))).comp hεl
    have h2 : ∀ f : (Fin (d + 1) → ℝ) → ℝ, pair (grad f x) (b x) = fderiv ℝ f x (unsplit (b x)) := fun f => by
      rw [← fderivWithin_of_mem_nhds (slab_mem_nhds hx), fderivWithin_eq_pair, split_unsplit]
    rw [← grad_ext σ hx]
    simp_rw [h2]
    exact h1
  calc ∫⁻ x, ENNReal.ofReal (pair (grad σ x) (b x)) ∂μ
      = ∫⁻ x, liminf (fun n => ENNReal.ofReal (pair (grad (mol w (ε n)) x) (b x))) atTop ∂μ :=
        lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (pair (grad (mol w (ε n)) x) (b x)) ∂μ) atTop :=
        lintegral_liminf_le' fun n => (hint n).1.aemeasurable.ennreal_ofReal
    _ ≤ 1 := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hle n)

omit hT hK hKs hμK hμ in
lemma pair_comm' (p Y : ℝ × EuclideanSpace ℝ (Fin d)) : pair p Y = pair Y p := by
  simp only [pair, real_inner_comm, mul_comm]

omit hT hK hKs hμK hμ in
lemma A_A {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : Timelike p) : A (A p) = p := by
  have h := hp.q_pos.ne'
  rw [A, q_A hp, inv_inv, A]
  ext i
  · simp [sharp, h]
  · simp [sharp, h]

omit hT hK hKs hμK in
/-- The cost of the field `A(dσ)`: `-entropy μ (A(dσ)) = entropy μ (dσ)`. -/
lemma entropy_A {σ : (Fin (d + 1) → ℝ) → ℝ} (h1 : entropy μ (grad σ) ≠ ⊥) (h2 : entropy μ (grad σ) ≠ ⊤) :
    (∀ᵐ x ∂μ, Timelike (A (grad σ x))) ∧ Integrable (fun x => 1 / 2 * Real.log (q (A (grad σ x)))) μ ∧
    entropy μ (fun x => A (grad σ x)) = -entropy μ (grad σ) := by
  obtain ⟨t, i⟩ := of_entropy_finite (aesm_grad_ac hμ σ) h1 h2
  have t' : ∀ᵐ x ∂μ, Timelike (A (grad σ x)) := t.mono fun x hx => timelike_A hx
  have e : (fun x => 1 / 2 * Real.log (q (A (grad σ x)))) =ᵐ[μ] fun x => -(1 / 2 * Real.log (q (grad σ x))) :=
    t.mono fun x hx => by simp only [q_A hx, Real.log_inv]; ring
  have i' := i.neg.congr e.symm
  refine ⟨t', i', ?_⟩
  rw [entropy_eq_integral t i, entropy_eq_integral t' i', integral_congr_ae e, integral_neg, EReal.coe_neg]

/-- **Weak duality and its case of equality** (Theorem 7.10). For every current `J = b μ + Y λ` and every isotone
function `σ` of finite entropy, `entropy μ (dσ) ≤ -entropy μ b`: the entropy of `σ` is at most the cost of
`J`. Equality holds if and only if `b = A(dσ)` `μ`-almost everywhere. -/
theorem IsCurrent.entropy_le [IsProbabilityMeasure μ] (hJ : IsCurrent T K μ b lam Y)
    {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) (hσT : Inv T σ) (h1 : entropy μ (grad σ) ≠ ⊥)
    (h2 : entropy μ (grad σ) ≠ ⊤) :
    entropy μ (grad σ) ≤ -entropy μ b ∧
      (entropy μ (grad σ) = -entropy μ b ↔ b =ᵐ[μ] fun x => A (grad σ x)) := by
  obtain ⟨t, -⟩ := of_entropy_finite (aesm_grad_ac hμ σ) h1 h2
  obtain ⟨t', i', e'⟩ := entropy_A hμ h1 h2
  have hm : AEStronglyMeasurable (fun x => A (grad σ x)) μ := by
    have hg := aesm_grad_ac hμ σ
    exact ((aesm_q hg).inv.aestronglyMeasurable).smul (hg.fst.prodMk hg.snd.neg)
  have hv : firstVar μ (fun x => A (grad σ x)) b ≤ 1 := by
    refine le_of_eq_of_le (lintegral_congr_ae (t.mono fun x hx => ?_))
      (hJ.firstVar_le_one hT hK hKs hμK hμ hσ hσT)
    simp only [A_A hx, pair_comm' (b x)]
  obtain ⟨c1, c2⟩ := calibration hm hJ.int_b.1 t' i' hJ.causal_b hv
  rw [e'] at c1 c2
  refine ⟨EReal.le_neg_of_le_neg c1, ?_⟩
  rw [← c2]
  constructor
  · intro h; rw [h, neg_neg]
  · intro h; rw [h, neg_neg]

/-- **The optimal current is unique, without singular part** (Theorem 10.6, part 3, in general). If the
isotone function `u` has finite entropy and if `A(du) μ` is a current from face to face, then `A(du) μ` is optimal, its cost is
the entropy of `u`, and every current `b μ + Y λ` of the same cost has `b = A(du)` `μ`-almost everywhere and
`Y = 0` `λ`-almost everywhere. -/
theorem IsCurrent.unique [IsProbabilityMeasure μ] {u : (Fin (d + 1) → ℝ) → ℝ} (hu : IsIsotone u)
    (huT : Inv T u) (h1 : entropy μ (grad u) ≠ ⊥) (h2 : entropy μ (grad u) ≠ ⊤)
    (h0 : IsFaceCurrent T K μ (fun x => A (grad u x)) 0 0) (hJ : IsCurrent T K μ b lam Y) :
    -entropy μ (fun x => A (grad u x)) ≤ -entropy μ b ∧
      (-entropy μ b = -entropy μ (fun x => A (grad u x)) →
        b =ᵐ[μ] (fun x => A (grad u x)) ∧ Y =ᵐ[lam] 0) := by
  obtain ⟨-, -, e'⟩ := entropy_A hμ h1 h2
  obtain ⟨c1, c2⟩ := hJ.entropy_le hT hK hKs hμK hμ hu huT h1 h2
  rw [e', neg_neg]
  refine ⟨c1, fun h => ?_⟩
  have hb := c2.1 h.symm
  refine ⟨hb, ?_⟩
  have ht : ContDiff ℝ 1 fun x : Fin (d + 1) → ℝ => x 0 := by fun_prop
  have htT : Inv T fun x : Fin (d + 1) → ℝ => x 0 := fun x _ k hk => by simp [hT k hk]
  have hgt : ∀ x ∈ slab d, ∀ Z : ℝ × EuclideanSpace ℝ (Fin d),
      pair (grad (fun x : Fin (d + 1) → ℝ => x 0) x) Z = Z.1 := fun x hx Z => by
    have h3 : HasFDerivAt (fun x : Fin (d + 1) → ℝ => x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).hasFDerivAt
    rw [← split_unsplit Z, ← fderivWithin_eq_pair, h3.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_slab x hx)]
    simp [unsplit, split]
  have hone : ∀ {b' Y' : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)}
      {lam' : Measure (Fin (d + 1) → ℝ)}, IsFaceCurrent T K μ b' lam' Y' →
      ∫ x, (b' x).1 ∂μ + ∫ x, (Y' x).1 ∂lam' = 1 := fun {b' Y' lam'} hJ' => by
    obtain ⟨π₀, π₁, i₀, i₁, p0, p1, hfl⟩ := hJ'.flux
    have h3 := hfl _ ht.contDiffOn htT
    rw [integral_congr_ae (hμK.mono fun x hx => hgt x (hKs hx) (b' x)),
      integral_congr_ae (hJ'.carried.mono fun x hx => hgt x (hKs hx) (Y' x)), integral_congr_ae p0,
      integral_congr_ae p1] at h3
    simpa using h3
  have e1 : ∫ x, (b x).1 ∂μ + ∫ x, (Y x).1 ∂lam ≤ 1 := by
    obtain ⟨π₀, π₁, i₀, i₁, p0, p1, hfl⟩ := hJ.flux
    have h3 := hfl _ ht.contDiffOn htT
    rw [integral_congr_ae (hμK.mono fun x hx => hgt x (hKs hx) (b x)),
      integral_congr_ae (hJ.carried.mono fun x hx => hgt x (hKs hx) (Y x))] at h3
    have h5 : 0 ≤ ∫ x, x 0 ∂π₀ := integral_nonneg_of_ae (p0.mono fun x hx => hx.1)
    have h6 : ∫ x, x 0 ∂π₁ ≤ 1 := by
      have := integral_mono_of_nonneg (μ := π₁) (f := fun x => x 0) (p1.mono fun x hx => hx.1)
        (integrable_const (1 : ℝ)) (p1.mono fun x hx => hx.2)
      simpa using this
    linarith
  have e2 := hone h0
  rw [integral_congr_ae (hb.mono fun x hx => congrArg Prod.fst hx)] at e1
  simp only [integral_zero_measure, add_zero] at e2
  rw [e2] at e1
  have h3 : ∫ x, (Y x).1 ∂lam = 0 :=
    le_antisymm (by linarith) (integral_nonneg_of_ae (hJ.causal_Y.mono fun x hx => hx.fst_nonneg))
  have h4 := (integral_eq_zero_iff_of_nonneg_ae (hJ.causal_Y.mono fun x hx => hx.fst_nonneg) hJ.int_Y.fst).1 h3
  filter_upwards [h4, hJ.causal_Y] with x h5 h6
  have h5 : (Y x).1 = 0 := h5
  have h7 : ‖(Y x).2‖ ≤ 0 := by rw [← h5]; exact h6
  exact Prod.ext h5 (norm_le_zero_iff.1 h7)

end

end EntropicTime.Complement
