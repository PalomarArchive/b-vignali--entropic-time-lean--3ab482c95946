module

public import Mathlib
public import EntropicTime.Maximal
public import EntropicTime.Sobolev10

/-!
# Sharpness of the Sobolev exponent (Theorem 8.12)

For every `Λ > 1` we build on the flat slab `[0, 1] × ℝ / ℤ` a density `ρ` of contrast at most `Λ`,
whose entropic time `u` (the maximizer of the entropy among all isotone functions) is continuous, in
`W^{1, 1}`, locally Lipschitz away from one point `z`, and satisfies `∫_U |du| ^ p = ∞` for every
neighborhood `U` of `z` and every `p ≥ (√Λ + 1) / (√Λ - 1)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace EntropicTime.Laminate

/-! ### The squares -/

/-- The centers of the squares, in null coordinates. -/
noncomputable def cen (j : ℕ) : Plane := (1 + 1 / 4 * (1 / 4) ^ j, 0)

/-- The radii of the squares. -/
noncomputable def rad (j : ℕ) : ℝ := 1 / 16 * (1 / 4) ^ j

lemma mem_cell {j : ℕ} {x : Plane} : x ∈ closedBall (cen j) (rad j) ↔
    |x.1 - (1 + 1 / 4 * (1 / 4) ^ j)| ≤ rad j ∧ |x.2| ≤ rad j := by
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  simp [cen]

lemma rad_pos (j : ℕ) : 0 < rad j := by unfold rad; positivity

lemma disjoint_cells : Pairwise (Function.onFun Disjoint fun j => closedBall (cen j) (rad j)) := by
  have key : ∀ i j : ℕ, i < j → Disjoint (closedBall (cen i) (rad i)) (closedBall (cen j) (rad j)) := by
    intro i j hij
    refine disjoint_left.2 fun x h1 h2 => ?_
    have h1 := abs_le.1 (mem_cell.1 h1).1
    have h2 := abs_le.1 (mem_cell.1 h2).1
    unfold rad at h1 h2
    have h3 : (1 / 4 : ℝ) ^ j ≤ (1 / 4) ^ (i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    have h4 : (0 : ℝ) < (1 / 4) ^ i := by positivity
    rw [pow_succ] at h3
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

/-- A family of laminates gives a family of patches: on each square `j`, the mean of the functional
`G j` of the gradient is close to its mean for the laminate `ν j`. -/
theorem exists_patches {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {I : Set ℝ} (hq : 1 / 4 ∈ I) {G : ℕ → Mat → E}
    (hG : ∀ j, LocBounded (KSet I) (G j)) {ν : ℕ → Measure Mat}
    (hν : ∀ j, IsLaminate (KSet (interior I)) (KSet I) bg (ν j)) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) :
    ∃ (C : ℕ → Set Mat) (h : ℕ → Plane → Plane), Patches I cen rad (1, 0) C h ∧
      ∀ j, ‖(∫ x in ball (cen j) (rad j), G j (bg + fderiv ℝ (h j) x)) -
        volume.real (ball (cen j) (rad j)) • ∫ Z, G j Z ∂(ν j)‖ ≤
          ε j * volume.real (ball (cen j) (rad j)) := by
  have h1 := fun j => realization (hG j) (hν j) (ε j) (hε j)
  choose C hCS hC L h1 using h1
  choose h hh using fun j => h1 j (ball (cen j) (rad j)) isOpen_ball isBounded_ball
  refine ⟨C, h, ⟨rad_pos, fun j => ?_, disjoint_cells, ?_, fun j x hx => ?_, fun j => ⟨_, (hh j).lip⟩,
    fun j => (hh j).zero, hC, hCS, fun j => (hh j).jac, hq⟩, fun j => (hh j).int⟩
  · have h2 : (1 / 4 : ℝ) ^ j ≤ (1 / 2) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have h3 : (0 : ℝ) < (1 / 4) ^ j := by positivity
    unfold rad; linarith
  · have h2 : Tendsto (fun j : ℕ => (1 / 4 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 := ((h2.const_mul (1 / 4)).const_add 1).prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
    rw [mul_zero, add_zero] at h3
    exact h3
  · obtain ⟨h2, h3⟩ := mem_cell.1 hx
    have h2 := abs_le.1 h2
    have h3 := abs_le.1 h3
    unfold rad at h2 h3
    have h4 : (0 : ℝ) < (1 / 4) ^ j := by positivity
    have h5 : (1 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [bg_apply]
    exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, ⟨by simp only; linarith,
      by simp only; linarith⟩⟩

/-! ### Integrals over the squares -/

/-- The null coordinates of a point of the slab. -/
noncomputable def null (x : Fin (1 + 1) → ℝ) : Plane := nul (coord x)

lemma continuous_null : Continuous null := nul.continuous.comp continuous_coord

lemma map_null : Measure.map null (volume : Measure (Fin (1 + 1) → ℝ)) = (2⁻¹ : ℝ≥0∞) • volume := by
  have h1 : null = nul ∘ coord := rfl
  rw [h1, ← Measure.map_map nul.continuous.measurable continuous_coord.measurable,
    measurePreserving_coord.map_eq]
  have h2 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Plane)
    (f := (nul : Plane →ₗ[ℝ] Plane)) (by
      have := det_nul
      rw [ContinuousLinearMap.det] at this
      rw [this]; norm_num)
  have h3 := det_nul
  rw [ContinuousLinearMap.det] at h3
  rw [h3] at h2
  refine Eq.trans h2 ?_
  congr 1
  rw [abs_inv, abs_neg, abs_two, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

lemma ae_null {p : Plane → Prop} (hp : ∀ᵐ z, p z) : ∀ᵐ x : Fin (1 + 1) → ℝ, p (null x) := by
  have h1 : QuasiMeasurePreserving null volume volume := by
    refine ⟨continuous_null.measurable.aemeasurable, ?_⟩
    rw [map_null]
    exact Measure.smul_absolutelyContinuous
  exact h1.ae hp

lemma setLIntegral_null {f : Plane → ℝ≥0∞} (hf : Measurable f) {S : Set Plane} (hS : MeasurableSet S) :
    ∫⁻ x in null ⁻¹' S, f (null x) = 2⁻¹ * ∫⁻ z in S, f z := by
  rw [← setLIntegral_map hS hf continuous_null.measurable, map_null, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul]

lemma vec_bg_null (x : Fin (1 + 1) → ℝ) : vec (bg (null x)) = x := by
  rw [null, bg_nul, vec_coord]

namespace Patches

variable {I : Set ℝ} {c : ℕ → Plane} {r : ℕ → ℝ} {z₀ : Plane} {C : ℕ → Set Mat}
  {h : ℕ → Plane → Plane} (H : Patches I c r z₀ C h)

include H

/-- The Jacobian on the square `j`. -/
lemma ae_ball (j : ℕ) : ∀ᵐ z ∂(volume.restrict (ball (c j) (r j))),
    DifferentiableAt ℝ (pair₀ h) z ∧ fderiv ℝ (pair₀ h) z = bg + fderiv ℝ (h j) z ∧
      fderiv ℝ (pair₀ h) z ∈ C j := by
  filter_upwards [ae_restrict_of_ae H.ae_jac, ae_restrict_mem measurableSet_ball] with z hz hzj
  rcases hz with ⟨i, hi, h1, h2⟩ | ⟨h1, -⟩
  · have : i = j := by
      by_contra hij
      exact disjoint_left.1 (H.disj hij) (ball_subset_closedBall hi) (ball_subset_closedBall hzj)
    subst this
    exact ⟨h2.differentiableAt, h2.fderiv, by rw [h2.fderiv]; exact h1⟩
  · exact absurd (ball_subset_closedBall hzj) (h1 j)

/-- The squares are eventually contained in every neighborhood of the limit point. -/
lemma eventually_subset {U : Set (Fin (1 + 1) → ℝ)} (hU : U ∈ 𝓝 (vec (bg z₀))) :
    ∀ᶠ j in atTop, null ⁻¹' ball (c j) (r j) ⊆ U := by
  have h1 : (fun z => vec (bg z)) ⁻¹' U ∈ 𝓝 z₀ :=
    (continuous_vec.comp bg.continuous).continuousAt.preimage_mem_nhds hU
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  have h3 : ∀ᶠ j in atTop, dist (c j) z₀ < δ / 2 := H.acc (ball_mem_nhds z₀ (half_pos hδ))
  have h4 : ∀ᶠ j : ℕ in atTop, (1 / 2 : ℝ) ^ j < δ / 2 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (half_pos hδ))
  filter_upwards [h3, h4] with j h3 h4 x hx
  have h5 : dist (null x) (c j) < r j := hx
  have h6 : null x ∈ ball z₀ δ := by
    rw [mem_ball]
    linarith [dist_triangle (null x) (c j) z₀, H.small j]
  have h7 := h2 h6
  rwa [mem_preimage, vec_bg_null] at h7

/-- **Divergence of a gradient integral at the limit point.** If the integral of `g (∂_u s)` over each
square is at least one, for a non-decreasing `g`, then the integral of `g |du|` over every neighborhood
of the limit point is infinite. -/
lemma lintegral_eq_top {g : ℝ → ℝ} (hg : MonotoneOn g (Ici 0)) (hgm : Measurable g)
    (h1 : ∀ᶠ j in atTop, 1 ≤ ∫⁻ z in ball (c j) (r j), ENNReal.ofReal (g (su (bg + fderiv ℝ (h j) z))))
    {U : Set (Fin (1 + 1) → ℝ)} (hU : U ∈ 𝓝 (vec (bg z₀))) :
    ∫⁻ x in U, ENNReal.ofReal (g ‖grad (d := 1) (timeFn h) x‖) = ⊤ := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h1.and (H.eventually_subset hU))
  set T : ℕ → Set (Fin (1 + 1) → ℝ) := fun j => null ⁻¹' ball (c (J + j)) (r (J + j)) with hT
  have hTm : ∀ j, MeasurableSet (T j) := fun j => measurableSet_ball.preimage continuous_null.measurable
  have hTd : Pairwise (Function.onFun Disjoint T) := fun i j hij =>
    Disjoint.preimage _ ((H.disj (by simpa using hij : J + i ≠ J + j)).mono ball_subset_closedBall
      ball_subset_closedBall)
  have hTU : (⋃ j, T j) ⊆ U := iUnion_subset fun j => (hJ (J + j) (by omega)).2
  have hmeas : Measurable fun z => ENNReal.ofReal (g (su (fderiv ℝ (pair₀ h) z))) :=
    (hgm.comp (continuous_su.measurable.comp (measurable_fderiv ℝ (pair₀ h)))).ennreal_ofReal
  have key : ∀ j, (2⁻¹ : ℝ≥0∞) ≤ ∫⁻ x in T j, ENNReal.ofReal (g ‖grad (d := 1) (timeFn h) x‖) := by
    intro j
    have h2 : ∫⁻ x in T j, ENNReal.ofReal (g (su (fderiv ℝ (pair₀ h) (null x)))) ≤
        ∫⁻ x in T j, ENNReal.ofReal (g ‖grad (d := 1) (timeFn h) x‖) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae (ae_null H.ae_mem_KSet), ae_restrict_mem (hTm j)] with x hx hxT
      have h3 := H.inside (J + j) (null x) (ball_subset_closedBall hxT)
      rw [null, bg_nul] at h3
      rw [H.grad_timeFn h3.1 h3.2 hx]
      have h4 := hx.2
      have h5 : su (fderiv ℝ (pair₀ h) (null x)) ≤ ‖covec (fderiv ℝ (pair₀ h) (null x))‖ := by
        refine le_trans ?_ (norm_fst_le _)
        refine le_trans ?_ (le_abs_self _)
        show _ ≤ su _ + sv _
        linarith [h4.2.1]
      exact ENNReal.ofReal_le_ofReal (hg h4.1.le (h4.1.le.trans h5) h5)
    refine le_trans ?_ h2
    rw [setLIntegral_null hmeas measurableSet_ball]
    have h3 := (hJ (J + j) (by omega)).1
    calc (2⁻¹ : ℝ≥0∞) = 2⁻¹ * 1 := (mul_one _).symm
      _ ≤ 2⁻¹ * ∫⁻ z in ball (c (J + j)) (r (J + j)),
            ENNReal.ofReal (g (su (bg + fderiv ℝ (h (J + j)) z))) := by gcongr
      _ = _ := by
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [H.ae_ball (J + j)] with z hz
        rw [hz.2.1]
  refine eq_top_iff.2 ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (2⁻¹ : ℝ≥0∞) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by simp)).symm
    _ ≤ ∑' j, ∫⁻ x in T j, ENNReal.ofReal (g ‖grad (d := 1) (timeFn h) x‖) := tsum_le_tsum key
    _ = ∫⁻ x in ⋃ j, T j, ENNReal.ofReal (g ‖grad (d := 1) (timeFn h) x‖) :=
        (lintegral_iUnion hTm hTd _).symm
    _ ≤ _ := lintegral_mono_set hTU

/-- The time is locally Lipschitz at every interior point of the fundamental domain other than the limit
point. -/
lemma timeFn_locally_lipschitz {x : Fin (1 + 1) → ℝ} (hx1 : x 1 ∈ Ioo (0 : ℝ) 1)
    (hx : x ≠ vec (bg z₀)) : ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L (timeFn h) U := by
  have h1 : null x ≠ z₀ := fun e => hx (by rw [← e, vec_bg_null])
  obtain ⟨L, U, hU, hL⟩ := H.locally_lipschitz h1
  have h2 : ∀ᶠ y : Fin (1 + 1) → ℝ in 𝓝 x, y 1 ∈ Ioo (0 : ℝ) 1 :=
    (continuous_apply 1).continuousAt.eventually (isOpen_Ioo.mem_nhds hx1)
  have h3 : LipschitzWith (1 * ‖nul.comp coordL‖₊) fun x : Fin (1 + 1) → ℝ => (null x) := by
    rw [one_mul]; exact (nul.comp coordL).lipschitzWith
  refine ⟨1 * (L * (1 * ‖nul.comp coordL‖₊)), _, inter_mem h2
    (continuous_null.continuousAt.preimage_mem_nhds hU), ?_⟩
  have h4 := LipschitzWith.prod_fst (α := ℝ) (β := ℝ) |>.comp_lipschitzOnWith
    (hL.comp (h3.lipschitzOnWith (s := {y | y 1 ∈ Ioo (0 : ℝ) 1} ∩ null ⁻¹' U)) fun y hy => hy.2)
  have e : ∀ y ∈ {y : Fin (1 + 1) → ℝ | y 1 ∈ Ioo (0 : ℝ) 1} ∩ null ⁻¹' U,
      timeFn h y = (pair₀ h (null y)).1 := fun y hy => by
    rw [H.timeFn_eq, wrap_eq ⟨hy.1.1.le, hy.1.2⟩, H.homeoT_apply]; rfl
  intro a ha b hb
  rw [e a ha, e b hb]
  exact h4 ha hb

end Patches

/-! ### The theorem -/

/-- The interval of the weights: density between `1 / √Λ` and `√Λ`. -/
noncomputable def band (Λ : ℝ) : Set ℝ := Icc (1 * (1 / 2) * (1 / 2) / √Λ) (1 * (1 / 2) * (1 / 2) * √Λ)

lemma su_rpow_le {x p q : ℝ} (hx : 0 < x) (hpq : p ≤ q) (hp : 0 ≤ p) : x ^ p ≤ 1 + x ^ q := by
  rcases le_total x 1 with h | h
  · have h1 := Real.rpow_le_one hx.le h hp
    have h2 := Real.rpow_nonneg hx.le q
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hpq
    linarith

lemma volume_cell (j : ℕ) : volume (ball (cen j) (rad j)) ≤ 1 ∧
    0 < volume.real (ball (cen j) (rad j)) := by
  constructor
  · calc volume (ball (cen j) (rad j)) = volume (ball (cen j).1 (rad j) ×ˢ ball (cen j).2 (rad j)) := by
          rw [ball_prod_same]
      _ ≤ 1 * 1 := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          have h2 : (0 : ℝ) < (1 / 4) ^ j := by positivity
          have h5 : (1 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          gcongr <;>
          · rw [Real.volume_ball]
            refine ENNReal.ofReal_le_one.2 ?_
            unfold rad; linarith
      _ = 1 := one_mul 1
  · exact ENNReal.toReal_pos (measure_ball_pos volume _ (rad_pos j)).ne' measure_ball_lt_top.ne

/-- From the mean of `s_u ^ p₀` on a square to the lower integral of `s_u ^ p`, `p ≥ p₀`. -/
lemma one_le_lintegral {j : ℕ} {f : Plane → ℝ} {p₀ p V m : ℝ} (hV : V = volume.real (ball (cen j) (rad j)))
    (hp0 : 0 ≤ p₀) (hp : p₀ ≤ p) (hf : ∀ᵐ z ∂(volume.restrict (ball (cen j) (rad j))), 0 < f z)
    (hm : 1 + 2 / V ≤ m)
    (h1 : ‖(∫ z in ball (cen j) (rad j), f z ^ p₀) - V • m‖ ≤ 1 * V) :
    1 ≤ ∫⁻ z in ball (cen j) (rad j), ENNReal.ofReal (f z ^ p) := by
  have hV0 : 0 < V := hV ▸ (volume_cell j).2
  have h2 : 2 ≤ ∫ z in ball (cen j) (rad j), f z ^ p₀ := by
    have h3 := (abs_le.1 h1).1
    rw [smul_eq_mul] at h3
    have h4 := mul_le_mul_of_nonneg_left hm hV0.le
    have h5 : V * (1 + 2 / V) = V + 2 := by field_simp
    linarith
  have h3 : Integrable (fun z => f z ^ p₀) (volume.restrict (ball (cen j) (rad j))) := by
    by_contra hc
    rw [integral_undef hc] at h2; norm_num at h2
  have h4 : ENNReal.ofReal 2 ≤ ∫⁻ z in ball (cen j) (rad j), ENNReal.ofReal (f z ^ p₀) := by
    rw [← ofReal_integral_eq_lintegral_ofReal h3 (hf.mono fun z hz => Real.rpow_nonneg hz.le _)]
    exact ENNReal.ofReal_le_ofReal h2
  have h5 : ∫⁻ z in ball (cen j) (rad j), ENNReal.ofReal (f z ^ p₀) ≤
      1 + ∫⁻ z in ball (cen j) (rad j), ENNReal.ofReal (f z ^ p) := by
    calc _ ≤ ∫⁻ z in ball (cen j) (rad j), (1 + ENNReal.ofReal (f z ^ p)) := by
          refine lintegral_mono_ae (hf.mono fun z hz => ?_)
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hz.le _)]
          exact ENNReal.ofReal_le_ofReal (su_rpow_le hz hp hp0)
      _ = volume (ball (cen j) (rad j)) + ∫⁻ z in ball (cen j) (rad j), ENNReal.ofReal (f z ^ p) := by
          rw [lintegral_add_left measurable_const]; simp
      _ ≤ _ := by gcongr; exact (volume_cell j).1
  have h6 := h4.trans h5
  rw [ENNReal.ofReal_ofNat, ← one_add_one_eq_two] at h6
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h6

/-- The patches for the contrast `Λ`. -/
lemma exists_sharp_patches {Λ : ℝ} (hΛ : 1 < Λ) : ∃ (C : ℕ → Set Mat) (h : ℕ → Plane → Plane),
    Patches (band Λ) cen rad (1, 0) C h ∧ ∀ p, (√Λ + 1) / (√Λ - 1) ≤ p → ∀ j,
      1 ≤ ∫⁻ z in ball (cen j) (rad j), ENNReal.ofReal (su (bg + fderiv ℝ (h j) z) ^ p) := by
  have hs : 1 < √Λ := Real.lt_sqrt_of_sq_lt (by simpa using hΛ)
  set p₀ := (√Λ + 1) / (√Λ - 1) with hp₀
  have hp0 : 0 ≤ p₀ := div_nonneg (by linarith) (by linarith)
  have hq : 1 / 4 ∈ band Λ := by
    constructor
    · rw [div_le_iff₀ (by linarith)]; linarith
    · linarith
  have hint : interior (band Λ) = Ioo (1 * (1 / 2) * (1 / 2) / √Λ) (1 * (1 / 2) * (1 / 2) * √Λ) :=
    interior_Icc
  have hG : ∀ _ : ℕ, LocBounded (KSet (band Λ)) fun Z => su Z ^ p₀ := fun _ => by
    have hc : Continuous fun Z : Mat => su Z ^ p₀ := continuous_su.rpow_const fun _ => Or.inr hp0
    exact ⟨hc.stronglyMeasurable, fun C _ hC => hC.exists_bound_of_continuousOn hc.continuousOn⟩
  choose ν hν hM using fun j : ℕ => exists_laminate_moment hΛ (a := 1 / 2) (b := 1 / 2) (q := 1)
    (by norm_num) (by norm_num) one_pos (1 + 2 / volume.real (ball (cen j) (rad j)))
  have hν' : ∀ j, IsLaminate (KSet (interior (band Λ))) (KSet (band Λ)) bg (ν j) := fun j => by
    rw [hint]; exact hν j
  obtain ⟨C, h, H, hi⟩ := exists_patches hq hG hν' (ε := fun _ => 1) fun _ => one_pos
  refine ⟨C, h, H, fun p hp j => ?_⟩
  refine one_le_lintegral rfl hp0 hp ?_ ?_ (hi j)
  · filter_upwards [H.jac j] with z hz
    exact (H.sub j hz.2).1
  · have h1 : ENNReal.ofReal (∫ Z, su Z ^ p₀ ∂(ν j)) = ∫⁻ Z, ENNReal.ofReal (su Z ^ p₀) ∂(ν j) :=
      ofReal_integral_eq_lintegral_ofReal ((hν j).integrable _)
        ((hν j).ae_mem.mono fun Z hZ => Real.rpow_nonneg hZ.1.le _)
    have h2 := hM j
    rw [← h1] at h2
    have h3 : 0 ≤ ∫ Z, su Z ^ p₀ ∂(ν j) :=
      integral_nonneg_of_ae ((hν j).ae_mem.mono fun Z hZ => Real.rpow_nonneg hZ.1.le _)
    exact (ENNReal.ofReal_le_ofReal_iff h3).1 h2

open Sobolev in
/-- **Sharpness of the Sobolev exponent** (Theorem 8.12), on the flat slab `[0, 1] × ℝ / ℤ`.

Let `Λ > 1` and `p₀ = (√Λ + 1) / (√Λ - 1)`. There are a measurable periodic density `ρ` of integral one,
with `1 / √Λ ≤ ρ ≤ √Λ` at every point (contrast at most `Λ`), a periodic function `u` and an interior
point `z` such that

* `u` maximizes the entropy `∫ F(dσ) ρ dx` among **all** functions `σ` isotone for the causal order with
  values in `[0, 1]`, and it is the only maximizer: equality holds if and only if `σ = u` on the closed
  fundamental domain. So `u` is the entropic time of `ρ`;
* `u` is continuous on the plane, equal to `0` and `1` on the two faces, and locally Lipschitz in the
  interior of the fundamental domain away from `z`;
* `u ∈ W^{1, 1}`: `grad u` is its weak differential, and `∫ |du| ≤ 1`;
* for every neighborhood `U` of `z` and every `p ≥ p₀`, `∫_U |du| ^ p = ∞`.

`|·|` is the norm `max |∂_t u| |∂_x u|`. No hypothesis is made besides `Λ > 1`. The article states this
on the cylinder of height and circumference `1/2`; the slab here has height and circumference `1`, and the
two are exchanged by a dilation, which changes the entropy by a constant. -/
theorem sharp_exponent {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ (ρ u : (Fin (1 + 1) → ℝ) → ℝ) (z : Fin (1 + 1) → ℝ),
      (z 0 ∈ Ioo (0 : ℝ) 1 ∧ z 1 ∈ Ioo (0 : ℝ) 1) ∧
      (Measurable ρ ∧ Periodic ρ ∧ (∀ x, 1 / √Λ ≤ ρ x ∧ ρ x ≤ √Λ) ∧ ∫ x in box 1, ρ x = 1) ∧
      IsMaximizer ρ u ∧
      (∀ σ, IsIsotone (d := 1) σ → entropy (mass ρ) (grad σ) ≤ entropy (mass ρ) (grad u) ∧
        (entropy (mass ρ) (grad σ) = entropy (mass ρ) (grad u) ↔ EqOn σ u (box 1))) ∧
      (Continuous u ∧ (∀ x, x 0 = 0 → u x = 0) ∧ (∀ x, x 0 = 1 → u x = 1) ∧
        ∀ x, x 0 ∈ Ioo (0 : ℝ) 1 → x 1 ∈ Ioo (0 : ℝ) 1 → x ≠ z →
          ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L u U) ∧
      (HasWeakGrad u ∧ ∫⁻ x in box 1, ENNReal.ofReal ‖grad (d := 1) u x‖ ≤ 1) ∧
      ∀ p, (√Λ + 1) / (√Λ - 1) ≤ p → ∀ U ∈ 𝓝 z,
        ∫⁻ x in U, ENNReal.ofReal (‖grad (d := 1) u x‖ ^ p) = ⊤ := by
  have hs : 1 < √Λ := Real.lt_sqrt_of_sq_lt (by simpa using hΛ)
  obtain ⟨C, h, H, hdiv⟩ := exists_sharp_patches hΛ
  have hI : MeasurableSet (band Λ) := measurableSet_Icc
  have hb : ∀ x, 1 / √Λ ≤ density (band Λ) h x ∧ density (band Λ) h x ≤ √Λ := fun x => by
    have h1 := (dens_mem H.quarter h (wrap x)).2
    have h2 : 1 * (1 / 2) * (1 / 2) / √Λ = (1 / √Λ) / 4 := by ring
    exact ⟨by have := h1.1; rw [h2] at this; show _ ≤ dens (band Λ) h (wrap x); linarith,
      by have := h1.2; show dens (band Λ) h (wrap x) ≤ _; linarith⟩
  have hm := measurable_density hI h
  have hpos : ∀ x, 0 < density (band Λ) h x := fun x => (by positivity : 0 < 1 / √Λ).trans_le (hb x).1
  have hlog : IntegrableOn (fun x => density (band Λ) h x * Real.log (density (band Λ) h x))
      (box 1) := by
    refine Measure.integrableOn_of_bounded (M := √Λ * Real.log √Λ) isCompact_box.measure_lt_top.ne
      (hm.mul (Real.measurable_log.comp hm)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hpos x).le]
    refine mul_le_mul (hb x).2 ?_ (norm_nonneg _) (by positivity)
    refine abs_le.2 ⟨?_, Real.log_le_log (hpos x) (hb x).2⟩
    have := Real.log_le_log (by positivity) (hb x).1
    rwa [one_div, Real.log_inv] at this
  have hint : ∫ x in box 1, density (band Λ) h x = 1 := by
    have h1 := H.isProbabilityMeasure.measure_univ
    rw [mass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (hpos x).le) hm.aestronglyMeasurable,
      h1, ENNReal.toReal_one]
  have hmax := fun σ (hσ : IsIsotone (d := 1) σ) => H.maximal hI hlog hσ
  have hM : IsMaximizer (density (band Λ) h) (timeFn h) :=
    ⟨H.isIsotone_timeFn, periodic_of_wrap fun p => (pair₀ h (nul p)).1, fun σ hσ _ => (hmax σ hσ).1⟩
  have hB : HasBounds (density (band Λ) h) (1 / √Λ) √Λ :=
    ⟨by positivity, hm.aemeasurable, ae_of_all _ hb, hint⟩
  have hz : bg (1, 0) = (1 / 2, 1 / 2) := by rw [bg_apply]; norm_num
  refine ⟨density (band Λ) h, timeFn h, vec (bg (1, 0)), ?_, ⟨hm, periodic_of_wrap _, hb, hint⟩, hM,
    hmax, ⟨H.continuous_timeFn, fun x hx => (H.timeFn_face (Or.inl hx)).trans hx,
      fun x hx => (H.timeFn_face (Or.inr hx)).trans hx,
      fun x _ hx hxz => H.timeFn_locally_lipschitz hx hxz⟩,
    ⟨hasWeakGrad hB (isCritical_of_maximizer hB hM), H.lintegral_grad_le⟩, fun p hp U hU => ?_⟩
  · rw [hz]; constructor <;> constructor <;> norm_num [vec]
  · have hp0 : 0 ≤ p := le_trans (div_nonneg (by linarith) (by linarith)) hp
    exact H.lintegral_eq_top (g := fun y => y ^ p)
      (fun a ha b _ hab => Real.rpow_le_rpow ha hab hp0) (by fun_prop)
      (Eventually.of_forall fun j => hdiv p hp j) hU

/-! ### The order of the critical exponent -/

/-- `p` is an admissible exponent for the contrast `Λ`: for every density of contrast at most `Λ` on the
slab `[0, 1] × ℝ / ℤ`, the differential of every maximizer of the entropy is in `L ^ p`. -/
def IsAdmissibleExponent (Λ p : ℝ) : Prop :=
  ∀ (ρ u : (Fin (1 + 1) → ℝ) → ℝ) (m M : ℝ), Sobolev.HasBounds ρ m M → M ≤ Λ * m →
    Sobolev.IsMaximizer ρ u → IntegrableOn (fun x => ‖grad (d := 1) u x‖ ^ p) (box 1)

/-- The critical exponent `p^*(Λ)`: the supremum of the admissible exponents.
The integrability is asked on the whole slab, up to the faces, whereas the article uses the local spaces
`W^{1,p}_loc`. The singularities of the examples are interior points, so the upper bounds hold for the local
exponent too. -/
noncomputable def criticalExponent (Λ : ℝ) : ℝ := sSup {p | 1 ≤ p ∧ IsAdmissibleExponent Λ p}

/-- No exponent `p ≥ (√Λ + 1) / (√Λ - 1)` is admissible. -/
theorem not_admissible {Λ p : ℝ} (hΛ : 1 < Λ) (hp : (√Λ + 1) / (√Λ - 1) ≤ p) :
    ¬ IsAdmissibleExponent Λ p := by
  intro hc
  have hs : 1 < √Λ := Real.lt_sqrt_of_sq_lt (by simpa using hΛ)
  obtain ⟨ρ, u, z, hz, ⟨hm, -, hb, hi⟩, hM, -, -, -, hd⟩ := sharp_exponent hΛ
  have h1 := hc ρ u (1 / √Λ) √Λ ⟨by positivity, hm.aemeasurable, ae_of_all _ hb, hi⟩ (by
    rw [mul_one_div, Real.div_sqrt]) hM
  have hU : box 1 ∈ 𝓝 z := by
    have : IsOpen (coord ⁻¹' Sq) := (isOpen_Ioo.prod isOpen_Ioo).preimage continuous_coord
    refine mem_of_superset (this.mem_nhds hz) fun y hy => ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    · exact hy.1.1.le
    · exact hy.2.1.le
    · exact hy.1.2.le
    · exact hy.2.2.le
  have h2 := h1.2
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _),
    hd p hp _ hU] at h2
  exact lt_irrefl _ h2

/-- The exponent `1 + 1 / (3 √Λ)` is admissible (Theorem 8.2, from `Sobolev7.lean`). -/
theorem admissible {Λ : ℝ} (hΛ : 1 < Λ) : IsAdmissibleExponent Λ (1 + 1 / (3 * √Λ)) := by
  intro ρ u m M hb hΛ' hu
  have hm := hb.pos
  have hM : 0 < M := hm.trans_le hb.le
  have h0 : 0 < 1 / (3 * √Λ) := by positivity
  have h1 : 1 / (3 * √Λ) ≤ 1 / (3 * √(M / m)) := by
    have : M / m ≤ Λ := (div_le_iff₀ hm).2 hΛ'
    have h2 : 0 < M / m := by positivity
    gcongr
  obtain ⟨h2, h3, -⟩ := Sobolev.sobolev_maximizer hb hu h0 h1
  refine h3.congr ?_
  filter_upwards [h2] with x hx
  have h4 : 0 ≤ (grad u x).1 := (norm_nonneg _).trans hx.2.le
  rw [Prod.norm_def, max_eq_left, Real.norm_of_nonneg h4]
  rw [Real.norm_of_nonneg h4]; exact hx.2.le

/-- **The order of the sharp exponent** (Corollary 8.13, with the simpler lower bound
`1 + 1 / (3 √Λ)`): `1 + 1 / (3 √Λ) ≤ p^*(Λ) ≤ (√Λ + 1) / (√Λ - 1) = 1 + 2 / (√Λ - 1)`. If the
upper bound is an equality, the supremum is not attained, by `not_admissible`. -/
theorem criticalExponent_bounds {Λ : ℝ} (hΛ : 1 < Λ) :
    1 + 1 / (3 * √Λ) ≤ criticalExponent Λ ∧ criticalExponent Λ ≤ 1 + 2 / (√Λ - 1) := by
  have hs : 1 < √Λ := Real.lt_sqrt_of_sq_lt (by simpa using hΛ)
  have e : (√Λ + 1) / (√Λ - 1) = 1 + 2 / (√Λ - 1) := by
    have : √Λ - 1 ≠ 0 := by linarith
    field_simp; ring
  have h1 : ∀ p ∈ {p | 1 ≤ p ∧ IsAdmissibleExponent Λ p}, p ≤ 1 + 2 / (√Λ - 1) := fun p hp => by
    by_contra hc
    exact not_admissible hΛ (e.trans_le (not_le.1 hc).le) hp.2
  have h2 : 1 + 1 / (3 * √Λ) ∈ {p | 1 ≤ p ∧ IsAdmissibleExponent Λ p} :=
    ⟨by have : 0 < 1 / (3 * √Λ) := by positivity
        linarith, admissible hΛ⟩
  exact ⟨le_csSup ⟨_, h1⟩ h2, csSup_le ⟨_, h2⟩ h1⟩

end EntropicTime.Laminate
