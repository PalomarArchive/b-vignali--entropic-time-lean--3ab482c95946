module

public import Mathlib
public import EntropicTime.JumpLow7

/-!
# The density of Theorem 10.7, complements 1: the derivative of the field is bounded above

Before the time `1/2` and near the null segment, `∂ᵣ v ≤ C`. (`JumpLow4.lean` bounds it below.) So the
spreading of the trajectories between `t` and `1/2` is bounded above.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump.Low

/-- The lower bound that goes with `abs_ineq`. -/
lemma abs_lower {t r s T y a a' b b' σ Ca b₀ C₁ : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hT : 0 ≤ T) (hy : 0 ≤ y) (hy1 : y ≤ 3 / 4 * (1 / r) * (t / (t + r)))
    (ha : 0 ≤ a) (ha1 : a ≤ Ca * r) (hb0 : 0 < b₀) (hb : b₀ ≤ b) (ha' : |a'| ≤ C₁) (hb' : |b'| ≤ C₁)
    (hCa : 0 ≤ Ca) (hσ0 : 0 ≤ σ) :
    -(C₁ / b₀ + (1 + Ca / b₀) * (C₁ / b₀) + Ca / b₀) ≤
      ((T * a' - T * a * y) * (1 + s + T * b) - (1 + T * a) * (-σ + T * b' - T * b * y)) /
        (1 + s + T * b) ^ 2 := by
  have hb1 : 0 < b := hb0.trans_le hb
  have hTb : 0 ≤ T * b := by positivity
  set D := 1 + s + T * b with hD
  have hDp : 0 < D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hC1 : 0 ≤ C₁ := (abs_nonneg _).trans ha'
  have hTD : T / D ≤ 1 / b₀ := by
    rw [div_le_div_iff₀ hDp hb0]
    have : T * b₀ ≤ T * b := mul_le_mul_of_nonneg_left hb hT
    linarith
  have hcb : 0 ≤ Ca / b₀ := by positivity
  have hTaD : T * a / D ≤ Ca / b₀ * r := by
    calc T * a / D ≤ T * (Ca * r) / D := by gcongr
      _ = T / D * (Ca * r) := by ring
      _ ≤ 1 / b₀ * (Ca * r) := by gcongr
      _ = _ := by ring
  have hTaD1 : T * a / D ≤ Ca / b₀ := hTaD.trans (mul_le_of_le_one_right hcb hr1)
  have hnD : (1 + T * a) / D ≤ 1 + Ca / b₀ := by
    rw [add_div]
    have : 1 / D ≤ 1 := by rw [div_le_one hDp]; exact hD1
    linarith
  have e : ((T * a' - T * a * y) * D - (1 + T * a) * (-σ + T * b' - T * b * y)) / D ^ 2 =
      -(T / D * -a') - T * a / D * y - (1 + T * a) / D * (T / D * b') + σ / D ^ 2 +
        T * a * σ / D ^ 2 + y * (T * b / D ^ 2) + (T * a / D) * (T * b / D) * y := by
    field_simp; ring
  have i1 : T / D * -a' ≤ C₁ / b₀ := by
    calc T / D * -a' ≤ T / D * C₁ :=
          mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ha') (by positivity)
      _ ≤ 1 / b₀ * C₁ := mul_le_mul_of_nonneg_right hTD hC1
      _ = _ := by ring
  have i2 : (1 + T * a) / D * (T / D * b') ≤ (1 + Ca / b₀) * (C₁ / b₀) := by
    have h1 : T / D * b' ≤ C₁ / b₀ := by
      calc T / D * b' ≤ T / D * C₁ :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb') (by positivity)
        _ ≤ 1 / b₀ * C₁ := mul_le_mul_of_nonneg_right hTD hC1
        _ = _ := by ring
    calc _ ≤ (1 + T * a) / D * (C₁ / b₀) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hnD (by positivity)
  have hyr : y * r ≤ 1 := by
    have h1 : t / (t + r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc y * r ≤ 3 / 4 * (1 / r) * (t / (t + r)) * r := by gcongr
      _ = 3 / 4 * (t / (t + r)) := by field_simp
      _ ≤ 1 := by linarith
  have i6 : T * a / D * y ≤ Ca / b₀ := by
    calc T * a / D * y ≤ Ca / b₀ * r * y := by gcongr
      _ = Ca / b₀ * (y * r) := by ring
      _ ≤ Ca / b₀ * 1 := by gcongr
      _ = _ := mul_one _
  have j1 : 0 ≤ σ / D ^ 2 := by positivity
  have j2 : 0 ≤ T * a * σ / D ^ 2 := by positivity
  have j3 : 0 ≤ y * (T * b / D ^ 2) := by positivity
  have j4 : 0 ≤ (T * a / D) * (T * b / D) * y := by positivity
  rw [e]
  linarith only [i1, i2, i6, j1, j2, j3, j4]

section
variable {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
include hL hc

/-- **The derivative of the field is bounded above** before the time `1/2`. -/
theorem velR_le_past : ∃ C > 0, ∀ {t r : ℝ}, Near L t r → t ≤ 1 / 2 →
    velR L c (t, r) ≤ C := by
  obtain ⟨Ca, C₁, b₀, hCa, hb₀, H⟩ := coef_bounds hL hc
  refine ⟨|C₁ / b₀ + (1 + Ca / b₀) * (C₁ / b₀) + Ca / b₀| + 1, by positivity,
    fun {t r} h ht2 => ?_⟩
  obtain ⟨hA, hA1, hB, a', b', da, db, ha', hb'⟩ := H h ht2
  have hr := h.r_pos
  have ht := h.t_nonneg
  have hw := h.w_ge hL
  have hX := X_pos h.mem
  have hX1 := X_le h.mem
  have dP : 0 < t + fP L r := dP_pos (z := (t, r)) h.mem
  have hb1 := h.b1_ge hL
  have hb1' := h.b1_le hL
  have hB0 : 0 < cB L c t r := hb₀.trans_le hB
  have hri : 0 < 1 / r := by positivity
  have hs0 : 0 ≤ t * (1 / r - 5 / (L - r)) := mul_nonneg ht (by linarith)
  have dX := hasDerivAt_X_r h.mem
  have ds := hasDerivAt_b1 (L := L) t h.r_ne (h.w_pos hL).ne'
  have hv : (fun x => vel L c (t, x)) =ᶠ[𝓝 r] fun x =>
      -((1 + t * (cA L c t x / (fX L (t, x) * (1 + fX L (t, x))))) /
      (1 + t * (1 / x - 5 / (L - x)) + t * (cB L c t x / (fX L (t, x) * (1 + fX L (t, x)))))) := by
    filter_upwards [Ioo_mem_nhds h.mem.2.1 h.mem.2.2] with x hx
    exact vel_eq hL hc ⟨h.mem.1, hx⟩ ht2
  set X := fX L (t, r) with hXd
  set X' := X * (t / (t + fP L r)) * (1 / r - 5 / (L - r)) / 2 with hX'
  have hY : 0 < X * (1 + X) := by positivity
  have hD : 0 < 1 + t * (1 / r - 5 / (L - r)) + t * (cB L c t r / (X * (1 + X))) := by positivity
  have dY := dX.mul (dX.const_add 1)
  have dn := ((da.div dY hY.ne').const_mul t).const_add 1
  have dD := ds.add ((db.div dY hY.ne').const_mul t)
  have dv := ((dn.div dD hD.ne').neg.congr_of_eventuallyEq hv).unique (hasDerivAt_vel hL hc h.mem)
  have key := abs_lower (t := t) (r := r) (s := t * (1 / r - 5 / (L - r))) (T := t / (X * (1 + X)))
    (y := (X' * (1 + X) + X * X') / (X * (1 + X))) (a := cA L c t r) (a' := a') (b := cB L c t r)
    (b' := b') (σ := t * (1 / r ^ 2 + 5 / (L - r) ^ 2)) (Ca := Ca) (b₀ := b₀) (C₁ := C₁)
    ht hr (by linarith [h.small]) hs0 (by positivity) ?_ ?_ hA hA1 hb₀ hB ha' hb' hCa (by positivity)
  · have e2 : -velR L c (t, r) = ((t / (X * (1 + X)) * a' - t / (X * (1 + X)) * cA L c t r *
        ((X' * (1 + X) + X * X') / (X * (1 + X)))) *
          (1 + t * (1 / r - 5 / (L - r)) + t / (X * (1 + X)) * cB L c t r) -
        (1 + t / (X * (1 + X)) * cA L c t r) * (-(t * (1 / r ^ 2 + 5 / (L - r) ^ 2)) +
          t / (X * (1 + X)) * b' - t / (X * (1 + X)) * cB L c t r *
            ((X' * (1 + X) + X * X') / (X * (1 + X))))) /
        (1 + t * (1 / r - 5 / (L - r)) + t / (X * (1 + X)) * cB L c t r) ^ 2 := by
      rw [← dv, neg_neg]
      have r1 : ∀ k : ℝ, t * (k / (X * (1 + X))) = t / (X * (1 + X)) * k := fun k => by ring
      have r2 : ∀ k k' : ℝ, t * ((k' * (X * (1 + X)) - k * (X' * (1 + X) + X * X')) / (X * (1 + X)) ^ 2) =
          t / (X * (1 + X)) * k' - t / (X * (1 + X)) * k *
            ((X' * (1 + X) + X * X') / (X * (1 + X))) := fun k k' => by
        field_simp
      simp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply, ← hXd]
      simp only [r1, r2]
      congr 1
      ring
    rw [← e2] at key
    have := le_abs_self (C₁ / b₀ + (1 + Ca / b₀) * (C₁ / b₀) + Ca / b₀)
    linarith
  · have p1 : 0 ≤ X' := by
      have : 0 ≤ 1 / r - 5 / (L - r) := by linarith
      positivity
    positivity
  · have e3 : (X' * (1 + X) + X * X') / (X * (1 + X)) =
        t / (t + fP L r) * (1 / r - 5 / (L - r)) * ((1 + 2 * X) / (2 * (1 + X))) := by
      rw [hX']; field_simp; ring
    have e4 : (1 + 2 * X) / (2 * (1 + X)) ≤ 3 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hPr := h.P_ge hL
    have hb0 : 0 ≤ 1 / r - 5 / (L - r) := by linarith
    calc _ = t / (t + fP L r) * (1 / r - 5 / (L - r)) * ((1 + 2 * X) / (2 * (1 + X))) := e3
      _ ≤ t / (t + r) * (1 / r) * (3 / 4) := by gcongr
      _ = _ := by ring

end

end EntropicTime.Jump.Low
