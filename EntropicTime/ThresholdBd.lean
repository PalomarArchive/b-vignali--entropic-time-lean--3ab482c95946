module

public import Mathlib
public import EntropicTime.ThresholdMult

/-!
# Bounded functions on a region, and the atoms of the residue
-/

@[expose] public section

open Real Set Filter Topology
open scoped ContDiff

namespace EntropicTime.Threshold

/-- `f` is bounded on the region `R` of the variables `(u, v, s)`. -/
def Bd (R : ℝ → ℝ → ℝ → Prop) (f : ℝ → ℝ → ℝ → ℝ) : Prop := ∃ C, ∀ u v s, R u v s → |f u v s| ≤ C

namespace Bd
variable {R : ℝ → ℝ → ℝ → Prop} {f g : ℝ → ℝ → ℝ → ℝ}

lemma nonneg (hf : Bd R f) : ∃ C, 0 ≤ C ∧ ∀ u v s, R u v s → |f u v s| ≤ C := by
  obtain ⟨C, h⟩ := hf
  exact ⟨max C 0, le_max_right _ _, fun u v s hr => (h u v s hr).trans (le_max_left _ _)⟩
lemma const (c : ℝ) : Bd R (fun _ _ _ => c) := ⟨|c|, fun _ _ _ _ => le_rfl⟩
lemma add (hf : Bd R f) (hg : Bd R g) : Bd R (fun u v s => f u v s + g u v s) := by
  obtain ⟨C, h⟩ := hf; obtain ⟨D, h'⟩ := hg
  exact ⟨C + D, fun u v s hr => (abs_add_le _ _).trans (add_le_add (h u v s hr) (h' u v s hr))⟩
lemma neg (hf : Bd R f) : Bd R (fun u v s => -f u v s) := by
  obtain ⟨C, h⟩ := hf
  exact ⟨C, fun u v s hr => by rw [abs_neg]; exact h u v s hr⟩
lemma sub (hf : Bd R f) (hg : Bd R g) : Bd R (fun u v s => f u v s - g u v s) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma mul (hf : Bd R f) (hg : Bd R g) : Bd R (fun u v s => f u v s * g u v s) := by
  obtain ⟨C, hC, h⟩ := hf.nonneg; obtain ⟨D, -, h'⟩ := hg.nonneg
  exact ⟨C * D, fun u v s hr => by
    rw [abs_mul]; exact mul_le_mul (h u v s hr) (h' u v s hr) (abs_nonneg _) hC⟩
lemma div_const (hf : Bd R f) (c : ℝ) : Bd R (fun u v s => f u v s / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)
lemma congr (hf : Bd R f) (h : ∀ u v s, R u v s → g u v s = f u v s) : Bd R g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun u v s hr => by rw [h u v s hr]; exact hC u v s hr⟩
lemma mono {R' : ℝ → ℝ → ℝ → Prop} (hf : Bd R f) (h : ∀ u v s, R' u v s → R u v s) : Bd R' f := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun u v s hr => hC u v s (h u v s hr)⟩
end Bd

/-- Proves boundedness of a polynomial expression in bounded atoms. -/
macro "bd" : tactic => `(tactic| repeat' first
  | with_reducible assumption | with_reducible exact Bd.const _ | with_reducible apply Bd.add
  | with_reducible apply Bd.sub | with_reducible apply Bd.mul | with_reducible apply Bd.neg
  | with_reducible apply Bd.div_const)

lemma e2_mem {y : ℝ} (hy : 0 ≤ y) : |e2 y| ≤ 1 ∧ |y * e2 y| ≤ 1 ∧ |y * (y * e2 y)| ≤ 1 := by
  have h1 := one_le_sqrt' y
  have h2 : 0 ≤ 1 / (√(1 + y ^ 2) * (1 + y ^ 2)) := by positivity
  have h3 : (1 + y ^ 2) * (1 / (√(1 + y ^ 2) * (1 + y ^ 2))) ≤ 1 := by
    have : (1 + y ^ 2) * (1 / (√(1 + y ^ 2) * (1 + y ^ 2))) = 1 / √(1 + y ^ 2) := by field_simp
    rw [this]; exact (div_le_one (by linarith)).2 h1
  unfold e2
  generalize 1 / (√(1 + y ^ 2) * (1 + y ^ 2)) = X at *
  have h4 : 0 ≤ y ^ 2 * X := by positivity
  have h5 : 0 ≤ y * X := by positivity
  have h6 : y * X ≤ (1 + y ^ 2) * X := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (y - 1)]) h2
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

namespace Prof
variable {k : ℕ} (P : Prof k)

lemma cut_mem {y : ℝ} (hy : 0 ≤ y) {φ : ℝ → ℝ} (h : ∀ y, |φ y| ≤ P.L)
    (h' : ∀ y, P.Λ ≤ y → φ y = 0) :
    |φ y| ≤ P.Λ ^ 2 * P.L ∧ |y * φ y| ≤ P.Λ ^ 2 * P.L ∧ |y * (y * φ y)| ≤ P.Λ ^ 2 * P.L := by
  have hΛ := P.hΛ; have hL := P.hL
  have h0 : 0 ≤ P.Λ ^ 2 * P.L := by positivity
  by_cases hy' : P.Λ ≤ y
  · rw [h' y hy']; simpa using h0
  push Not at hy'
  have h1 := h y
  have h2 := abs_nonneg (φ y)
  have h3 : y ≤ P.Λ ^ 2 := by nlinarith
  have h4 : y * y ≤ P.Λ ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ P.Λ ^ 2 by nlinarith) h2]
  · rw [abs_mul, abs_of_nonneg hy]; exact mul_le_mul h3 h1 h2 (by positivity)
  · rw [← mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul h4 h1 h2 (by positivity)

/-- The region where all amplitudes are active. -/
def Rg (_u v s : ℝ) : Prop := 0 < v ∧ 0 < s ∧ v ≤ 1 / 8 ∧ s ≤ 1 / 8

variable {R : ℝ → ℝ → ℝ → Prop}

/-- The atoms that are bounded everywhere. -/
structure Atoms (P : Prof k) (R : ℝ → ℝ → ℝ → Prop) : Prop where
  A : ∀ i ≤ 2, ∀ j ≤ 2, ∀ l ≤ 2, Bd R (P.A i j l)
  v : Bd R (fun _ v _ => v)
  s : Bd R (fun _ _ s => s)
  p0 : Bd R P.p0
  FU : Bd R P.FU
  b : Bd R (fun _ v s => P.b (P.ta v s))
  b1 : Bd R (fun _ v s => P.b1 (P.ta v s))
  b2 : Bd R (fun _ v s => P.b2 (P.ta v s))
  H : Bd R (fun _ v s => P.H (P.ta v s))
  H1 : Bd R (fun _ v s => P.H1 (P.ta v s))
  a0 : Bd R (fun _ v s => P.β (al v s))
  a1 : Bd R (fun _ v s => P.β1 (al v s))
  a2 : Bd R (fun _ v s => P.β2 (al v s))
  β0 : Bd R (fun u v s => P.β (P.y u v s))
  β1 : Bd R (fun u v s => P.β1 (P.y u v s))
  β2 : Bd R (fun u v s => P.β2 (P.y u v s))
  yβ1 : Bd R (fun u v s => P.y u v s * P.β1 (P.y u v s))
  yβ2 : Bd R (fun u v s => P.y u v s * P.β2 (P.y u v s))
  yyβ1 : Bd R (fun u v s => P.y u v s * (P.y u v s * P.β1 (P.y u v s)))
  yyβ2 : Bd R (fun u v s => P.y u v s * (P.y u v s * P.β2 (P.y u v s)))
  e0 : Bd R (fun u v s => e0 (P.y u v s))
  e1 : Bd R (fun u v s => e1 (P.y u v s))
  w0 : Bd R (fun u v s => w0 (P.y u v s))
  ye1 : Bd R (fun u v s => P.y u v s * Threshold.e1 (P.y u v s))
  e2 : Bd R (fun u v s => e2 (P.y u v s))
  ye2 : Bd R (fun u v s => P.y u v s * Threshold.e2 (P.y u v s))
  yye2 : Bd R (fun u v s => P.y u v s * (P.y u v s * Threshold.e2 (P.y u v s)))

lemma atoms (hR : ∀ u v s, R u v s → Rg u v s) : Atoms P R := by
  have hy : ∀ u v s, R u v s → 0 ≤ P.y u v s := fun u v s h =>
    P.y_nonneg (hR u v s h).1 (hR u v s h).2.1
  have ha : ∀ u v s, R u v s → 0 ≤ al v s := fun u v s h =>
    (al_pos (hR u v s h).1 (hR u v s h).2.1).le
  have c1 := fun (y : ℝ) (hy : 0 ≤ y) => P.cut_mem hy (φ := P.β1) (fun y => (P.hβL y).1)
    (fun y h => (P.hβ_one y h).2.1)
  have c2 := fun (y : ℝ) (hy : 0 ≤ y) => P.cut_mem hy (φ := P.β2) (fun y => (P.hβL y).2)
    (fun y h => (P.hβ_one y h).2.2)
  have c0 : ∀ y, |P.β y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(P.hβ_mem y).1], (P.hβ_mem y).2⟩
  have hw : Bd R (fun u v s => w0 (P.y u v s)) := ⟨1 / 8, fun u v s h => by
    rw [abs_of_nonneg (w0_mem _).1]; exact (w0_mem _).2⟩
  have he : Bd R (fun u v s => e0 (P.y u v s)) := ⟨1 / 8, fun u v s h => by
    rw [abs_of_nonneg (e0_mem (hy u v s h)).1]; exact (e0_mem (hy u v s h)).2.1⟩
  exact {
    A := fun i hi j hj l hl => ⟨_, fun u v s _ => P.A_small hi hj hl u v s⟩
    v := ⟨1 / 8, fun u v s h => by rw [abs_of_pos (hR u v s h).1]; exact (hR u v s h).2.2.1⟩
    s := ⟨1 / 8, fun u v s h => by rw [abs_of_pos (hR u v s h).2.1]; exact (hR u v s h).2.2.2⟩
    p0 := ⟨2, fun u v s _ => by
      have := abs_le.1 (P.p0_mem u v s)
      exact abs_le.2 ⟨by linarith, by linarith⟩⟩
    FU := ⟨2, fun u v s h => by
      have := abs_le.1 (P.FU_mem (u := u) (hR u v s h).1 (hR u v s h).2.1)
      exact abs_le.2 ⟨by linarith, by linarith⟩⟩
    b := ⟨1, fun u v s _ => by
      have := P.hb_mem (P.ta v s)
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩⟩
    b1 := ⟨_, fun u v s _ => (P.hbL _).1⟩
    b2 := ⟨_, fun u v s _ => (P.hbL _).2⟩
    H := ⟨P.L, fun u v s _ => by
      have := P.hHL (P.ta v s)
      have h2 := inv_pos.2 (show 0 < P.L by linarith [P.hL])
      exact abs_le.2 ⟨by linarith [this.1, P.hL], this.2.1⟩⟩
    H1 := ⟨_, fun u v s _ => (P.hHL _).2.2⟩
    a0 := ⟨1, fun u v s _ => c0 _⟩
    a1 := ⟨_, fun u v s h => (c1 _ (ha u v s h)).1⟩
    a2 := ⟨_, fun u v s h => (c2 _ (ha u v s h)).1⟩
    β0 := ⟨1, fun u v s _ => c0 _⟩
    β1 := ⟨_, fun u v s h => (c1 _ (hy u v s h)).1⟩
    β2 := ⟨_, fun u v s h => (c2 _ (hy u v s h)).1⟩
    yβ1 := ⟨_, fun u v s h => (c1 _ (hy u v s h)).2.1⟩
    yβ2 := ⟨_, fun u v s h => (c2 _ (hy u v s h)).2.1⟩
    yyβ1 := ⟨_, fun u v s h => (c1 _ (hy u v s h)).2.2⟩
    yyβ2 := ⟨_, fun u v s h => (c2 _ (hy u v s h)).2.2⟩
    e0 := he
    e1 := ⟨1 / 8, fun u v s h => by
      rw [abs_of_nonneg (e1_mem (hy u v s h)).1]; exact (e1_mem (hy u v s h)).2⟩
    w0 := hw
    ye1 := (he.sub hw).congr fun u v s _ => by rw [w0_eq]; ring
    e2 := ⟨1, fun u v s h => (e2_mem (hy u v s h)).1⟩
    ye2 := ⟨1, fun u v s h => (e2_mem (hy u v s h)).2.1⟩
    yye2 := ⟨1, fun u v s h => (e2_mem (hy u v s h)).2.2⟩ }

/-- The layer functions are bounded. -/
structure Atoms2 (P : Prof k) (R : ℝ → ℝ → ℝ → Prop) : Prop where
  eh : Bd R (fun u v s => P.eh (P.y u v s) (P.p0 u v s) (P.ta v s))
  Eh : Bd R (fun u v s => P.Eh (P.y u v s) (P.p0 u v s) (P.ta v s))
  ehy : Bd R (fun u v s => P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s))
  Ehy : Bd R (fun u v s => P.Ehy (P.y u v s) (P.p0 u v s) (P.ta v s))
  ehyy : Bd R (fun u v s => P.ehyy (P.y u v s) (P.p0 u v s) (P.ta v s))
  yehy : Bd R (fun u v s => P.y u v s * P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s))
  yEhy : Bd R (fun u v s => P.y u v s * P.Ehy (P.y u v s) (P.p0 u v s) (P.ta v s))
  yehyy : Bd R (fun u v s => P.y u v s * P.ehyy (P.y u v s) (P.p0 u v s) (P.ta v s))
  ehd : Bd R P.ehd
  Xx : Bd R P.Xx
  Xd : Bd R P.Xd

lemma atoms2 (h : Atoms P R) : Atoms2 P R := by
  obtain ⟨hA, hv, hs, hp0, hFU, hb, hb1, hb2, hH, hH1, ha0, ha1, ha2, h0, h1, h2, hy1, hy2, hyy1, hyy2,
    he0, he1, hw0, hye1, he2, hye2, hyye2⟩ := h
  have A001 := hA 0 (by norm_num) 0 (by norm_num) 1 (by norm_num)
  have A002 := hA 0 (by norm_num) 0 (by norm_num) 2 (by norm_num)
  have A101 := hA 1 (by norm_num) 0 (by norm_num) 1 (by norm_num)
  have A102 := hA 1 (by norm_num) 0 (by norm_num) 2 (by norm_num)
  have heh : Bd R (fun u v s => P.eh (P.y u v s) (P.p0 u v s) (P.ta v s)) := by
    unfold eh; bd
  have hEh : Bd R (fun u v s => P.Eh (P.y u v s) (P.p0 u v s) (P.ta v s)) := by
    unfold Eh; bd
  have hehy : Bd R (fun u v s => P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s)) := by
    unfold ehy; bd
  have hEhy : Bd R (fun u v s => P.Ehy (P.y u v s) (P.p0 u v s) (P.ta v s)) := by
    unfold Ehy; bd
  have hehyy : Bd R (fun u v s => P.ehyy (P.y u v s) (P.p0 u v s) (P.ta v s)) := by
    unfold ehyy; bd
  have hyehy : Bd R (fun u v s => P.y u v s * P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s)) := by
    have : Bd R (fun u v s => (1 - P.β (P.y u v s)) * (P.y u v s * e1 (P.y u v s)) +
      (P.y u v s * P.β1 (P.y u v s)) * (P.p0 u v s * P.b (P.ta v s) - e0 (P.y u v s))) := by bd
    exact this.congr fun u v s _ => by unfold ehy; ring
  have hyEhy : Bd R (fun u v s => P.y u v s * P.Ehy (P.y u v s) (P.p0 u v s) (P.ta v s)) := by
    have : Bd R (fun u v s => (P.y u v s * P.β1 (P.y u v s)) * (P.p0 u v s * P.b (P.ta v s) -
      w0 (P.y u v s)) - (1 - P.β (P.y u v s)) * (P.y u v s * (P.y u v s * e2 (P.y u v s))) +
      ((P.y u v s * P.β1 (P.y u v s)) + (P.y u v s * (P.y u v s * P.β2 (P.y u v s)))) *
        (e0 (P.y u v s) - P.p0 u v s * P.b (P.ta v s)) +
      (P.y u v s * (P.y u v s * P.β1 (P.y u v s))) * e1 (P.y u v s)) := by bd
    exact this.congr fun u v s _ => by unfold Ehy; ring
  have hyehyy : Bd R (fun u v s => P.y u v s * P.ehyy (P.y u v s) (P.p0 u v s) (P.ta v s)) := by
    have : Bd R (fun u v s => (1 - P.β (P.y u v s)) * (P.y u v s * e2 (P.y u v s)) -
      2 * ((P.y u v s * P.β1 (P.y u v s)) * e1 (P.y u v s)) +
      (P.y u v s * P.β2 (P.y u v s)) * (P.p0 u v s * P.b (P.ta v s) - e0 (P.y u v s))) := by bd
    exact this.congr fun u v s _ => by unfold ehyy; ring
  refine ⟨heh, hEh, hehy, hEhy, hehyy, hyehy, hyEhy, hyehyy, ?_, ?_, ?_⟩
  · have : Bd R (fun u v s => -(P.y u v s * P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s)) +
      P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * (v / 2 * P.A 0 0 1 u v s) +
      P.β (P.y u v s) * (s * P.A 1 0 1 u v s / 8 * P.b (P.ta v s) +
        P.p0 u v s * P.b1 (P.ta v s) / 2)) := by bd
    exact this.congr fun u v s _ => by unfold ehd; ring
  · unfold Xx; bd
  · have : Bd R (fun u v s => -(P.y u v s * P.Ehy (P.y u v s) (P.p0 u v s) (P.ta v s)) +
      P.Ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * (v / 2 * P.A 0 0 1 u v s) +
    (P.β (P.y u v s) - P.y u v s * P.β1 (P.y u v s)) * (s * P.A 1 0 1 u v s / 8 * P.b (P.ta v s) +
      P.p0 u v s * P.b1 (P.ta v s) / 2) +
    (-(P.y u v s * P.ehyy (P.y u v s) (P.p0 u v s) (P.ta v s)) +
      P.ehyy (P.y u v s) (P.p0 u v s) (P.ta v s) * (v / 2 * P.A 0 0 1 u v s) +
      P.β1 (P.y u v s) * (s * P.A 1 0 1 u v s / 8 * P.b (P.ta v s) +
        P.p0 u v s * P.b1 (P.ta v s) / 2)) * (v / 2 * P.A 0 0 1 u v s) +
    P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * (v / 2 * (s * P.A 0 0 2 u v s)) +
    (-(P.y u v s * P.β1 (P.y u v s)) + P.β1 (P.y u v s) * (v / 2 * P.A 0 0 1 u v s)) *
      (P.p0 u v s * P.b1 (P.ta v s) / 2 + P.b (P.ta v s) * (s * P.A 1 0 1 u v s / 8)) +
    P.β (P.y u v s) * (s * P.A 1 0 1 u v s / 8 * P.b1 (P.ta v s) / 2 +
      P.p0 u v s * P.b2 (P.ta v s) / 4 + P.b1 (P.ta v s) / 2 * (s * P.A 1 0 1 u v s / 8) +
      P.b (P.ta v s) * (s * P.A 1 0 1 u v s / 8 + s * s * P.A 1 0 2 u v s / 8))) := by bd
    exact this.congr fun u v s _ => by unfold Xd; ring

end Prof
end EntropicTime.Threshold
