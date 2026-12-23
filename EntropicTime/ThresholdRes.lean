module

public import Mathlib
public import EntropicTime.ThresholdBd

/-!
# The residue is controlled by the monotone function
-/

@[expose] public section

open Real Set Filter Topology
open scoped ContDiff

namespace EntropicTime.Threshold
namespace Prof
variable {k : ℕ} (P : Prof k) {R : ℝ → ℝ → ℝ → Prop} {u v s : ℝ}

/-- The part of the residue that is a multiple of `s`. -/
noncomputable def Bs (u v s : ℝ) : ℝ := P.A 1 1 0 u v s / 2 -
  (P.A 0 0 1 u v s + s * P.A 0 0 2 u v s) / 2 - ((k : ℝ) / 2 - 1) * P.A 0 0 1 u v s / 2

lemma Bs_bd : Bd (fun _ _ s => 0 < s) P.Bs := by
  have hA : ∀ i ≤ 2, ∀ j ≤ 2, ∀ l ≤ 2, Bd (fun _ _ s => 0 < s) (P.A i j l) :=
    fun i hi j hj l hl => ⟨_, fun u v s _ => P.A_small hi hj hl u v s⟩
  have h1 := hA 1 (by norm_num) 1 (by norm_num) 0 (by norm_num)
  have h2 := hA 0 (by norm_num) 0 (by norm_num) 1 (by norm_num)
  have h3 : Bd (fun _ _ s => 0 < s) (fun u v s => s * P.A 0 0 2 u v s) := ⟨1, fun u v s hs => by
    show |s * P.A 0 0 2 u v s| ≤ 1
    by_cases h : 1 / 8 ≤ |s|
    · rw [P.A_zero_s h]; simp
    · push Not at h
      rw [abs_mul]
      have := P.A_small (i := 0) (j := 0) (l := 2) (by norm_num) (by norm_num) (by norm_num) u v s
      nlinarith [abs_nonneg s, abs_nonneg (P.A 0 0 2 u v s)]⟩
  unfold Bs; bd

/-- Region `α ≥ Λ`, outside the cone. -/
lemma Er_out (hv : 0 < v) (hs : 0 < s) (h : P.Λ ≤ al v s) : P.Er u v s = s * P.Bs u v s := by
  obtain ⟨h0, h1, h2⟩ := P.hβ_one _ h
  rw [P.Er_eq hv hs, P.tr_g hv hs]
  simp [Mu2, Pp_eq, Pd, h0, h1, h2, Bs]

/-- Outside of the support of the amplitude. -/
lemma Er_zero (hv : 0 < v) (hs : 0 < s) (h : 1 / 8 ≤ v ∨ 1 / 8 ≤ s) : P.Er u v s = 0 := by
  have hA : ∀ i j l, P.A i j l u v s = 0 := fun i j l => by
    rcases h with h | h
    · exact P.A_zero_v (h.trans (le_abs_self v))
    · exact P.A_zero_s (h.trans (le_abs_self s))
  obtain ⟨h0, h1, h2⟩ := P.hβ_zero 0 (by simp)
  have hy : P.y u v s = 0 := by simp [y, hA]
  have e0' : e0 0 = 0 := by simp [e0]
  have w0' : w0 0 = 0 := by simp [w0]
  rw [P.Er_eq hv hs, P.tr_g hv hs]
  simp [Mu2, Pp_eq, Pd, Xx, Xd, ehd, Ehy, ehyy, Eh, eh, ehy, XC, In, C0, hA, hy, h0, h1, h2, e0', w0',
    hs.ne']

/-- Region where `α` or `y` is of order one. -/
def Rmid (P : Prof k) (u v s : ℝ) : Prop := Rg u v s ∧ al v s ≤ P.Λ ∧
  (1 ≤ al v s ∨ (1 ≤ P.y u v s ∧ P.y u v s ≤ P.Λ))

/-- `1 / (α + 4 y²)`. -/
noncomputable def r0 (u v s : ℝ) : ℝ := 1 / (al v s + 4 * P.y u v s ^ 2)
noncomputable def Dd (u v s : ℝ) : ℝ := v * P.A 0 0 1 u v s / 16 - P.Pp u v s
noncomputable def Nn (u v s : ℝ) : ℝ := al v s / 2 + al v s / 2 * P.A 0 1 0 u v s / 8 + P.Mm u v s

lemma FD_S (hv : 0 < v) : P.FD u v s = S v s * P.Dd u v s := by
  have e3 := S_mul_v (s := s) hv
  unfold FD Dd
  linear_combination (-P.A 0 0 1 u v s / 16) * e3
lemma FN_S (hv : 0 < v) (hs : 0 < s) : P.FN u v s = S v s * P.Nn u v s := by
  have e2 := al_mul_S hv hs
  unfold FN Nn
  linear_combination (-(1 / 2) - P.A 0 1 0 u v s / 16) * e2

/-- The quotient of `tr gg` by `α S`. -/
noncomputable def Qg (u v s : ℝ) : ℝ :=
  P.β1 (al v s) * (1 - P.In u v s) * (2 * (P.FU u v s + 2 * P.Dd u v s)) + (1 - P.β (al v s)) *
    ((P.H (P.ta v s) - P.r0 u v s) * (P.β1 (P.y u v s) * (P.Nn u v s * P.A 1 0 0 u v s +
        P.FU u v s * (al v s / 2 * P.A 0 1 0 u v s) - 4 * P.Dd u v s * (v / 2 * P.A 0 0 1 u v s)) +
        (P.y u v s * P.β1 (P.y u v s)) * (P.FU u v s + 4 * P.Dd u v s)) +
      (1 - P.β (P.y u v s)) * (-4 * P.r0 u v s * (2 * (P.y u v s * P.r0 u v s) * P.Nn u v s *
        P.A 1 0 0 u v s + al v s * (P.y u v s * P.r0 u v s) * P.FU u v s * P.A 0 1 0 u v s +
        4 * P.Dd u v s * ((P.y u v s * (P.y u v s * P.r0 u v s)) - al v s * (P.y u v s * P.r0 u v s) *
          S v s / 2 * P.A 0 0 1 u v s))) +
      P.β (P.y u v s) * (P.H (P.ta v s) * (2 * (P.FU u v s + 2 * P.Dd u v s)) +
        P.H1 (P.ta v s) * (-P.V * P.FU u v s - 2 * P.Dd u v s)))

lemma C0_eq (hv : 0 < v) (hs : 0 < s) : P.C0 u v s = al v s * P.r0 u v s := by
  unfold C0 r0; rw [P.core_eq hv hs]; ring

lemma XC_eq (hv : 0 < v) (hs : 0 < s) : P.XC u v s = al v s * S v s *
    (-4 * P.r0 u v s * (2 * (P.y u v s * P.r0 u v s) * P.Nn u v s *
        P.A 1 0 0 u v s + al v s * (P.y u v s * P.r0 u v s) * P.FU u v s * P.A 0 1 0 u v s +
        4 * P.Dd u v s * ((P.y u v s * (P.y u v s * P.r0 u v s)) - al v s * (P.y u v s * P.r0 u v s) *
          S v s / 2 * P.A 0 0 1 u v s))) := by
  have e1 := P.y_mul_S (u := u) hv hs
  have e2 := al_mul_S hv hs
  have e3 := S_mul_v (s := s) hv
  have hS := (S_pos hv hs)
  have ha := al_pos hv hs
  have e4 : v = al v s * S v s / 2 := by rw [e2]; ring
  have e5 : s = S v s * (al v s * S v s / 2) / 2 := by rw [← e4, e3]; ring
  unfold XC r0
  rw [P.FN_S hv hs, P.FD_S hv, ← e1]
  generalize P.Nn u v s = N
  generalize P.Dd u v s = D
  generalize P.y u v s = y
  generalize P.FU u v s = U
  generalize P.A 1 0 0 u v s = X1
  generalize P.A 0 1 0 u v s = X2
  generalize P.A 0 0 1 u v s = X3
  generalize al v s = a at *
  generalize S v s = S at *
  have h1 : a + 4 * y ^ 2 ≠ 0 := by positivity
  have h2 : S ^ 2 * (a + 4 * y ^ 2) ≠ 0 := by positivity
  subst e5; subst e4
  have h3 : S * (a * S / 2) / 2 + (y * S) ^ 2 = S ^ 2 * (a + 4 * y ^ 2) / 4 := by ring
  rw [h3]
  field_simp
  ring

lemma tr_g_mid (hv : 0 < v) (hs : 0 < s) : P.tr (P.gu u v s) (P.gv u v s) (P.gs u v s) u v s =
    al v s * S v s * P.Qg u v s := by
  have e2 := al_mul_S hv hs
  rw [P.tr_g hv hs, P.XC_eq hv hs, P.C0_eq hv hs]
  unfold Gy Ga Qg
  rw [P.FN_S hv hs, P.FD_S hv, ← P.y_mul_S (u := u) hv hs]
  have e4 : v * P.A 0 1 0 u v s = al v s * S v s / 2 * P.A 0 1 0 u v s := by rw [e2]; ring
  rw [e4]
  ring

/-- The quotient of `Mu2` by `S`. -/
noncomputable def Qm (u v s : ℝ) : ℝ :=
  (1 - P.β (al v s)) * (P.Ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * P.A 1 0 0 u v s +
    S v s * (P.β (P.y u v s) - P.y u v s * P.β1 (P.y u v s)) *
      (P.A 2 0 0 u v s / 8 * P.b (P.ta v s)) -
    al v s / 2 * ((P.ehyy (P.y u v s) (P.p0 u v s) (P.ta v s) * P.A 1 0 0 u v s +
      S v s * P.β1 (P.y u v s) * (P.A 2 0 0 u v s / 8 * P.b (P.ta v s))) * P.A 0 1 0 u v s) -
    v * (P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * P.A 1 1 0 u v s) +
    P.β1 (P.y u v s) * (P.A 1 0 0 u v s *
      (P.V * P.p0 u v s * P.b1 (P.ta v s) - P.b (P.ta v s) * (v * P.A 1 1 0 u v s / 8))) +
    S v s * P.β (P.y u v s) * (P.V * (P.A 2 0 0 u v s / 8) * P.b1 (P.ta v s) -
      P.b (P.ta v s) * (v * P.A 2 1 0 u v s / 8))) +
  (al v s / 2 * (4 * P.β1 (al v s) * (P.ehy (P.y u v s) (P.p0 u v s) (P.ta v s) * P.A 1 0 0 u v s)) +
    S v s * P.β (P.y u v s) * (2 * (al v s * P.β1 (al v s)) *
      (P.A 2 0 0 u v s / 8 * P.b (P.ta v s))))

lemma Mu2_mid (hv : 0 < v) (hs : 0 < s) : P.Mu2 u v s = S v s * P.Qm u v s := by
  have e2 := al_mul_S hv hs
  have e3 := S_mul_v (s := s) hv
  have e5 : ∀ x, s * (2 * x) = S v s * v * x := fun x => by rw [e3]; ring
  have e4 : ∀ x, v * ((x : ℝ) * P.A 0 1 0 u v s) = al v s * S v s / 2 * (x * P.A 0 1 0 u v s) :=
    fun x => by rw [e2]; ring
  have e6 : ∀ x, v * (4 * P.β1 (al v s) * x) = al v s * S v s / 2 * (4 * P.β1 (al v s) * x) :=
    fun x => by rw [e2]; ring
  unfold Mu2 Qm
  rw [e5, e4, e6]
  ring

lemma Er_mid (hv : 0 < v) (hs : 0 < s) : P.Er u v s = s * P.Bs u v s + S v s * (2 * P.Qm u v s +
    4 * P.Pd u v s + 2 * k * P.Pp u v s + al v s / P.gg u v s * P.Qg u v s) := by
  rw [P.Er_eq hv hs, P.tr_g_mid hv hs, P.Mu2_mid hv hs]
  unfold Bs; ring

lemma mid_S (h : P.Rmid u v s) : S v s ≤ 1 ∧
    S v s ≤ 2 * ((if al v s ≤ P.Λ then v else 0) +
      if al v s ≤ 1 ∧ P.y u v s ≤ P.Λ then P.A 0 0 0 u v s else 0) := by
  obtain ⟨⟨hv, hs, hv8, hs8⟩, ha, h⟩ := h
  have hS := S_pos hv hs
  have e2 := al_mul_S hv hs
  have e1 := P.y_mul_S (u := u) hv hs
  have hA := P.A_nonneg u v s
  have hA1 := (abs_le.1 (P.A_small (i := 0) (j := 0) (l := 0) (by norm_num) (by norm_num) (by norm_num)
    u v s)).2
  rw [ite_eq_left ha]
  by_cases h1 : 1 ≤ al v s
  · have : S v s ≤ 2 * v := by nlinarith
    refine ⟨by linarith, ?_⟩
    split_ifs <;> linarith
  · have h2 := h.resolve_left h1
    push Not at h1
    rw [ite_eq_left ⟨h1.le, h2.2⟩]
    have : S v s ≤ P.A 0 0 0 u v s := by nlinarith [h2.1]
    constructor <;> linarith

lemma mid_bd : Bd P.Rmid (fun u v s => 2 * P.Qm u v s +
    4 * P.Pd u v s + 2 * k * P.Pp u v s + al v s / P.gg u v s * P.Qg u v s) := by
  have hΛ := P.hΛ; have hcg := P.cg_pos
  have h := P.atoms (R := P.Rmid) fun u v s h => h.1
  have h' := P.atoms2 h
  obtain ⟨hA, hv, hs, hp0, hFU, hb, hb1, hb2, hH, hH1, ha0, ha1, ha2, h0, h1, h2, hy1, hy2, hyy1, hyy2,
    he0, he1, hw0, hye1, he2, hye2, hyye2⟩ := h
  obtain ⟨heh, hEh, hehy, hEhy, hehyy, hyehy, hyEhy, hyehyy, hehd, hXx, hXd⟩ := h'
  have hS : Bd P.Rmid (fun _ v s => S v s) := ⟨1, fun u v s h => by
    rw [abs_of_pos (S_pos h.1.1 h.1.2.1)]; exact (P.mid_S h).1⟩
  have hal : Bd P.Rmid (fun _ v s => al v s) := ⟨P.Λ, fun u v s h => by
    rw [abs_of_pos (al_pos h.1.1 h.1.2.1)]; exact h.2.1⟩
  have A010 := hA 0 (by norm_num) 1 (by norm_num) 0 (by norm_num)
  have A001 := hA 0 (by norm_num) 0 (by norm_num) 1 (by norm_num)
  have A100 := hA 1 (by norm_num) 0 (by norm_num) 0 (by norm_num)
  have A110 := hA 1 (by norm_num) 1 (by norm_num) 0 (by norm_num)
  have A200 := hA 2 (by norm_num) 0 (by norm_num) 0 (by norm_num)
  have A210 := hA 2 (by norm_num) 1 (by norm_num) 0 (by norm_num)
  have hrr : ∀ u v s, P.Rmid u v s → 0 ≤ P.y u v s ∧ 0 ≤ P.r0 u v s ∧ P.r0 u v s ≤ 1 ∧
      P.y u v s * P.r0 u v s ≤ 1 ∧ P.y u v s * (P.y u v s * P.r0 u v s) ≤ 1 := by
    intro u v s h
    have hy := P.y_nonneg (u := u) h.1.1 h.1.2.1
    have ha := al_pos h.1.1 h.1.2.1
    have h1 : 1 ≤ al v s + 4 * P.y u v s ^ 2 := by
      rcases h.2.2 with h | ⟨h, -⟩ <;> nlinarith
    unfold r0
    rw [← mul_assoc, mul_one_div, mul_one_div]
    refine ⟨hy, by positivity, (div_le_one (by positivity)).2 h1, (div_le_one (by positivity)).2 ?_,
      (div_le_one (by positivity)).2 (by nlinarith)⟩
    nlinarith [sq_nonneg (2 * P.y u v s - 1)]
  have hr0 : Bd P.Rmid P.r0 := ⟨1, fun u v s h => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hrr u v s h; rwa [abs_of_nonneg a2]⟩
  have hr1 : Bd P.Rmid (fun u v s => P.y u v s * P.r0 u v s) := ⟨1, fun u v s h => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hrr u v s h; rwa [abs_of_nonneg (by positivity)]⟩
  have hr2 : Bd P.Rmid (fun u v s => P.y u v s * (P.y u v s * P.r0 u v s)) := ⟨1, fun u v s h => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hrr u v s h; rwa [abs_of_nonneg (by positivity)]⟩
  have hg : Bd P.Rmid (fun u v s => al v s / P.gg u v s) := ⟨5 * P.Λ / P.cg, fun u v s h => by
    obtain ⟨g1, g2, g3⟩ := P.gg_lower (u := u) h.1.1 h.1.2.1
    have ha := al_pos h.1.1 h.1.2.1
    rw [abs_of_pos (by positivity), div_le_div_iff₀ g1 hcg]
    rcases h.2.2 with h' | h'
    · have a1 := g3 h'
      have a2 : al v s * P.cg ≤ P.Λ * P.cg := mul_le_mul_of_nonneg_right h.2.1 hcg.le
      have a3 : P.Λ * (P.cg / 5) ≤ P.Λ * P.gg u v s := mul_le_mul_of_nonneg_left a1 (by linarith)
      linarith
    · have a1 := g2 h'.1 h.2.1
      rw [div_le_iff₀ (by linarith)] at a1
      have : 0 ≤ P.gg u v s * P.Λ := by positivity
      linarith⟩
  have hPp : Bd P.Rmid P.Pp := by
    have : Bd P.Rmid (fun u v s => (1 - P.β (al v s)) * P.Xx u v s +
      al v s * P.β1 (al v s) * P.eh (P.y u v s) (P.p0 u v s) (P.ta v s)) := by bd
    exact this
  have hPd : Bd P.Rmid P.Pd := by
    have : Bd P.Rmid (fun u v s => al v s * P.β1 (al v s) * P.Xx u v s + (1 - P.β (al v s)) * P.Xd u v s -
      (al v s * P.β1 (al v s) + al v s * al v s * P.β2 (al v s)) *
      P.eh (P.y u v s) (P.p0 u v s) (P.ta v s) + al v s * P.β1 (al v s) * P.ehd u v s) := by bd
    exact this.congr fun u v s _ => by unfold Pd; ring
  have hMm : Bd P.Rmid P.Mm := by unfold Mm; bd
  have hDd : Bd P.Rmid P.Dd := by unfold Dd; bd
  have hNn : Bd P.Rmid P.Nn := by unfold Nn; bd
  have hIn : Bd P.Rmid P.In := by
    have : Bd P.Rmid (fun u v s => (1 - P.β (P.y u v s)) * (al v s * P.r0 u v s) +
      P.β (P.y u v s) * (al v s * P.H (P.ta v s))) := by bd
    exact this.congr fun u v s h => by unfold In; rw [P.C0_eq h.1.1 h.1.2.1]
  have hQm : Bd P.Rmid P.Qm := by unfold Qm; bd
  have hQg : Bd P.Rmid P.Qg := by unfold Qg; bd
  bd

/-- The oscillating tail. -/
def Rtail (P : Prof k) (u v s : ℝ) : Prop := Rg u v s ∧ al v s ≤ 1 ∧ P.Λ ≤ P.y u v s

noncomputable def t1 (u v s : ℝ) : ℝ := 4 * S v s * (P.A 1 0 1 u v s / 8 * P.b (P.ta v s) +
    P.A 1 0 1 u v s / 8 * P.b1 (P.ta v s) + P.b (P.ta v s) * (P.A 1 0 1 u v s / 8 +
      s * P.A 1 0 2 u v s / 8)) + 2 * k * (S v s * P.b (P.ta v s) * P.A 1 0 1 u v s / 8) +
  (4 - 2 * (P.H1 (P.ta v s) / P.H (P.ta v s))) * (P.A 0 0 1 u v s / 8 -
    S v s * P.b (P.ta v s) * P.A 1 0 1 u v s / 8)
noncomputable def t2 (u v s : ℝ) : ℝ := 2 * (P.A 2 0 0 u v s / 8 * P.b (P.ta v s) +
    P.V * (P.A 2 0 0 u v s / 8) * P.b1 (P.ta v s) - P.b (P.ta v s) * (v * P.A 2 1 0 u v s / 8)) -
  2 * P.b (P.ta v s) * P.A 2 0 0 u v s / 8 +
  P.H1 (P.ta v s) / P.H (P.ta v s) * P.V * P.b (P.ta v s) * P.A 2 0 0 u v s / 8

lemma H_pos (t : ℝ) : 0 < P.H t := lt_of_lt_of_le (inv_pos.2 (by linarith [P.hL])) (P.hHL t).1

/-- In the tail the main term vanishes: this is the balance equation of Lemma 11.8. -/
lemma Er_tail (hv : 0 < v) (hs : 0 < s) (ha : al v s ≤ 1) (hy : P.Λ ≤ P.y u v s) :
    P.Er u v s = s * (P.Bs u v s + P.t1 u v s) + S v s ^ 2 * P.t2 u v s := by
  obtain ⟨a0, a1, a2⟩ := P.hβ_zero _ (abs_le.2 ⟨by linarith [al_pos hv hs], ha⟩)
  obtain ⟨b0, b1', b2'⟩ := P.hβ_one _ hy
  have hH := P.H_pos (P.ta v s)
  have hode := P.hode (P.ta v s)
  have hal := al_pos hv hs
  have hode' : P.b2 (P.ta v s) + k * P.b1 (P.ta v s) + (2 * k - 4) * P.b (P.ta v s) + 2 +
    (2 * P.b (P.ta v s) + P.b1 (P.ta v s) - P.V) * (P.H1 (P.ta v s) / P.H (P.ta v s)) = 0 := by
    field_simp; linarith
  have hg : P.tr (P.gu u v s) (P.gv u v s) (P.gs u v s) u v s / P.gg u v s = 2 * P.Ga u v s +
      P.H1 (P.ta v s) / P.H (P.ta v s) * (-P.V * (S v s * P.FU u v s) - 2 * P.FD u v s) := by
    rw [P.tr_g hv hs]
    simp only [gg, a0, a1, b0, b1', sub_self, sub_zero, zero_mul, one_mul, zero_add]
    field_simp
  rw [P.Er_eq hv hs, hg]
  simp only [Ga, FU, FD, Mu2, Pp_eq, Pd, Xx, Xd, ehd, Ehy, ehyy, Eh, eh, ehy, a0, a1, a2, b0, b1', b2',
    t1, t2, Bs, sub_self, sub_zero, zero_mul, mul_zero, one_mul, zero_add, add_zero]
  generalize P.H1 (P.ta v s) / P.H (P.ta v s) = h at *
  linear_combination (S v s * P.p0 u v s) * hode'

lemma tail_S (h : P.Rtail u v s) : S v s ≤ 1 ∧ S v s ^ 2 ≤ 40 * (S v s * P.FN u v s) := by
  obtain ⟨⟨hv, hs, hv8, hs8⟩, ha, h⟩ := h
  have hΛ := P.hΛ
  have hS := S_pos hv hs
  have e1 := P.y_mul_S (u := u) hv hs
  have hA1 := (abs_le.1 (P.A_small (i := 0) (j := 0) (l := 0) (by norm_num) (by norm_num) (by norm_num)
    u v s)).2
  have hy0 := P.y_nonneg (u := u) hv hs
  have hT : 1 / 40 ≤ P.T u v s := by
    rw [P.T_of_al_le hv hs ha]
    exact (P.layer (t := P.ta v s) hy0 (P.p0_mem u v s)).2.2.2.2.2 (by linarith)
  obtain ⟨-, -, -, -, -, g3, -⟩ := P.cone (u := u) hv hs
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (S v s)]

lemma tail_bd : Bd P.Rtail (fun u v s => P.Bs u v s + P.t1 u v s) ∧ Bd P.Rtail P.t2 := by
  obtain ⟨hA, hv, hs, hp0, hFU, hb, hb1, hb2, hH, hH1, ha0, ha1, ha2, h0, h1, h2, hy1, hy2, hyy1, hyy2,
    he0, he1, hw0, hye1, he2, hye2, hyye2⟩ := P.atoms (R := P.Rtail) fun u v s h => h.1
  have hS : Bd P.Rtail (fun _ v s => S v s) := ⟨1, fun u v s h => by
    rw [abs_of_pos (S_pos h.1.1 h.1.2.1)]; exact (P.tail_S h).1⟩
  have A001 := hA 0 (by norm_num) 0 (by norm_num) 1 (by norm_num)
  have A101 := hA 1 (by norm_num) 0 (by norm_num) 1 (by norm_num)
  have A102 := hA 1 (by norm_num) 0 (by norm_num) 2 (by norm_num)
  have A200 := hA 2 (by norm_num) 0 (by norm_num) 0 (by norm_num)
  have A210 := hA 2 (by norm_num) 1 (by norm_num) 0 (by norm_num)
  have hBs : Bd P.Rtail P.Bs := P.Bs_bd.mono fun u v s h => h.1.2.1
  have hHH : Bd P.Rtail (fun _ v s => P.H1 (P.ta v s) / P.H (P.ta v s)) := ⟨P.L * P.L, fun u v s _ => by
    have h1 := P.H_pos (P.ta v s)
    have h2 := P.hHL (P.ta v s)
    have hL := P.hL
    rw [abs_div, abs_of_pos h1, div_le_iff₀ h1]
    have h3 : 1 ≤ P.L * P.H (P.ta v s) := by
      have := mul_le_mul_of_nonneg_left h2.1 (show 0 ≤ P.L by linarith)
      rwa [mul_inv_cancel₀ (by linarith)] at this
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ P.L by linarith)
    linarith [h2.2.2]⟩
  constructor
  · unfold t1; bd
  · unfold t2; bd

/-- The core. -/
def Rcore (P : Prof k) (u v s : ℝ) : Prop := Rg u v s ∧ al v s ≤ 1 ∧ P.y u v s ≤ 1

noncomputable def qw (u v s : ℝ) : ℝ := w0 (P.y u v s) / P.y u v s
noncomputable def a2 (u v s : ℝ) : ℝ := P.A 0 0 0 u v s ^ 2 / (s + P.A 0 0 0 u v s ^ 2)
noncomputable def nn (u v s : ℝ) : ℝ := S v s * P.FN u v s / (s + P.A 0 0 0 u v s ^ 2)
noncomputable def c1 (u v s : ℝ) : ℝ := -4 * e1 (P.y u v s) * P.A 1 1 0 u v s +
  4 * (e2 (P.y u v s) * (v / 2) * (P.A 0 0 1 u v s * P.A 0 0 1 u v s) +
    s * e1 (P.y u v s) * P.A 0 0 2 u v s) + 2 * k * (e1 (P.y u v s) * P.A 0 0 1 u v s) -
  4 * (P.A 0 0 1 u v s / 8 - e1 (P.y u v s) * P.A 0 0 1 u v s) *
    (P.a2 u v s - 2 * P.C0 u v s * P.A 0 0 0 u v s * P.A 0 0 1 u v s)
noncomputable def c2 (u v s : ℝ) : ℝ := -2 * e2 (P.y u v s) * P.A 1 0 0 u v s * P.A 0 1 0 u v s
noncomputable def c3 (u v s : ℝ) : ℝ := -2 * e2 (P.y u v s) * P.A 1 0 0 u v s +
  4 * (P.y u v s * e2 (P.y u v s) - e2 (P.y u v s) * v * P.A 0 0 1 u v s) + 2 * k * P.qw u v s -
  2 * (P.nn u v s * P.A 1 0 0 u v s + 2 * P.C0 u v s * P.FU u v s * P.A 0 1 0 u v s) +
  4 * P.qw u v s * (P.a2 u v s - 2 * P.C0 u v s * P.A 0 0 0 u v s * P.A 0 0 1 u v s)

lemma Er_core (hv : 0 < v) (hs : 0 < s) (ha : al v s ≤ 1) (hy : P.y u v s ≤ 1) :
    P.Er u v s = s * (P.Bs u v s + P.c1 u v s) + v * P.c2 u v s +
      P.A 0 0 0 u v s * P.c3 u v s := by
  obtain ⟨a0, a1, a2'⟩ := P.hβ_zero _ (abs_le.2 ⟨by linarith [al_pos hv hs], ha⟩)
  have hy0 := P.y_nonneg (u := u) hv hs
  obtain ⟨b0, b1', b2'⟩ := P.hβ_zero _ (abs_le.2 ⟨by linarith, hy⟩ : |P.y u v s| ≤ 1)
  have e1' := P.y_mul_S (u := u) hv hs
  have e3 := S_mul_v (s := s) hv
  have hq : S v s * w0 (P.y u v s) = P.A 0 0 0 u v s * P.qw u v s := by
    rw [← e1']; unfold qw
    by_cases h : P.y u v s = 0
    · simp [h, w0]
    · field_simp
  have hR : s + P.A 0 0 0 u v s ^ 2 ≠ 0 := by positivity
  have hg : P.tr (P.gu u v s) (P.gv u v s) (P.gs u v s) u v s / P.gg u v s =
      -(2 * P.A 0 0 0 u v s * (P.nn u v s * P.A 1 0 0 u v s +
        2 * P.C0 u v s * P.FU u v s * P.A 0 1 0 u v s) + 4 * P.FD u v s *
        (P.a2 u v s - 2 * P.C0 u v s * P.A 0 0 0 u v s * P.A 0 0 1 u v s)) := by
    rw [P.tr_g hv hs]
    simp only [gg, a0, a1, b0, b1', sub_zero, zero_mul, one_mul, zero_add, add_zero, XC, nn, C0, a2]
    rw [e3]
    field_simp
  have hFD : P.FD u v s = s * (P.A 0 0 1 u v s / 8 - e1 (P.y u v s) * P.A 0 0 1 u v s) -
      P.A 0 0 0 u v s * P.qw u v s := by
    simp only [FD, Pp_eq, Xx, Eh, ehy, a0, a1, b0, b1', sub_zero, zero_mul, mul_zero, one_mul,
      add_zero]
    linear_combination (-1) * hq - (e1 (P.y u v s) * P.A 0 0 1 u v s / 2) * e3
  rw [P.Er_eq hv hs, hg, hFD]
  simp only [Mu2, Pp_eq, Pd, Xx, Xd, ehd, Ehy, ehyy, Eh, eh, ehy, a0, a1, a2', b0, b1', b2',
    c1, c2, c3, Bs, sub_self, sub_zero, zero_mul, mul_zero, one_mul, zero_add, add_zero,
    zero_sub]
  generalize P.qw u v s = q at *
  generalize P.nn u v s = n at *
  generalize P.C0 u v s = C at *
  generalize P.a2 u v s = a at *
  generalize P.FU u v s = U at *
  generalize e2 (P.y u v s) = E2 at *
  generalize e1 (P.y u v s) = E1 at *
  generalize w0 (P.y u v s) = W0 at *
  generalize P.A 0 0 1 u v s = X1 at *
  generalize P.A 0 0 0 u v s = A at *
  generalize P.y u v s = y at *
  generalize S v s = S at *
  linear_combination (-2 * E2 * P.A 1 0 0 u v s + 4 * y * E2 - 4 * E2 * v * X1) * e1' + (2 * k) * hq +
    (E2 * v * X1 ^ 2 + 2 * E1 * s * P.A 0 0 2 u v s + k * E1 * X1) * e3

lemma core_bd : Bd P.Rcore (fun u v s => P.Bs u v s + P.c1 u v s) ∧ Bd P.Rcore P.c2 ∧
    Bd P.Rcore P.c3 := by
  obtain ⟨hA, hv, hs, hp0, hFU, hb, hb1, hb2, hH, hH1, ha0, ha1, ha2, h0, h1, h2, hy1, hy2, hyy1, hyy2,
    he0, he1, hw0, hye1, he2, hye2, hyye2⟩ := P.atoms (R := P.Rcore) fun u v s h => h.1
  have A000 := hA 0 (by norm_num) 0 (by norm_num) 0 (by norm_num)
  have A001 := hA 0 (by norm_num) 0 (by norm_num) 1 (by norm_num)
  have A002 := hA 0 (by norm_num) 0 (by norm_num) 2 (by norm_num)
  have A010 := hA 0 (by norm_num) 1 (by norm_num) 0 (by norm_num)
  have A100 := hA 1 (by norm_num) 0 (by norm_num) 0 (by norm_num)
  have A110 := hA 1 (by norm_num) 1 (by norm_num) 0 (by norm_num)
  have hBs : Bd P.Rcore P.Bs := P.Bs_bd.mono fun u v s h => h.1.2.1
  have hq : Bd P.Rcore P.qw := ⟨1, fun u v s h => by
    have hy := P.y_nonneg (u := u) h.1.1 h.1.2.1
    unfold qw
    rw [abs_of_nonneg (div_nonneg (w0_mem _).1 hy)]
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [div_le_one h0]
      have := w0_le (P.y u v s)
      nlinarith [h.2.2]⟩
  have hC : Bd P.Rcore P.C0 := ⟨1, fun u v s h => by
    have := P.core_mem (u := u) h.1.1 h.1.2.1
    unfold C0; rw [abs_of_pos this.1]; exact this.2⟩
  have ha : Bd P.Rcore P.a2 := ⟨1, fun u v s h => by
    have hs := h.1.2.1
    unfold a2; rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith⟩
  have hn : Bd P.Rcore P.nn := ⟨3, fun u v s h => by
    have hv := h.1.1; have hs := h.1.2.1
    obtain ⟨g0, -, -, -, -, -, g4⟩ := P.cone (u := u) hv hs
    have hS := S_pos hv hs
    have hy := P.y_nonneg (u := u) hv hs
    have hFN : 0 < P.FN u v s := by linarith
    have hT : P.T u v s ≤ P.y u v s ^ 2 := by
      rw [P.T_of_al_le hv hs h.2.1, ((P.layer (t := P.ta v s) hy (P.p0_mem u v s)).2.2.2.2.1 h.2.2).1]
      exact w0_le _
    unfold nn
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 : S v s ^ 2 * P.T u v s ≤ P.A 0 0 0 u v s ^ 2 := by
      rw [← P.y_mul_S (u := u) hv hs, mul_pow, mul_comm (P.y u v s ^ 2)]
      exact mul_le_mul_of_nonneg_left hT (sq_nonneg _)
    nlinarith [sq_nonneg (P.A 0 0 0 u v s)]⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold c1; bd
  · unfold c2; bd
  · unfold c3; bd

/-- **The residue is controlled by the four basic terms.** -/
theorem Er_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v s, 0 < v → 0 < s → |P.Er u v s| ≤
    C * (s + S v s * P.FN u v s + (if al v s ≤ P.Λ then v else 0) +
        if al v s ≤ 1 ∧ P.y u v s ≤ P.Λ then P.A 0 0 0 u v s else 0) := by
  obtain ⟨B0, hB0, h0⟩ := P.Bs_bd.nonneg
  obtain ⟨B1, hB1, h1⟩ := P.mid_bd.nonneg
  obtain ⟨B2, hB2, h2⟩ := P.tail_bd.1.nonneg
  obtain ⟨B3, hB3, h3⟩ := P.tail_bd.2.nonneg
  obtain ⟨B4, hB4, h4⟩ := P.core_bd.1.nonneg
  obtain ⟨B5, hB5, h5⟩ := P.core_bd.2.1.nonneg
  obtain ⟨B6, hB6, h6⟩ := P.core_bd.2.2.nonneg
  refine ⟨B0 + 2 * B1 + B2 + 40 * B3 + B4 + B5 + B6, by positivity, fun u v s hv hs => ?_⟩
  have hΛ := P.hΛ
  have hS := S_pos hv hs
  have hA := P.A_nonneg u v s
  have hSF : 0 ≤ S v s * P.FN u v s := by linarith [(P.cone (u := u) hv hs).2.1]
  have hV0 : 0 ≤ (if al v s ≤ P.Λ then v else 0) := by split_ifs <;> linarith
  have hQ0 : 0 ≤ (if al v s ≤ 1 ∧ P.y u v s ≤ P.Λ then P.A 0 0 0 u v s else 0) := by
    split_ifs <;> linarith
  have k0 := mul_le_mul_of_nonneg_left (h0 u v s hs) hs.le
  set V := (if al v s ≤ P.Λ then v else 0) with hV
  set Q := (if al v s ≤ 1 ∧ P.y u v s ≤ P.Λ then P.A 0 0 0 u v s else 0) with hQ
  have main : ∀ x a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      a ≤ B0 + 2 * B1 + B2 + 40 * B3 + B4 + B5 + B6 → b ≤ B0 + 2 * B1 + B2 + 40 * B3 + B4 + B5 + B6 →
      c ≤ B0 + 2 * B1 + B2 + 40 * B3 + B4 + B5 + B6 → d ≤ B0 + 2 * B1 + B2 + 40 * B3 + B4 + B5 + B6 →
      x ≤ a * s + b * (S v s * P.FN u v s) + c * V + d * Q →
      x ≤ (B0 + 2 * B1 + B2 + 40 * B3 + B4 + B5 + B6) * (s + S v s * P.FN u v s + V + Q) := by
    intro x a b c d _ _ _ _ ha hb hc hd hx
    have := mul_le_mul_of_nonneg_right ha hs.le
    have := mul_le_mul_of_nonneg_right hb hSF
    have := mul_le_mul_of_nonneg_right hc hV0
    have := mul_le_mul_of_nonneg_right hd hQ0
    linarith
  by_cases hout : P.Λ ≤ al v s
  · refine main _ B0 0 0 0 hB0 le_rfl le_rfl le_rfl (by linarith) (by positivity) (by positivity)
      (by positivity) ?_
    rw [P.Er_out hv hs hout, abs_mul, abs_of_pos hs]; linarith
  push Not at hout
  by_cases hz : 1 / 8 ≤ v ∨ 1 / 8 ≤ s
  · rw [P.Er_zero hv hs hz, abs_zero]
    exact mul_nonneg (by positivity) (by linarith)
  push Not at hz
  have hRg : Rg u v s := ⟨hv, hs, hz.1.le, hz.2.le⟩
  by_cases hmid : 1 ≤ al v s ∨ (1 ≤ P.y u v s ∧ P.y u v s ≤ P.Λ)
  · have hR : P.Rmid u v s := ⟨hRg, hout.le, hmid⟩
    have hS2 := (P.mid_S hR).2
    refine main _ B0 0 (2 * B1) (2 * B1) hB0 le_rfl (by positivity) (by positivity) (by linarith)
      (by positivity) (by linarith) (by linarith) ?_
    rw [P.Er_mid hv hs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hs, abs_mul, abs_of_pos hS]
    have a1 := mul_le_mul_of_nonneg_left (h1 u v s hR) hS.le
    have a2 := mul_le_mul_of_nonneg_left hS2 hB1
    linarith
  push Not at hmid
  by_cases hy : 1 ≤ P.y u v s
  · have hR : P.Rtail u v s := ⟨hRg, hmid.1.le, (hmid.2 hy).le⟩
    have hS2 := (P.tail_S hR).2
    refine main _ B2 (40 * B3) 0 0 hB2 (by positivity) le_rfl le_rfl (by linarith)
      (by linarith) (by positivity) (by positivity) ?_
    rw [P.Er_tail hv hs hR.2.1 hR.2.2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hs, abs_mul, abs_of_nonneg (sq_nonneg (S v s))]
    have a0 := mul_le_mul_of_nonneg_left (h2 u v s hR) hs.le
    have a1 := mul_le_mul_of_nonneg_left (h3 u v s hR) (sq_nonneg (S v s))
    have a2 := mul_le_mul_of_nonneg_left hS2 hB3
    linarith
  · push Not at hy
    have hR : P.Rcore u v s := ⟨hRg, hmid.1.le, hy.le⟩
    refine main _ B4 0 B5 B6 hB4 le_rfl hB5 hB6 (by linarith)
      (by positivity) (by linarith) (by linarith) ?_
    rw [P.Er_core hv hs hR.2.1 hR.2.2, hV, hQ, ite_eq_left hout.le,
      ite_eq_left ⟨hmid.1.le, by linarith⟩]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add_left (abs_add_le _ _) _).trans ?_
    rw [abs_mul, abs_of_pos hs, abs_mul, abs_of_pos hv, abs_mul, abs_of_nonneg hA]
    have a0 := mul_le_mul_of_nonneg_left (h4 u v s hR) hs.le
    have a1 := mul_le_mul_of_nonneg_left (h5 u v s hR) hv.le
    have a2 := mul_le_mul_of_nonneg_left (h6 u v s hR) hA
    linarith

/-- **The monotone function dominates the residue** (this replaces the count of the passages of
Lemma 11.9 in the article). -/
theorem exists_W : ∃ K0 K1 K2 : ℝ, 0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2 ∧ ∀ u v s, 0 < v → 0 < s →
    |P.Er u v s| + 200 * (s + v + if al v s ≤ 1 ∧ P.y u v s ≤ P.Λ then P.A 0 0 0 u v s else 0) *
      (if al v s ≤ P.Λ then 1 else 0) ≤
      P.tr (P.Wu K0 K2 u v s) (P.Wv K0 K1 K2 u v s) (P.Ws K1 K2 u v s) u v s := by
  obtain ⟨C, hC, h⟩ := P.Er_bound
  obtain ⟨K0, K1, K2, h0, h1, h2, h3⟩ := P.W_control (C := C + 200) (by positivity)
  refine ⟨K0, K1, K2, h0, h1, h2, fun u v s hv hs => le_trans ?_ (h3 u v s hv hs)⟩
  have hS := S_pos hv hs
  have hA := P.A_nonneg u v s
  have hSF : 0 ≤ S v s * P.FN u v s := by linarith [(P.cone (u := u) hv hs).2.1]
  have a := h u v s hv hs
  have hQ0 : 0 ≤ (if al v s ≤ 1 ∧ P.y u v s ≤ P.Λ then P.A 0 0 0 u v s else 0) := by
    split_ifs <;> linarith
  generalize (if al v s ≤ 1 ∧ P.y u v s ≤ P.Λ then P.A 0 0 0 u v s else 0) = Q at *
  split_ifs at a ⊢ <;> linarith

end Prof
end EntropicTime.Threshold
