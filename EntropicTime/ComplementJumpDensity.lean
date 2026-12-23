module

public import Mathlib
public import EntropicTime.ComplementFlow
public import EntropicTime.JumpMain

/-!
# Complements: a jump without defect, with a density of class `C^∞`

`JumpMain.lean` gives the example of Theorem 10.6 with a continuous density. Here the weight of the
trajectories is a series `∑ εₙ χₙ` of functions of class `C^∞` with compact support in `(0, L)`, as in
Step 7 of the proof of the article. The coefficients `εₙ` are so small that the density is of class `C^∞`
on the closed cylinder and vanishes on the null segment with all its derivatives.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff Pointwise

namespace EntropicTime.Complement
open EntropicTime.Jump

variable {L c : ℝ} {U Ut Ur g gr : ℝ × ℝ → ℝ}

/-! ### Functions with compact support in `(0, L)` -/

lemma glue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  unfold expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))

/-- A function of class `C^∞`, positive on `(L / (n + 3), L - L / (n + 3))` and zero elsewhere. -/
noncomputable def bump (L : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  expNegInvGlue (y - L / (n + 3)) * expNegInvGlue (L - L / (n + 3) - y)

lemma contDiff_bump (L : ℝ) (n : ℕ) : ContDiff ℝ ∞ (bump L n) :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

lemma bump_nonneg (L : ℝ) (n : ℕ) (y : ℝ) : 0 ≤ bump L n y :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

lemma bump_le_one (L : ℝ) (n : ℕ) (y : ℝ) : bump L n y ≤ 1 :=
  (mul_le_mul (glue_le_one _) (glue_le_one _) (expNegInvGlue.nonneg _) zero_le_one).trans (mul_one 1).le

lemma bump_eq_zero {n : ℕ} {y : ℝ} (h : y ≤ L / (n + 3) ∨ L - L / (n + 3) ≤ y) : bump L n y = 0 := by
  rcases h with h | h
  · rw [bump, expNegInvGlue.zero_of_nonpos (by linarith), zero_mul]
  · rw [bump, expNegInvGlue.zero_of_nonpos (x := L - L / (n + 3) - y) (by linarith), mul_zero]

lemma exists_bump_pos {y : ℝ} (hy : y ∈ Ioo 0 L) : ∃ n, 0 < bump L n y := by
  have hL : 0 < L := hy.1.trans hy.2
  have hm : 0 < min y (L - y) := lt_min hy.1 (sub_pos.2 hy.2)
  obtain ⟨n, hn⟩ := exists_nat_gt (L / min y (L - y))
  have h1 : L / (n + 3) < min y (L - y) := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hm] at hn
    nlinarith
  refine ⟨n, mul_pos (expNegInvGlue.pos_of_pos ?_) (expNegInvGlue.pos_of_pos ?_)⟩
  · linarith [min_le_left y (L - y)]
  · linarith [min_le_right y (L - y)]

/-! ### The density of a weight with compact support -/

section
variable (hJ : JumpData L c U Ut Ur g gr)

lemma rho_eq {a : ℝ → ℝ} {n : ℤ} {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) (hn : x ∈ stripN L n) :
    rhoJ hJ.toStripData a 0 x = dens hJ.toStripData a (loc L n x) := by
  have hm := loc_mem hx hn
  rw [rhoJ, red_loc hJ hn, ite_eq_right hm.2.1.ne']; rfl

lemma rho_null {a : ℝ → ℝ} {x : Fin (1 + 1) → ℝ} (hx : x ∈ nullSeg L) :
    rhoJ hJ.toStripData a 0 x = 0 := by
  obtain ⟨-, n, hn⟩ := hx
  have : red L (x 1 - x 0) = 0 := by
    rw [red_eq (n := n) hJ.pos hn.ge (by linarith [hJ.pos])]; linarith
  rw [rhoJ, ite_eq_left this]

lemma rho_periodic (a : ℝ → ℝ) : PeriodicL L (rhoJ hJ.toStripData a 0) := fun x _ n => by
  have : x 1 + n * L - x 0 = x 1 - x 0 + n * L := by ring
  simp only [rhoJ, Pi.add_apply, shiftL_zero, shiftL_one, add_zero, this, red_add hJ.pos]

/-- The density of `bump L n` vanishes near the null segment. -/
lemma dens_bump (n : ℕ) : ∃ ε > 0, ε ≤ L / 2 ∧ ∀ z ∈ strip L, z.2 < ε ∨ L - ε < z.2 →
    dens hJ.toStripData (bump L n) z = 0 := by
  have hL := hJ.pos
  have hδ : 0 < L / (n + 3) := by positivity
  obtain ⟨ε, hε, H⟩ := flow_mem_compact hJ.toFlowData hδ
  refine ⟨min (min ε (L / (n + 3))) (L / 2), by positivity, min_le_right _ _, fun z hz hzz => ?_⟩
  have hy := lab_mem hJ.toFlowData hz.1 hz.2
  have he := flow_lab hJ.toFlowData hz.1 hz.2
  have h0 : bump L n (lab hJ.toFlowData z.1 z.2) = 0 := by
    refine bump_eq_zero ?_
    rcases hzz with h1 | h1
    · left
      by_contra hcon
      have := H z.1 hz.1 _ hy (not_le.1 hcon).le
      rw [he] at this
      linarith [h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))]
    · right
      have h2 := flow_le hJ.toFlowData hz.1 hy
      rw [he] at h2
      linarith [(min_le_left (min ε (L / (n + 3))) (L / 2)).trans (min_le_right ε (L / (n + 3)))]
  rw [dens, h0, zero_mul, zero_div]

variable {a : ℝ → ℝ} {ε : ℝ}

/-- If the density on the strip vanishes near the two ends, the density vanishes near the null
segment. -/
lemma rho_eventually_zero (hε : 0 < ε) (hεL : ε ≤ L / 2)
    (h0 : ∀ z ∈ strip L, z.2 < ε ∨ L - ε < z.2 → dens hJ.toStripData a z = 0)
    {x : Fin (1 + 1) → ℝ} (hx : x ∈ nullSeg L) :
    rhoJ hJ.toStripData a 0 =ᶠ[𝓝[slab 1] x] fun _ => 0 := by
  have hL := hJ.pos
  obtain ⟨-, n, hn⟩ := hx
  have o1 : {y : Fin (1 + 1) → ℝ | y 1 - y 0 ∈ Ioo (n * L - ε) (n * L + ε)} ∈ 𝓝 x :=
    (isOpen_Ioo.preimage (f := fun y : Fin (1 + 1) → ℝ => y 1 - y 0) (by fun_prop)).mem_nhds
      ⟨by simp only [hn]; linarith, by simp only [hn]; linarith⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds o1] with y hy hyo
  obtain ⟨y1, y2⟩ := hyo
  rcases lt_trichotomy (y 1 - y 0) (n * L) with h1 | h1 | h1
  · have hyn : y ∈ stripN L (n - 1) := by constructor <;> push_cast <;> linarith
    rw [rho_eq hJ hy hyn]
    refine h0 _ (loc_mem hy hyn) (Or.inr ?_)
    simp only [loc]; push_cast; linarith
  · exact rho_null hJ ⟨hy, n, h1⟩
  · have hyn : y ∈ stripN L n := by constructor <;> linarith
    rw [rho_eq hJ hy hyn]
    refine h0 _ (loc_mem hy hyn) (Or.inl ?_)
    simp only [loc]; linarith

/-- The density of a smooth weight with compact support is of class `C^∞` on the closed cylinder. -/
lemma contDiffOn_rho (ha : ContDiffOn ℝ ∞ a (Ioo 0 L)) (hε : 0 < ε) (hεL : ε ≤ L / 2)
    (h0 : ∀ z ∈ strip L, z.2 < ε ∨ L - ε < z.2 → dens hJ.toStripData a z = 0) :
    ContDiffOn ℝ ∞ (rhoJ hJ.toStripData a 0) (slab 1) := by
  intro x hx
  by_cases hn : x ∈ nullSeg L
  · exact contDiffWithinAt_const.congr_of_eventuallyEq (rho_eventually_zero hJ hε hεL h0 hn)
      (rho_null hJ hn)
  · obtain ⟨n, h1⟩ := exists_open_strip hJ.pos hx hn
    have h2 : ContDiffOn ℝ ∞ (fun y => dens hJ.toStripData a (loc L n y)) (slab 1 ∩ stripN L n) :=
      (contDiffOn_dens hJ.toStripData hJ.smooth ha).comp (contDiff_loc L n).contDiffOn
        fun y hy => loc_mem hy.1 hy.2
    have h3 : ContDiffWithinAt ℝ ∞ (rhoJ hJ.toStripData a 0) (slab 1 ∩ stripN L n) x :=
      (h2 x ⟨hx, h1⟩).congr (fun y hy => rho_eq hJ hy.1 hy.2) (rho_eq hJ hx h1)
    exact h3.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((isOpen_stripN L n).mem_nhds h1)))

end

/-! ### Derivatives of a periodic function -/

lemma vadd_slab (n : ℤ) : (shiftL L n) +ᵥ (slab 1) = slab 1 := by
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  simp only [slab, shiftL, Set.mem_ofPred_eq, Set.mem_Icc]
  simp

/-- The derivatives of every order of a periodic function of class `C^∞` are bounded. -/
lemma exists_deriv_bound (hL : 0 < L) {f : (Fin (1 + 1) → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f (slab 1))
    (hp : PeriodicL L f) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ slab 1, ‖iteratedFDerivWithin ℝ k f (slab 1) x‖ ≤ C := by
  have hper : ∀ x ∈ slab 1, ∀ n : ℤ, iteratedFDerivWithin ℝ k f (slab 1) (x + shiftL L n) =
      iteratedFDerivWithin ℝ k f (slab 1) x := fun x hx n => by
    have h1 := iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (f := f) (s := slab 1) k (shiftL L n) x
    rw [vadd_slab] at h1
    rw [← h1]
    exact iteratedFDerivWithin_congr (fun y hy => hp y hy n) hx k
  have hK : IsCompact (Icc (![0, 0] : Fin (1 + 1) → ℝ) ![1, L]) := isCompact_Icc
  have hKs : Icc (![0, 0] : Fin (1 + 1) → ℝ) ![1, L] ⊆ slab 1 := fun x hx =>
    ⟨by simpa using hx.1 0, by simpa using hx.2 0⟩
  have hc : ContinuousOn (iteratedFDerivWithin ℝ k f (slab 1)) (slab 1) :=
    hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) uniqueDiffOn_slab
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKs)
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨n, n1, n2⟩ := exists_strip hL (x 1)
  rw [← hper x hx (-n)]
  refine (hC _ ⟨fun i => ?_, fun i => ?_⟩).trans (le_max_left _ _)
  · fin_cases i
    · simpa using hx.1
    · simp; linarith
  · fin_cases i
    · simpa using hx.2
    · simp; linarith

/-! ### The weight -/

section
variable (hJ : JumpData L c U Ut Ur g gr)
include hJ

/-- `density × |log q(du)|` is bounded for a weight with compact support. -/
lemma exists_log_bound (n : ℕ) : ∃ D, 0 ≤ D ∧ ∀ z ∈ strip L,
    dens hJ.toStripData (bump L n) z * |Real.log (Ut z * (Ut z - 2 * Ur z))| ≤ D := by
  obtain ⟨ε, hε, hεL, h0⟩ := dens_bump hJ n
  have hs : Icc (0 : ℝ) 1 ×ˢ Icc ε (L - ε) ⊆ strip L :=
    prod_mono le_rfl fun y hy => ⟨hε.trans_le hy.1, by linarith [hy.2]⟩
  have hc : ContinuousOn (fun z => dens hJ.toStripData (bump L n) z *
      |Real.log (Ut z * (Ut z - 2 * Ur z))|) (strip L) :=
    (continuousOn_dens hJ.toStripData (contDiff_bump L n).continuous.continuousOn).mul
      ((hJ.contT.mul (hJ.contT.sub (continuousOn_const.mul hJ.contR))).log
        fun z hz => (mul_pos (hJ.posT z hz) (hJ.posU z hz)).ne').abs
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hc.mono hs)
  refine ⟨max D 0, le_max_right _ _, fun z hz => ?_⟩
  by_cases h1 : z.2 < ε ∨ L - ε < z.2
  · rw [h0 z hz h1, zero_mul]; exact le_max_right _ _
  · push Not at h1
    exact (le_abs_self _).trans ((hD z ⟨hz.1, h1⟩).trans (le_max_left _ _))

lemma dens_nonneg' (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ strip L) :
    0 ≤ dens hJ.toStripData (bump L n) z :=
  div_nonneg (mul_nonneg (bump_nonneg _ _ _) (hJ.sp_pos hz).le) (jac_pos _ _ _).le

/-- **There is a weight whose density is of class `C^∞` on the closed cylinder and vanishes on the null
segment with all its derivatives.** -/
theorem exists_smooth_weight : ∃ a, IsWeight hJ.toStripData a ∧
    ContDiffOn ℝ ∞ (rhoJ hJ.toStripData a 0) (slab 1) ∧
    ∀ k : ℕ, ∀ x ∈ nullSeg L, iteratedFDerivWithin ℝ k (rhoJ hJ.toStripData a 0) (slab 1) x = 0 := by
  have hL := hJ.pos
  let r : ℕ → (Fin (1 + 1) → ℝ) → ℝ := fun n => rhoJ hJ.toStripData (bump L n) 0
  have hr : ∀ n, ContDiffOn ℝ ∞ (r n) (slab 1) := fun n => by
    obtain ⟨ε, hε, hεL, h0⟩ := dens_bump hJ n
    exact contDiffOn_rho hJ (contDiff_bump L n).contDiffOn hε hεL h0
  have hz : ∀ n, ∀ x ∈ nullSeg L, r n =ᶠ[𝓝[slab 1] x] fun _ => 0 := fun n x hx => by
    obtain ⟨ε, hε, hεL, h0⟩ := dens_bump hJ n
    exact rho_eventually_zero hJ hε hεL h0 hx
  choose C hC0 hC using fun n k => exists_deriv_bound hL (hr n) (rho_periodic hJ (bump L n)) k
  choose D hD0 hD using fun n => exists_log_bound hJ n
  let K : ℕ → ℝ := fun n => 1 + ((∑ k ∈ Finset.range (n + 1), C n k) + D n)
  have hK : ∀ n, 1 ≤ K n := fun n =>
    le_add_of_nonneg_right (add_nonneg (Finset.sum_nonneg fun k _ => hC0 n k) (hD0 n))
  let e : ℕ → ℝ := fun n => (1 / 2) ^ n / K n
  have he : ∀ n, 0 < e n := fun n => div_pos (by positivity) (zero_lt_one.trans_le (hK n))
  have hes : ∀ n, ∀ X, 0 ≤ X → X ≤ K n → e n * X ≤ (1 / 2) ^ n := fun n X h0 h1 => by
    have h2 : 0 < K n := zero_lt_one.trans_le (hK n)
    rw [div_mul_eq_mul_div, div_le_iff₀ h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hgeo : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n := summable_geometric_two
  have he1 : ∀ n, e n ≤ (1 / 2) ^ n := fun n => by simpa using hes n 1 zero_le_one (hK n)
  have hsum : Summable e := .of_nonneg_of_le (fun n => (he n).le) he1 hgeo
  -- the weight before normalization
  let a₀ : ℝ → ℝ := fun y => ∑' n, e n * bump L n y
  have hb0 : ∀ n y, 0 ≤ e n * bump L n y := fun n y => mul_nonneg (he n).le (bump_nonneg _ _ _)
  have hb1 : ∀ n y, e n * bump L n y ≤ e n := fun n y =>
    mul_le_of_le_one_right (he n).le (bump_le_one _ _ _)
  have hbs : ∀ y, Summable fun n => e n * bump L n y := fun y =>
    .of_nonneg_of_le (fun n => hb0 n y) (fun n => hb1 n y) hsum
  have ha₀c : Continuous a₀ := continuous_tsum
    (fun n => continuous_const.mul (contDiff_bump L n).continuous) hsum fun n y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb0 n y)]; exact hb1 n y
  have ha₀p : ∀ y ∈ Ioo 0 L, 0 < a₀ y := fun y hy => by
    obtain ⟨n, hn⟩ := exists_bump_pos hy
    exact (hbs y).tsum_pos (fun n => hb0 n y) n (mul_pos (he n) hn)
  have hai : IntegrableOn a₀ (Ioo 0 L) :=
    (ha₀c.integrableOn_Icc (a := 0) (b := L)).mono_set Ioo_subset_Icc_self
  set Z := ∫ y in Ioo 0 L, a₀ y with hZ
  have hZ0 : 0 < Z := by
    rw [hZ, setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => (ha₀p y hy).le)) hai]
    have : Function.support a₀ ∩ Ioo 0 L = Ioo 0 L :=
      inter_eq_right.2 fun y hy => (ha₀p y hy).ne'
    rw [this, Real.volume_Ioo]; simpa using hL
  let a : ℝ → ℝ := fun y => Z⁻¹ * a₀ y
  have hdens : ∀ z, dens hJ.toStripData a z =
      Z⁻¹ * ∑' n, e n * dens hJ.toStripData (bump L n) z := fun z => by
    simp only [dens, a, a₀]
    rw [mul_assoc, mul_div_assoc, ← tsum_mul_right, ← tsum_div_const]
    congr 1; refine tsum_congr fun n => ?_
    ring
  have hrho : rhoJ hJ.toStripData a 0 = fun x => Z⁻¹ • ∑' n, e n • r n x := by
    funext x
    simp only [r, rhoJ, smul_eq_mul]
    split_ifs with h
    · simp
    · exact hdens _
  -- the series of the densities
  have hf : ∀ n, ContDiffOn ℝ ∞ (fun x => e n • r n x) (slab 1) := fun n =>
    (hr n).const_smul (e n)
  have hv : ∀ k, Summable fun n => e n * C n k := fun k => by
    refine .of_norm_bounded_eventually_nat hgeo ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (he n).le (hC0 n k))]
    refine hes n _ (hC0 n k) ?_
    have h1 := Finset.single_le_sum (f := fun k => C n k) (fun k _ => hC0 n k)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    simp only [K]; linarith [hD0 n]
  have hbd : ∀ k n, ∀ x ∈ slab 1,
      ‖iteratedFDerivWithin ℝ k (fun x => e n • r n x) (slab 1) x‖ ≤ e n * C n k := by
    intro k n x hx
    have h1 := iteratedFDerivWithin_const_smul_apply (𝕜 := ℝ) (i := k) (a := e n)
      (((hr n) x hx).of_le (by exact_mod_cast le_top)) uniqueDiffOn_slab hx
    have h2 : (fun x => e n • r n x) = e n • r n := rfl
    rw [h2, h1, norm_smul, Real.norm_eq_abs, abs_of_pos (he n)]
    exact mul_le_mul_of_nonneg_left (hC n k x hx) (he n).le
  have hS := contDiffOn_tsum convex_slab uniqueDiffOn_slab hf hv hbd
  refine ⟨a, ⟨(continuous_const.mul ha₀c).continuousOn,
    fun y hy => mul_pos (inv_pos.2 hZ0) (ha₀p y hy), ?_, ?_⟩, ?_, fun k x hx => ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal (hai.const_mul _)
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy =>
        (mul_pos (inv_pos.2 hZ0) (ha₀p y hy)).le)), MeasureTheory.integral_const_mul,
      ← hZ, inv_mul_cancel₀ hZ0.ne', ENNReal.ofReal_one]
  · have hvol : volume (cutSlab L) < ⊤ := by
      have h1 := measurePreserving_vec.measure_preimage_emb vecEquiv.measurableEmbedding (cutSlab L)
      have h2 : vec ⁻¹' cutSlab L = Ioo (0 : ℝ) 1 ×ˢ Ioo 0 L := by ext z; exact vec_mem_cutSlab
      rw [← h1, h2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt (b := ∫⁻ _ in cutSlab L, ENNReal.ofReal (Z⁻¹ * 2)) ?_ ?_
    · refine setLIntegral_mono' isOpen_cutSlab.measurableSet fun x hx => ?_
      have hz := toS_mem_strip hx
      set z := toS x
      set l := |Real.log (Ut z * (Ut z - 2 * Ur z))|
      have h3 : ∀ n, e n * dens hJ.toStripData (bump L n) z * l ≤ (1 / 2) ^ n := fun n => by
        rw [mul_assoc]
        refine hes n _ (mul_nonneg (dens_nonneg' hJ n hz) (abs_nonneg _)) ((hD n z hz).trans ?_)
        simp only [K]
        linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (n + 1)) => hC0 n k]
      have h4 : ∀ n, 0 ≤ e n * dens hJ.toStripData (bump L n) z * l := fun n =>
        mul_nonneg (mul_nonneg (he n).le (dens_nonneg' hJ n hz)) (abs_nonneg _)
      have h5 : dens hJ.toStripData a z * l ≤ Z⁻¹ * 2 := by
        rw [hdens, mul_assoc, ← tsum_mul_right, ← tsum_geometric_two]
        exact mul_le_mul_of_nonneg_left ((Summable.of_nonneg_of_le h4 h3 hgeo).tsum_le_tsum h3 hgeo)
          (inv_pos.2 hZ0).le
      have h6 : 0 ≤ dens hJ.toStripData a z := by
        rw [hdens]
        exact mul_nonneg (inv_pos.2 hZ0).le
          (tsum_nonneg fun n => mul_nonneg (he n).le (dens_nonneg' hJ n hz))
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul h6]
      exact ENNReal.ofReal_le_ofReal h5
    · rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
  · rw [hrho]; exact hS.const_smul Z⁻¹
  · have h1 := iteratedFDerivWithin_const_smul_apply (𝕜 := ℝ) (i := k) (a := Z⁻¹)
      ((hS x hx.1).of_le (by exact_mod_cast le_top)) uniqueDiffOn_slab hx.1
    have h2 : rhoJ hJ.toStripData a 0 = Z⁻¹ • fun x => ∑' n, e n • r n x := hrho
    rw [h2, h1, (iteratedFDerivWithin_tsum convex_slab uniqueDiffOn_slab hf hv hbd k x hx.1).1]
    have h3 : ∀ n, iteratedFDerivWithin ℝ k (fun x => e n • r n x) (slab 1) x = 0 := fun n => by
      have h4 : (fun x => e n • r n x) =ᶠ[𝓝[slab 1] x] fun _ => 0 :=
        (hz n x hx).mono fun y hy => by simp only [hy, smul_zero]
      rw [h4.iteratedFDerivWithin_eq (h4.self_of_nhdsWithin hx.1) k]
      exact congrFun (iteratedFDerivWithin_zero (𝕜 := ℝ)) x
    rw [tsum_congr h3, tsum_zero, smul_zero]

end

end EntropicTime.Complement
