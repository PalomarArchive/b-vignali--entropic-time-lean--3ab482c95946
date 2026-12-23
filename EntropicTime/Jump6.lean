module

public import Mathlib
public import EntropicTime.Jump5

/-!
# A jump without defect, part 6: the entropic time and the density on the cylinder

The function `uJ` is the periodic extension of the profile of part 4, with the value `1/2` on the
interior of the null segment. It is isotone and of class `C^∞` off the null segment, with timelike
differential, and it jumps from `c` to `1 - c` across the null segment.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump

/-- A profile for a jump from `c` to `1 - c`: a smooth function `U` on the strip `[0, 1] × (0, L)` of the
coordinates `(t, r)`, `r = x - t`, with the properties of `StripData` (values `0` and `1` on the faces,
timelike differential, trajectories that do not come near the null segment), and with the limits `c`
at `r = 0` and `1 - c` at `r = L`, at the interior times. -/
structure JumpData (L c : ℝ) (U Ut Ur g gr : ℝ × ℝ → ℝ) : Prop extends StripData L U Ut Ur g gr where
  two_lt : 2 < L
  hc : c ∈ Ioo (0 : ℝ) (1 / 2)
  smooth : ∀ z ∈ strip L, ContDiffAt ℝ ∞ U z
  lim_zero : ∀ t ∈ Ioo (0 : ℝ) 1, Tendsto U (𝓝[strip L] (t, 0)) (𝓝 c)
  lim_top : ∀ t ∈ Ioo (0 : ℝ) 1, Tendsto U (𝓝[strip L] (t, L)) (𝓝 (1 - c))

/-- **The entropic time of the example**, on the covering of the cylinder: the periodic extension of the
profile `U`. -/
noncomputable def uJ (L : ℝ) (U : ℝ × ℝ → ℝ) (x : Fin (1 + 1) → ℝ) : ℝ :=
  if x 0 ≤ 0 then 0 else if 1 ≤ x 0 then 1 else
    if red L (x 1 - x 0) = 0 then 1 / 2 else U (x 0, red L (x 1 - x 0))

/-- The coordinates `(t, x - t - n L)`. -/
def loc (L : ℝ) (n : ℤ) (x : Fin (1 + 1) → ℝ) : ℝ × ℝ := (x 0, x 1 - x 0 - n * L)

/-- The open strip number `n` of the covering, closed in time. -/
def stripN (L : ℝ) (n : ℤ) : Set (Fin (1 + 1) → ℝ) :=
  {x | n * L < x 1 - x 0 ∧ x 1 - x 0 < (n + 1) * L}

lemma isOpen_stripN (L : ℝ) (n : ℤ) : IsOpen (stripN L n) :=
  isOpen_Ioo.preimage (f := fun x : Fin (1 + 1) → ℝ => x 1 - x 0) (by fun_prop)

lemma loc_mem {L : ℝ} {n : ℤ} {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) (hn : x ∈ stripN L n) :
    loc L n x ∈ strip L :=
  ⟨hx, by simp only [loc]; linarith [hn.1], by simp only [loc]; linarith [hn.2]⟩

lemma contDiff_loc (L : ℝ) (n : ℤ) : ContDiff ℝ ∞ (loc L n) := by unfold loc; fun_prop

section
variable {L c : ℝ} {U Ut Ur g gr : ℝ × ℝ → ℝ} (hJ : JumpData L c U Ut Ur g gr)
include hJ

lemma red_loc {n : ℤ} {x : Fin (1 + 1) → ℝ} (hn : x ∈ stripN L n) :
    red L (x 1 - x 0) = (loc L n x).2 := red_eq hJ.pos hn.1.le hn.2

/-- The function `uJ` in the strip number `n`. -/
lemma uJ_eq {n : ℤ} {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) (hn : x ∈ stripN L n) :
    uJ L U x = U (loc L n x) := by
  have hm := loc_mem hx hn
  have hr := red_loc hJ hn
  have h0 : 0 ≤ x 0 := hx.1
  have h1 : x 0 ≤ 1 := hx.2
  have hs := hJ.toStripData
  unfold uJ
  by_cases a0 : x 0 ≤ 0
  · have e : loc L n x = (0, (loc L n x).2) := by ext <;> simp [loc, le_antisymm a0 h0]
    rw [ite_eq_left a0, e]; exact (hs.bot _ hm.2).symm
  by_cases a1 : 1 ≤ x 0
  · have e : loc L n x = (1, (loc L n x).2) := by ext <;> simp [loc, le_antisymm h1 a1]
    rw [ite_eq_right a0, ite_eq_left a1, e]; exact (hs.top _ hm.2).symm
  rw [ite_eq_right a0, ite_eq_right a1, hr, ite_eq_right hm.2.1.ne']; rfl

lemma uJ_bot {x : Fin (1 + 1) → ℝ} (hx : x 0 = 0) : uJ L U x = 0 := by simp [uJ, hx]

lemma uJ_top {x : Fin (1 + 1) → ℝ} (hx : x 0 = 1) : uJ L U x = 1 := by simp [uJ, hx]

lemma uJ_periodic : PeriodicL L (uJ L U) := fun x _ n => by
  have : x 1 + n * L - x 0 = x 1 - x 0 + n * L := by ring
  simp only [uJ, Pi.add_apply, shiftL_zero, shiftL_one, add_zero, this, red_add hJ.pos]

lemma uJ_mem {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) : uJ L U x ∈ Icc (0 : ℝ) 1 := by
  by_cases hn : x ∈ nullSeg L
  · obtain ⟨-, n, hn⟩ := hn
    have : red L (x 1 - x 0) = 0 := by
      rw [red_eq (n := n) hJ.pos hn.ge (by linarith [hJ.pos])]; linarith
    unfold uJ
    rw [this]
    rw [ite_eq_left (rfl : (0 : ℝ) = 0)]
    split_ifs <;> norm_num
  · obtain ⟨n, h1⟩ := exists_open_strip hJ.pos hx hn
    rw [uJ_eq hJ hx h1]
    exact hJ.toStripData.U_mem (loc_mem hx h1)

/-! ### Differentiability off the null segment -/

lemma uJ_eventuallyEq {n : ℤ} {x : Fin (1 + 1) → ℝ} (hn : x ∈ stripN L n) :
    uJ L U =ᶠ[𝓝[slab 1] x] fun y => U (loc L n y) := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((isOpen_stripN L n).mem_nhds hn)] with y hy hyn using uJ_eq hJ hy hyn

lemma contDiffWithinAt_uJ {n : ℤ} {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) (hn : x ∈ stripN L n) :
    ContDiffWithinAt ℝ ∞ (uJ L U) (slab 1) x :=
  (((hJ.smooth _ (loc_mem hx hn)).comp x
    (contDiff_loc L n).contDiffAt).contDiffWithinAt).congr_of_eventuallyEq
      (uJ_eventuallyEq hJ hn) (uJ_eq hJ hx hn)

lemma grad_uJ {n : ℤ} {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) (hn : x ∈ stripN L n) :
    grad (uJ L U) x = cov (Ut (loc L n x)) (Ur (loc L n x)) := by
  let D : (Fin (1 + 1) → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) => ℝ) 0).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) => ℝ) 1 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) => ℝ) 0)
  have h1 : HasFDerivAt (loc L n) D x := by
    have a0 : HasFDerivAt (fun x : Fin (1 + 1) → ℝ => x 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) => ℝ) 0) x := hasFDerivAt_apply 0 x
    have a1 : HasFDerivAt (fun x : Fin (1 + 1) → ℝ => x 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) => ℝ) 1) x := hasFDerivAt_apply 1 x
    exact a0.prodMk ((a1.sub a0).sub_const _)
  have h2 := ((hJ.derivU _ (loc_mem hx hn)).comp x h1).hasFDerivWithinAt
    (s := slab 1) |>.congr_of_eventuallyEq (uJ_eventuallyEq hJ hn) (uJ_eq hJ hx hn)
  have h3 := h2.fderivWithin (uniqueDiffOn_slab x hx)
  have e0 : D (Pi.single 0 1) = (1, -1) := by ext <;> simp [D]
  have e1 : D (Pi.single 1 1) = (0, 1) := by ext <;> simp [D]
  simp only [grad, cov, h3]
  ext i
  · simp [e0]; ring
  · fin_cases i
    simp [e1]

lemma timelike_grad_uJ {x : Fin (1 + 1) → ℝ} (hx : x ∈ slab 1) (hn : x ∉ nullSeg L) :
    Timelike (grad (uJ L U) x) := by
  obtain ⟨n, h1⟩ := exists_open_strip hJ.pos hx hn
  rw [grad_uJ hJ hx h1]
  exact timelike_cov (hJ.toStripData.posT _ (loc_mem hx h1)) (hJ.toStripData.posU _ (loc_mem hx h1))

/-! ### Isotony -/

/-- The profile increases along the future causal segments of the strip: `r` does not increase and
`r + 2 t` does not decrease. -/
lemma prof_mono {z z' : ℝ × ℝ} (hz : z ∈ strip L) (hz' : z' ∈ strip L) (h1 : z'.2 ≤ z.2)
    (h2 : z.2 + 2 * z.1 ≤ z'.2 + 2 * z'.1) : U z ≤ U z' := by
  have hconv : Convex ℝ (strip L) := (convex_Icc 0 1).prod (convex_Ioo 0 L)
  have hs := hJ.toStripData
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, z + s • (z' - z) ∈ strip L := fun s hs' =>
    hconv.add_smul_sub_mem hz hz' hs'
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => U (z + s • (z' - z)))
      (Ut (z + s • (z' - z)) * (z'.1 - z.1) + Ur (z + s • (z' - z)) * (z'.2 - z.2)) s := by
    intro s hs'
    have hl : HasDerivAt (fun s : ℝ => z + s • (z' - z)) (z' - z) s := by
      simpa using ((hasDerivAt_id s).smul_const (z' - z)).const_add z
    exact (hs.derivU _ (hin s hs')).comp_hasDerivAt s hl
  have hm : MonotoneOn (fun s : ℝ => U (z + s • (z' - z))) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun s hs' => (hd s hs').continuousAt.continuousWithinAt)
      (f' := fun s => Ut (z + s • (z' - z)) * (z'.1 - z.1) +
        Ur (z + s • (z' - z)) * (z'.2 - z.2)) (fun s hs' => ?_) (fun s hs' => ?_)
    · rw [interior_Icc] at hs'
      exact (hd s (Ioo_subset_Icc_self hs')).hasDerivWithinAt
    · rw [interior_Icc] at hs'
      have h3 := hs.posT _ (hin s (Ioo_subset_Icc_self hs'))
      have h4 := hs.posU _ (hin s (Ioo_subset_Icc_self hs'))
      set T := Ut (z + s • (z' - z))
      set W := Ur (z + s • (z' - z))
      nlinarith [mul_nonneg h4.le (sub_nonneg.2 h1), mul_nonneg h3.le
        (show 0 ≤ (z'.2 + 2 * z'.1) - (z.2 + 2 * z.1) by linarith)]
  have := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simpa using this

/-- Below the null segment the profile is at most `c`. -/
lemma prof_le {z : ℝ × ℝ} (hz : z ∈ strip L) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : z.2 + 2 * z.1 ≤ 2 * t) : U z ≤ c := by
  have hin : ∀ s ∈ Ioo (0 : ℝ) 1, z + s • (((t, 0) : ℝ × ℝ) - z) ∈ strip L := fun s hs => by
    have hz1 : 0 < z.2 := hz.2.1
    have a1 : 0 ≤ (1 - s) * z.1 := mul_nonneg (by linarith [hs.2]) hz.1.1
    have a2 : (1 - s) * z.1 ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left hz.1.2 (by linarith [hs.2])
    have a3 : 0 < (1 - s) * z.2 := mul_pos (by linarith [hs.2]) hz1
    have a4 : 0 < s * z.2 := mul_pos hs.1 hz1
    have a5 : 0 < s * t := mul_pos hs.1 ht.1
    have a6 : s * t < s * 1 := mul_lt_mul_of_pos_left ht.2 hs.1
    have hzL : z.2 < L := hz.2.2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul] <;> linarith
  have hev : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have hl : Tendsto (fun s : ℝ => U (z + s • ((t, 0) - z))) (𝓝[<] 1) (𝓝 c) := by
    have h3 : Continuous (fun s : ℝ => z + s • (((t, 0) : ℝ × ℝ) - z)) := by fun_prop
    have h4 := h3.tendsto 1
    simp only [one_smul, add_sub_cancel] at h4
    exact (hJ.lim_zero t ht).comp (tendsto_nhdsWithin_iff.2
      ⟨h4.mono_left nhdsWithin_le_nhds, by filter_upwards [hev] with s hs using hin s hs⟩)
  refine ge_of_tendsto hl ?_
  filter_upwards [hev] with s hs
  have a4 : 0 < s * z.2 := mul_pos hs.1 hz.2.1
  have a7 : s * (z.2 + 2 * z.1) ≤ s * (2 * t) := mul_le_mul_of_nonneg_left h hs.1.le
  refine prof_mono hJ hz (hin s hs) ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul] <;> linarith

/-- Above the null segment the profile is at least `1 - c`. -/
lemma le_prof {z : ℝ × ℝ} (hz : z ∈ strip L) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : L + 2 * t ≤ z.2 + 2 * z.1) : 1 - c ≤ U z := by
  have hin : ∀ s ∈ Ioo (0 : ℝ) 1, z + s • (((t, L) : ℝ × ℝ) - z) ∈ strip L := fun s hs => by
    have hz1 : 0 < z.2 := hz.2.1
    have a1 : 0 ≤ (1 - s) * z.1 := mul_nonneg (by linarith [hs.2]) hz.1.1
    have a2 : (1 - s) * z.1 ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left hz.1.2 (by linarith [hs.2])
    have a3 : 0 < (1 - s) * (L - z.2) := mul_pos (by linarith [hs.2]) (sub_pos.2 hz.2.2)
    have a4 : 0 < s * (L - z.2) := mul_pos hs.1 (sub_pos.2 hz.2.2)
    have a5 : 0 < s * t := mul_pos hs.1 ht.1
    have a6 : s * t < s * 1 := mul_lt_mul_of_pos_left ht.2 hs.1
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul] <;> linarith
  have hev : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have hl : Tendsto (fun s : ℝ => U (z + s • ((t, L) - z))) (𝓝[<] 1) (𝓝 (1 - c)) := by
    have h3 : Continuous (fun s : ℝ => z + s • (((t, L) : ℝ × ℝ) - z)) := by fun_prop
    have h4 := h3.tendsto 1
    simp only [one_smul, add_sub_cancel] at h4
    exact (hJ.lim_top t ht).comp (tendsto_nhdsWithin_iff.2
      ⟨h4.mono_left nhdsWithin_le_nhds, by filter_upwards [hev] with s hs using hin s hs⟩)
  refine le_of_tendsto hl ?_
  filter_upwards [hev] with s hs
  have a4 : 0 < s * (L - z.2) := mul_pos hs.1 (sub_pos.2 hz.2.2)
  have a7 : s * (L + 2 * t) ≤ s * (z.2 + 2 * z.1) := mul_le_mul_of_nonneg_left h hs.1.le
  refine prof_mono hJ (hin s hs) hz ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul] <;> linarith

omit hJ in
lemma causalLE_iff {x y : Fin (1 + 1) → ℝ} :
    CausalLE x y ↔ y 1 - y 0 ≤ x 1 - x 0 ∧ x 1 + x 0 ≤ y 1 + y 0 := by
  have : (split (y - x)).2 = WithLp.toLp 2 fun _ : Fin 1 => y 1 - x 1 := by
    ext i; fin_cases i; simp [split]
  rw [CausalLE, Causal, this, norm_toLp_const]
  simp only [split, Pi.sub_apply, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma uJ_null {n : ℤ} {x : Fin (1 + 1) → ℝ} (h0 : x 0 ∈ Ioo (0 : ℝ) 1) (hn : x 1 - x 0 = n * L) :
    uJ L U x = 1 / 2 := by
  have : red L (x 1 - x 0) = 0 := by
    rw [red_eq (n := n) hJ.pos hn.ge (by linarith [hJ.pos])]; linarith
  rw [uJ, ite_eq_right (not_le.2 h0.1), ite_eq_right (not_le.2 h0.2), ite_eq_left this]

/-- `uJ` is isotone: it does not decrease along the causal curves, and it takes values in `[0, 1]`. -/
theorem isIsotone_uJ : IsIsotone (d := 1) (uJ L U) := by
  refine ⟨fun x hx => uJ_mem hJ hx, fun x hx y hy hxy => ?_⟩
  obtain ⟨h1, h2⟩ := causalLE_iff.1 hxy
  have hx0 : 0 ≤ x 0 := hx.1
  have hy1 : y 0 ≤ 1 := hy.2
  rcases hx0.eq_or_lt with h0 | h0
  · rw [uJ_bot hJ h0.symm]; exact (uJ_mem hJ hy).1
  rcases hy1.eq_or_lt with h3 | h3
  · rw [uJ_top hJ h3]; exact (uJ_mem hJ hx).2
  have hx' : x 0 ∈ Ioo (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hy' : y 0 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, h3⟩
  have hc1 := hJ.hc.2
  have hL2 := hJ.two_lt
  obtain ⟨n, n1, n2⟩ := exists_strip hJ.pos (x 1 - x 0)
  rcases lt_or_ge ((n : ℝ) * L) (y 1 - y 0) with h4 | h4
  · -- no crossing
    have hxn : x ∈ stripN L n := ⟨h4.trans_le h1, n2⟩
    have hyn : y ∈ stripN L n := ⟨h4, h1.trans_lt n2⟩
    rw [uJ_eq hJ hx hxn, uJ_eq hJ hy hyn]
    refine prof_mono hJ (loc_mem hx hxn) (loc_mem hy hyn) ?_ ?_ <;> simp only [loc] <;> linarith
  have hxle : uJ L U x ≤ 1 / 2 ∧ (n * L < x 1 - x 0 → uJ L U x ≤ c) := by
    have : n * L < x 1 - x 0 → uJ L U x ≤ c := fun h5 => by
      have hxn : x ∈ stripN L n := ⟨h5, n2⟩
      rw [uJ_eq hJ hx hxn]
      refine prof_le hJ (loc_mem hx hxn) hy' ?_
      simp only [loc]; linarith
    refine ⟨?_, this⟩
    rcases n1.eq_or_lt with h5 | h5
    · exact (uJ_null hJ hx' h5.symm).le
    · linarith [this h5]
  have hyge : 1 / 2 ≤ uJ L U y := by
    rcases h4.eq_or_lt with h5 | h5
    · exact (uJ_null hJ hy' h5).ge
    · have hyn : y ∈ stripN L (n - 1) := by
        constructor
        · push_cast; linarith
        · push_cast; linarith
      rw [uJ_eq hJ hy hyn]
      refine le_trans (by linarith) (le_prof hJ (loc_mem hy hyn) hx' ?_)
      simp only [loc]; push_cast; linarith
  exact hxle.1.trans hyge

/-! ### The jump -/

/-- On the past side of the null segment (`x - t > n L`) the limit of `uJ` is `c`. -/
lemma tendsto_uJ_past {n : ℤ} {x : Fin (1 + 1) → ℝ} (h0 : x 0 ∈ Ioo (0 : ℝ) 1)
    (hn : x 1 - x 0 = n * L) : Tendsto (uJ L U) (𝓝[{y | x 1 - x 0 < y 1 - y 0}] x) (𝓝 c) := by
  have e : loc L n x = (x 0, 0) := by simp [loc, hn]
  have o1 : {y : Fin (1 + 1) → ℝ | y 0 ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 x := isOpen_openSlab.mem_nhds h0
  have o2 : {y : Fin (1 + 1) → ℝ | y 1 - y 0 < (n + 1) * L} ∈ 𝓝 x :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
      simp only [mem_ofPred_eq, hn]; linarith [hJ.pos])
  have hev : ∀ᶠ y in 𝓝[{y | x 1 - x 0 < y 1 - y 0}] x, y ∈ slab 1 ∧ y ∈ stripN L n := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds o1,
      mem_nhdsWithin_of_mem_nhds o2] with y hy hy1 hy2
    exact ⟨⟨hy1.1.le, hy1.2.le⟩, by rw [← hn]; exact hy, hy2⟩
  have h3 : Tendsto (loc L n) (𝓝[{y | x 1 - x 0 < y 1 - y 0}] x) (𝓝[strip L] (x 0, 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      rw [← e]; exact ((contDiff_loc L n).continuous.tendsto x).mono_left nhdsWithin_le_nhds,
      hev.mono fun y hy => loc_mem hy.1 hy.2⟩
  exact ((hJ.lim_zero _ h0).comp h3).congr' (hev.mono fun y hy => (uJ_eq hJ hy.1 hy.2).symm)

/-- On the future side of the null segment (`x - t < n L`) the limit of `uJ` is `1 - c`. -/
lemma tendsto_uJ_future {n : ℤ} {x : Fin (1 + 1) → ℝ} (h0 : x 0 ∈ Ioo (0 : ℝ) 1)
    (hn : x 1 - x 0 = n * L) :
    Tendsto (uJ L U) (𝓝[{y | y 1 - y 0 < x 1 - x 0}] x) (𝓝 (1 - c)) := by
  have e : loc L (n - 1) x = (x 0, L) := by simp only [loc, hn]; push_cast; ext <;> simp; ring
  have o1 : {y : Fin (1 + 1) → ℝ | y 0 ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 x := isOpen_openSlab.mem_nhds h0
  have o2 : {y : Fin (1 + 1) → ℝ | (n - 1) * L < y 1 - y 0} ∈ 𝓝 x :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by
      simp only [mem_ofPred_eq, hn]; linarith [hJ.pos])
  have hev : ∀ᶠ y in 𝓝[{y | y 1 - y 0 < x 1 - x 0}] x, y ∈ slab 1 ∧ y ∈ stripN L (n - 1) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds o1,
      mem_nhdsWithin_of_mem_nhds o2] with y hy hy1 hy2
    have hy : y 1 - y 0 < x 1 - x 0 := hy
    have hy2 : (n - 1) * L < y 1 - y 0 := hy2
    refine ⟨⟨hy1.1.le, hy1.2.le⟩, ?_, ?_⟩ <;> push_cast <;> linarith
  have h3 : Tendsto (loc L (n - 1)) (𝓝[{y | y 1 - y 0 < x 1 - x 0}] x) (𝓝[strip L] (x 0, L)) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      rw [← e]; exact ((contDiff_loc L (n - 1)).continuous.tendsto x).mono_left nhdsWithin_le_nhds,
      hev.mono fun y hy => loc_mem hy.1 hy.2⟩
  exact ((hJ.lim_top _ h0).comp h3).congr' (hev.mono fun y hy => (uJ_eq hJ hy.1 hy.2).symm)

end

end EntropicTime.Jump
