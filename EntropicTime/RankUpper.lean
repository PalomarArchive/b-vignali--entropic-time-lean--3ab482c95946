module

public import Mathlib
public import EntropicTime.RankCubes

/-!
# The upper bound

Choice of the pieces (small cubes) and of the parameters, then concentration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.RankLimit
variable {d : ℕ}

lemma exists_fine {E : Type*} [PseudoMetricSpace E] {f : Pt d → E} (hf : ContinuousOn f (box d))
    {ω : ℝ} (hω : 0 < ω) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ∀ κ : Fin (d + 1) → Fin n,
      ∀ x ∈ Leaves.cell n κ, ∀ y ∈ Leaves.cell n κ, dist (f x) (f y) ≤ ω := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_box.uniformContinuousOn_of_continuous hf) ω hω
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨n₀, fun n hn hn0 κ x hx y hy => (h x (Leaves.cell_subset_box κ hx) y
    (Leaves.cell_subset_box κ hy) ((dist_cell hx hy).trans_lt ?_)).le⟩
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn0
  have h2 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ h1]
  rw [div_lt_iff₀ hδ] at hn₀
  nlinarith

lemma A_A {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Y : ℝ × V} (hY : Timelike Y) :
    A (A Y) = Y := by
  have h := hY.q_pos.ne'
  have h1 : sharp (A Y) = (q Y)⁻¹ • Y := by ext <;> simp [A, sharp]
  rw [show A (A Y) = (q (A Y))⁻¹ • sharp (A Y) from rfl, h1, q_A hY, inv_inv, smul_smul,
    mul_inv_cancel₀ h, one_smul]

/-- The charts, with the same constant everywhere. -/
lemma exists_charts {Y : Pt d → ℝ × EuclideanSpace ℝ (Fin d)} (hY : ContinuousOn Y (box d))
    (hYt : ∀ z ∈ box d, Timelike (Y z)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ box d, ∃ 𝒞 : Chart d C,
      len (Y x) • split (𝒞.φ (Pi.single 0 1)) = Y x := by
  have hne : (box d).Nonempty := ⟨0, by constructor <;> intro i <;> simp⟩
  have hq : ContinuousOn (fun z => q (Y z)) (box d) := continuous_q.comp_continuousOn hY
  obtain ⟨M, hM⟩ := isCompact_box.exists_bound_of_continuousOn hq
  have hqi : ContinuousOn (fun z => (q (Y z))⁻¹ * (Y z).1) (box d) :=
    (hq.inv₀ fun z hz => (hYt z hz).q_pos.ne').mul hY.fst
  obtain ⟨M', hM'⟩ := isCompact_box.exists_bound_of_continuousOn hqi
  have hM0 : 0 < M := by
    obtain ⟨z, hz⟩ := hne
    exact (hYt z hz).q_pos.trans_le ((le_abs_self _).trans (hM z hz))
  obtain ⟨C, hC⟩ := exists_boost d (m := 1 / M) (M := M') (by positivity)
  refine ⟨|C|, abs_nonneg _, fun x hx => ?_⟩
  have ht := hYt x hx
  have hA := timelike_A ht
  obtain ⟨φ, h1, -, h3, h4, h5, h6⟩ := hC (A (Y x)) hA
    (by rw [q_A ht, one_div]
        exact inv_anti₀ ht.q_pos ((le_abs_self _).trans (hM x hx)))
    (by simpa [A, sharp] using (le_abs_self _).trans (hM' x hx))
  refine ⟨⟨φ, h1, h4, fun v => (h5 v).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (norm_nonneg _)), fun v => (h6 v).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (norm_nonneg _))⟩, ?_⟩
  simp only
  rw [h3, split_unsplit, A_A ht, len_A ht, smul_smul, mul_inv_cancel₀ (len_pos ht).ne', one_smul]

lemma flatErr_le {C : ℝ} (S : Sizes C) : Pieces.flatErr d S / ((2 * S.m + 1) ^ d) ^ 2 ≤
    (2 * S.e + 1) ^ d * ((d * (4 * S.e)) ^ 2 * 2) / (2 * S.m + 1) ^ 2 := by
  have hM : (0 : ℝ) < 2 * S.m + 1 := by positivity
  unfold Pieces.flatErr
  rcases d with _ | d
  · simp
  · refine le_of_eq ?_
    push_cast
    rw [pow_succ (2 * (S.m : ℝ) + 1) d]
    field_simp

/-- The margin around the cubes. -/
lemma exists_margin (D n : ℕ) (hn : 0 < n) (Λ : ℝ) {ω : ℝ} (hω : 0 < ω) :
    ∃ r > 0, 2 * r ≤ 1 / (n : ℝ) ∧
    n ^ D * (Λ * ((1 / (n : ℝ)) ^ D - (1 / (n : ℝ) - 2 * r) ^ D)) ≤ ω := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Tendsto (fun r : ℝ => n ^ D * (Λ * ((1 / (n : ℝ)) ^ D - (1 / (n : ℝ) - 2 * r) ^ D)))
      (𝓝 0) (𝓝 0) := by
    have : Continuous fun r : ℝ =>
        n ^ D * (Λ * ((1 / (n : ℝ)) ^ D - (1 / (n : ℝ) - 2 * r) ^ D)) := by fun_prop
    simpa using this.tendsto 0
  have h2 : ∀ᶠ r : ℝ in 𝓝 0, r < 1 / (2 * n) := gt_mem_nhds (by positivity)
  obtain ⟨r, ⟨h3, h4⟩, h5⟩ := (((h1.eventually (gt_mem_nhds hω)).and h2).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨r, h5, ?_, h3.le⟩
  rw [lt_div_iff₀ (by positivity)] at h4
  rw [le_div_iff₀ hn']; linarith

set_option maxHeartbeats 400000 in
/-- **Choice of the parameters.** -/
theorem exists_sizes {ρ : Pt d → ℝ} (hρ : IsDensity ρ) {Y : Pt d → ℝ × EuclideanSpace ℝ (Fin d)}
    (hY : ContinuousOn Y (box d)) (hYt : ∀ z ∈ box d, Timelike (Y z)) {c : ℝ} (hc : IsSlabConst d c)
    (m : ℝ) {ε : ℝ} (hε : 0 < ε) {ρ₁ : Pt d → ℝ} (hρ₁ : Measurable ρ₁)
    (hρe : ∀ z ∈ box d, ρ₁ z = ρ z)
    [IsProbabilityMeasure (mass ρ₁)] :
    ∃ (J : Type) (_ : Fintype J) (C : ℝ) (𝒬 : Pieces d C J ρ₁) (S : Sizes C) (K : ℝ),
      ∀ σ, ∀ hσ : IsCompetitor σ, flux σ (fun z => ρ z • Y z) ≤ m → ∀ N : ℕ, 1 ≤ N →
        ∃ (t : Idx d) (p q : Fin d → ℤ) (hp : p ∈ cells d S.m) (hq : q ∈ cells d S.m),
          ∫ x, (𝒬.scheme S hρ₁ hσ t hp hq).H x ∂Measure.pi (fun _ : Fin N => marked ρ₁) ≤
            -(N / (d + 1) * Real.log N) + N * (dualEnergy ρ Y + c + m - 1 + 11 * ε) + K := by
  have hbox : (box d).Nonempty := ⟨0, by constructor <;> intro i <;> simp⟩
  have hρc : ContinuousOn ρ (box d) := hρ.continuousOn.mono box_subset_slab
  have hρ0 : ∀ z ∈ box d, 0 < ρ z := fun z hz => hρ.pos z (box_subset_slab hz)
  let g : Pt d → ℝ := fun z => -(1 / 2 * Real.log (q (Y z))) - 1 / (d + 1) * Real.log (ρ z)
  have hg : ContinuousOn g (box d) := by
    have h1 : ContinuousOn (fun z => Real.log (q (Y z))) (box d) :=
      (continuous_q.comp_continuousOn hY).log fun z hz => (hYt z hz).q_pos.ne'
    have h2 : ContinuousOn (fun z => Real.log (ρ z)) (box d) := hρc.log fun z hz => (hρ0 z hz).ne'
    exact (continuousOn_const.mul h1).neg.sub (continuousOn_const.mul h2)
  have hV : ContinuousOn (fun z => ρ z • Y z) (box d) := hρc.smul hY
  -- uniform bounds
  obtain ⟨C, hC, hch⟩ := exists_charts hY hYt
  obtain ⟨G₀, hG₀⟩ := isCompact_box.exists_bound_of_continuousOn hg
  obtain ⟨Λ', hΛ'⟩ := isCompact_box.exists_bound_of_continuousOn hρc
  set Λ := max Λ' 1 with hΛd
  have hΛ : ∀ z ∈ box d, ρ z ≤ Λ := fun z hz =>
    (le_abs_self _).trans ((hΛ' z hz).trans (le_max_left _ _))
  have hΛ1 : 1 ≤ Λ := le_max_right _ _
  have hlen : ContinuousOn (fun z => len (Y z)) (box d) := (continuous_q.comp_continuousOn hY).sqrt
  obtain ⟨L, hL'⟩ := isCompact_box.exists_bound_of_continuousOn hlen
  have hL : ∀ z ∈ box d, len (Y z) ≤ L := fun z hz => (le_abs_self _).trans (hL' z hz)
  have hL0 : 0 ≤ L := by obtain ⟨z, hz⟩ := hbox; exact (norm_nonneg _).trans (hL' z hz)
  have hG0 : 0 ≤ G₀ := by obtain ⟨z, hz⟩ := hbox; exact (norm_nonneg _).trans (hG₀ z hz)
  obtain ⟨κ₀, hκ₀⟩ := eventually_atTop.1 (hc.high ε hε)
  obtain ⟨R, hR0, hR⟩ := exists_rest_bound d hΛ1 hε
  set c₀ := c + ε - 1 with hc₀
  set A₀ := G₀ + |c₀| + R with hA₀
  have hA0 : 0 ≤ A₀ := by positivity
  -- the cubes
  obtain ⟨ω, hω, hωε, hωA⟩ : ∃ ω > 0, ω ≤ ε ∧ A₀ * (2 * ω) ≤ ε := by
    refine ⟨min ε (ε / (2 * (A₀ + 1))), by positivity, min_le_left _ _, ?_⟩
    calc A₀ * (2 * min ε (ε / (2 * (A₀ + 1)))) ≤ A₀ * (2 * (ε / (2 * (A₀ + 1)))) := by
          gcongr; exact min_le_right _ _
      _ = A₀ / (A₀ + 1) * ε := by field_simp
      _ ≤ 1 * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε.le
          rw [div_le_one (by linarith)]; linarith
      _ = ε := one_mul _
  obtain ⟨n1, hn1⟩ := exists_fine hρc hω
  obtain ⟨n2, hn2⟩ := exists_fine hg hω
  obtain ⟨n3, hn3⟩ := exists_fine hV hω
  obtain ⟨n, hn, hn1', hn2', hn3'⟩ : ∃ n : ℕ, 0 < n ∧ n1 ≤ n ∧ n2 ≤ n ∧ n3 ≤ n :=
    ⟨n1 + n2 + n3 + 1, by omega, by omega, by omega, by omega⟩
  replace hn1 := hn1 n hn1' hn
  replace hn2 := hn2 n hn2' hn
  replace hn3 := hn3 n hn3' hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmin : ∀ κ : Fin (d + 1) → Fin n, ∃ x ∈ Leaves.cell n κ, ∀ z ∈ Leaves.cell n κ, ρ x ≤ ρ z :=
      by
    intro κ
    refine IsCompact.exists_isMinOn isCompact_Icc ?_ (hρc.mono (Leaves.cell_subset_box κ))
    exact nonempty_Icc.2 fun i => by simp only; gcongr; linarith
  choose x hxc hxm using hmin
  have hxb : ∀ κ, x κ ∈ box d := fun κ => Leaves.cell_subset_box κ (hxc κ)
  choose 𝒞 h𝒞 using fun κ => hch (x κ) (hxb κ)
  have hsub : ∀ κ, hcell (d := d) n κ ⊆ box d := fun κ =>
    (hcell_sub_cell κ).trans (Leaves.cell_subset_box κ)
  obtain ⟨r', hr', hr2, hrω⟩ := exists_margin (d + 1) n hn Λ hω
  let 𝒬 : Pieces d C (Fin (d + 1) → Fin n) ρ₁ :=
    { B := hcell n
      𝒞 := 𝒞
      r := fun κ => ρ (x κ)
      meas := measurableSet_hcell
      sub := hsub
      disj := fun κ κ' h => disjoint_hcell hn h
      r_pos := fun κ => hρ0 _ (hxb κ)
      r_le := fun κ z hz => by rw [hρe z (hsub κ hz)]; exact hxm κ z (hcell_sub_cell κ hz) }
  -- the sizes
  have hmar := mar_nonneg (d := d) hC
  set T₂ := 2 * (mar d C + d + 2) with hT₂
  have hT0 : 0 ≤ T₂ := by positivity
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℕ, 0 < k ∧ T₂ * (|m| / ε + 1) ≤ k := by
    obtain ⟨k, hk⟩ := exists_nat_ge (T₂ * (|m| / ε + 1))
    exact ⟨k + 1, by omega, hk.trans (by push_cast; linarith)⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have ha1 : T₂ / k ≤ 1 := by
    rw [div_le_one hkR]
    refine le_trans ?_ hk
    have : 0 ≤ |m| / ε := by positivity
    nlinarith
  have ha2 : T₂ / k * |m| ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hkR]
    have h1 : T₂ * |m| = ε * (T₂ * (|m| / ε)) := by field_simp
    have h2 : T₂ * (|m| / ε) ≤ k := le_trans (by nlinarith) hk
    rw [h1]; exact mul_le_mul_of_nonneg_left h2 hε.le
  obtain ⟨e, he⟩ : ∃ e : ℕ, κ₀ ≤ (2 * e + 1) / k := by
    obtain ⟨e, he⟩ := exists_nat_ge (κ₀ * k)
    refine ⟨e, ?_⟩
    rw [le_div_iff₀ hkR]
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith
  obtain ⟨C₁', hC₁'⟩ := hκ₀ _ he
  set C₁ := max C₁' 0 with hC₁d
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  set b := (e : ℝ) + k + mar d C + C + d + 4 with hb
  have hb0 : 0 < b := by positivity
  set a₀ := r' / ((C + 1) * (b + 3)) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  set E₃ : ℝ := (2 * e + 1) ^ d * ((d * (4 * e)) ^ 2 * 2) with hE₃
  have hE₃0 : 0 ≤ E₃ := by positivity
  obtain ⟨mm, hmm⟩ := exists_nat_ge (L * E₃ / (a₀ * ε))
  have hmR : (0 : ℝ) < mm + 1 := by positivity
  set w := a₀ / (mm + 1) with hw
  have hw0 : 0 < w := by positivity
  let S : Sizes C :=
    { k := k
      e := e
      m := mm
      w := w
      δ := min (1 / 2) (ε * (k * w) / (3 * (L + 1)))
      hC := hC
      hk := hk0
      hw := hw0
      hδ := by positivity
      hδ1 := min_le_left _ _ }
  have hrad : rad d C k e mm = 2 * mm + b := by rw [rad, hb]; ring
  have hmargin : C * (w * (rad d C k e mm + 1)) ≤ r' := by
    have h1 : 2 * (mm : ℝ) + b + 1 ≤ (mm + 1) * (b + 3) := by nlinarith
    calc C * (w * (rad d C k e mm + 1)) ≤ C * (w * ((mm + 1) * (b + 3))) := by
          rw [hrad]; gcongr
      _ = C * (a₀ * (b + 3)) := by rw [hw]; field_simp
      _ = C / (C + 1) * r' := by rw [ha₀]; field_simp
      _ ≤ 1 * r' := by
          refine mul_le_mul_of_nonneg_right ?_ hr'.le
          rw [div_le_one (by linarith)]; linarith
      _ = r' := one_mul _
  -- the shares
  have hvol := fun κ => volume_real_hcell (d := d) hn κ
  have hi := profile_integrableOn hρc
  have hfin : ∀ κ, volume (hcell (d := d) n κ) ≠ ∞ := fun κ =>
    ((measure_mono (hsub κ)).trans_lt isCompact_box.measure_lt_top).ne
  have hsh0 : ∀ κ, 0 ≤ 𝒬.share S κ := fun κ =>
    mul_nonneg (𝒬.r_pos κ).le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hw0.le _))
  have hrad1 : 1 ≤ rad d C k e mm := by
    rw [hrad]
    have h1 : (0 : ℝ) ≤ mm := Nat.cast_nonneg _
    have h2 : 4 ≤ b := by
      rw [hb]
      have : 0 ≤ (e : ℝ) + k + mar d C + C + d := by positivity
      linarith
    linarith
  have hsh1 : ∀ κ, 𝒬.share S κ ≤ ∫ z in hcell n κ, ρ z := by
    intro κ
    have h1 := card_good_le (𝒞 κ) hw0 hrad1 (hfin κ) (𝒬.anchors S κ)
      fun c hc => (Pieces.mem_anchors 𝒬 S).1 hc
    refine (mul_le_mul_of_nonneg_left h1 (𝒬.r_pos κ).le).trans ?_
    have h2 : ∫ _ in hcell (d := d) n κ, ρ (x κ) ≤ ∫ z in hcell n κ, ρ z :=
      setIntegral_mono_on (integrableOn_const (hfin κ)) (hi.mono_set (hsub κ))
        (measurableSet_hcell κ)
        fun z hz => hxm κ z (hcell_sub_cell κ hz)
    refine le_trans (le_of_eq ?_) h2
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hsh2 : ∀ κ, ∫ z in hcell n κ, ρ z ≤ 𝒬.share S κ + ω * (1 / (n : ℝ)) ^ (d + 1) +
      Λ * ((1 / (n : ℝ)) ^ (d + 1) - (1 / (n : ℝ) - 2 * r') ^ (d + 1)) := by
    intro κ
    have h1 := le_card_good (𝒞 κ) hw0 hmargin hC (𝒬.anchors S κ)
      (fun c hc => (Pieces.mem_anchors 𝒬 S).2 hc) (I := innerCube n r' κ)
      fun z hz y hy => mem_of_inner hz hy
    rw [volume_real_inner hr2] at h1
    have h2 : ∫ z in hcell n κ, ρ z ≤ ∫ _ in hcell (d := d) n κ, (ρ (x κ) + ω) :=
      setIntegral_mono_on (hi.mono_set (hsub κ)) (integrableOn_const (hfin κ))
        (measurableSet_hcell κ)
        fun z hz => by
          have := hn1 κ z (hcell_sub_cell κ hz) (x κ) (hxc κ)
          rw [Real.dist_eq] at this
          linarith [le_abs_self (ρ z - ρ (x κ))]
    rw [setIntegral_const, smul_eq_mul, hvol] at h2
    have h3 : ρ (x κ) * (1 / (n : ℝ) - 2 * r') ^ (d + 1) ≤ 𝒬.share S κ :=
      mul_le_mul_of_nonneg_left h1 (𝒬.r_pos κ).le
    have h4 : (1 / (n : ℝ) - 2 * r') ^ (d + 1) ≤ (1 / (n : ℝ)) ^ (d + 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have h5 := mul_le_mul_of_nonneg_right (hΛ _ (hxb κ)) (sub_nonneg.2 h4)
    linarith
  have hM1 : ∑ κ, ∫ z in hcell (d := d) n κ, ρ z = 1 :=
    (sum_integral_hcell hn hi).trans hρ.integral_eq_one
  set Θ := 1 - ∑ κ, 𝒬.share S κ with hΘ
  have hΘ0 : 0 ≤ Θ := by
    rw [hΘ, ← hM1]; exact sub_nonneg.2 (Finset.sum_le_sum fun κ _ => hsh1 κ)
  have hΘ1 : Θ ≤ 2 * ω := by
    have h1 := Finset.sum_le_sum fun κ (_ : κ ∈ Finset.univ) => hsh2 κ
    rw [hM1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul, Nat.cast_pow] at h1
    have h2 : (n : ℝ) ^ (d + 1) * (ω * (1 / (n : ℝ)) ^ (d + 1)) = ω := by
      rw [one_div, inv_pow]; field_simp
    rw [hΘ]; linarith
  have hsum1 : ∑ κ, 𝒬.share S κ ≤ 1 := by linarith
  -- the errors
  have herr : ∀ κ, len (Y (x κ)) / (k * w) *
      (3 * S.δ + Pieces.flatErr d S / ((2 * S.m + 1) ^ d) ^ 2) ≤
      2 * ε := by
    intro κ
    have hkw : 0 < k * w := by positivity
    have h1 : L / (k * w) * (3 * S.δ) ≤ ε := by
      have : S.δ ≤ ε * (k * w) / (3 * (L + 1)) := min_le_right _ _
      calc L / (k * w) * (3 * S.δ) ≤ L / (k * w) * (3 * (ε * (k * w) / (3 * (L + 1)))) := by gcongr
        _ = L / (L + 1) * ε := by field_simp
        _ ≤ 1 * ε := by
            refine mul_le_mul_of_nonneg_right ?_ hε.le
            rw [div_le_one (by linarith)]; linarith
        _ = ε := one_mul _
    have h2 : L / (k * w) * (Pieces.flatErr d S / ((2 * S.m + 1) ^ d) ^ 2) ≤ ε := by
      have h3 : Pieces.flatErr d S / ((2 * S.m + 1) ^ d) ^ 2 ≤ E₃ / (2 * mm + 1) ^ 2 := flatErr_le S
      have h4 : E₃ / (2 * (mm : ℝ) + 1) ^ 2 ≤ E₃ / (mm + 1) ^ 2 := by
        have : (0 : ℝ) ≤ mm := Nat.cast_nonneg _
        gcongr; linarith
      have h5 : L * E₃ ≤ mm * (a₀ * ε) := (div_le_iff₀ (by positivity)).1 hmm
      calc _ ≤ L / (k * w) * (E₃ / (mm + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
        _ = L * E₃ / (k * (a₀ * (mm + 1))) := by rw [hw]; field_simp
        _ ≤ ε := by
            rw [div_le_iff₀ (by positivity)]
            have h6 : ε * (1 * (a₀ * (mm + 1))) ≤ ε * (k * (a₀ * (mm + 1))) := by gcongr
            have : 0 < ε * a₀ := by positivity
            linarith
    have h3 : 0 ≤ 3 * S.δ + Pieces.flatErr d S / ((2 * S.m + 1) ^ d) ^ 2 := by
      have := S.hδ
      unfold Pieces.flatErr; positivity
    calc _ ≤ L / (k * w) * (3 * S.δ + Pieces.flatErr d S / ((2 * S.m + 1) ^ d) ^ 2) := by
          have := hL _ (hxb κ)
          gcongr
      _ ≤ _ := by rw [mul_add]; linarith
  -- conclusion
  refine ⟨_, inferInstance, C, 𝒬, S, ∑ κ, (𝒬.anchors S κ).card * C₁, fun σ hσ hm N hN => ?_⟩
  obtain ⟨t, p, q, hp, hq, h⟩ := 𝒬.exists_scheme_mean_le S hρ₁ hσ (ℓ := fun κ => len (Y (x κ)))
    (fun κ => len_pos (hYt _ (hxb κ))) (c' := c + ε) hC₁
    (fun n => (hC₁' n).trans (add_le_add le_rfl (le_max_left _ _))) (R := R) (t₀ := ε)
    (fun hT N hN => hR hρ₁ (fun z hz => (hρe z hz).trans_le (hΛ z hz)) hT hN) hN
  refine ⟨t, p, q, hp, hq, h.trans ?_⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hN0)) le_rfl
  -- the flux
  set X := ∑ κ, ρ (x κ) * len (Y (x κ)) * 𝒬.axisFlux σ κ with hX
  have hX1 : X ≤ m + 2 * ω := by
    have h1 := sum_flux_le hn hσ hV (V' := fun κ => ρ (x κ) • Y (x κ)) hω.le fun κ z hz => by
      rw [← dist_eq_norm]; exact hn3 κ _ (hxc κ) _ (hcell_sub_cell κ hz)
    refine le_trans (le_of_eq ?_) (h1.trans (by linarith))
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Pieces.axisFlux, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have e1 : ρ (x κ) • Y (x κ) =
        ρ (x κ) • len (Y (x κ)) • split ((𝒬.𝒞 κ).φ (Pi.single 0 1)) := congrArg _ (h𝒞 κ).symm
    simp only
    rw [e1, pair_smul_right, pair_smul_right, mul_assoc]
  have hm0 : 0 ≤ m := (flux_nonneg hρ hσ hYt).trans hm
  have hX2 : (1 + T₂ / k) * X ≤ m + 5 * ε := by
    have h0 : 0 ≤ T₂ / k := by positivity
    rw [abs_of_nonneg hm0] at ha2
    have h1 := mul_le_mul_of_nonneg_left hX1 (by linarith : 0 ≤ 1 + T₂ / k)
    have h2 := mul_le_mul_of_nonneg_right ha1 (by linarith : 0 ≤ 2 * ω)
    linarith
  -- the entropy
  have hE := sum_entropy_le hn hρc (fun z hz => (hρ0 z hz).le) hρ.integral_eq_one hg
    (a := 𝒬.share S) (g' := fun κ => g (x κ)) (ω := ω) (G₀ := G₀) (c₀ := c₀) hsh1
    (fun κ z hz => by
      have := hn2 κ (x κ) (hxc κ) z (hcell_sub_cell κ hz)
      rw [Real.dist_eq] at this
      linarith [le_abs_self (g (x κ) - g z)])
    fun κ => hG₀ _ (hxb κ)
  have hrate : ∑ κ, 𝒬.rate S σ (fun κ => len (Y (x κ))) (c + ε) κ ≤
      (1 + T₂ / k) * X + ∑ κ, 𝒬.share S κ * (g (x κ) + c₀) + 2 * ε := by
    have h1 : ∀ κ, 𝒬.rate S σ (fun κ => len (Y (x κ))) (c + ε) κ ≤
        (1 + T₂ / k) * (ρ (x κ) * len (Y (x κ)) * 𝒬.axisFlux σ κ) +
          𝒬.share S κ * (g (x κ) + c₀) + 𝒬.share S κ * (2 * ε) := by
      intro κ
      have h2 := mul_le_mul_of_nonneg_left (herr κ) (hsh0 κ)
      have h3 : 𝒬.rate S σ (fun κ => len (Y (x κ))) (c + ε) κ =
          (1 + T₂ / k) * (ρ (x κ) * len (Y (x κ)) * 𝒬.axisFlux σ κ) +
          𝒬.share S κ * (g (x κ) + c₀) + 𝒬.share S κ *
            (len (Y (x κ)) / (k * w) * (3 * S.δ + Pieces.flatErr d S / ((2 * S.m + 1) ^ d) ^ 2)) :=
                by
        simp only [Pieces.rate, g]
        rw [log_len (hYt _ (hxb κ)), hc₀, hT₂]
        change ρ (x κ) * _ * (1 + 2 * (mar d C + d + 2) / k) * _ + 𝒬.share S κ *
          (len (Y (x κ)) / (k * w) * _ + (c + ε) - 1 - _ - _ * Real.log (ρ (x κ))) = _
        ring
      rw [h3]; linarith
    refine (Finset.sum_le_sum fun κ _ => h1 κ).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_right hsum1 (by linarith : 0 ≤ 2 * ε)
    linarith
  have hdual : dualEnergy ρ Y = ∫ z in box d, ρ z * g z := rfl
  have hΘA : (G₀ + |c₀|) * Θ + Θ * R ≤ ε := by
    calc _ = A₀ * Θ := by rw [hA₀]; ring
      _ ≤ A₀ * (2 * ω) := mul_le_mul_of_nonneg_left hΘ1 hA0
      _ ≤ ε := hωA
  rw [← hdual, ← hΘ] at hE
  rw [← hΘ]
  linarith

/-- **The upper bound.** -/
theorem upper {ρ : Pt d → ℝ} (hρ : IsDensity ρ) {Y : Pt d → ℝ × EuclideanSpace ℝ (Fin d)}
    (hY : ContinuousOn Y (box d)) (hYt : ∀ z ∈ box d, Timelike (Y z)) {c : ℝ} (hc : IsSlabConst d c)
    (m : ℝ) {η s₁ : ℝ} (hη : 0 < η) (hs₁ : 0 < s₁) :
    ∃ s ∈ Ioo 0 s₁, HighProb ρ fun N x =>
      volume (followed s x fun σ => flux σ (fun z => ρ z • Y z) ≤ m) ≤ ENNReal.ofReal
        (Real.exp (-(N / (d + 1) * Real.log N) + N * (dualEnergy ρ Y + c + m - 1 + η))) := by
  classical
  have hρc : ContinuousOn ρ (box d) := hρ.continuousOn.mono box_subset_slab
  set ρ₁ : Pt d → ℝ := (box d).indicator ρ with hρ₁d
  have hρ₁ : Measurable ρ₁ := by
    have h' := hρc.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_box
    rwa [show (box d).piecewise ρ (fun _ => 0) = ρ₁ from piecewise_eq_indicator] at h'
  have hρe : ∀ z ∈ box d, ρ₁ z = ρ z := fun z hz => indicator_of_mem hz _
  have hmass : mass ρ = mass ρ₁ := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_box] with z hz
    rw [hρe z hz]
  have hprob : IsProbabilityMeasure (mass ρ₁) := hmass ▸ isProbabilityMeasure_mass hρ
  have hε : 0 < η / 16 := by positivity
  set ε := η / 16 with hεd
  obtain ⟨J, _, C, 𝒬, S, K, hS⟩ := exists_sizes hρ hY hYt hc m hε hρ₁ hρe
  have hδ1 : S.δ ≤ 1 := S.hδ1.trans (by norm_num)
  refine ⟨min S.w (s₁ / 2), ⟨lt_min S.hw (by positivity),
      (min_le_right _ _).trans_lt (by linarith)⟩,
    1, one_pos, ?_⟩
  set s := min S.w (s₁ / 2) with hsd
  have hs0 : 0 < s := lt_min S.hw (by positivity)
  obtain ⟨F, hF, hFr⟩ := exists_representatives 𝒬.𝒞 S.hw S.hδ S.k
    (fun σ => flux σ (fun z => ρ z • Y z) ≤ m)
  have hK : ∀ᶠ N : ℕ in atTop, K ≤ ε * N :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop _
  have hFl : ∀ᶠ N : ℕ in atTop, Real.log (F.card + 1) ≤ ε * N :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop _
  filter_upwards [scheme_concentration S.hδ hδ1 (measurable_fst (α := Pt d) (β := ℝ)) (marked ρ₁)
    (𝒬.all S).card hε F, hK, hFl, eventually_ge_atTop 1] with N h1 h2 h3 h4
  have hE := fun σ : F => hS σ (hF σ σ.2).1 (hF σ σ.2).2 N h4
  choose t p q hp hq hE using hE
  have h5 := h1 (fun σ => {x // x ∈ 𝒬.ofPhase S (t σ)})
    (fun σ => by rw [Fintype.card_coe]; exact Finset.card_le_card (Finset.filter_subset _ _))
    fun σ => 𝒬.scheme S hρ₁ (hF σ σ.2).1 (t σ) (hp σ) (hq σ)
  rw [one_mul, hmass]
  refine (measure_marks_le (mass ρ₁) (volume.restrict (Icc (0 : ℝ) 1)) fun x hx => ?_).trans h5
  by_contra hcon
  refine hx ?_
  simp only [mem_ofPred_eq, not_exists, not_le] at hcon
  set X : ℝ := -(N / (d + 1) * Real.log N) + N * (dualEnergy ρ Y + c + m - 1 + 13 * ε) with hXd
  have hcov : (followed s (fun i => (x i).1) fun σ => flux σ (fun z => ρ z • Y z) ≤ m) ⊆
      ⋃ σ : F, {l | l ∈ labelings (rel (markR Prod.fst) x) 0 1 ∧
        ∀ y, ∀ i, x i ∈ (𝒬.scheme S hρ₁ (hF σ σ.2).1 (t σ) (hp σ) (hq σ)).S y →
          (𝒬.scheme S hρ₁ (hF σ σ.2).1 (t σ) (hp σ) (hq σ)).A y (x i) ≤ l i ∧
          l i ≤ (𝒬.scheme S hρ₁ (hF σ σ.2).1 (t σ) (hp σ) (hq σ)).B y (x i)} := by
    rintro l ⟨hl, σ, hσ, hf, hQ⟩
    obtain ⟨σ', hσ', hmo⟩ := hFr σ hσ hQ
    refine mem_iUnion.2 ⟨⟨σ', hσ'⟩, ⟨fun i j hij => hl.1 i j (minkR_sub_torusR hij), hl.2⟩, ?_⟩
    intro y i hi
    have h6 := env_of_follows (𝒬.𝒞 y.1.1) S.hC S.hw S.hδ S.hδ1 hσ (𝒬.sub _)
      (Pieces.mem_ofPhase y.2).1 (hp ⟨σ', hσ'⟩) (hq ⟨σ', hσ'⟩) hs0 (min_le_left _ _)
      (fun j => ⟨hl.2.1 j, hl.2.2 j⟩) hf (j := i) hi.1
    rw [← hmo] at h6
    exact h6
  refine (measure_mono hcov).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have h6 : ∀ σ : F, volume {l | l ∈ labelings (rel (markR Prod.fst) x) 0 1 ∧
        ∀ y, ∀ i, x i ∈ (𝒬.scheme S hρ₁ (hF σ σ.2).1 (t σ) (hp σ) (hq σ)).S y →
          (𝒬.scheme S hρ₁ (hF σ σ.2).1 (t σ) (hp σ) (hq σ)).A y (x i) ≤ l i ∧
          l i ≤ (𝒬.scheme S hρ₁ (hF σ σ.2).1 (t σ) (hp σ) (hq σ)).B y (x i)} ≤
      ENNReal.ofReal (Real.exp X) := by
    intro σ
    refine (Scheme.volume_le _ S.hδ hδ1 x).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have h7 := hcon σ
    have h8 := hE σ
    rw [hXd]; linarith
  refine (Finset.sum_le_sum fun σ _ => h6 σ).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 : (F.card : ℝ) ≤ Real.exp (ε * N) := by
    refine le_trans ?_ ((Real.log_le_iff_le_exp (by positivity)).1 h3)
    linarith
  calc F.card * Real.exp X ≤ Real.exp (ε * N) * Real.exp X := by gcongr
    _ = Real.exp (ε * N + X) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        have h8 : η = 16 * ε := by rw [hεd]; ring
        rw [hXd, h8]
        nlinarith)

end EntropicTime.RankLimit
