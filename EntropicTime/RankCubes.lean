module

public import Mathlib
public import EntropicTime.RankMean

/-!
# Small cubes, motifs

Small cubes of the box, flux and entropy of a field frozen in each cube, finiteness of the motifs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.RankLimit
variable {d : ℕ}

/-! ### Small cubes -/

/-- The half-open cubes of side `1 / n` of the box. -/
noncomputable def hcell (n : ℕ) (κ : Fin (d + 1) → Fin n) : Set (Pt d) :=
  univ.pi fun i => Ico ((κ i : ℝ) / n) (((κ i : ℝ) + 1) / n)

lemma hcell_sub_cell {n : ℕ} (κ : Fin (d + 1) → Fin n) : hcell n κ ⊆ Leaves.cell n κ :=
  fun _ hz => ⟨fun i => (hz i (mem_univ i)).1, fun i => (hz i (mem_univ i)).2.le⟩

lemma measurableSet_hcell {n : ℕ} (κ : Fin (d + 1) → Fin n) : MeasurableSet (hcell n κ) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma mem_hcell {n : ℕ} (hn : 0 < n) {κ : Fin (d + 1) → Fin n} {z : Pt d} :
    z ∈ hcell n κ ↔ ∀ i, ⌊z i * n⌋ = (κ i : ℤ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [hcell, mem_univ_pi, mem_Ico, div_le_iff₀ hn', lt_div_iff₀ hn', Int.floor_eq_iff,
    Int.cast_natCast]

lemma disjoint_hcell {n : ℕ} (hn : 0 < n) {κ κ' : Fin (d + 1) → Fin n} (h : κ ≠ κ') :
    Disjoint (hcell n κ) (hcell n κ') := by
  refine disjoint_left.2 fun z h1 h2 => h (funext fun i => Fin.ext ?_)
  have := ((mem_hcell hn).1 h1 i).symm.trans ((mem_hcell hn).1 h2 i)
  exact_mod_cast this

lemma iUnion_hcell {n : ℕ} (hn : 0 < n) :
    ⋃ κ, hcell (d := d) n κ = univ.pi fun _ => Ico (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  ext z
  constructor
  · intro hz
    obtain ⟨κ, hκ⟩ := mem_iUnion.1 hz
    intro i _
    have h1 := hκ i (mem_univ i)
    refine ⟨le_trans (by positivity) h1.1, h1.2.trans_le ?_⟩
    rw [div_le_one hn']
    exact_mod_cast (κ i).2
  · intro hz
    have h1 : ∀ i, 0 ≤ ⌊z i * n⌋ := fun i =>
      Int.floor_nonneg.2 (mul_nonneg (hz i (mem_univ i)).1 hn'.le)
    have h2 : ∀ i, ⌊z i * n⌋ < n := fun i => by
      rw [Int.floor_lt]; push_cast; nlinarith [(hz i (mem_univ i)).2]
    refine mem_iUnion.2 ⟨fun i => ⟨⌊z i * n⌋.toNat, by have := h1 i; have := h2 i; omega⟩, ?_⟩
    rw [mem_hcell hn]
    intro i
    simp [Int.toNat_of_nonneg (h1 i)]

lemma box_ae_eq : box d =ᵐ[volume] univ.pi fun _ => Ico (0 : ℝ) 1 := by
  rw [box]
  exact (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin (d + 1) => (volume : Measure ℝ))
    (f := 0) (g := 1)).symm

lemma sum_integral_hcell {n : ℕ} (hn : 0 < n) {f : Pt d → ℝ} (hf : IntegrableOn f (box d)) :
    ∑ κ, ∫ z in hcell n κ, f z = ∫ z in box d, f z := by
  rw [setIntegral_congr_set box_ae_eq, ← iUnion_hcell hn,
    integral_iUnion_fintype (fun κ => measurableSet_hcell κ) (fun κ κ' h => disjoint_hcell hn h)
      fun κ => hf.mono_set ((hcell_sub_cell κ).trans (Leaves.cell_subset_box κ))]

lemma volume_real_hcell {n : ℕ} (hn : 0 < n) (κ : Fin (d + 1) → Fin n) :
    volume.real (hcell n κ) = (1 / (n : ℝ)) ^ (d + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Measure.real, hcell, Real.volume_pi_Ico]
  have : ∀ i, ((κ i : ℝ) + 1) / n - (κ i : ℝ) / n = 1 / n := fun i => by ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]

/-- The points of the cube at distance more than `r` of the complement. -/
noncomputable def innerCube (n : ℕ) (r : ℝ) (κ : Fin (d + 1) → Fin n) : Set (Pt d) :=
  univ.pi fun i => Ioo ((κ i : ℝ) / n + r) (((κ i : ℝ) + 1) / n - r)

lemma mem_of_inner {n : ℕ} {r : ℝ} {κ : Fin (d + 1) → Fin n} {z : Pt d} (hz : z ∈ innerCube n r κ)
    {y : Pt d} (hy : ‖y - z‖ ≤ r) : y ∈ hcell n κ := by
  intro i _
  have h1 := hz i (mem_univ i)
  have h2 := abs_le.1 ((norm_le_pi_norm (y - z) i).trans hy)
  rw [Pi.sub_apply] at h2
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

lemma volume_real_inner {n : ℕ} {r : ℝ} (hr : 2 * r ≤ 1 / n) (κ : Fin (d + 1) → Fin n) :
    volume.real (innerCube n r κ) = (1 / (n : ℝ) - 2 * r) ^ (d + 1) := by
  rw [Measure.real, innerCube, Real.volume_pi_Ioo]
  have : ∀ i, ((κ i : ℝ) + 1) / n - r - ((κ i : ℝ) / n + r) = 1 / n - 2 * r := fun i => by ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]

lemma dist_cell {n : ℕ} {κ : Fin (d + 1) → Fin n} {x y : Pt d}
    (hx : x ∈ Leaves.cell n κ) (hy : y ∈ Leaves.cell n κ) : dist x y ≤ 1 / n := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have a1 := hx.1 i; have a2 := hx.2 i; have b1 := hy.1 i; have b2 := hy.2 i
  simp only at a1 a2 b1 b2
  have : ((κ i : ℝ) + 1) / n = (κ i : ℝ) / n + 1 / n := by ring
  rw [this] at a2 b2
  rw [Real.dist_eq, abs_le]; constructor <;> linarith

/-! ### Flux and entropy of the pieces -/

/-- The total variation in time of a competitor is at most one. -/
lemma integral_grad_fst_le {σ : Pt d → ℝ} (hσ : IsCompetitor σ) :
    ∫ z in box d, (grad σ z).1 ≤ 1 := by
  have hc : ContinuousOn (fun z => (grad σ z).1) (box d) :=
    ((continuousOn_grad hσ.smooth).mono box_subset_slab).fst
  rw [profile_fubini hc]
  have hline : ∀ (y : Fin d → ℝ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → (Fin.cons t y : Pt d) ∈ slab d :=
    fun y t ht => by simpa [slab] using ht
  have hcont : ∀ y : Fin d → ℝ, Continuous fun t : ℝ => (Fin.cons t y : Pt d) := fun y =>
    continuous_pi fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp <;> fun_prop
  have h1 : ∀ y, ∫ t in (0 : ℝ)..1, (grad σ (Fin.cons t y)).1 ≤ 1 := by
    intro y
    have hg : ContinuousOn (fun t : ℝ => (grad σ (Fin.cons t y)).1) (Icc 0 1) :=
      ((continuousOn_grad hσ.smooth).fst).comp (hcont y).continuousOn (hline y)
    have hs : ContinuousOn (fun t : ℝ => σ (Fin.cons t y)) (Icc 0 1) :=
      hσ.smooth.continuousOn.comp (hcont y).continuousOn (hline y)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hs
      (fun t ht => profile_hasDerivAt_line hσ.smooth y ht)
      (hg.intervalIntegrable_of_Icc zero_le_one)]
    have a := (hσ.mem_Icc _ (hline y 1 ⟨zero_le_one, le_rfl⟩)).2
    have b := (hσ.mem_Icc _ (hline y 0 ⟨le_rfl, zero_le_one⟩)).1
    linarith
  by_cases hi : IntegrableOn (fun y : Fin d → ℝ => ∫ t in (0 : ℝ)..1, (grad σ (Fin.cons t y)).1)
      (Icc 0 1)
  · refine (setIntegral_mono hi (integrableOn_const (by simp [Real.volume_Icc_pi])) h1).trans ?_
    simp [Measure.real, Real.volume_Icc_pi]
  · rw [integral_undef hi]; exact zero_le_one

lemma pair_le_of_norm {g V V' : ℝ × EuclideanSpace ℝ (Fin d)} (hg : Causal g) {ω : ℝ}
    (h : ‖V - V'‖ ≤ ω) : pair g V ≤ pair g V' + 2 * ω * g.1 := by
  have h1 : pair g V - pair g V' = g.1 * (V - V').1 + inner ℝ g.2 (V - V').2 := by
    simp only [pair, Prod.fst_sub, Prod.snd_sub, inner_sub_right]; ring
  have h2 : (V - V').1 ≤ ω := (le_abs_self _).trans ((norm_fst_le (V - V')).trans h)
  have h3 : inner ℝ g.2 (V - V').2 ≤ g.1 * ω :=
    (real_inner_le_norm _ _).trans (mul_le_mul hg ((norm_snd_le (V - V')).trans h) (norm_nonneg _)
      hg.fst_nonneg)
  have h4 := mul_le_mul_of_nonneg_left h2 hg.fst_nonneg
  linarith

lemma flux_nonneg {ρ σ : Pt d → ℝ} (hρ : IsDensity ρ) (hσ : IsCompetitor σ)
    {Y : Pt d → ℝ × EuclideanSpace ℝ (Fin d)} (hYt : ∀ z ∈ box d, Timelike (Y z)) :
    0 ≤ flux σ fun z => ρ z • Y z := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_box_interior (d := d)] with z hz
  rw [Pi.zero_apply, pair_smul_right]
  exact mul_nonneg (hρ.pos z (box_subset_slab hz.1)).le
    (pair_nonneg (causal_grad hσ hz.2) (hYt z hz.1).causal)

/-- The flux through the piecewise constant field. -/
lemma sum_flux_le {n : ℕ} (hn : 0 < n) {σ : Pt d → ℝ} (hσ : IsCompetitor σ)
    {V : Pt d → ℝ × EuclideanSpace ℝ (Fin d)} (hV : ContinuousOn V (box d))
    {V' : (Fin (d + 1) → Fin n) → ℝ × EuclideanSpace ℝ (Fin d)} {ω : ℝ} (hω : 0 ≤ ω)
    (h : ∀ κ, ∀ z ∈ hcell n κ, ‖V' κ - V z‖ ≤ ω) :
    ∑ κ, ∫ z in hcell n κ, pair (grad σ z) (V' κ) ≤ flux σ V + 2 * ω := by
  have hsub : ∀ κ, hcell (d := d) n κ ⊆ box d := fun κ =>
    (hcell_sub_cell κ).trans (Leaves.cell_subset_box κ)
  have hg := (continuousOn_grad hσ.smooth).mono (box_subset_slab (d := d))
  have h1 : IntegrableOn (fun z => pair (grad σ z) (V z) + 2 * ω * (grad σ z).1) (box d) :=
    profile_integrableOn ((profile_continuousOn_pair hg hV).add (continuousOn_const.mul hg.fst))
  have h2 : ∀ κ, ∫ z in hcell n κ, pair (grad σ z) (V' κ) ≤
      ∫ z in hcell n κ, (pair (grad σ z) (V z) + 2 * ω * (grad σ z).1) := by
    intro κ
    refine setIntegral_mono_ae_restrict
      ((profile_integrableOn (profile_continuousOn_pair' hg _)).mono_set (hsub κ))
      (h1.mono_set (hsub κ)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub κ) (ae_box_interior (d := d)),
      ae_restrict_mem (measurableSet_hcell κ)] with z hz hz'
    exact pair_le_of_norm (causal_grad hσ hz.2) (h κ z hz')
  refine (Finset.sum_le_sum fun κ _ => h2 κ).trans ?_
  have i2 : IntegrableOn (fun z => 2 * ω * (grad σ z).1) (box d) :=
    profile_integrableOn (continuousOn_const.mul hg.fst)
  rw [sum_integral_hcell hn h1, integral_add (profile_integrableOn (profile_continuousOn_pair hg
      hV))
    i2, integral_const_mul]
  have := mul_le_mul_of_nonneg_left (integral_grad_fst_le hσ) (by linarith : 0 ≤ 2 * ω)
  unfold flux
  linarith

/-- The entropy of the piecewise constant field. -/
lemma sum_entropy_le {n : ℕ} (hn : 0 < n) {ρ g : Pt d → ℝ} (hρ : ContinuousOn ρ (box d))
    (hρ0 : ∀ z ∈ box d, 0 ≤ ρ z) (hρ1 : ∫ z in box d, ρ z = 1) (hg : ContinuousOn g (box d))
    {a g' : (Fin (d + 1) → Fin n) → ℝ} {ω G₀ c₀ : ℝ}
    (ha : ∀ κ, a κ ≤ ∫ z in hcell n κ, ρ z)
    (h : ∀ κ, ∀ z ∈ hcell n κ, g' κ ≤ g z + ω) (hG : ∀ κ, |g' κ| ≤ G₀) :
    ∑ κ, a κ * (g' κ + c₀) ≤ (∫ z in box d, ρ z * g z) + c₀ + ω + (G₀ + |c₀|) * (1 - ∑ κ, a κ) := by
  have hsub : ∀ κ, hcell (d := d) n κ ⊆ box d := fun κ =>
    (hcell_sub_cell κ).trans (Leaves.cell_subset_box κ)
  have hi := profile_integrableOn hρ
  have hi2 : IntegrableOn (fun z => ρ z * g z) (box d) := profile_integrableOn (hρ.mul hg)
  have hM : ∑ κ, ∫ z in hcell n κ, ρ z = 1 := (sum_integral_hcell hn hi).trans hρ1
  have h1 : ∀ κ, a κ * (g' κ + c₀) ≤ (∫ z in hcell n κ, ρ z * g z) + ω * (∫ z in hcell n κ, ρ z) +
      G₀ * ((∫ z in hcell n κ, ρ z) - a κ) + c₀ * a κ := by
    intro κ
    have h2 : g' κ * ∫ z in hcell n κ, ρ z ≤ ∫ z in hcell n κ, (ρ z * g z + ω * ρ z) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hi.mono_set (hsub κ)).const_mul _)
        ((hi2.mono_set (hsub κ)).add ((hi.mono_set (hsub κ)).const_mul ω)) (measurableSet_hcell κ)
        fun z hz => ?_
      have := mul_le_mul_of_nonneg_right (h κ z hz) (hρ0 z (hsub κ hz))
      linarith
    rw [integral_add (hi2.mono_set (hsub κ)) ((hi.mono_set (hsub κ)).const_mul ω),
      integral_const_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right ((neg_abs_le (g' κ)).trans' (neg_le_neg (hG κ)))
      (sub_nonneg.2 (ha κ))
    linarith
  refine (Finset.sum_le_sum fun κ _ => h1 κ).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hM, sum_integral_hcell hn hi2]
  have h4 : 0 ≤ 1 - ∑ κ, a κ := by rw [← hM]; exact sub_nonneg.2 (Finset.sum_le_sum fun κ _ => ha κ)
  have h5 := mul_le_mul_of_nonneg_right (neg_abs_le c₀) h4
  linarith

/-! ### Finitely many motifs -/

lemma finite_motifs {C : ℝ} {J : Type} [Finite J] (𝒞 : J → Chart d C) {w δ : ℝ} (hw : 0 < w)
    (hδ : 0 < δ) (k : ℕ) : {M : J → Idx d → ℤ × ℤ | ∃ σ, IsCompetitor σ ∧
      M = fun j => motif (𝒞 j) w δ k σ}.Finite := by
  classical
  let V : Finset (ℤ × ℤ) := Finset.Icc 0 ⌊1 / δ⌋ ×ˢ Finset.Icc 0 ⌊1 / δ⌋
  let F : J → Finset (Idx d) := fun j => (finite_box (𝒞 j) hw (-Pi.single 0 (mar d C))).toFinset
  let t : J → Set (Idx d → ℤ × ℤ) := fun j =>
    range fun (h : F j → V) (c : Idx d) => if hc : c ∈ F j then (h ⟨c, hc⟩ : ℤ × ℤ) else 0
  refine (Set.Finite.pi' (t := t) fun j => Set.finite_range _).subset ?_
  rintro M ⟨σ, hσ, rfl⟩ j
  have h0 : (0 : ℤ) ≤ ⌊1 / δ⌋ := Int.floor_nonneg.2 (by positivity)
  have hval : ∀ c, motif (𝒞 j) w δ k σ c ∈ V := by
    intro c
    unfold motif
    split_ifs with h
    · have key : ∀ y ∈ box d, ⌊σ y / δ⌋ ∈ Finset.Icc 0 ⌊1 / δ⌋ := fun y hy => by
        have h1 := hσ.mem_Icc y (box_subset_slab hy)
        exact Finset.mem_Icc.2 ⟨Int.floor_nonneg.2 (div_nonneg h1.1 hδ.le),
          Int.floor_le_floor (div_le_div_of_nonneg_right h1.2 hδ.le)⟩
      exact Finset.mem_product.2 ⟨key _ h.1, key _ h.2⟩
    · exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, h0⟩, Finset.mem_Icc.2 ⟨le_rfl, h0⟩⟩
  refine ⟨fun c => ⟨motif (𝒞 j) w δ k σ c, hval c⟩, funext fun c => ?_⟩
  by_cases hc : c ∈ F j
  · simp [hc]
  · simp only [hc, dite_false]
    unfold motif
    rw [ite_eq_right]
    rintro ⟨h1, -⟩
    refine hc ((finite_box (𝒞 j) hw _).mem_toFinset.2 ?_)
    rw [mem_ofPred_eq, ← sub_eq_add_neg]; exact h1

/-- Finitely many competitors represent all the motifs. -/
lemma exists_representatives {C : ℝ} {J : Type} [Finite J] (𝒞 : J → Chart d C) {w δ : ℝ} (hw :
    0 < w)
    (hδ : 0 < δ) (k : ℕ) (Q : (Pt d → ℝ) → Prop) : ∃ F : Finset (Pt d → ℝ),
      (∀ σ ∈ F, IsCompetitor σ ∧ Q σ) ∧ ∀ σ, IsCompetitor σ → Q σ →
        ∃ σ' ∈ F, ∀ j, motif (𝒞 j) w δ k σ' = motif (𝒞 j) w δ k σ := by
  classical
  let Mo : (Pt d → ℝ) → J → Idx d → ℤ × ℤ := fun σ j => motif (𝒞 j) w δ k σ
  have hfin : (Mo '' {σ | IsCompetitor σ ∧ Q σ}).Finite :=
    (finite_motifs 𝒞 hw hδ k).subset (by rintro _ ⟨σ, hσ, rfl⟩; exact ⟨σ, hσ.1, rfl⟩)
  obtain ⟨F, hF, hFe⟩ := (Set.exists_subset_bijOn {σ | IsCompetitor σ ∧ Q σ} Mo)
  have hF' : F.Finite := Set.Finite.of_finite_image (hFe.image_eq ▸ hfin) hFe.injOn
  refine ⟨hF'.toFinset, fun σ hσ => hF (hF'.mem_toFinset.1 hσ), fun σ hσ hQ => ?_⟩
  obtain ⟨σ', h1, h2⟩ := hFe.surjOn ⟨σ, ⟨hσ, hQ⟩, rfl⟩
  exact ⟨σ', hF'.mem_toFinset.2 h1, fun j => congrFun h2 j⟩

/-! ### From the torus to Minkowski space -/

lemma minkR_sub_torusR {z : Pt d × Pt d} (h : z ∈ minkR d) : z ∈ torusR d := by
  obtain ⟨h1, h2⟩ := h
  have h0 : shift (0 : Fin d → ℤ) = 0 := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      [shift]
  refine ⟨⟨0, by rwa [h0, add_zero]⟩, ?_⟩
  rintro ⟨k, hk⟩
  have h3 : z.1 0 ≤ z.2 0 := by
    have := h1.fst_nonneg; simpa [split] using this
  have h4 : z.2 0 ≤ z.1 0 := by
    have := (show Causal _ from hk).fst_nonneg; simpa [split, shift] using this
  have h5 : z.1 0 = z.2 0 := le_antisymm h3 h4
  refine h2 (funext fun i => ?_)
  refine Fin.cases h5 (fun j => ?_) i
  have h6 : ‖(split (z.2 - z.1)).2‖ ≤ 0 := by
    have : (split (z.2 - z.1)).1 = 0 := by simp [split, h5]
    exact this ▸ h1
  have h7 := norm_le_zero_iff.1 h6
  have h8 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j) h7
  simp only [split, Pi.sub_apply, PiLp.zero_apply] at h8
  linarith

end EntropicTime.RankLimit
