module

public import Mathlib
public import EntropicTime.RankSlope

/-!
# Averaging over the partitions

The data: finitely many disjoint pieces `B j` of the box, in each of them a chart, and the density
`r j ≤ ρ`. For each competitor `σ`, each phase `t` and each pair `p, q` of the window, the columns
of phase `t` shifted by `p + q` are the blocks of a scheme. `exists_scheme_mean_le` bounds the mean
of the log-volume `Scheme.H` for one of these schemes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.RankLimit
variable {d : ℕ}

/-- The indices of the cells. -/
abbrev Idx (d : ℕ) := ℤ × (Fin d → ℤ)

/-- The phase of a cell. -/
def phase (k e : ℕ) (c : Idx d) : Idx d := (c.1 % k, fun l => c.2 l % (2 * e + 1))

/-- The set of the phases. -/
def phases (d k e : ℕ) : Finset (Idx d) :=
  Finset.Ico (0 : ℤ) k ×ˢ Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) (2 * e + 1)

lemma card_phases (d k e : ℕ) : (phases d k e).card = k * (2 * e + 1) ^ d := by
  have : (2 * (e : ℤ) + 1).toNat = 2 * e + 1 := by omega
  simp [phases, Fintype.card_piFinset, this]

lemma phase_mem {k e : ℕ} (hk : 0 < k) (c : Idx d) : phase k e c ∈ phases d k e := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have he : (0 : ℤ) < 2 * e + 1 := by omega
  simp only [phases, phase, Finset.mem_product, Finset.mem_Ico, Fintype.mem_piFinset]
  exact ⟨⟨Int.emod_nonneg _ hk'.ne', Int.emod_lt_of_pos _ hk'⟩,
    fun l => ⟨Int.emod_nonneg _ he.ne', Int.emod_lt_of_pos _ he⟩⟩

lemma eq_of_emod_eq {a b n : ℤ} (h : a % n = b % n) (h1 : a - b < n) (h2 : b - a < n) : a = b := by
  obtain ⟨c, hc⟩ := Int.ModEq.dvd (show b ≡ a [ZMOD n] from h.symm)
  have hn : 0 < n := by omega
  have h3 : c < 1 := by
    by_contra h4
    push Not at h4
    nlinarith
  have h4 : -1 < c := by
    by_contra h4
    push Not at h4
    nlinarith
  have : c = 0 := by omega
  rw [this, mul_zero] at hc; omega

lemma mem_col_bounds {k e : ℕ} {v : Pt d} (hv : v ∈ col d k e) :
    v 0 ∈ Ioo (0 : ℝ) k ∧ ∀ l : Fin d, v l.succ ∈ Ioo (-(e : ℝ) - 1 / 2) (e + 1 / 2) := by
  obtain ⟨x, hx, h0, h1⟩ := hv
  refine ⟨h0, fun i => ?_⟩
  have h2 : (-(e : ℝ)) ≤ x i := by exact_mod_cast (mem_cells.1 hx i).1
  have h3 : (x i : ℝ) ≤ e := by exact_mod_cast (mem_cells.1 hx i).2
  exact ⟨by linarith [(h1 i).1], by linarith [(h1 i).2]⟩

variable {C : ℝ}

lemma disjoint_colSet (𝒞 : Chart d C) {w : ℝ} {k e : ℕ} {c c' : Idx d} (b : Fin d → ℤ) (h : c ≠ c')
    (hp : phase k e c = phase k e c') : Disjoint (colSet 𝒞 w k e (lat (c.1, c.2 + b)))
      (colSet 𝒞 w k e (lat (c'.1, c'.2 + b))) := by
  refine disjoint_left.2 fun x h1 h2 => h ?_
  obtain ⟨a1, a2⟩ := mem_col_bounds h1
  obtain ⟨b1, b2⟩ := mem_col_bounds h2
  simp only [phase, Prod.mk.injEq] at hp
  simp only [lat, Pi.sub_apply, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Int.cast_add, mem_Ioo]
    at a1 a2 b1 b2
  refine Prod.ext (eq_of_emod_eq hp.1 ?_ ?_) (funext fun l =>
    eq_of_emod_eq (congrFun hp.2 l) ?_ ?_)
  · have : (c.1 : ℝ) - c'.1 < k := by linarith [a1.1, b1.2]
    exact_mod_cast this
  · have : (c'.1 : ℝ) - c.1 < k := by linarith [a1.2, b1.1]
    exact_mod_cast this
  · have : (c.2 l : ℝ) - c'.2 l < 2 * e + 1 := by linarith [(a2 l).1, (b2 l).2]
    exact_mod_cast this
  · have : (c'.2 l : ℝ) - c.2 l < 2 * e + 1 := by linarith [(a2 l).2, (b2 l).1]
    exact_mod_cast this

/-- The data of the construction. -/
structure Pieces (d : ℕ) (C : ℝ) (J : Type) (ρ : Pt d → ℝ) where
  B : J → Set (Pt d)
  𝒞 : J → Chart d C
  r : J → ℝ
  meas : ∀ j, MeasurableSet (B j)
  sub : ∀ j, B j ⊆ box d
  disj : ∀ j j', j ≠ j' → Disjoint (B j) (B j')
  r_pos : ∀ j, 0 < r j
  r_le : ∀ j, ∀ x ∈ B j, r j ≤ ρ x

/-- The sizes. -/
structure Sizes (C : ℝ) where
  (k e m : ℕ)
  (w δ : ℝ)
  hC : 0 ≤ C
  hk : 0 < k
  hw : 0 < w
  hδ : 0 < δ
  hδ1 : δ ≤ 1 / 2

namespace Pieces
variable {J : Type} {ρ : Pt d → ℝ} (𝒬 : Pieces d C J ρ) (S : Sizes C)

lemma finite_cells (j : J) : (good (𝒬.𝒞 j) S.w (rad d C S.k S.e S.m) (𝒬.B j)).Finite :=
  finite_good _ S.hw (by unfold rad; have := mar_nonneg (d := d) S.hC; have := S.hC; positivity)
    (𝒬.sub j)

/-- The good cells of the piece `j`. -/
noncomputable def anchors (j : J) : Finset (Idx d) := (𝒬.finite_cells S j).toFinset

lemma mem_anchors {j : J} {c : Idx d} :
    c ∈ 𝒬.anchors S j ↔ c ∈ good (𝒬.𝒞 j) S.w (rad d C S.k S.e S.m) (𝒬.B j) := by simp [anchors]

variable [Fintype J]

/-- All the good cells. -/
noncomputable def all : Finset ((_ : J) × Idx d) := Finset.univ.sigma (𝒬.anchors S)

open Classical in
/-- The good cells of a given phase. -/
noncomputable def ofPhase (t : Idx d) : Finset ((_ : J) × Idx d) :=
  (𝒬.all S).filter fun x => phase S.k S.e x.2 = t

variable {𝒬 S}

lemma mem_ofPhase {t : Idx d} {x : (_ : J) × Idx d} (hx : x ∈ 𝒬.ofPhase S t) :
    (x.2.1, x.2.2) ∈ good (𝒬.𝒞 x.1) S.w (rad d C S.k S.e S.m) (𝒬.B x.1) ∧
      phase S.k S.e x.2 = t := by
  classical
  have h := Finset.mem_filter.1 hx
  exact ⟨(mem_anchors 𝒬 S).1 (Finset.mem_sigma.1 h.1).2, h.2⟩

variable (𝒬 S)

/-- The column of the cell `x`, shifted by `b`. -/
def column (x : (_ : J) × Idx d) (b : Fin d → ℤ) : Set (Pt d) :=
  colSet (𝒬.𝒞 x.1) S.w S.k S.e (lat (x.2.1, x.2.2 + b))

/-- The bounds in this column. -/
noncomputable def bounds (σ : Pt d → ℝ) (x : (_ : J) × Idx d) (b : Fin d → ℤ) :
    (Fin d → ℤ) ⊕ (Fin d → ℤ) → ℝ :=
  view (low S.δ (motif (𝒬.𝒞 x.1) S.w S.δ S.k σ) x.2.1)
    (high S.δ (motif (𝒬.𝒞 x.1) S.w S.δ S.k σ) x.2.1) (x.2.2 + b) 1

variable {𝒬 S}

omit [Fintype J] in
lemma column_sub {x : (_ : J) × Idx d}
    (hx : (x.2.1, x.2.2) ∈ good (𝒬.𝒞 x.1) S.w (rad d C S.k S.e S.m) (𝒬.B x.1)) {p q : Fin d → ℤ}
    (hp : p ∈ cells d S.m) (hq : q ∈ cells d S.m) : 𝒬.column S x (p + q) ⊆ 𝒬.B x.1 := by
  intro y hy
  have h := near_mem (𝒬.𝒞 x.1) S.hC hx (norm_lat_add_le hp hq) hy (η := 0) (by simpa using S.hC)
  rwa [add_zero, sub_add_cancel, (𝒬.𝒞 x.1).pt_co S.hw] at h

variable (𝒬 S)

/-- **The scheme** of a competitor, a phase and two shifts. -/
noncomputable def scheme (hρ : Measurable ρ) {σ : Pt d → ℝ} (hσ : IsCompetitor σ) (t : Idx d)
    {p q : Fin d → ℤ} (hp : p ∈ cells d S.m) (hq : q ∈ cells d S.m) :
    Scheme (Prod.fst : Pt d × ℝ → Pt d) S.δ {x // x ∈ 𝒬.ofPhase S t} where
  S x := kept ρ (𝒬.column S x.1 (p + q)) (𝒬.r x.1.1)
  A x z := lo S.k S.e (𝒬.bounds S σ x.1 (p + q))
    ((𝒬.𝒞 x.1.1).co S.w z.1 - lat (x.1.2.1, x.1.2.2 + (p + q)))
  B x z := up S.k S.e (𝒬.bounds S σ x.1 (p + q))
    ((𝒬.𝒞 x.1.1).co S.w z.1 - lat (x.1.2.1, x.1.2.2 + (p + q)))
  block x := isBlock_column _ S.hw (view_mem_admSet _ S.hC S.hw S.hk S.hδ S.hδ1 hσ (𝒬.sub _)
    (mem_ofPhase x.2).1 hp hq) hρ _ _
  disj := by
    rintro ⟨⟨j, c⟩, hx⟩ ⟨⟨j', c'⟩, hx'⟩ hne
    obtain ⟨h1, h2⟩ := mem_ofPhase hx
    obtain ⟨h1', h2'⟩ := mem_ofPhase hx'
    have key : Disjoint (𝒬.column S ⟨j, c⟩ (p + q)) (𝒬.column S ⟨j', c'⟩ (p + q)) := by
      by_cases hj : j = j'
      · subst hj
        refine disjoint_colSet _ _ (fun h => hne ?_) (h2.trans h2'.symm)
        subst h; rfl
      · exact (𝒬.disj j j' hj).mono (column_sub h1 hp hq) (column_sub h1' hp hq)
    exact disjoint_left.2 fun z hz hz' => disjoint_left.1 key hz.1 hz'.1

/-- The mass of a column of the piece `j`. -/
noncomputable def P (j : J) : ℝ := colMass d S.k S.e S.w (𝒬.r j)

omit [Fintype J] in
lemma P_pos (j : J) : 0 < 𝒬.P S j := by
  have := 𝒬.r_pos j; have := S.hw
  have : (0 : ℝ) < S.k := by exact_mod_cast S.hk
  unfold P colMass; positivity

/-- The mass of the remainder. -/
noncomputable def restMass (t : Idx d) : ℝ := 1 - ∑ x ∈ 𝒬.ofPhase S t, 𝒬.P S x.1

variable [IsProbabilityMeasure (mass ρ)]

instance : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

lemma marked_rest (hρ : Measurable ρ) {σ : Pt d → ℝ} (hσ : IsCompetitor σ) (t : Idx d)
    {p q : Fin d → ℤ} (hp : p ∈ cells d S.m) (hq : q ∈ cells d S.m) :
    (marked ρ).real (𝒬.scheme S hρ hσ t hp hq).rest = 𝒬.restMass S t := by
  set 𝒮 := 𝒬.scheme S hρ hσ t hp hq with h𝒮
  have h1 : 𝒮.rest = (⋃ x, 𝒮.S x)ᶜ := by ext z; simp [Scheme.rest]
  have h2 : ∀ x, (marked ρ).real (𝒮.S x) = 𝒬.P S x.1.1 := by
    intro x
    have hsub := column_sub (mem_ofPhase x.2).1 hp hq
    have h3 := marked_col (𝒬.𝒞 x.1.1) S.hw hρ (hsub.trans (𝒬.sub _)) (𝒬.r_pos x.1.1)
      fun y hy => 𝒬.r_le _ y (hsub hy)
    rw [Measure.real]
    exact (congrArg ENNReal.toReal h3).trans (ENNReal.toReal_ofReal (𝒬.P_pos S _).le)
  rw [h1, probReal_compl_eq_one_sub (MeasurableSet.iUnion fun x => (𝒮.block x).meas),
    measureReal_iUnion_fintype (fun x x' h => 𝒮.disj x x' h) fun x => (𝒮.block x).meas]
  simp only [h2, restMass]
  exact congrArg (1 - ·) (Finset.sum_coe_sort (𝒬.ofPhase S t) fun x => 𝒬.P S x.1)

lemma integrable_isBlock {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {T : Set (Pt d × ℝ)}
    {A B : Pt d × ℝ → ℝ}
    (h : IsBlock Prod.fst δ T A B) (N : ℕ) :
    Integrable (fun x : Fin N → Pt d × ℝ => lvolOn (rel (markR Prod.fst) x) {i | x i ∈ T}
      (A ∘ x) (B ∘ x)) (Measure.pi fun _ => marked ρ) := by
  have hR : MeasurableSet (markR (Prod.fst : Pt d × ℝ → Pt d)) :=
    (measurableSet_minkR d).preimage
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  refine Integrable.of_bound (measurable_lvolOn hR h.meas h.measA h.measB N).aestronglyMeasurable
    (N * Real.log ((N + 2) / δ) + N * Real.log 2) (Eventually.of_forall fun x => ?_)
  have : IsStrictOrder (Fin N) (rel (markR Prod.fst) x) := isStrictOrder_minkR Prod.fst x
  have h1 := (lvolOn_mem hδ hδ1 one_le_two (h.admissible x (s := {i | x i ∈ T}) fun i hi => hi)
    fun i hi => h.width _ hi).2
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h2 : (1 : ℝ) ≤ (N + 2) / δ := by rw [le_div_iff₀ hδ]; linarith
  have h5 : 0 ≤ N * Real.log ((N + 2) / δ) := mul_nonneg hn0 (Real.log_nonneg h2)
  have h6 : 0 ≤ N * Real.log 2 := mul_nonneg hn0 (Real.log_nonneg one_le_two)
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h1.1, h1.2]

/-- The mean of the log-volume of a scheme. -/
lemma mean_scheme (hρ : Measurable ρ) {σ : Pt d → ℝ} (hσ : IsCompetitor σ) (t : Idx d)
    {p q : Fin d → ℤ} (hp : p ∈ cells d S.m) (hq : q ∈ cells d S.m) (N : ℕ) :
    ∫ x, (𝒬.scheme S hρ hσ t hp hq).H x ∂Measure.pi (fun _ : Fin N => marked ρ) =
      ∑ x ∈ 𝒬.ofPhase S t, colG S.k S.e N (𝒬.P S x.1) (𝒬.bounds S σ x (p + q)) +
      ∫ x : Fin N → Pt d × ℝ, lvolOn (rel (markR Prod.fst) x)
        {i | x i ∈ (𝒬.scheme S hρ hσ t hp hq).rest} 0 1 ∂Measure.pi (fun _ : Fin N => marked ρ) :=
            by
  set 𝒮 := 𝒬.scheme S hρ hσ t hp hq with h𝒮
  have hδ1 : S.δ ≤ 1 := S.hδ1.trans (by norm_num)
  have hrest : Integrable (fun x : Fin N → Pt d × ℝ => lvolOn (rel (markR Prod.fst) x)
      {i | x i ∈ 𝒮.rest} 0 1) (Measure.pi fun _ => marked ρ) :=
    integrable_isBlock S.hδ hδ1 (𝒮.isBlock_rest hδ1) N
  simp only [Scheme.H]
  rw [integral_add (integrable_finsetSum _ fun x _ => integrable_isBlock S.hδ hδ1 (𝒮.block x) N)
    hrest,
    integral_finsetSum _ fun x _ => integrable_isBlock S.hδ hδ1 (𝒮.block x) N]
  congr 1
  refine Eq.trans ?_ (Finset.sum_coe_sort (𝒬.ofPhase S t)
    fun x => colG S.k S.e N (𝒬.P S x.1) (𝒬.bounds S σ x (p + q)))
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsub := column_sub (mem_ofPhase x.2).1 hp hq
  exact block_mean (𝒬.𝒞 x.1.1) S.hw S.hk S.hδ hδ1
    (view_mem_admSet _ S.hC S.hw S.hk S.hδ S.hδ1 hσ (𝒬.sub _) (mem_ofPhase x.2).1 hp hq) hρ
    (hsub.trans (𝒬.sub _)) (𝒬.r_pos x.1.1) (fun y hy => 𝒬.r_le _ y (hsub hy)) N

end Pieces

/-- The coarse bound for the remainder. -/
lemma exists_rest_bound (d : ℕ) {Λ t₀ : ℝ} (hΛ : 1 ≤ Λ) (ht₀ : 0 < t₀) : ∃ R : ℝ, 0 ≤ R ∧
    ∀ {ρ : Pt d → ℝ} [IsProbabilityMeasure (mass ρ)] (_ : Measurable ρ) (_ : ∀ x ∈ box d, ρ x ≤ Λ)
      {T : Set (Pt d × ℝ)} (_ : MeasurableSet T) {N : ℕ} (_ : 1 ≤ N),
      ∫ x : Fin N → Pt d × ℝ, lvolOn (rel (markR Prod.fst) x) {i | x i ∈ T} 0 1
        ∂Measure.pi (fun _ : Fin N => marked ρ) ≤
      N * ((marked ρ).real T * (R - 1 / (d + 1) * Real.log N) + t₀) := by
  obtain ⟨C, hC⟩ := coarse_bound d
  refine ⟨|C + Real.log Λ - Real.log t₀|, abs_nonneg _, fun {ρ} _ hρ hle {T} hT {N} hN => ?_⟩
  have hprob : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcube : volume.restrict (box d) = volume.restrict (cube (0 : Pt d) 1) := by
    refine Measure.restrict_congr_set ?_
    have : cube (0 : Pt d) 1 = univ.pi fun _ => Ico (0 : ℝ) 1 := by ext; simp [cube]
    rw [this, box]
    exact (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin (d + 1) => (volume : Measure ℝ))
      (f := 0) (g := 1)).symm
  have hdom : ((marked ρ).restrict T).map Prod.fst ≤
      ENNReal.ofReal Λ • volume.restrict (cube (0 : Pt d) 1) := by
    calc _ ≤ (marked ρ).map Prod.fst := Measure.map_mono Measure.restrict_le_self measurable_fst
      _ = mass ρ := by simp [marked, Measure.map_fst_prod]
      _ ≤ ENNReal.ofReal Λ • volume.restrict (box d) := by
          rw [mass, ← withDensity_const]
          refine withDensity_mono ?_
          filter_upwards [ae_restrict_mem measurableSet_box] with x hx
          exact ENNReal.ofReal_le_ofReal (hle x hx)
      _ = _ := by rw [hcube]
  have h := hC (marked ρ) measurable_fst hT one_pos (one_pos.trans_le hΛ) hdom (N := N)
    (by rw [one_pow, mul_one]; nlinarith)
  refine h.trans ?_
  set x := (marked ρ).real T with hx
  have hx0 : 0 ≤ x := measureReal_nonneg
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rcases hx0.eq_or_lt with h0 | h0
  · rw [← h0]; simp [ht₀.le]
  have hl1 : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
  have h1 : Real.log (N * Λ) = Real.log N + Real.log Λ :=
    Real.log_mul (by linarith) hΛ0.ne'
  have h2 : Real.log (Λ * 1 ^ (d + 1) / x) = Real.log Λ - Real.log x := by
    rw [one_pow, mul_one, Real.log_div hΛ0.ne' h0.ne']
  have h3 : -(x * Real.log x) ≤ t₀ - x * Real.log t₀ := by
    have h4 := Real.log_le_sub_one_of_pos (div_pos ht₀ h0)
    rw [Real.log_div ht₀.ne' h0.ne'] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 h0.le
    have h6 : x * (t₀ / x - 1) = t₀ - x := by field_simp
    rw [h6] at h5
    linarith
  have h4 := mul_le_mul_of_nonneg_left (le_abs_self (C + Real.log Λ - Real.log t₀)) h0.le
  have h5 : 0 ≤ x * (1 / (d + 1) * Real.log Λ) := by positivity
  rw [h1, h2, Real.log_one]
  linarith

namespace Pieces
variable {C : ℝ} {J : Type} {ρ : Pt d → ℝ} (𝒬 : Pieces d C J ρ) (S : Sizes C)

/-- The mass of the good cells of the piece `j`. -/
noncomputable def share (j : J) : ℝ := 𝒬.r j * ((𝒬.anchors S j).card * S.w ^ (d + 1))

/-- The flux of the competitor through the axis of the piece `j`. -/
noncomputable def axisFlux (σ : Pt d → ℝ) (j : J) : ℝ :=
  ∫ z in 𝒬.B j, pair (grad σ z) (split ((𝒬.𝒞 j).φ (Pi.single 0 1)))

/-- The error of the flattening. -/
noncomputable def flatErr (d : ℕ) (S : Sizes C) : ℝ :=
  (2 * S.e + 1) ^ d * (((d * (4 * S.e * (2 * S.m + 1) ^ (d - 1))) ^ 2 : ℕ) * 2)

/-- The coefficient of `N` in the bound of the piece `j`. -/
noncomputable def rate (σ : Pt d → ℝ) (ℓ : J → ℝ) (c' : ℝ) (j : J) : ℝ :=
  𝒬.r j * ℓ j * (1 + 2 * (mar d C + d + 2) / S.k) * 𝒬.axisFlux σ j +
    𝒬.share S j * (ℓ j / (S.k * S.w) * (3 * S.δ + flatErr d S / ((2 * S.m + 1) ^ d) ^ 2) + c' - 1 -
      Real.log (ℓ j) - 1 / (d + 1) * Real.log (𝒬.r j))

lemma P_eq (j : J) : 𝒬.P S j = (phases d S.k S.e).card * (𝒬.r j * S.w ^ (d + 1)) := by
  rw [card_phases]; push_cast; unfold P colMass; ring

/-- The columns centered at the good cells of one piece. -/
lemma piece_le [IsProbabilityMeasure (mass ρ)] (hρ : Measurable ρ) {σ : Pt d → ℝ}
    (hσ : IsCompetitor σ) {ℓ : J → ℝ} (hℓ : ∀ j, 0 < ℓ j) {c' C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hc : ∀ n : ℕ, meanLog (RankLimit.column d ((2 * S.e + 1) / S.k)) n ≤
      n * (c' - 1 / (d + 1) * Real.log (n / ((2 * S.e + 1) / S.k : ℝ) ^ d)) + C₁)
    {N : ℕ} (hN : 1 ≤ N) (j : J) :
    ∑ c ∈ 𝒬.anchors S j, ∑ p ∈ cells d S.m, ∑ q ∈ cells d S.m,
      colG S.k S.e N (𝒬.P S j) (𝒬.bounds S σ ⟨j, c⟩ (p + q)) ≤
    (phases d S.k S.e).card * ((2 * S.m + 1) ^ d) ^ 2 *
      (N * 𝒬.rate S σ ℓ c' j - 𝒬.share S j * (N / (d + 1) * Real.log N) +
        (𝒬.anchors S j).card * C₁) := by
  have hk : (0 : ℝ) < S.k := by exact_mod_cast S.hk
  have hw := S.hw
  have hr := 𝒬.r_pos j
  have hl := hℓ j
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := one_pos.trans_le hN'
  have he : (0 : ℝ) < 2 * S.e + 1 := by positivity
  have hT0 : (1 : ℝ) ≤ (phases d S.k S.e).card := by
    have : 0 < (phases d S.k S.e).card := by rw [card_phases]; have := S.hk; positivity
    exact_mod_cast this
  set T : ℝ := ((phases d S.k S.e).card : ℝ) with hT
  have hTe : T = S.k * (2 * S.e + 1) ^ d := by rw [hT, card_phases]; push_cast; rfl
  set W : ℝ := ((2 * S.m + 1) ^ d) ^ 2 with hW
  have hW0 : 0 < W := by positivity
  have hWc : ((cells d S.m).card : ℝ) * (cells d S.m).card = W := by
    rw [card_cells, hW]; push_cast; ring
  set h : ℝ := S.k * S.w / ℓ j with hh
  have hh0 : 0 < h := by positivity
  have hP := 𝒬.P_pos S j
  have hPe := 𝒬.P_eq S j
  rw [← hT] at hPe
  set P := 𝒬.P S j with hPd
  set Q : ℝ := -Real.log (ℓ j) - 1 / (d + 1) * Real.log N - 1 / (d + 1) * Real.log (𝒬.r j) - 1 + c'
    with hQ
  -- the logarithms
  have hlog : Real.log h - 1 + c' - 1 / (d + 1) * Real.log (N * P / ((2 * S.e + 1) / S.k : ℝ) ^ d) =
      Q := by
    have h1 : N * P / ((2 * S.e + 1) / S.k : ℝ) ^ d = N * 𝒬.r j * (S.k * S.w) ^ (d + 1) := by
      rw [hPe, hTe, div_pow]; field_simp; ring
    have hd : (d : ℝ) + 1 ≠ 0 := by positivity
    rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_mul hN0.ne' hr.ne', Real.log_pow,
      hh, Real.log_div (by positivity) hl.ne', hQ]
    push_cast; field_simp; ring
  let Δ : Idx d → (Fin d → ℤ) → ℝ := fun c b =>
    high S.δ (motif (𝒬.𝒞 j) S.w S.δ S.k σ) c.1 (c.2 + b) -
      low S.δ (motif (𝒬.𝒞 j) S.w S.δ S.k σ) c.1 (c.2 + b)
  set E₂ := flatErr d S with hE₂
  have h1 : ∀ c ∈ 𝒬.anchors S j, ∑ p ∈ cells d S.m, ∑ q ∈ cells d S.m,
      colG S.k S.e N P (𝒬.bounds S σ ⟨j, c⟩ (p + q)) ≤
      N * P / h * (∑ p ∈ cells d S.m, ∑ q ∈ cells d S.m, Δ c (p + q) + E₂) +
        W * (N * P * Q + C₁) := by
    intro c hc'
    have hgood := (mem_anchors 𝒬 S).1 hc'
    have hP1 : P ≤ 1 := by
      have hsub := column_sub (𝒬 := 𝒬) (S := S) (x := ⟨j, c⟩) hgood (zero_mem_cells d S.m)
        (zero_mem_cells d S.m)
      have h3 := marked_col (𝒬.𝒞 j) hw hρ (hsub.trans (𝒬.sub _)) hr fun y hy => 𝒬.r_le _ y (hsub hy)
      have h4 : ENNReal.ofReal P ≤ 1 := h3 ▸ prob_le_one
      exact ENNReal.ofReal_le_one.1 h4
    have h2 := layer_bound (d := d) (k := S.k) (e := S.e) (δ := S.δ) S.hk S.hδ
      (S.hδ1.trans (by norm_num)) S.m (low S.δ (motif (𝒬.𝒞 j) S.w S.δ S.k σ) c.1)
      (high S.δ (motif (𝒬.𝒞 j) S.w S.δ S.k σ) c.1) c.2
      (fun p hp q hq => view_mem_admSet _ S.hC S.hw S.hk S.hδ S.hδ1 hσ (𝒬.sub _) hgood hp hq)
      (N := N) (P := P) ⟨hP.le, hP1⟩ (by positivity) hh0 hc
    rw [hlog] at h2
    exact h2
  have h2 : ∀ p ∈ cells d S.m, ∀ q ∈ cells d S.m,
      S.w ^ (d + 1) * ∑ c ∈ 𝒬.anchors S j, Δ c (p + q) ≤
      (𝒬.anchors S j).card * S.w ^ (d + 1) * (3 * S.δ) +
        (S.k + 2 * (mar d C + d + 2)) * S.w * 𝒬.axisFlux σ j := fun p hp q hq =>
    sum_increment_le (𝒬.𝒞 j) S.hC S.hw S.hδ hσ (𝒬.sub j) (𝒬.meas j) (𝒬.anchors S j)
      (fun c hc => (mem_anchors 𝒬 S).1 hc) (norm_lat_add_le hp hq)
  set U := (𝒬.anchors S j).card * S.w ^ (d + 1) * (3 * S.δ) +
        (S.k + 2 * (mar d C + d + 2)) * S.w * 𝒬.axisFlux σ j with hU
  have h3 : S.w ^ (d + 1) * ∑ c ∈ 𝒬.anchors S j, ∑ p ∈ cells d S.m, ∑ q ∈ cells d S.m, Δ c (p + q) ≤
      W * U := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have : ∀ p ∈ cells d S.m, S.w ^ (d + 1) * ∑ c ∈ 𝒬.anchors S j, ∑ q ∈ cells d S.m, Δ c (p + q) ≤
        (cells d S.m).card * U := by
      intro p hp
      rw [Finset.sum_comm, Finset.mul_sum, ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun q hq => h2 p hp q hq
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans_eq ?_
    rw [nsmul_eq_mul, ← mul_assoc, hWc]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  set n : ℝ := ((𝒬.anchors S j).card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set X := ∑ c ∈ 𝒬.anchors S j, ∑ p ∈ cells d S.m, ∑ q ∈ cells d S.m, Δ c (p + q) with hX
  have h4 : N * P / h * X = T * (N * 𝒬.r j / h) * (S.w ^ (d + 1) * X) := by rw [hPe]; ring
  have h5 : N * P / h * X ≤ T * (N * 𝒬.r j / h) * (W * U) := by
    rw [h4]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h6 : n * (W * (N * P * Q + C₁)) ≤ T * W * (n * (𝒬.r j * S.w ^ (d + 1)) * N * Q + n * C₁) :=
      by
    have : n * W * C₁ ≤ T * (n * W * C₁) := le_mul_of_one_le_left (by positivity) hT0
    rw [hPe]; linarith
  have h7 : T * W * (N * 𝒬.rate S σ ℓ c' j - 𝒬.share S j * (N / (d + 1) * Real.log N) + n * C₁) =
      T * (N * 𝒬.r j / h) * (W * U) + N * P / h * (n * E₂) +
        T * W * (n * (𝒬.r j * S.w ^ (d + 1)) * N * Q + n * C₁) := by
    rw [rate, share, hPe, hU, hQ, hh, ← hn, ← hE₂, ← hW]
    field_simp
    ring
  rw [h7, mul_add]
  linarith

/-- **The mean over the partitions.** One phase and one pair of shifts are at least as good as the
average. -/
theorem exists_scheme_mean_le [Fintype J] [IsProbabilityMeasure (mass ρ)] (hρ : Measurable ρ)
    {σ : Pt d → ℝ}
    (hσ : IsCompetitor σ) {ℓ : J → ℝ} (hℓ : ∀ j, 0 < ℓ j) {c' C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hc : ∀ n : ℕ, meanLog (RankLimit.column d ((2 * S.e + 1) / S.k)) n ≤
      n * (c' - 1 / (d + 1) * Real.log (n / ((2 * S.e + 1) / S.k : ℝ) ^ d)) + C₁) {R t₀ : ℝ}
    (hR : ∀ {T : Set (Pt d × ℝ)} (_ : MeasurableSet T) {N : ℕ} (_ : 1 ≤ N),
      ∫ x : Fin N → Pt d × ℝ, lvolOn (rel (markR Prod.fst) x) {i | x i ∈ T} 0 1
        ∂Measure.pi (fun _ : Fin N => marked ρ) ≤
      N * ((marked ρ).real T * (R - 1 / (d + 1) * Real.log N) + t₀))
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ (t : Idx d) (p q : Fin d → ℤ) (hp : p ∈ cells d S.m) (hq : q ∈ cells d S.m),
      ∫ x, (𝒬.scheme S hρ hσ t hp hq).H x ∂Measure.pi (fun _ : Fin N => marked ρ) ≤
      -(N / (d + 1) * Real.log N) + N * (∑ j, 𝒬.rate S σ ℓ c' j + (1 - ∑ j, 𝒬.share S j) * R + t₀) +
        ∑ j, (𝒬.anchors S j).card * C₁ := by
  classical
  set Tar := -(N / (d + 1) * Real.log N) + N * (∑ j, 𝒬.rate S σ ℓ c' j +
    (1 - ∑ j, 𝒬.share S j) * R + t₀) + ∑ j, (𝒬.anchors S j).card * C₁ with hTar
  let g : Idx d → (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun t pq =>
    ∑ x ∈ 𝒬.ofPhase S t, colG S.k S.e N (𝒬.P S x.1) (𝒬.bounds S σ x (pq.1 + pq.2)) +
      N * (𝒬.restMass S t * (R - 1 / (d + 1) * Real.log N) + t₀)
  suffices h : ∃ a ∈ phases d S.k S.e ×ˢ (cells d S.m ×ˢ cells d S.m), g a.1 a.2 ≤ Tar by
    obtain ⟨⟨t, p, q⟩, ha, h⟩ := h
    simp only [Finset.mem_product] at ha
    refine ⟨t, p, q, ha.2.1, ha.2.2, le_trans ?_ h⟩
    rw [mean_scheme]
    refine add_le_add le_rfl ((hR (Scheme.measurableSet_rest _) hN).trans_eq ?_)
    rw [marked_rest]
  have hne : (phases d S.k S.e ×ˢ (cells d S.m ×ˢ cells d S.m)).Nonempty :=
    Finset.Nonempty.product ⟨_, phase_mem S.hk 0⟩
      ((cells_nonempty d S.m).product (cells_nonempty d S.m))
  refine Finset.exists_le_of_sum_le hne ?_
  set T : ℝ := ((phases d S.k S.e).card : ℝ) with hT
  set W : ℝ := ((2 * S.m + 1) ^ d) ^ 2 with hW
  have hWc : ((cells d S.m).card : ℝ) * (cells d S.m).card = W := by
    rw [card_cells, hW]; push_cast; ring
  have hmaps : ∀ x ∈ 𝒬.all S, phase S.k S.e x.2 ∈ phases d S.k S.e := fun x _ => phase_mem S.hk _
  -- the remainders
  have h1 : ∑ t ∈ phases d S.k S.e, 𝒬.restMass S t = T * (1 - ∑ j, 𝒬.share S j) := by
    simp only [restMass]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← hT]
    simp only [ofPhase]
    rw [Finset.sum_fiberwise_of_maps_to hmaps, all, Finset.sum_sigma, mul_sub, mul_one,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul, P_eq, share, ← hT]
    ring
  rw [Finset.sum_product]
  simp only [g]
  have h2 : ∑ t ∈ phases d S.k S.e, ∑ pq ∈ cells d S.m ×ˢ cells d S.m,
      ∑ x ∈ 𝒬.ofPhase S t, colG S.k S.e N (𝒬.P S x.1) (𝒬.bounds S σ x (pq.1 + pq.2)) =
      ∑ j, ∑ c ∈ 𝒬.anchors S j, ∑ p ∈ cells d S.m, ∑ q ∈ cells d S.m,
        colG S.k S.e N (𝒬.P S j) (𝒬.bounds S σ ⟨j, c⟩ (p + q)) := by
    have : ∀ t, ∑ pq ∈ cells d S.m ×ˢ cells d S.m,
        ∑ x ∈ 𝒬.ofPhase S t, colG S.k S.e N (𝒬.P S x.1) (𝒬.bounds S σ x (pq.1 + pq.2)) =
        ∑ x ∈ 𝒬.ofPhase S t, ∑ p ∈ cells d S.m, ∑ q ∈ cells d S.m,
          colG S.k S.e N (𝒬.P S x.1) (𝒬.bounds S σ x (p + q)) := fun t => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_product _ _ _
    rw [Finset.sum_congr rfl fun t _ => this t]
    simp only [ofPhase]
    rw [Finset.sum_fiberwise_of_maps_to hmaps, all, Finset.sum_sigma]
  simp only [Finset.sum_add_distrib]
  rw [h2]
  have h3 : ∑ t ∈ phases d S.k S.e, ∑ pq ∈ cells d S.m ×ˢ cells d S.m,
      N * (𝒬.restMass S t * (R - 1 / (d + 1) * Real.log N) + t₀) =
      T * W * (N * ((1 - ∑ j, 𝒬.share S j) * (R - 1 / (d + 1) * Real.log N) + t₀)) := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, hWc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, h1,
      Finset.sum_const, nsmul_eq_mul, ← hT]
    ring
  rw [h3]
  have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => 𝒬.piece_le S hρ hσ hℓ hC₁ hc hN j
  refine (add_le_add h4 le_rfl).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_product, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Nat.cast_mul,
    Nat.cast_mul, hWc, ← hT, hTar]
  ring

end Pieces

end EntropicTime.RankLimit
