module

public import Mathlib
public import EntropicTime.WeakFailHalf

/-!
# A flow in the half-cell, from its time and its stream function

`Flow` is a pair of functions on the half-cell below the front (null coordinates `(p, b)`): `N`, which is
`1 - 2 u`, and the label `lab` of the trajectories. They are monotone, equal to the right constants on the
sides, and satisfy `∂_p N ∂_b lab + ∂_b N ∂_p lab = 0` outside a null set. From this we construct the
trajectories (the inverse of `(lab, u)`) and an element of `Half`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.WeakFail

/-- The domain of the labels. -/
def Dom : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 ≤ 6 ∧ 0 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 8}

/-- The points of the half-cell outside the interfaces between the sectors. -/
def Reg (lab : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) := {z | z ∈ K ∧ z.2 ≠ 0 ∧ z.1 ≠ 1 ∧ lab z.1 z.2 ≠ 2 / 3}

/-- A time and a stream function in the half-cell. -/
structure Flow where
  /-- `1 - 2 u` -/
  N : ℝ → ℝ → ℝ
  /-- the label of the trajectories -/
  lab : ℝ → ℝ → ℝ
  N_cont : ContinuousOn (fun z : ℝ × ℝ => N z.1 z.2) {z | 0 ≤ z.1 ∧ z.2 ≤ 8}
  N_zero : ∀ {b : ℝ}, b ≤ 8 → N 0 b = 0
  N_mono : ∀ {p p' b : ℝ}, 0 ≤ p → p ≤ p' → b ≤ 8 → N p b ≤ N p' b
  N_anti : ∀ {p b b' : ℝ}, 0 ≤ p → b ≤ b' → b' ≤ 8 → N p b' ≤ N p b
  N_strict : ∀ {p b b' : ℝ}, 0 < p → 0 ≤ p + b → b < b' → p + b' ≤ 8 → N p b' < N p b
  N_strict' : ∀ {p p' b : ℝ}, 0 < p → p < p' → 0 ≤ p + b → p' + b ≤ 8 → N p b < N p' b
  N_face : ∀ {p b : ℝ}, p - b = 4 → 0 ≤ p + b → p + b ≤ 8 → N p b = 1
  lab_cont : ContinuousOn (fun z : ℝ × ℝ => lab z.1 z.2) Dom
  lab_strict : ∀ {p b b' : ℝ}, 0 < p → p ≤ 6 → 0 ≤ p + b → b < b' → p + b' ≤ 8 → lab p b < lab p b'
  lab_strict' : ∀ {p p' b : ℝ}, 0 < p → p < p' → p' ≤ 6 → 0 ≤ p + b → p' + b ≤ 8 → lab p b < lab p' b
  lab_axis : ∀ {p : ℝ}, 0 < p → p ≤ 6 → lab p (-p) = 0
  lab_axis' : ∀ {p : ℝ}, 0 < p → p ≤ 6 → lab p (8 - p) = 1
  lab_P : ∀ {p b : ℝ}, 0 < p → p ≤ 6 → 0 ≤ p + b → p + b ≤ 8 → lab p b ≤ 2 / 3 → b ≤ 0
  lab_Q : ∀ ω > (2 / 3 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p b : ℝ, 0 < p → p < δ → 0 ≤ p + b →
    b ≤ 8 - ε → lab p b < ω
  /-- the density of the trajectories -/
  dens : ℝ × ℝ → ℝ
  measurable_dens : Measurable dens
  dens_nonneg : ∀ z, 0 ≤ dens z
  dens_pos : ∀ {z}, z ∈ K → 0 < dens z
  null_reg : volume (K \ Reg lab) = 0
  /-- a constant -/
  B : ℝ
  deriv : ∀ z ∈ Reg lab, ∃ Np Nr lp lb : ℝ,
    HasFDerivAt (fun z : ℝ × ℝ => N z.1 z.2)
      (Np • ContinuousLinearMap.fst ℝ ℝ ℝ + (-Nr) • ContinuousLinearMap.snd ℝ ℝ ℝ) z ∧
    HasFDerivAt (fun z : ℝ × ℝ => lab z.1 z.2)
      (lp • ContinuousLinearMap.fst ℝ ℝ ℝ + lb • ContinuousLinearMap.snd ℝ ℝ ℝ) z ∧
    0 < Np ∧ 0 < Nr ∧ 0 < lp ∧ Np * lb = Nr * lp ∧ dens z = lp * Nr ∧
    Real.exp (-B) * N z.1 z.2 ^ 2 ≤ Np * Nr / 4 ∧ Np * Nr / 4 ≤ Real.exp B * (N z.1 z.2 ^ 2)⁻¹

namespace Flow

variable (Fl : Flow)

/-- The part of the domain below the slab's half-cell and its sides. -/
def Cl : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 8 ∧ z.1 - z.2 ≤ 4}

lemma Cl_sub {z : ℝ × ℝ} (h : z ∈ Cl) : z ∈ Dom := ⟨h.1, by linarith [h.2.2.1, h.2.2.2], h.2.1, h.2.2.1⟩

lemma K_sub {z : ℝ × ℝ} (h : z ∈ K) : z ∈ Cl := ⟨h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

lemma N_pos {p b : ℝ} (hp : 0 < p) (h : 0 ≤ p + b) (h' : b < 8) : 0 < Fl.N p b := by
  have h1 : 0 < min p (8 - b) := lt_min hp (by linarith)
  rcases le_total 0 b with hb | hb
  · have h2 := Fl.N_strict' (p := min p (8 - b) / 2) (p' := min p (8 - b)) (b := b) (by linarith)
      (by linarith) (by linarith) (by linarith [min_le_right p (8 - b)])
    have h3 := Fl.N_mono (p := 0) (p' := min p (8 - b) / 2) (b := b) le_rfl (by linarith) h'.le
    have h4 := Fl.N_mono (p := min p (8 - b)) (p' := p) (b := b) h1.le (min_le_left _ _) h'.le
    rw [Fl.N_zero h'.le] at h3
    linarith
  · have h2 := Fl.N_strict' (p := min p 1 / 2) (p' := min p 1) (b := 0) (by positivity)
      (by linarith [lt_min hp one_pos]) (by positivity) (by linarith [min_le_right p 1])
    have h3 := Fl.N_mono (p := 0) (p' := min p 1 / 2) (b := 0) le_rfl (by positivity) (by norm_num)
    have h4 := Fl.N_mono (p := min p 1) (p' := p) (b := 0) (by positivity) (min_le_left _ _) (by norm_num)
    have h5 := Fl.N_anti hp.le hb (by norm_num)
    rw [Fl.N_zero (by norm_num)] at h3
    linarith

lemma N_ge_one {p b : ℝ} (hp : 0 < p) (hp' : p ≤ 6) (h1 : 0 ≤ p + b) (h2 : p + b ≤ 8) (h3 : 4 ≤ p - b) :
    1 ≤ Fl.N p b := by
  rw [← Fl.N_face (p := p) (b := p - 4) (by ring) (by linarith) (by linarith)]
  exact Fl.N_anti hp.le (by linarith) (by linarith)

lemma N_lt_one {p b : ℝ} (h : (p, b) ∈ K) : Fl.N p b < 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  rcases le_total 2 p with hp | hp
  · rw [← Fl.N_face (p := p) (b := p - 4) (by ring) (by linarith) (by linarith)]
    exact Fl.N_strict h1 (by linarith) (by linarith) h3.le
  · calc Fl.N p b < Fl.N p (-p) := Fl.N_strict h1 (by linarith) (by linarith) h3.le
      _ ≤ Fl.N 2 (-p) := Fl.N_mono h1.le hp (by linarith)
      _ ≤ Fl.N 2 (-2) := Fl.N_anti (by norm_num) (by linarith) (by linarith)
      _ = 1 := Fl.N_face (by norm_num) (by norm_num) (by norm_num)

lemma mem_Cl {z : ℝ × ℝ} (h : z ∈ Dom) (h' : Fl.N z.1 z.2 ≤ 1) : z ∈ Cl := by
  refine ⟨h.1, h.2.2.1, h.2.2.2, not_lt.1 fun h4 => ?_⟩
  obtain ⟨h1, h2, h3, h3'⟩ := h
  rcases h3'.eq_or_lt with h5 | h5
  · linarith
  · have := Fl.N_strict (b' := min (8 - z.1) (z.1 - 4)) h1 h3 (lt_min (by linarith) (by linarith))
      (by linarith [min_le_left (8 - z.1) (z.1 - 4)])
    have h6 := Fl.N_ge_one (b := min (8 - z.1) (z.1 - 4)) h1 h2
      (by linarith [lt_min (show z.2 < 8 - z.1 by linarith) (show z.2 < z.1 - 4 by linarith)])
      (by linarith [min_le_left (8 - z.1) (z.1 - 4)])
      (by linarith [min_le_right (8 - z.1) (z.1 - 4)])
    linarith

/-- On a level set of the label, the coordinate `p` increases with `N`. -/
lemma fst_le {z z' : ℝ × ℝ} (h : z ∈ Dom) (h' : z' ∈ Dom) (e : Fl.lab z.1 z.2 = Fl.lab z'.1 z'.2)
    (e' : Fl.N z'.1 z'.2 ≤ Fl.N z.1 z.2) : z'.1 ≤ z.1 := by
  refine not_lt.1 fun hlt => ?_
  obtain ⟨p, b⟩ := z
  obtain ⟨p', b'⟩ := z'
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  simp only at *
  rcases lt_or_ge b b' with hb | hb
  · -- both coordinates of `z'` are larger
    have k1 := Fl.lab_strict h1 h2 h3 hb (by linarith)
    have k2 := Fl.lab_strict' (b := b') h1 hlt h2' (by linarith) h4'
    linarith
  · have h5 : Fl.N p b < Fl.N p' b' := by
      rcases h3.eq_or_lt with h6 | h6
      · exact (Fl.N_strict' h1 hlt h3 (by linarith)).trans_le (Fl.N_anti h1'.le hb (by linarith))
      rcases hb.eq_or_lt with h7 | h7
      · subst h7; exact Fl.N_strict' h1 hlt h3 h4'
      have m1 := le_max_left b' (-p)
      have m2 := le_max_right b' (-p)
      have m3 : max b' (-p) < b := max_lt h7 (by linarith)
      calc Fl.N p b < Fl.N p (max b' (-p)) := Fl.N_strict h1 (by linarith) m3 h4
        _ ≤ Fl.N p' (max b' (-p)) := Fl.N_mono h1.le hlt.le (by linarith)
        _ ≤ Fl.N p' b' := Fl.N_anti h1'.le m1 (by linarith)
    linarith

/-- On a level set of the label, the coordinate `b` decreases with `N`. -/
lemma snd_le {z z' : ℝ × ℝ} (h : z ∈ Dom) (h' : z' ∈ Dom) (e : Fl.lab z.1 z.2 = Fl.lab z'.1 z'.2)
    (e' : Fl.N z'.1 z'.2 ≤ Fl.N z.1 z.2) : z.2 ≤ z'.2 := by
  have hp := Fl.fst_le h h' e e'
  refine not_lt.1 fun hlt => ?_
  obtain ⟨p, b⟩ := z
  obtain ⟨p', b'⟩ := z'
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  simp only at *
  have k1 := Fl.lab_strict h1 h2 (show 0 ≤ p + b' by linarith) hlt h4
  rcases hp.eq_or_lt with h5 | h5
  · subst h5; linarith
  · have k2 := Fl.lab_strict' (b := b') h1' h5 h2 h3' (by linarith)
    linarith

/-- The time and the label determine the point. -/
lemma unique {z z' : ℝ × ℝ} (h : z ∈ Dom) (h' : z' ∈ Dom) (e : Fl.lab z.1 z.2 = Fl.lab z'.1 z'.2)
    (e' : Fl.N z.1 z.2 = Fl.N z'.1 z'.2) : z = z' :=
  Prod.ext (le_antisymm (Fl.fst_le h' h e.symm e'.le) (Fl.fst_le h h' e e'.ge))
    (le_antisymm (Fl.snd_le h h' e e'.ge) (Fl.snd_le h' h e.symm e'.le))

/-- The time and the label vary continuously. -/
lemma cont_pair : ContinuousOn (fun z : ℝ × ℝ => (Fl.lab z.1 z.2, Fl.N z.1 z.2)) Dom :=
  Fl.lab_cont.prodMk (Fl.N_cont.mono fun z hz => ⟨hz.1.le, by linarith [hz.1, hz.2.2.2]⟩)

/-- The part of the domain where `N ≥ N δ (8 - δ)`. -/
lemma isCompact_Dom {δ : ℝ} (hδ : 0 < δ) : IsCompact {z : ℝ × ℝ | δ ≤ z.1 ∧ z ∈ Dom} := by
  have h1 : IsCompact (Icc (0 : ℝ) 6 ×ˢ Icc (-6 : ℝ) 8) := isCompact_Icc.prod isCompact_Icc
  refine h1.of_isClosed_subset ?_ ?_
  · have : {z : ℝ × ℝ | δ ≤ z.1 ∧ z ∈ Dom} =
        {z : ℝ × ℝ | δ ≤ z.1 ∧ z.1 ≤ 6 ∧ 0 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 8} := by
      ext z; constructor
      · rintro ⟨h, _, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨h, hδ.trans_le h, h'⟩
    rw [this]
    simp only [ofPred_and]
    repeat' apply IsClosed.inter
    all_goals exact isClosed_le (by fun_prop) (by fun_prop)
  · rintro z ⟨h, h1, h2, h3, h4⟩
    exact ⟨⟨h1.le, h2⟩, by linarith, by linarith⟩

lemma le_of_N {δ : ℝ} (hδ : 0 < δ) {z : ℝ × ℝ} (hz : z ∈ Dom)
    (h : Fl.N z.1 z.2 < Fl.N δ (8 - δ)) : z.1 < δ := by
  by_contra h1
  have h1 := not_lt.1 h1
  have h2 := Fl.N_mono (b := z.2) hδ.le h1 (by linarith [hz.1, hz.2.2.2])
  have h3 := Fl.N_anti (p := δ) (b := z.2) (b' := 8 - δ) hδ.le (by linarith [hz.2.2.2]) (by linarith)
  linarith

/-- Every continuous selection principle used below: a map into a compact set whose image under a
continuous map converges to a value taken only at `z₀` converges to `z₀`. -/
lemma tendsto_of_compact {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {C : Set Y} (hC : IsCompact C) {f : Y → Z} (hf : ContinuousOn f C) {y₀ : Y}
    (hinj : ∀ y ∈ C, f y = f y₀ → y = y₀) {l : Filter X} {g : X → Y} (hg : ∀ᶠ x in l, g x ∈ C)
    (hfg : Tendsto (fun x => f (g x)) l (𝓝 (f y₀))) : Tendsto g l (𝓝 y₀) := by
  refine hC.tendsto_nhds_of_unique_mapClusterPt hg fun y hy hcl => hinj y hy ?_
  rw [mapClusterPt_iff_ultrafilter] at hcl
  obtain ⟨U, hU, hU'⟩ := hcl
  have h1 : Tendsto g U (𝓝[C] y) := tendsto_nhdsWithin_iff.2 ⟨hU', hU hg⟩
  exact tendsto_nhds_unique ((hf y hy).tendsto.comp h1) (hfg.mono_left hU)

/-- For every label and every `p` there is one point. -/
lemma exists_b {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 6) :
    ∃ b, (p, b) ∈ Dom ∧ Fl.lab p b = ω := by
  have h1 : ContinuousOn (fun b => Fl.lab p b) (Icc (-p) (8 - p)) :=
    Fl.lab_cont.comp (f := fun b => (p, b)) (by fun_prop) fun b hb => ⟨hp, hp', by linarith [hb.1], by linarith [hb.2]⟩
  have h2 := intermediate_value_Icc (by linarith) h1
  rw [Fl.lab_axis hp hp', Fl.lab_axis' hp hp'] at h2
  obtain ⟨b, hb, hb'⟩ := h2 ⟨hω.1.le, hω.2.le⟩
  exact ⟨b, ⟨hp, hp', by linarith [hb.1], by linarith [hb.2]⟩, hb'⟩

/-- For every label and every time there is one point. -/
lemma exists_point {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) {m : ℝ} (hm : 0 < m) (hm' : m ≤ 1) :
    ∃ z ∈ Dom, Fl.lab z.1 z.2 = ω ∧ Fl.N z.1 z.2 = m := by
  choose! β hβ hβ' using fun p (hp : p ∈ Ioc (0 : ℝ) 6) => Fl.exists_b hω hp.1 hp.2
  have hcont : ∀ p ∈ Ioc (0 : ℝ) 6, ContinuousWithinAt β (Ioc 0 6) p := by
    intro p hp
    have h1 : Tendsto (fun p' => (p', β p')) (𝓝[Ioc 0 6] p) (𝓝 (p, β p)) := by
      refine tendsto_of_compact (isCompact_Dom (half_pos hp.1))
        (f := fun z : ℝ × ℝ => (Fl.lab z.1 z.2, z.1))
        ((Fl.lab_cont.prodMk continuousOn_fst).mono fun z hz => hz.2) ?_ ?_ ?_
      · rintro ⟨p', b'⟩ hz h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        subst h2
        have hz2 := hz.2
        have hb := hβ p' hp
        refine Prod.ext rfl ?_
        rcases lt_trichotomy b' (β p') with h2 | h2 | h2
        · exact absurd h1 (Fl.lab_strict hp.1 hp.2 hz2.2.2.1 h2 hb.2.2.2).ne
        · exact h2
        · exact absurd h1.symm (Fl.lab_strict hp.1 hp.2 hb.2.2.1 h2 hz2.2.2.2).ne
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self hp.1))] with p' h1 h2
        exact ⟨le_of_lt h2, hβ p' h1⟩
      · refine Tendsto.prodMk_nhds ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p' h1
        rw [hβ' p' h1, hβ' p hp]
    exact h1.snd_nhds
  -- `N` is small at the beginning
  have h0 : Tendsto (fun p : ℝ => Fl.N p (-p)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Fl.N_cont (0, 0) ⟨le_rfl, by norm_num⟩).tendsto
    simp only [Fl.N_zero (show (0 : ℝ) ≤ 8 by norm_num)] at h1
    refine h1.comp (f := fun p : ℝ => (p, -p)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Continuous fun p : ℝ => (p, -p) := by fun_prop
      have h2 := this.tendsto 0
      rw [neg_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact ⟨le_of_lt hp, by linarith [show (0 : ℝ) < p from hp]⟩
  obtain ⟨p₀, h1, h2⟩ := ((h0.eventually (gt_mem_nhds hm)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 6 by norm_num))).exists
  have h3 : ContinuousOn (fun p => Fl.N p (β p)) (Icc p₀ 6) := by
    have hs : Icc p₀ 6 ⊆ Ioc 0 6 := fun p hp => ⟨h2.1.trans_le hp.1, hp.2⟩
    exact Fl.N_cont.comp (f := fun p => (p, β p))
      (continuousOn_id.prodMk fun p hp => (hcont p (hs hp)).mono hs) fun p hp => by
        have := hβ p (hs hp)
        exact ⟨this.1.le, by linarith [this.1, this.2.2.2]⟩
  have h4 := intermediate_value_Icc h2.2.le h3
  have h5 := hβ p₀ ⟨h2.1, h2.2.le⟩
  have h6 := hβ 6 ⟨by norm_num, le_rfl⟩
  have h7 := Fl.N_anti (p := p₀) h2.1.le (by linarith [h5.2.2.1] : -p₀ ≤ β p₀)
    (by linarith [h5.1, h5.2.2.2])
  have h8 := Fl.N_ge_one (p := 6) (by norm_num) le_rfl h6.2.2.1 h6.2.2.2 (by linarith [h6.2.2.2])
  obtain ⟨p, hp, hp'⟩ := h4 ⟨(h7.trans_lt h1).le, hm'.trans h8⟩
  have hp2 : p ∈ Ioc (0 : ℝ) 6 := ⟨h2.1.trans_le hp.1, hp.2⟩
  exact ⟨(p, β p), hβ p hp2, hβ' p hp2, hp'⟩

open Classical in
/-- The point of label `ω` at the time `s`. -/
noncomputable def point (ω s : ℝ) : ℝ × ℝ :=
  if h : ∃ z ∈ Dom, Fl.lab z.1 z.2 = ω ∧ Fl.N z.1 z.2 = 1 - 2 * s then h.choose else (0, 0)

lemma point_spec {ω s : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s) (hs' : s < 1 / 2) :
    Fl.point ω s ∈ Dom ∧ Fl.lab (Fl.point ω s).1 (Fl.point ω s).2 = ω ∧
      Fl.N (Fl.point ω s).1 (Fl.point ω s).2 = 1 - 2 * s := by
  have h := Fl.exists_point hω (m := 1 - 2 * s) (by linarith) (by linarith)
  rw [point, dite_eq_left h]
  exact h.choose_spec

/-- The trajectory of label `ω`. -/
noncomputable def traj (ω s : ℝ) : ℝ × ℝ :=
  if ω ∈ Ioo (0 : ℝ) 1 ∧ s < 1 / 2 then Fl.point ω (max s 0) else if ω ≤ 2 / 3 then (0, 0) else (0, 8)

lemma traj_eq {ω s : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (hs' : s < 1 / 2) :
    Fl.traj ω s = Fl.point ω (max s 0) := ite_eq_left ⟨hω, hs'⟩

lemma traj_spec {ω s : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (hs' : s < 1 / 2) :
    Fl.traj ω s ∈ Dom ∧ Fl.lab (Fl.traj ω s).1 (Fl.traj ω s).2 = ω ∧
      Fl.N (Fl.traj ω s).1 (Fl.traj ω s).2 = 1 - 2 * max s 0 := by
  rw [Fl.traj_eq hω hs']
  exact Fl.point_spec hω (le_max_right _ _) (max_lt hs' (by norm_num))

lemma traj_half {ω : ℝ} : Fl.traj ω (1 / 2) = if ω ≤ 2 / 3 then (0, 0) else (0, 8) :=
  ite_eq_right fun h => lt_irrefl _ h.2

lemma traj_zero {ω : ℝ} (h : 0 < ω) (h' : ω < 1) : (Fl.traj ω 0).1 - (Fl.traj ω 0).2 = 4 := by
  obtain ⟨h1, h2, h3⟩ := Fl.traj_spec ⟨h, h'⟩ (s := 0) (by norm_num)
  rw [max_self, mul_zero, sub_zero] at h3
  have h4 := Fl.mem_Cl h1 h3.le
  refine le_antisymm h4.2.2.2 (not_lt.1 fun h5 => ?_)
  generalize Fl.traj ω 0 = z at *
  obtain ⟨p, b⟩ := z
  simp only at *
  have h6 : (p, b) ∈ K := by
    refine ⟨h1.1, lt_of_le_of_ne h1.2.2.1 fun h7 => ?_, lt_of_le_of_ne h1.2.2.2 fun h7 => ?_, h5⟩
    · have : b = -p := by simp only at h7; linarith
      rw [this, Fl.lab_axis h1.1 h1.2.1] at h2; linarith
    · have : b = 8 - p := by simp only at h7; linarith
      rw [this, Fl.lab_axis' h1.1 h1.2.1] at h2; linarith
  linarith [Fl.N_lt_one h6]

lemma traj_mem_K {ω s : ℝ} (h : (ω, s) ∈ S) : Fl.traj ω s ∈ K := by
  obtain ⟨hω, hs⟩ := h
  simp only at hω hs
  obtain ⟨h1, h2, h3⟩ := Fl.traj_spec hω hs.2
  rw [max_eq_left hs.1.le] at h3
  have h4 := Fl.mem_Cl h1 (by linarith [hs.1])
  generalize Fl.traj ω s = z at *
  obtain ⟨p, b⟩ := z
  simp only at *
  refine ⟨h1.1, lt_of_le_of_ne h1.2.2.1 fun h7 => ?_, lt_of_le_of_ne h1.2.2.2 fun h7 => ?_,
    lt_of_le_of_ne h4.2.2.2 fun h7 => ?_⟩
  · have : b = -p := by simp only at h7; linarith
    rw [this, Fl.lab_axis h1.1 h1.2.1] at h2; linarith [hω.1]
  · have : b = 8 - p := by simp only at h7; linarith
    rw [this, Fl.lab_axis' h1.1 h1.2.1] at h2; linarith [hω.2]
  · rw [Fl.N_face h7 h1.2.2.1 h1.2.2.2] at h3; linarith [hs.1]

/-- The trajectories depend continuously on the label and on the time. -/
lemma continuousAt_traj {ω s : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (hs : s < 1 / 2) :
    ContinuousAt (fun w : ℝ × ℝ => Fl.traj w.1 w.2) (ω, s) := by
  obtain ⟨h1, h2, h3⟩ := Fl.traj_spec hω hs
  have hev : ∀ᶠ w : ℝ × ℝ in 𝓝 (ω, s), w.1 ∈ Ioo (0 : ℝ) 1 ∧ w.2 < 1 / 2 :=
    (continuous_fst.continuousAt.eventually_mem (Ioo_mem_nhds hω.1 hω.2)).and
      (continuous_snd.continuousAt.eventually_mem (Iio_mem_nhds hs))
  have hm : 0 < 1 - 2 * max s 0 := by linarith [max_lt hs (by norm_num : (0 : ℝ) < 1 / 2)]
  -- the points stay away from `p = 0`
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 (ω, s), δ ≤ (Fl.traj w.1 w.2).1 := by
    have h0 : Tendsto (fun p : ℝ => Fl.N p (-p)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (Fl.N_cont (0, 0) ⟨le_rfl, by norm_num⟩).tendsto
      simp only [Fl.N_zero (show (0 : ℝ) ≤ 8 by norm_num)] at h1
      refine h1.comp (f := fun p : ℝ => (p, -p)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Continuous fun p : ℝ => (p, -p) := by fun_prop
        have h2 := this.tendsto 0
        rw [neg_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact ⟨le_of_lt hp, by linarith [show (0 : ℝ) < p from hp]⟩
    obtain ⟨p₀, k1, k2⟩ := ((h0.eventually (gt_mem_nhds (half_pos hm))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 6 by norm_num))).exists
    refine ⟨p₀, k2.1, ?_⟩
    have hc : ContinuousAt (fun w : ℝ × ℝ => 1 - 2 * max w.2 0) (ω, s) := by fun_prop
    filter_upwards [hev, hc.eventually (lt_mem_nhds (half_lt_self hm))] with w hw hw'
    obtain ⟨e1, e2, e3⟩ := Fl.traj_spec hw.1 hw.2
    by_contra h
    have h := not_le.1 h
    have l1 := Fl.N_mono (b := -p₀) e1.1.le h.le (by linarith [k2.1])
    have l2 := Fl.N_anti (p := (Fl.traj w.1 w.2).1) (b := -p₀) (b' := (Fl.traj w.1 w.2).2)
      e1.1.le (by linarith [e1.2.2.1]) (by linarith [e1.2.2.2, e1.1])
    linarith
  refine tendsto_of_compact (isCompact_Dom hδ) (Fl.cont_pair.mono fun z hz => hz.2) ?_ ?_ ?_
  · intro z hz h
    exact Fl.unique hz.2 h1 (congrArg Prod.fst h) (congrArg Prod.snd h)
  · filter_upwards [hev, hδ'] with w hw hw' using ⟨hw', (Fl.traj_spec hw.1 hw.2).1⟩
  · have hc : ContinuousAt (fun w : ℝ × ℝ => (w.1, 1 - 2 * max w.2 0)) (ω, s) := by fun_prop
    have e : (Fl.lab (Fl.traj ω s).1 (Fl.traj ω s).2, Fl.N (Fl.traj ω s).1 (Fl.traj ω s).2) =
        (ω, 1 - 2 * max s 0) := Prod.ext h2 h3
    change Tendsto _ _ (𝓝 (Fl.lab (Fl.traj ω s).1 (Fl.traj ω s).2,
      Fl.N (Fl.traj ω s).1 (Fl.traj ω s).2))
    rw [e]
    refine hc.tendsto.congr' ?_
    filter_upwards [hev] with w hw
    obtain ⟨e1, e2, e3⟩ := Fl.traj_spec hw.1 hw.2
    exact (Prod.ext e2 e3).symm

lemma tendsto_half {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) :
    Tendsto (Fl.traj ω) (𝓝[<] (1 / 2)) (𝓝 (if ω ≤ 2 / 3 then (0, 0) else (0, 8))) := by
  have hp : ∀ ε > 0, ∀ᶠ s in 𝓝[<] (1 / 2 : ℝ), (Fl.traj ω s).1 < ε := by
    intro ε hε
    have hδ : 0 < min ε 1 := lt_min hε one_pos
    have h1 : 0 < Fl.N (min ε 1) (8 - min ε 1) := Fl.N_pos hδ (by linarith) (by linarith)
    have hc : ContinuousAt (fun s : ℝ => 1 - 2 * max s 0) (1 / 2) := by fun_prop
    have h2 : (1 : ℝ) - 2 * max (1 / 2) 0 = 0 := by norm_num
    have h3 := hc.tendsto
    rw [h2] at h3
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h3.eventually (gt_mem_nhds h1))]
      with s hs hs'
    obtain ⟨e1, e2, e3⟩ := Fl.traj_spec hω hs
    exact (Fl.le_of_N hδ e1 (by rw [e3]; exact hs')).trans_le (min_le_left _ _)
  have hD : ∀ᶠ s in 𝓝[<] (1 / 2 : ℝ), Fl.traj ω s ∈ Dom ∧
      Fl.lab (Fl.traj ω s).1 (Fl.traj ω s).2 = ω := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ⟨(Fl.traj_spec hω hs).1, (Fl.traj_spec hω hs).2.1⟩
  have h1 : Tendsto (fun s => (Fl.traj ω s).1) (𝓝[<] (1 / 2)) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hp ε hε, hD] with s hs hs'
    rw [Real.dist_eq, sub_zero, abs_of_pos hs'.1.1]; exact hs
  by_cases h : ω ≤ 2 / 3
  · have h3 : Tendsto (fun s => (Fl.traj ω s).2) (𝓝[<] (1 / 2)) (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hp ε hε, hD] with s hs hs'
      have h2 := Fl.lab_P hs'.1.1 hs'.1.2.1 hs'.1.2.2.1 hs'.1.2.2.2 (hs'.2.le.trans h)
      rw [Real.dist_eq, sub_zero, abs_of_nonpos h2]; linarith [hs'.1.2.2.1]
    rw [ite_eq_left h]; exact h1.prodMk_nhds h3
  · have h3 : Tendsto (fun s => (Fl.traj ω s).2) (𝓝[<] (1 / 2)) (𝓝 8) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨δ, hδ, hQ⟩ := Fl.lab_Q ω (not_le.1 h) ε hε
      filter_upwards [hp δ hδ, hD] with s hs hs'
      have h2 : 8 - ε < (Fl.traj ω s).2 := by
        by_contra h3
        exact absurd hs'.2 (hQ _ _ hs'.1.1 hs hs'.1.2.2.1 (not_lt.1 h3)).ne
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs'.1.1, hs'.1.2.2.2])]; linarith
    rw [ite_eq_right h]; exact h1.prodMk_nhds h3

lemma traj_of_ge {ω s : ℝ} (h : 1 / 2 ≤ s) :
    Fl.traj ω s = if ω ≤ 2 / 3 then (0, 0) else (0, 8) :=
  ite_eq_right fun h' => absurd h'.2 (not_lt.2 h)

lemma continuous_traj (ω : ℝ) : Continuous (Fl.traj ω) := by
  by_cases hω : ω ∈ Ioo (0 : ℝ) 1
  · refine continuous_iff_continuousAt.2 fun s => ?_
    rcases lt_trichotomy s (1 / 2) with h | h | h
    · exact (Fl.continuousAt_traj hω h).comp (f := fun s => (ω, s)) (by fun_prop)
    · subst h
      refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
      · change Tendsto _ _ _
        rw [Fl.traj_half]; exact Fl.tendsto_half hω
      · change Tendsto _ _ _
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [Fl.traj_half, Fl.traj_of_ge (le_of_lt hs)]
    · refine (continuousAt_const (x := s) (y := if ω ≤ 2 / 3 then ((0 : ℝ), (0 : ℝ)) else (0, 8))).congr ?_
      filter_upwards [Ioi_mem_nhds h] with r hr
      rw [Fl.traj_of_ge (le_of_lt hr)]
  · have : Fl.traj ω = fun _ => if ω ≤ 2 / 3 then ((0 : ℝ), (0 : ℝ)) else (0, 8) := by
      funext s; exact ite_eq_right fun h => hω h.1
    rw [this]; exact continuous_const

lemma measurable_traj : Measurable fun w : ℝ × ℝ => Fl.traj w.1 w.2 := by
  have hs : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Iio (1 / 2 : ℝ)) := measurableSet_Ioo.prod measurableSet_Iio
  refine measurable_of_measurable_union_cover _ _ hs hs.compl (by rw [union_compl_self]) ?_ ?_
  · have hc : ContinuousOn (fun w : ℝ × ℝ => Fl.traj w.1 w.2) (Ioo (0 : ℝ) 1 ×ˢ Iio (1 / 2 : ℝ)) :=
      fun w hw => (Fl.continuousAt_traj hw.1 hw.2).continuousWithinAt
    exact (continuousOn_iff_continuous_restrict.1 hc).measurable
  · have : Measurable fun w : ℝ × ℝ => if w.1 ≤ 2 / 3 then ((0 : ℝ), (0 : ℝ)) else (0, 8) :=
      Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const measurable_const
    have e : (fun a : ↥(Ioo (0 : ℝ) 1 ×ˢ Iio (1 / 2 : ℝ))ᶜ => Fl.traj a.1.1 a.1.2) =
        (fun w : ℝ × ℝ => if w.1 ≤ 2 / 3 then ((0 : ℝ), (0 : ℝ)) else (0, 8)) ∘ Subtype.val := by
      funext w; exact ite_eq_right w.2
    exact e ▸ this.comp measurable_subtype_coe

/-- The exceptional times. -/
def bad₀ (ω : ℝ) : Set ℝ := {s | s ∈ Ioo (0 : ℝ) (1 / 2) ∧ ω ∈ Ioo (0 : ℝ) 1 ∧
  ((Fl.traj ω s).2 = 0 ∨ (Fl.traj ω s).1 = 1)}

lemma time_unique {ω s s' : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) (1 / 2))
    (hs' : s' ∈ Ioo (0 : ℝ) (1 / 2)) (h : Fl.traj ω s = Fl.traj ω s') : s = s' := by
  have h1 := (Fl.traj_spec hω hs.2).2.2
  have h2 := (Fl.traj_spec hω hs'.2).2.2
  rw [max_eq_left hs.1.le] at h1
  rw [max_eq_left hs'.1.le, ← h] at h2
  linarith

lemma countable_bad₀ (ω : ℝ) : (Fl.bad₀ ω).Countable := by
  have h1 : {s | s ∈ Ioo (0 : ℝ) (1 / 2) ∧ ω ∈ Ioo (0 : ℝ) 1 ∧ (Fl.traj ω s).2 = 0}.Subsingleton := by
    rintro s ⟨hs, hω, h⟩ s' ⟨hs', _, h'⟩
    refine Fl.time_unique hω hs hs' ?_
    obtain ⟨a1, a2, _⟩ := Fl.traj_spec hω hs.2
    obtain ⟨b1, b2, _⟩ := Fl.traj_spec hω hs'.2
    generalize Fl.traj ω s = z at *
    generalize Fl.traj ω s' = z' at *
    obtain ⟨p, b⟩ := z
    obtain ⟨p', b'⟩ := z'
    simp only at *
    subst h; subst h'
    rcases lt_trichotomy p p' with h | h | h
    · have := Fl.lab_strict' a1.1 h b1.2.1 a1.2.2.1 b1.2.2.2
      simp only at this; linarith
    · rw [h]
    · have := Fl.lab_strict' b1.1 h a1.2.1 b1.2.2.1 a1.2.2.2
      simp only at this; linarith
  have h2 : {s | s ∈ Ioo (0 : ℝ) (1 / 2) ∧ ω ∈ Ioo (0 : ℝ) 1 ∧ (Fl.traj ω s).1 = 1}.Subsingleton := by
    rintro s ⟨hs, hω, h⟩ s' ⟨hs', _, h'⟩
    refine Fl.time_unique hω hs hs' ?_
    obtain ⟨a1, a2, _⟩ := Fl.traj_spec hω hs.2
    obtain ⟨b1, b2, _⟩ := Fl.traj_spec hω hs'.2
    generalize Fl.traj ω s = z at *
    generalize Fl.traj ω s' = z' at *
    obtain ⟨p, b⟩ := z
    obtain ⟨p', b'⟩ := z'
    simp only at *
    subst h; subst h'
    rcases lt_trichotomy b b' with h | h | h
    · have := Fl.lab_strict a1.1 a1.2.1 a1.2.2.1 h b1.2.2.2
      simp only at this; linarith
    · rw [h]
    · have := Fl.lab_strict a1.1 a1.2.1 b1.2.2.1 h a1.2.2.2
      simp only at this; linarith
  refine (h1.countable.union h2.countable).mono ?_
  rintro s ⟨hs, hω, h | h⟩
  · exact Or.inl ⟨hs, hω, h⟩
  · exact Or.inr ⟨hs, hω, h⟩

lemma mem_Reg {ω s : ℝ} (h : (ω, s) ∈ S) (hω : ω ≠ 2 / 3) (hb : s ∉ Fl.bad₀ ω) :
    Fl.traj ω s ∈ Reg Fl.lab := by
  refine ⟨Fl.traj_mem_K h, fun h1 => hb ⟨h.2, h.1, Or.inl h1⟩, fun h1 => hb ⟨h.2, h.1, Or.inr h1⟩, ?_⟩
  rw [(Fl.traj_spec h.1 h.2.2).2.1]; exact hω

/-- The pair (label, time). -/
noncomputable def Ψ (z : ℝ × ℝ) : ℝ × ℝ := (Fl.lab z.1 z.2, (1 - Fl.N z.1 z.2) / 2)

lemma Ψ_traj {ω s : ℝ} (h : (ω, s) ∈ S) : Fl.Ψ (Fl.traj ω s) = (ω, s) := by
  obtain ⟨-, h2, h3⟩ := Fl.traj_spec h.1 h.2.2
  rw [max_eq_left h.2.1.le] at h3
  refine Prod.ext h2 ?_
  simp only [Ψ, h3]; ring

lemma Ψ_mem {z : ℝ × ℝ} (h : z ∈ K) : Fl.Ψ z ∈ S := by
  have h0 := Cl_sub (K_sub h)
  have h1 := Fl.N_lt_one (p := z.1) (b := z.2) h
  have h2 := Fl.N_pos h.1 h.2.1.le (by linarith [h.1, h.2.2.1])
  have h3 := Fl.lab_strict (b := -z.1) (b' := z.2) h.1 h0.2.1 (by linarith) (by linarith [h.2.1])
    h.2.2.1.le
  have h4 := Fl.lab_strict (b := z.2) (b' := 8 - z.1) h.1 h0.2.1 h.2.1.le (by linarith [h.2.2.1])
    (by linarith)
  rw [Fl.lab_axis h.1 h0.2.1] at h3
  rw [Fl.lab_axis' h.1 h0.2.1] at h4
  exact ⟨⟨h3, h4⟩, by simp only [Ψ]; linarith, by simp only [Ψ]; linarith⟩

lemma traj_Ψ {z : ℝ × ℝ} (h : z ∈ K) : Fl.traj (Fl.Ψ z).1 (Fl.Ψ z).2 = z := by
  have h1 := Fl.Ψ_mem h
  have h2 : Fl.Ψ (Fl.traj (Fl.Ψ z).1 (Fl.Ψ z).2) = Fl.Ψ z := Fl.Ψ_traj h1
  refine Fl.unique (Cl_sub (K_sub (Fl.traj_mem_K h1))) (Cl_sub (K_sub h)) (congrArg Prod.fst h2) ?_
  have := congrArg Prod.snd h2
  simp only [Ψ] at this ⊢
  linarith

lemma isOpen_Reg : IsOpen (Reg Fl.lab) := by
  have h1 : IsOpen (K ∩ (fun z : ℝ × ℝ => Fl.lab z.1 z.2) ⁻¹' {2 / 3}ᶜ) :=
    (Fl.lab_cont.mono fun z hz => Cl_sub (K_sub hz)).isOpen_inter_preimage isOpen_K isOpen_compl_singleton
  have h2 : IsOpen {z : ℝ × ℝ | z.2 ≠ 0} := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have h3 : IsOpen {z : ℝ × ℝ | z.1 ≠ 1} := isOpen_ne_fun (by fun_prop) (by fun_prop)
  convert (h1.inter h2).inter h3 using 1
  ext z
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨⟨a, d⟩, b⟩, c⟩
  · rintro ⟨⟨⟨a, d⟩, b⟩, c⟩; exact ⟨a, b, c, d⟩

/-- The derivative of `Ψ`. -/
lemma hasFDerivAt_Ψ {z : ℝ × ℝ} {Np Nr lp lb : ℝ} (h1 : HasFDerivAt (fun z : ℝ × ℝ => Fl.N z.1 z.2)
      (Np • ContinuousLinearMap.fst ℝ ℝ ℝ + (-Nr) • ContinuousLinearMap.snd ℝ ℝ ℝ) z)
    (h2 : HasFDerivAt (fun z : ℝ × ℝ => Fl.lab z.1 z.2)
      (lp • ContinuousLinearMap.fst ℝ ℝ ℝ + lb • ContinuousLinearMap.snd ℝ ℝ ℝ) z) :
    HasFDerivAt Fl.Ψ (mat lp lb (-Np / 2) (Nr / 2)) z := by
  refine (h2.prodMk ((h1.const_sub 1).mul_const (1 / 2 : ℝ))).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
  · refine ContinuousLinearMap.ext fun v => ?_
    simp [mat]; ring
  · exact Eventually.of_forall fun z => by simp only [Ψ]; ring_nf

lemma lintegral_traj (F : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ w in S, F (Fl.traj w.1 w.2) = ∫⁻ z in K, ENNReal.ofReal (Fl.dens z) * F z := by
  have hsub : Fl.Ψ '' Reg Fl.lab ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩; exact Fl.Ψ_mem hz.1
  have hae : (S : Set (ℝ × ℝ)) =ᵐ[volume] Fl.Ψ '' Reg Fl.lab := by
    refine (ae_eq_set.2 ⟨?_, by rw [sdiff_eq_empty.2 hsub, measure_empty]⟩)
    have h1 : volume {w : ℝ × ℝ | w.1 = 2 / 3} = 0 := by
      rw [Measure.volume_eq_prod, Measure.measure_prod_null (measurableSet_eq_fun measurable_fst
        measurable_const)]
      filter_upwards [Measure.ae_ne volume (2 / 3 : ℝ)] with x hx
      have : Prod.mk x ⁻¹' {w : ℝ × ℝ | w.1 = 2 / 3} = ∅ := by
        ext y; simp [hx]
      simp [this]
    have h2 : volume {w : ℝ × ℝ | w ∈ S ∧ ((Fl.traj w.1 w.2).2 = 0 ∨ (Fl.traj w.1 w.2).1 = 1)} = 0 := by
      have hm : MeasurableSet {w : ℝ × ℝ | w ∈ S ∧
          ((Fl.traj w.1 w.2).2 = 0 ∨ (Fl.traj w.1 w.2).1 = 1)} :=
        (measurableSet_Ioo.prod measurableSet_Ioo).inter
          ((measurableSet_eq_fun Fl.measurable_traj.snd measurable_const).union
            (measurableSet_eq_fun Fl.measurable_traj.fst measurable_const))
      rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
      refine Eventually.of_forall fun ω => ?_
      refine measure_mono_null (fun s hs => ?_) ((Fl.countable_bad₀ ω).measure_zero volume)
      exact ⟨hs.1.2, hs.1.1, hs.2⟩
    refine measure_mono_null ?_ (measure_union_null h1 h2)
    rintro ⟨ω, s⟩ ⟨h, h'⟩
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    refine h' ⟨Fl.traj ω s, Fl.mem_Reg h hcon.1 fun hb => hcon.2 ⟨h, hb.2.2⟩, Fl.Ψ_traj h⟩
  have hae' : (K : Set (ℝ × ℝ)) =ᵐ[volume] Reg Fl.lab :=
    ae_eq_set.2 ⟨Fl.null_reg, by rw [sdiff_eq_empty.2 (show Reg Fl.lab ⊆ K from fun z hz => hz.1), measure_empty]⟩
  rw [setLIntegral_congr hae, setLIntegral_congr hae']
  choose! Np Nr lp lb hd using Fl.deriv
  have hinj : InjOn Fl.Ψ (Reg Fl.lab) := fun z hz z' hz' h => by
    rw [← Fl.traj_Ψ hz.1, h, Fl.traj_Ψ hz'.1]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume Fl.isOpen_Reg.measurableSet
    (f' := fun z => mat (lp z) (lb z) (-Np z / 2) (Nr z / 2))
    (fun z hz => (Fl.hasFDerivAt_Ψ (hd z hz).1 (hd z hz).2.1).hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun Fl.isOpen_Reg.measurableSet fun z hz => ?_
  obtain ⟨-, -, h3, h4, h5, h6, h7, -⟩ := hd z hz
  simp only [det_mat, Fl.traj_Ψ hz.1]
  rw [show lp z * (Nr z / 2) - lb z * (-Np z / 2) = lp z * Nr z by linear_combination h6 / 2,
    abs_of_pos (by positivity), h7]

lemma traj_mono (ω : ℝ) {s s' : ℝ} (h : s ≤ s') (h' : s' ≤ 1 / 2) :
    (Fl.traj ω s').1 ≤ (Fl.traj ω s).1 ∧ (Fl.traj ω s).2 ≤ (Fl.traj ω s').2 := by
  by_cases hω : ω ∈ Ioo (0 : ℝ) 1
  · rcases h'.eq_or_lt with h1 | h1
    · subst h1
      rcases h.eq_or_lt with h2 | h2
      · rw [h2]; exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨a1, a2, a3⟩ := Fl.traj_spec hω h2
        rw [Fl.traj_half]
        split_ifs with h3
        · exact ⟨a1.1.le, Fl.lab_P a1.1 a1.2.1 a1.2.2.1 a1.2.2.2 (a2.le.trans h3)⟩
        · exact ⟨a1.1.le, by linarith [a1.1, a1.2.2.2]⟩
    · obtain ⟨a1, a2, a3⟩ := Fl.traj_spec hω (h.trans_lt h1)
      obtain ⟨b1, b2, b3⟩ := Fl.traj_spec hω h1
      have h5 : max s 0 ≤ max s' 0 := max_le_max h le_rfl
      have h6 : Fl.N (Fl.traj ω s').1 (Fl.traj ω s').2 ≤ Fl.N (Fl.traj ω s).1 (Fl.traj ω s).2 := by
        rw [a3, b3]; linarith
      exact ⟨Fl.fst_le a1 b1 (a2.trans b2.symm) h6, Fl.snd_le a1 b1 (a2.trans b2.symm) h6⟩
  · have : ∀ r, Fl.traj ω r = if ω ≤ 2 / 3 then ((0 : ℝ), (0 : ℝ)) else (0, 8) :=
      fun r => ite_eq_right fun h => hω h.1
    rw [this s, this s']; exact ⟨le_rfl, le_rfl⟩

/-- `N`, cut at `1` and extended to the plane. -/
noncomputable def M (p b : ℝ) : ℝ := min 1 (Fl.N (max p 0) (min b 8))

lemma M_eq {z : ℝ × ℝ} (h : z ∈ K) : Fl.M z.1 z.2 = Fl.N z.1 z.2 := by
  rw [M, max_eq_left h.1.le, min_eq_left (by linarith [h.1, h.2.2.1] : z.2 ≤ 8),
    min_eq_right (Fl.N_lt_one h).le]

lemma traj_ode {ω s : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (h1 : ω ≠ 2 / 3) (hs : s ∈ Ioo (0 : ℝ) (1 / 2))
    (hb : s ∉ Fl.bad₀ ω) : CharAtG (fun z => (1 - Fl.M z.1 z.2) / 2) Fl.traj Fl.B ω s := by
  have hS : (ω, s) ∈ S := ⟨hω, hs⟩
  have hR := Fl.mem_Reg hS h1 hb
  obtain ⟨Np, Nr, lp, lb, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := Fl.deriv _ hR
  have hΨ := Fl.hasFDerivAt_Ψ d1 d2
  have hdet : (mat lp lb (-Np / 2) (Nr / 2)).det ≠ 0 := by
    rw [det_mat, show lp * (Nr / 2) - lb * (-Np / 2) = lp * Nr by linear_combination d6 / 2]
    positivity
  have hS' : ∀ᶠ w : ℝ × ℝ in 𝓝 (ω, s), w ∈ S :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hS
  have hinv := HasFDerivAt.of_local_left_inverse (g := fun w : ℝ × ℝ => Fl.traj w.1 w.2)
    (f := Fl.Ψ) (a := (ω, s))
    (f' := ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ hdet)
    (Fl.continuousAt_traj hω hs.2) (by simpa using hΨ) (hS'.mono fun w hw => Fl.Ψ_traj hw)
  set e := ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ hdet with he
  have h2 : HasDerivAt (fun r => Fl.traj ω r) (e.symm (0, 1)) s :=
    hinv.comp_hasDerivAt s (f := fun r => (ω, r)) ((hasDerivAt_const s ω).prodMk (hasDerivAt_id s))
  have h3 : mat lp lb (-Np / 2) (Nr / 2) (e.symm (0, 1)) = (0, 1) := e.apply_symm_apply (0, 1)
  generalize e.symm (0, 1) = v at h2 h3
  have h4 : lp * v.1 + lb * v.2 = 0 := by simpa [mat] using congrArg Prod.fst h3
  have h5 : -Np / 2 * v.1 + Nr / 2 * v.2 = 1 := by simpa [mat] using congrArg Prod.snd h3
  have h6 : lp * (Np * v.1 + Nr * v.2) = 0 := by linear_combination Np * h4 - v.2 * d6
  have h7 : Np * v.1 + Nr * v.2 = 0 := (mul_eq_zero.1 h6).resolve_left d5.ne'
  have hN := (Fl.traj_spec hω hs.2).2.2
  rw [max_eq_left hs.1.le] at hN
  rw [hN] at d8 d9
  refine ⟨-Np / 2, Nr / 2, v.1, v.2, ?_, h2.fst, h2.snd, by linear_combination h5 / 2 - h7 / 4,
    by linear_combination h5 / 2 + h7 / 4, by linarith, by linarith, by linarith, by linarith, ?_⟩
  · have hK : ∀ᶠ z in 𝓝 (Fl.traj ω s), z ∈ K := isOpen_K.mem_nhds hR.1
    refine ((d1.const_sub 1).mul_const (1 / 2 : ℝ)).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
    · refine ContinuousLinearMap.ext fun v => ?_
      simp; ring
    · filter_upwards [hK] with z hz
      simp only [Fl.M_eq hz]; ring
  · simp only [Fl.M_eq hR.1, hN]; ring

/-- The half-cell of a flow. -/
noncomputable def toHalf : Half where
  M := Fl.M
  M_nonneg p b := le_min zero_le_one (by
    have := Fl.N_mono le_rfl (le_max_right p 0) (min_le_right b 8)
    rwa [Fl.N_zero (min_le_right b 8)] at this)
  M_le_one p b := min_le_left _ _
  M_of_nonpos {p} hp b := by
    rw [M, max_eq_right hp, Fl.N_zero (min_le_right _ _)]; norm_num
  continuous_M := by
    refine continuous_const.min ?_
    exact Fl.N_cont.comp_continuous (f := fun z : ℝ × ℝ => (max z.1 0, min z.2 8)) (by fun_prop)
      fun z => ⟨le_max_right _ _, min_le_right _ _⟩
  M_mono_left b p p' h := min_le_min le_rfl
    (Fl.N_mono (le_max_right _ _) (max_le_max h le_rfl) (min_le_right _ _))
  M_anti_right p b b' h := min_le_min le_rfl
    (Fl.N_anti (le_max_right _ _) (min_le_min h le_rfl) (min_le_right _ _))
  M_face {p b} h h1 h2 := by
    rw [M, max_eq_left (by linarith : 0 ≤ p), min_eq_left (by linarith : b ≤ 8), Fl.N_face h h1 h2, min_self]
  traj := Fl.traj
  dens := Fl.dens
  measurable_dens := Fl.measurable_dens
  dens_nonneg := Fl.dens_nonneg
  dens_pos := Fl.dens_pos
  lintegral_traj := Fl.lintegral_traj
  traj_mem_K := Fl.traj_mem_K
  continuous_traj := Fl.continuous_traj
  measurable_traj := Fl.measurable_traj
  traj_half := Fl.traj_half
  traj_zero := Fl.traj_zero
  traj_mono := Fl.traj_mono
  bad₀ := Fl.bad₀
  countable_bad₀ := Fl.countable_bad₀
  B := Fl.B
  traj_ode := Fl.traj_ode

end Flow

end EntropicTime.WeakFail
