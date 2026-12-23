module

public import EntropicTime.RanksPlusMain

/-!
# The order of the torus, the jump and the events in `ranks_not_uniform_of_jump`

Complements that make the statement of `RanksPlusMain.lean` explicit: the causal order of the quotient written
with a square root, the size of the jump as an essential limit, and the measurability of the events.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology EntropicTime.Sobolev RankJump
open scoped ENNReal NNReal RealInnerProductSpace

namespace EntropicTime.Ranks

variable {d : ℕ}

/-- The order of `Toric d`, unfolded: `x ≼ y` if and only if `|y⃗ - x⃗ - k| ≤ y⁰ - x⁰` for some integer vector `k`. -/
theorem toric_le_iff (x y : Fin (d + 1) → ℝ) : @LE.le (Toric d) _ x y ↔ ∃ k : Fin d → ℤ,
    √(∑ i, (y i.succ - x i.succ - k i) ^ 2) ≤ y 0 - x 0 := by
  change (∃ k, CausalLE (x + shift k) y) ↔ _
  refine exists_congr fun k => ?_
  rw [causalLE_def, EuclideanSpace.norm_eq]
  have e0 : (x + shift k : Fin (d + 1) → ℝ) 0 = x 0 := by simp [shift]
  have e : ∀ i : Fin d, ‖(sp y - sp (x + shift k)) i‖ ^ 2 = (y i.succ - x i.succ - k i) ^ 2 := by
    intro i
    rw [Real.norm_eq_abs, sq_abs]
    simp [sp, split, shift]
    ring
  rw [e0]
  simp only [e]

/-- `x ≺ y` means that `x` precedes `y` and that they are not the same point of the quotient. -/
theorem toric_lt_iff (x y : Fin (d + 1) → ℝ) : @LT.lt (Toric d) _ x y ↔
    @LE.le (Toric d) _ x y ∧ ∀ k : Fin d → ℤ, y ≠ x + shift k := by
  constructor
  · intro h
    refine ⟨@le_of_lt (Toric d) _ x y h, fun k hk => (toric_lt.1 h).2 ?_⟩
    subst hk
    exact toricLE_shift_right x k
  · rintro ⟨h, hne⟩
    refine toric_lt.2 ⟨h, fun h' => ?_⟩
    obtain ⟨k, hk⟩ := h
    obtain ⟨j, hj⟩ := h'
    rw [causalLE_def] at hk hj
    have e0 : ∀ (z : Fin (d + 1) → ℝ) (k : Fin d → ℤ), (z + shift k) 0 = z 0 := fun z k => by simp [shift]
    rw [e0] at hk hj
    have h1 := norm_nonneg (sp y - sp (x + shift k))
    have h2 := norm_nonneg (sp x - sp (y + shift j))
    have h3 : sp y - sp (x + shift k) = 0 := norm_eq_zero.1 (by linarith)
    refine hne k (split_injective (Prod.ext ?_ (sub_eq_zero.1 h3)))
    change y 0 = (x + shift k) 0
    rw [e0]; linarith

/-- The upper limit at `P` is an essential upper limit: above every level `c < limsup u`, `u` takes its values on
a set of positive measure in every neighbourhood of `P`. So `limsup u - liminf u` is the jump of the class of
`u` modulo null sets. -/
theorem limsup_is_essential {u : (Fin (d + 1) → ℝ) → ℝ} (hu : IsIsotone u) {P : Fin (d + 1) → ℝ}
    (hP : P ∈ openSlab d) {c : ℝ} (hc : c < limsup u (𝓝 P)) {N : Set (Fin (d + 1) → ℝ)} (hN : N ∈ 𝓝 P) :
    0 < volume (N ∩ {x | c < u x}) := by
  have hw := isGlobal_ext_of_isotone hu
  rw [← limsup_congr (ext_eventuallyEq u hP)] at hc
  obtain ⟨O, hO, hOo, hPO⟩ := mem_nhds_iff.1 (inter_mem hN (openSlab_mem_nhds hP))
  have hne : (O ∩ {x | ChronLT P x}).Nonempty := by
    obtain ⟨x, h1, h2⟩ := ((frequently_chron_future P).and_eventually (hOo.mem_nhds hPO)).exists
    exact ⟨x, h2, h1⟩
  refine ((hOo.inter (isOpen_chron_future P)).measure_pos volume hne).trans_le (measure_mono ?_)
  rintro x ⟨h1, h2⟩
  refine ⟨(hO h1).1, ?_⟩
  have := hc.trans_le (limsup_le_of_chron hw h2)
  rwa [ext_of_mem u (hO h1).2] at this

/-- The lower limit at `P` is an essential lower limit. -/
theorem liminf_is_essential {u : (Fin (d + 1) → ℝ) → ℝ} (hu : IsIsotone u) {P : Fin (d + 1) → ℝ}
    (hP : P ∈ openSlab d) {c : ℝ} (hc : liminf u (𝓝 P) < c) {N : Set (Fin (d + 1) → ℝ)} (hN : N ∈ 𝓝 P) :
    0 < volume (N ∩ {x | u x < c}) := by
  have hw := isGlobal_ext_of_isotone hu
  rw [← liminf_congr (ext_eventuallyEq u hP)] at hc
  obtain ⟨O, hO, hOo, hPO⟩ := mem_nhds_iff.1 (inter_mem hN (openSlab_mem_nhds hP))
  have hne : (O ∩ {x | ChronLT x P}).Nonempty := by
    obtain ⟨x, h1, h2⟩ := ((frequently_chron_past P).and_eventually (hOo.mem_nhds hPO)).exists
    exact ⟨x, h2, h1⟩
  refine ((hOo.inter (isOpen_chron_past P)).measure_pos volume hne).trans_le (measure_mono ?_)
  rintro x ⟨h1, h2⟩
  refine ⟨(hO h1).1, ?_⟩
  have := (le_liminf_of_chron hw h2).trans_lt hc
  rwa [ext_of_mem u (hO h1).2] at this

/-- Every representative `τ` between the two envelopes is almost everywhere equal to a measurable function. -/
theorem aemeasurable_between {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hu : IsIsotone u)
    {τ : (Fin (d + 1) → ℝ) → ℝ}
    (hτ : ∀ x ∈ openSlab d, liminf u (𝓝 x) ≤ τ x ∧ τ x ≤ limsup u (𝓝 x)) :
    ∃ g : (Fin (d + 1) → ℝ) → ℝ, Measurable g ∧ τ =ᵐ[mass ρ] g := by
  refine ⟨reg u, measurable_reg hu, mass_ae ?_⟩
  filter_upwards [ae_box (ae_reg hu)] with x hx'
  obtain ⟨hx, h1, -, h3, -⟩ := hx'
  have hc : Tendsto u (𝓝 x) (𝓝 (u x)) := h1.continuousAt
  have := hτ x hx
  rw [hc.liminf_eq, hc.limsup_eq] at this
  rw [h3]; linarith

/-- For a measurable `K` and every representative `τ` between the envelopes, measurable or not, `devProb` is a
random variable up to a null set: the sets in the conclusions are events of the completed probability. -/
theorem aemeasurable_devProb {ρ u : (Fin (d + 1) → ℝ) → ℝ} (hu : IsIsotone u) {τ : Toric d → ℝ}
    (hτ : ∀ x ∈ openSlab d, liminf u (𝓝 x) ≤ τ x ∧ τ x ≤ limsup u (𝓝 x))
    {K : Set (Toric d)} (hK : MeasurableSet K) (η : ℝ) {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X : ℕ → Ω → Toric d} (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, Q.map (X i) = mass ρ) (N : ℕ) :
    AEMeasurable (fun ω => devProb τ K η (fun i : Fin N => X i ω)) Q := by
  obtain ⟨g, hg, hgτ⟩ := aemeasurable_between (ρ := ρ) hu hτ
  refine ⟨_, measurable_devProb_toric (τ := g) hg hK η hX N, ?_⟩
  have h : ∀ i, ∀ᵐ ω ∂Q, τ (X i ω) = g (X i ω) := fun i => by
    have h1 : ∀ᵐ x ∂(Q.map (X i)), τ x = g x := by rw [hlaw i]; exact hgτ
    exact ae_of_ae_map (hX i).aemeasurable h1
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact devProb_congr (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) fun i => hω i

end EntropicTime.Ranks
