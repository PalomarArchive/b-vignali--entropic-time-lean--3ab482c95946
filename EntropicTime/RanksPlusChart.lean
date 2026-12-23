module

public import Mathlib
public import EntropicTime.MinkMain
public import EntropicTime.Sobolev10
public import EntropicTime.RanksPlusThin

/-!
# Light-cone charts along an arbitrary null direction, and the volumes of Lemma 11.4
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace EntropicTime.Ranks

open EntropicTime RankJump RankJump.Mink

/-- The space part of a point. -/
noncomputable abbrev sp {d : ℕ} (x : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) := (split x).2

lemma split_fst {d : ℕ} (x : Fin (d + 1) → ℝ) : (split x).1 = x 0 := rfl

lemma split_add {d : ℕ} (x y : Fin (d + 1) → ℝ) : split (x + y) = split x + split y := by
  ext <;> simp [split]

lemma split_sub {d : ℕ} (x y : Fin (d + 1) → ℝ) : split (x - y) = split x - split y := by
  ext <;> simp [split]

lemma split_injective {d : ℕ} : Function.Injective (split : (Fin (d + 1) → ℝ) → _) := by
  intro x y h
  have h1 : x 0 = y 0 := congrArg Prod.fst h
  have h2 : ∀ i : Fin d, x i.succ = y i.succ := fun i =>
    congrFun (congrArg (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.2 : Fin d → ℝ)) h) i
  ext i; exact Fin.cases h1 h2 i

/-- The chronological relation: `y - x` is future timelike. -/
def ChronLT {d : ℕ} (x y : Fin (d + 1) → ℝ) : Prop := Timelike (split (y - x))

/-- The future null vector `(1, e)`, for a unit vector `e` of space. -/
def nullVec {d : ℕ} (e : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ := unsplit (1, e)

/-! ### The charts -/

variable {k : ℕ}

instance : FiniteDimensional ℝ (Mink k) := inferInstanceAs (FiniteDimensional ℝ (Coord k))
instance : (volume : Measure (Mink k)).IsAddHaarMeasure := by
  have h : ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod
      (volume : Measure (EuclideanSpace ℝ (Fin k))))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact h

/-- An isometry of `ℝ ^ k` onto the orthogonal complement of the unit vector `e`. -/
lemma exists_transverse {e : EuclideanSpace ℝ (Fin (k + 1))} (he : ‖e‖ = 1) :
    ∃ J : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)), ∀ w, ⟪J w, e⟫ = 0 := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hf : Module.finrank ℝ (ℝ ∙ e)ᗮ = k := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton he0
  let b := (stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ).reindex (finCongr hf)
  refine ⟨(ℝ ∙ e)ᗮ.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry, fun w => ?_⟩
  have h := (b.repr.symm w).2
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at h
  exact h

/-- **Light-cone chart with axis the null line of direction `(1, e)`.** In the coordinates `(u, v, w)`
the time is `(u + v) / 2`, the coordinate along `e` is `(u - v) / 2`, and `w` is the transverse part.
The chart is linear, preserves the causal order and multiplies the volume by a constant. -/
theorem exists_chart {e : EuclideanSpace ℝ (Fin (k + 1))} (he : ‖e‖ = 1) :
    ∃ Φ : Mink k ≃L[ℝ] (Fin (k + 1 + 1) → ℝ),
      (∀ m, (Φ m) 0 = (u m + v m) / 2 ∧ ⟪sp (Φ m), e⟫ = (u m - v m) / 2 ∧
        ‖sp (Φ m) - ⟪sp (Φ m), e⟫ • e‖ = ‖w m‖) ∧
      (∀ m m', m ≤ m' ↔ CausalLE (Φ m) (Φ m')) ∧
      (∀ m m', Chron m m' ↔ ChronLT (Φ m) (Φ m')) ∧
      (∀ s : ℝ, Φ (null s) = (s / 2) • nullVec e) := by
  obtain ⟨J, hJ⟩ := exists_transverse he
  let f : Mink k → (Fin (k + 1 + 1) → ℝ) := fun m =>
    unsplit ((u m + v m) / 2, ((u m - v m) / 2) • e + J (w m))
  have hs : ∀ m, split (f m) = ((u m + v m) / 2, ((u m - v m) / 2) • e + J (w m)) := fun m =>
    split_unsplit _
  have hin : ∀ m, ⟪((u m - v m) / 2) • e + J (w m), e⟫ = (u m - v m) / 2 := fun m => by
    rw [inner_add_left, inner_smul_left, hJ, real_inner_self_eq_norm_sq, he]; simp
  let L : Mink k →ₗ[ℝ] (Fin (k + 1 + 1) → ℝ) :=
    { toFun := f
      map_add' := fun m m' => by
        apply split_injective
        rw [split_add, hs, hs, hs]
        have a1 : u (m + m') = u m + u m' := rfl
        have a2 : v (m + m') = v m + v m' := rfl
        have a3 : w (m + m') = w m + w m' := rfl
        rw [a1, a2, a3, map_add]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add]; ring
        · simp only [Prod.snd_add]; module
      map_smul' := fun c m => by
        apply split_injective
        rw [split_smul, hs, hs]
        have a1 : u (c • m) = c * u m := rfl
        have a2 : v (c • m) = c * v m := rfl
        have a3 : w (c • m) = c • w m := rfl
        rw [a1, a2, a3, map_smul]
        refine Prod.ext ?_ ?_
        · simp only [Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring
        · simp only [Prod.smul_snd, RingHom.id_apply]; module }
  have hnorm : ∀ m, ‖((u m - v m) / 2) • e + J (w m)‖ ^ 2 = ((u m - v m) / 2) ^ 2 + ‖w m‖ ^ 2 := by
    intro m
    rw [norm_add_sq_real, inner_smul_left, real_inner_comm, hJ, norm_smul, he, J.norm_map,
      Real.norm_eq_abs, mul_one, sq_abs]
    simp
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    have h1 : split (f m) = 0 := by
      rw [show f m = 0 from hm]; ext <;> simp [split]
    rw [hs] at h1
    have h2 : (u m + v m) / 2 = 0 := congrArg Prod.fst h1
    have h3 : ((u m - v m) / 2) • e + J (w m) = 0 := congrArg Prod.snd h1
    have h4 := hnorm m
    rw [h3, norm_zero] at h4
    have h5 : (u m - v m) / 2 = 0 := by nlinarith [sq_nonneg ((u m - v m) / 2), sq_nonneg ‖w m‖]
    have h6 : ‖w m‖ = 0 := by nlinarith [sq_nonneg ((u m - v m) / 2), sq_nonneg ‖w m‖]
    exact Prod.ext (show u m = 0 by linarith) (Prod.ext (show v m = 0 by linarith) (norm_eq_zero.1 h6))
  have hfr : Module.finrank ℝ (Mink k) = Module.finrank ℝ (Fin (k + 1 + 1) → ℝ) := by
    have : Module.finrank ℝ (Coord k) = Module.finrank ℝ (Fin (k + 1 + 1) → ℝ) := by
      simp [Coord]; ring
    exact this
  let Φ := (LinearEquiv.ofInjectiveOfFinrankEq L hinj hfr).toContinuousLinearEquiv
  have hΦ : ∀ m, Φ m = f m := fun m => rfl
  have hdiff : ∀ m m', split (Φ m' - Φ m) = ((u m' - u m + (v m' - v m)) / 2,
      ((u m' - u m - (v m' - v m)) / 2) • e + J (w m' - w m)) := fun m m' => by
    rw [← map_sub, hΦ, hs]; rfl
  have hn' : ∀ m m', ‖(split (Φ m' - Φ m)).2‖ ^ 2 =
      ((u m' - u m - (v m' - v m)) / 2) ^ 2 + ‖w m' - w m‖ ^ 2 := fun m m' => by
    rw [hdiff]; exact hnorm (m' - m)
  refine ⟨Φ, fun m => ?_, fun m m' => ?_, fun m m' => ?_, fun s => ?_⟩
  · have h0 : sp (Φ m) = ((u m - v m) / 2) • e + J (w m) := congrArg Prod.snd (hs m)
    refine ⟨congrArg Prod.fst (hs m), by rw [h0, hin], ?_⟩
    rw [h0, hin, add_sub_cancel_left, J.norm_map]
  · rw [Mink.le_def, cone_iff _ _ _ (by positivity)]
    have h1 := hn' m m'
    have h2 : (split (Φ m' - Φ m)).1 = (u m' - u m + (v m' - v m)) / 2 := by rw [hdiff]
    unfold CausalLE Causal
    rw [h2]
    constructor
    · rintro ⟨a, b⟩
      exact (abs_le_of_sq_le_sq (h1.trans_le b) a).trans' (le_abs_self _)
    · intro h
      have h0 := norm_nonneg (split (Φ m' - Φ m)).2
      exact ⟨h0.trans h, h1.symm.trans_le (pow_le_pow_left₀ h0 h 2)⟩
  · have h1 := hn' m m'
    have h2 : (split (Φ m' - Φ m)).1 = (u m' - u m + (v m' - v m)) / 2 := by rw [hdiff]
    unfold ChronLT Timelike Chron
    rw [h2]
    have e : ((u m' - u m + (v m' - v m)) / 2) ^ 2 - ((u m' - u m - (v m' - v m)) / 2) ^ 2 =
      (u m' - u m) * (v m' - v m) := by ring
    have hw := sq_nonneg ‖w m' - w m‖
    constructor
    · rintro ⟨a, b, c⟩
      exact (abs_lt_of_sq_lt_sq (by rw [h1]; linarith) (by linarith)).trans_le' (le_abs_self _)
    · intro h
      have h0 := norm_nonneg (split (Φ m' - Φ m)).2
      have h3 := pow_lt_pow_left₀ h h0 two_ne_zero
      rw [h1] at h3
      have h4 : ‖w m' - w m‖ ^ 2 < (u m' - u m) * (v m' - v m) := by linarith
      have h5 : 0 < (u m' - u m) + (v m' - v m) := by linarith [h0.trans_lt h]
      refine ⟨?_, ?_, h4⟩
      · by_contra hc; nlinarith
      · by_contra hc; nlinarith
  · apply split_injective
    rw [hΦ, hs, split_smul, nullVec, split_unsplit]
    refine Prod.ext ?_ ?_
    · simp
    · simp

lemma chart_volume (Φ : Mink k ≃L[ℝ] (Fin (k + 1 + 1) → ℝ)) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ S, volume (Φ ⁻¹' S) = c * volume S := by
  have h1 : (Measure.map Φ (volume : Measure (Mink k))).IsAddHaarMeasure :=
    Φ.isAddHaarMeasure_map volume
  have h := Measure.isAddLeftInvariant_eq_smul (Measure.map Φ volume)
    (volume : Measure (Fin (k + 1 + 1) → ℝ))
  have h0 := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (Measure.map Φ volume)
    (volume : Measure (Fin (k + 1 + 1) → ℝ))
  refine ⟨_, ENNReal.coe_ne_zero.2 h0.ne', ENNReal.coe_ne_top, fun S => ?_⟩
  have e : volume (Φ ⁻¹' S) = Measure.map Φ volume S :=
    ((Φ.toHomeomorph.toMeasurableEquiv).map_apply S).symm
  rw [e]
  exact congrArg (fun μ : Measure (Fin (k + 1 + 1) → ℝ) => μ S) h

/-! ### The volume estimate -/

/-- The part above the graph of `T` of the past of `q`. -/
def above {d : ℕ} (T : EuclideanSpace ℝ (Fin d) → ℝ) (q : Fin (d + 1) → ℝ) :
    Set (Fin (d + 1) → ℝ) := {z | T (sp z) ≤ z 0 ∧ CausalLE z q}

/-- The diamond between the origin and `q`. -/
def diamond {d : ℕ} (q : Fin (d + 1) → ℝ) : Set (Fin (d + 1) → ℝ) := {z | ChronLT 0 z ∧ CausalLE z q}

/-- The upper vertex `q` of Lemma 11.4. -/
noncomputable def vertex {d : ℕ} (R h : ℝ) (e : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  unsplit ((R + h) / 16, (R / 16) • e)

lemma causalLE_vertex {d : ℕ} {R h : ℝ} {e : EuclideanSpace ℝ (Fin d)} {z : Fin (d + 1) → ℝ} :
    CausalLE z (vertex R h e) ↔ ‖sp z - (R / 16) • e‖ ≤ (R + h) / 16 - z 0 := by
  unfold CausalLE Causal
  rw [split_sub, vertex, split_unsplit, norm_sub_rev]
  rfl

/-- **Volumes of the thin regions** (Lemma 11.4, flat case, at every scale). -/
theorem volume_thin (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (T : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (R h : ℝ)
    (e : EuclideanSpace ℝ (Fin (k + 1))), Thin.Good T R h e →
    volume (above T (vertex R h e)) ≤ ENNReal.ofReal C * volume (diamond (vertex R h e)) ∧
    0 < volume (diamond (vertex R h e)) ∧ volume (diamond (vertex R h e)) ≠ ⊤ := by
  refine ⟨6 * 41 * 43 ^ k * (24 * 48 * 48 ^ k), by positivity, fun T R h e g => ?_⟩
  have hh := g.h_pos
  have hR : 0 < R := hh.trans_le g.h_le
  obtain ⟨Φ, hΦ, -, -, -⟩ := exists_chart g.norm_e
  obtain ⟨c, hc0, hct, hc⟩ := chart_volume Φ
  set r := √(R * h) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (mul_pos hR hh)
  have hr2 : r ^ 2 = R * h := Real.sq_sqrt (mul_pos hR hh).le
  have hω := ω_pos k
  -- the large box
  let B₁ : Set (Mink k) := Mink.box (Icc (-(3 * R)) (3 * R)) (Icc (-(40 * h)) h) (43 * r)
  -- the small box
  let B₂ : Set (Mink k) := Mink.box (Icc (R / 24) (R / 12)) (Icc (h / 48) (h / 24)) (1 / 48 * r)
  have s1 : Φ ⁻¹' above T (vertex R h e) ⊆ B₁ := by
    rintro m ⟨h1, h2⟩
    obtain ⟨a1, a2, a3⟩ := hΦ m
    obtain ⟨b1, b2, b3, b4⟩ := g.region_subset h1 (causalLE_vertex.1 h2)
    rw [a1, a2] at b1 b2 b3
    rw [a3] at b4
    refine ⟨abs_le.1 (by convert b1 using 2; ring), ⟨by linarith, by linarith⟩, ?_⟩
    refine (abs_le_of_sq_le_sq ?_ (by positivity)).trans' (le_abs_self _)
    rw [mul_pow, hr2]; exact b4
  have s2 : B₂ ⊆ Φ ⁻¹' diamond (vertex R h e) := by
    rintro m ⟨h1, h2, h3⟩
    obtain ⟨a1, a2, a3⟩ := hΦ m
    obtain ⟨b1, b2⟩ := Thin.small_box_subset hR hh g.norm_e (x := sp (Φ m)) (t := Φ m 0)
      (by rw [a1, a2]; convert h1 using 1; ring) (by rw [a1, a2]; convert h2 using 1; ring)
      (by rw [a3, ← hr2, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h3 2)
    refine ⟨?_, causalLE_vertex.2 b2⟩
    unfold ChronLT Timelike; rw [sub_zero]; exact b1
  have v1 : volume B₁ = ENNReal.ofReal (6 * 41 * 43 ^ k * (R * h * r ^ k * ω k)) := by
    rw [Mink.volume_box (by positivity), Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
    congr 1; rw [mul_pow]; ring
  have v2 : ENNReal.ofReal (24 * 48 * 48 ^ k) * volume B₂ =
      ENNReal.ofReal (R * h * r ^ k * ω k) := by
    rw [Mink.volume_box (by positivity), Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_pow, div_pow, one_pow]; field_simp; ring
  have hB2 : 0 < volume B₂ := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, mul_zero, eq_comm, ENNReal.ofReal_eq_zero] at v2
    have : 0 < R * h * r ^ k * ω k := by positivity
    linarith
  have hsub : diamond (vertex R h e) ⊆ above T (vertex R h e) := by
    rintro z ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    unfold ChronLT Timelike at h1; rw [sub_zero] at h1
    have := g.lip (sp z) 0
    rw [g.zero, sub_zero, sub_zero] at this
    exact this.trans h1.le
  have i1 : volume (Φ ⁻¹' above T (vertex R h e)) ≤
      ENNReal.ofReal (6 * 41 * 43 ^ k * (24 * 48 * 48 ^ k)) *
        volume (Φ ⁻¹' diamond (vertex R h e)) := by
    calc _ ≤ volume B₁ := measure_mono s1
      _ = ENNReal.ofReal (6 * 41 * 43 ^ k) * (ENNReal.ofReal (24 * 48 * 48 ^ k) * volume B₂) := by
          rw [v1, v2, ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          gcongr
  have i2 : 0 < volume (Φ ⁻¹' diamond (vertex R h e)) := hB2.trans_le (measure_mono s2)
  have i3 : volume (Φ ⁻¹' diamond (vertex R h e)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [v1]; exact ENNReal.ofReal_ne_top)
      (measure_mono ((preimage_mono hsub).trans s1))
  rw [hc] at i1 i2 i3
  rw [hc, mul_left_comm] at i1
  refine ⟨(ENNReal.mul_le_mul_iff_right hc0 hct).1 i1, ?_, ?_⟩
  · exact pos_iff_ne_zero.2 fun h0 => by simp [h0] at i2
  · exact fun h0 => i3 (by rw [h0]; exact ENNReal.mul_top hc0)

end EntropicTime.Ranks
