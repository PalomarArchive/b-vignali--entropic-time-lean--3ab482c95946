module

public import Mathlib

/-!
# Convergence of the ranks: supermodularity of the volumes of order polytopes

* `four_functions_lintegral`: the four functions theorem of Ahlswede and Daykin for the Lebesgue
  measure of `ℝ ^ n` (Mathlib has the version for finite distributive lattices).
* `labelVol_supermodular`: for a finite relation, the volume of the isotone labelings `λ` such that
  `a ≤ λ ≤ b` is log-supermodular in the pair `(a, b)`.
* `exists_sorted`: for a log-supermodular functional, sorting a finite family of functions pointwise
  increases the product.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace EntropicTime.RankLimit

/-- The two point lemma. -/
lemma two_point {a b c e : ℝ≥0∞} (h1 : a ≤ c) (h2 : b ≤ c) (h3 : a * b ≤ c * e) : a + b ≤ c + e :=
    by
  rcases eq_or_ne c ∞ with rfl | hc
  · simp
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [nonpos_iff_eq_zero.1 h1, nonpos_iff_eq_zero.1 h2]
  rcases eq_or_ne e ∞ with rfl | he
  · simp
  lift c to NNReal using hc
  lift e to NNReal using he
  lift a to NNReal using (h1.trans_lt ENNReal.coe_lt_top).ne
  lift b to NNReal using (h2.trans_lt ENNReal.coe_lt_top).ne
  norm_cast at *
  have hc : (0 : ℝ) < c := by exact_mod_cast pos_iff_ne_zero.2 hc0
  have h1' : (a : ℝ) ≤ c := by exact_mod_cast h1
  have h2' : (b : ℝ) ≤ c := by exact_mod_cast h2
  have h3' : (a : ℝ) * b ≤ c * e := by exact_mod_cast h3
  have : (a : ℝ) + b ≤ c + e := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h2')]
  exact_mod_cast this

/-- The four functions theorem on the line. -/
lemma four_functions_real {f₁ f₂ f₃ f₄ : ℝ → ℝ≥0∞} (m₁ : Measurable f₁) (m₂ : Measurable f₂)
    (m₃ : Measurable f₃) (m₄ : Measurable f₄)
    (h : ∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)) :
    (∫⁻ x, f₁ x) * ∫⁻ x, f₂ x ≤ (∫⁻ x, f₃ x) * ∫⁻ x, f₄ x := by
  have prod : ∀ {f g : ℝ → ℝ≥0∞}, Measurable f → Measurable g →
      2 * ((∫⁻ x, f x) * ∫⁻ x, g x) =
        ∫⁻ z : ℝ × ℝ, (f z.1 * g z.2 + f z.2 * g z.1) ∂(volume.prod volume) := by
    intro f g hf hg
    rw [lintegral_add_left (by fun_prop), lintegral_prod_mul hf.aemeasurable hg.aemeasurable]
    have : ∫⁻ z : ℝ × ℝ, f z.2 * g z.1 ∂(volume.prod volume) = (∫⁻ x, g x) * ∫⁻ x, f x := by
      rw [← lintegral_prod_mul hg.aemeasurable hf.aemeasurable]
      exact lintegral_congr fun z => mul_comm _ _
    rw [this, two_mul, mul_comm (∫⁻ x, g x)]
  have key : ∀ x y, y ≤ x → f₁ x * f₂ y + f₁ y * f₂ x ≤ f₃ x * f₄ y + f₃ y * f₄ x := by
    intro x y hxy
    refine two_point ?_ ?_ ?_
    · simpa [hxy] using h x y
    · simpa [hxy] using h y x
    · calc f₁ x * f₂ y * (f₁ y * f₂ x) = f₁ x * f₂ x * (f₁ y * f₂ y) := by ring
        _ ≤ f₃ x * f₄ x * (f₃ y * f₄ y) := by
            refine mul_le_mul' ?_ ?_
            · simpa using h x x
            · simpa using h y y
        _ = _ := by ring
  have h2 : 2 * ((∫⁻ x, f₁ x) * ∫⁻ x, f₂ x) ≤ 2 * ((∫⁻ x, f₃ x) * ∫⁻ x, f₄ x) := by
    rw [prod m₁ m₂, prod m₃ m₄]
    refine lintegral_mono fun z => ?_
    rcases le_total z.2 z.1 with hz | hz
    · exact key _ _ hz
    · have := key _ _ hz
      rwa [add_comm (f₁ z.1 * f₂ z.2), add_comm (f₃ z.1 * f₄ z.2)]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- **Four functions theorem for the Lebesgue measure of `ℝ ^ n`.** -/
theorem four_functions_lintegral {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → ℝ) → ℝ≥0∞}
    (m₁ : Measurable f₁) (m₂ : Measurable f₂) (m₃ : Measurable f₃) (m₄ : Measurable f₄)
    (h : ∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)) :
    (∫⁻ x, f₁ x) * ∫⁻ x, f₂ x ≤ (∫⁻ x, f₃ x) * ∫⁻ x, f₄ x := by
  induction n with
  | zero =>
    have e : ∀ f : (Fin 0 → ℝ) → ℝ≥0∞, ∫⁻ x, f x = f default := fun f => by
      simp [volume_pi, lintegral_unique]
      exact congrArg f (Subsingleton.elim _ _)
    rw [e, e, e, e]
    exact (h default default).trans_eq
      (by rw [Subsingleton.elim (default ⊔ default) default,
        Subsingleton.elim (default ⊓ default) default])
  | succ n ih =>
    have e : ∀ {f : (Fin (n + 1) → ℝ) → ℝ≥0∞}, Measurable f →
        ∫⁻ x, f x = ∫⁻ t : ℝ, ∫⁻ y : Fin n → ℝ, f (Fin.cons t y) := by
      intro f hf
      have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
      rw [← mp.lintegral_comp hf, Measure.volume_eq_prod, lintegral_prod
        (fun z => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm z))
        (hf.comp (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm.measurable).aemeasurable]
      refine lintegral_congr fun t => lintegral_congr fun y => ?_
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    have mc : ∀ {f : (Fin (n + 1) → ℝ) → ℝ≥0∞}, Measurable f →
        Measurable fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2) := by
      intro f hf
      refine hf.comp (measurable_pi_iff.2 fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using measurable_fst
      · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
    rw [e m₁, e m₂, e m₃, e m₄]
    refine four_functions_real (mc m₁).lintegral_prod_right' (mc m₂).lintegral_prod_right'
      (mc m₃).lintegral_prod_right' (mc m₄).lintegral_prod_right' fun s t => ?_
    refine ih ((mc m₁).comp measurable_prodMk_left) ((mc m₂).comp measurable_prodMk_left)
      ((mc m₃).comp measurable_prodMk_left) ((mc m₄).comp measurable_prodMk_left) fun x y => ?_
    have h1 : (Fin.cons (s ⊔ t) (x ⊔ y) : Fin (n + 1) → ℝ) = Fin.cons s x ⊔ Fin.cons t y := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have h2 : (Fin.cons (s ⊓ t) (x ⊓ y) : Fin (n + 1) → ℝ) = Fin.cons s x ⊓ Fin.cons t y := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    simp only [h1, h2]
    exact h _ _

/-- The isotone labelings of the relation `r` that lie between `a` and `b`. -/
def labelings {n : ℕ} (r : Fin n → Fin n → Prop) (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {l | (∀ i j, r i j → l i ≤ l j) ∧ (∀ i, a i ≤ l i) ∧ ∀ i, l i ≤ b i}

lemma isClosed_labelings {n : ℕ} (r : Fin n → Fin n → Prop) (a b : Fin n → ℝ) :
    IsClosed (labelings r a b) := by
  have : labelings r a b = (⋂ i, ⋂ j, ⋂ _ : r i j, {l | l i ≤ l j}) ∩
      ((⋂ i, {l | a i ≤ l i}) ∩ ⋂ i, {l | l i ≤ b i}) := by
    ext l; simp [labelings]
  rw [this]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j)
  · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const

/-- **The volume of the isotone labelings between two bounds is log-supermodular in the bounds.** -/
theorem labelVol_supermodular {n : ℕ} (r : Fin n → Fin n → Prop) (a b a' b' : Fin n → ℝ) :
    volume (labelings r a b) * volume (labelings r a' b') ≤
      volume (labelings r (a ⊔ a') (b ⊔ b')) * volume (labelings r (a ⊓ a') (b ⊓ b')) := by
  have m := fun a b => (isClosed_labelings r a b).measurableSet
  have := four_functions_lintegral (measurable_one.indicator (m a b))
    (measurable_one.indicator (m a' b')) (measurable_one.indicator (m (a ⊔ a') (b ⊔ b')))
    (measurable_one.indicator (m (a ⊓ a') (b ⊓ b'))) fun x y => ?_
  · simpa only [lintegral_indicator_one (m _ _)] using this
  by_cases hx : x ∈ labelings r a b
  · by_cases hy : y ∈ labelings r a' b'
    · have h1 : x ⊔ y ∈ labelings r (a ⊔ a') (b ⊔ b') :=
        ⟨fun i j h => sup_le_sup (hx.1 i j h) (hy.1 i j h),
          fun i => sup_le_sup (hx.2.1 i) (hy.2.1 i), fun i => sup_le_sup (hx.2.2 i) (hy.2.2 i)⟩
      have h2 : x ⊓ y ∈ labelings r (a ⊓ a') (b ⊓ b') :=
        ⟨fun i j h => inf_le_inf (hx.1 i j h) (hy.1 i j h),
          fun i => inf_le_inf (hx.2.1 i) (hy.2.1 i), fun i => inf_le_inf (hx.2.2 i) (hy.2.2 i)⟩
      simp [hx, hy, h1, h2]
    · simp [hy]
  · simp [hx]

/-! ## Sorting a family of functions -/

section Sorting
variable {β : Type*}

/-- Insertion of `h` in a list of functions, by comparisons made at all points at once. -/
noncomputable def ins (h : β → ℝ) : List (β → ℝ) → List (β → ℝ)
  | [] => [h]
  | g :: t => (h ⊓ g) :: ins (h ⊔ g) t

lemma ins_perm (h : β → ℝ) (L : List (β → ℝ)) (x : β) :
    ((ins h L).map (· x)).Perm ((h :: L).map (· x)) := by
  induction L generalizing h with
  | nil => simp [ins]
  | cons g t ih =>
    simp only [ins, List.map_cons]
    refine ((ih (h ⊔ g)).cons _).trans ?_
    simp only [List.map_cons, Pi.inf_apply, Pi.sup_apply]
    rcases le_total (h x) (g x) with hh | hh
    · rw [inf_eq_left.2 hh, sup_eq_right.2 hh]
    · rw [inf_eq_right.2 hh, sup_eq_left.2 hh]; exact List.Perm.swap _ _ _

lemma le_ins {k h : β → ℝ} {L : List (β → ℝ)} (h1 : k ≤ h) (h2 : ∀ g ∈ L, k ≤ g) :
    ∀ g ∈ ins h L, k ≤ g := by
  induction L generalizing h with
  | nil => simpa [ins] using h1
  | cons g t ih =>
    intro g' hg'
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact le_inf h1 (h2 g (by simp))
    · exact ih (h1.trans le_sup_left) (fun g hg => h2 g (by simp [hg])) g' hg'

lemma ins_sorted {h : β → ℝ} {L : List (β → ℝ)} (hL : L.Pairwise (· ≤ ·)) :
    (ins h L).Pairwise (· ≤ ·) := by
  induction L generalizing h with
  | nil => simp [ins]
  | cons g t ih =>
    rw [List.pairwise_cons] at hL
    simp only [ins, List.pairwise_cons]
    exact ⟨le_ins (inf_le_left.trans le_sup_left) fun k hk => inf_le_right.trans (hL.1 k hk),
      ih hL.2⟩

/-- **Sorting increases a supermodular sum.** Let `G` be supermodular on a sublattice `S` of `β →
ℝ`. For every list `L` of elements of `S` there is a list `L'` of elements of `S`, increasing for
the pointwise order, which at every point has the same values as `L`, with `∑ G (L) ≤ ∑ G (L')`. -/
theorem exists_sorted {S : Set (β → ℝ)} (hsup : ∀ f ∈ S, ∀ g ∈ S, f ⊔ g ∈ S)
    (hinf : ∀ f ∈ S, ∀ g ∈ S, f ⊓ g ∈ S) {G : (β → ℝ) → ℝ}
    (hG : ∀ f ∈ S, ∀ g ∈ S, G f + G g ≤ G (f ⊔ g) + G (f ⊓ g)) (L : List (β → ℝ))
    (hL : ∀ f ∈ L, f ∈ S) :
    ∃ L' : List (β → ℝ), (∀ f ∈ L', f ∈ S) ∧ L'.Pairwise (· ≤ ·) ∧
      (∀ x, (L'.map (· x)).Perm (L.map (· x))) ∧ (L.map G).sum ≤ (L'.map G).sum := by
  have key : ∀ (L : List (β → ℝ)) (h : β → ℝ), h ∈ S → (∀ f ∈ L, f ∈ S) →
      (∀ f ∈ ins h L, f ∈ S) ∧ G h + (L.map G).sum ≤ ((ins h L).map G).sum := by
    intro L
    induction L with
    | nil => intro h hh _; simpa [ins] using hh
    | cons g t ih =>
      intro h hh hL
      have hg := hL g (by simp)
      obtain ⟨h1, h2⟩ := ih (h ⊔ g) (hsup h hh g hg) fun f hf => hL f (by simp [hf])
      refine ⟨fun f hf => ?_, ?_⟩
      · rcases List.mem_cons.1 hf with rfl | hf
        · exact hinf h hh g hg
        · exact h1 f hf
      · simp only [ins, List.map_cons, List.sum_cons]
        linarith [hG h hh g hg]
  induction L with
  | nil => exact ⟨[], by simp, by simp, by simp, by simp⟩
  | cons h t ih =>
    obtain ⟨L', h1, h2, h3, h4⟩ := ih fun f hf => hL f (by simp [hf])
    obtain ⟨h5, h6⟩ := key L' h (hL h (by simp)) h1
    refine ⟨ins h L', h5, ins_sorted h2, fun x => (ins_perm h L' x).trans ?_, ?_⟩
    · simpa using (h3 x).cons (h x)
    · simp only [List.map_cons, List.sum_cons]; linarith

end Sorting

end EntropicTime.RankLimit
