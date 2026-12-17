import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelFormData
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MinorsSpan
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizationForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ResidueImagePreimage
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.FormSpace
universe u

section
variable {R₀ K : Type u} [CommRing R₀] [Field K] [Algebra R₀ K]

theorem mem_span_of_le_of_mem_span {A R : Subalgebra R₀ K} (h : A ≤ R) (T : Set K) {x : K} (hx : x ∈ Submodule.span A T) : x ∈ Submodule.span R T := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => exact Submodule.smul_mem _ (⟨r, h r.2⟩ : R) hx

theorem span_span_of_le {W R : Subalgebra R₀ K} (h : W ≤ R) (T : Set K) :
    Submodule.span R ((Submodule.span W T : Submodule W K) : Set K) = Submodule.span R T :=
  le_antisymm (Submodule.span_le.2 fun _ hx => mem_span_of_le_of_mem_span h T hx) (Submodule.span_mono Submodule.subset_span)

theorem span_eq_span_of_le_of_span_eq {A R : Subalgebra R₀ K} (h : A ≤ R) {a b : Set K} (hab : Submodule.span A a = Submodule.span A b) :
    Submodule.span R a = Submodule.span R b := by
  apply le_antisymm <;> refine Submodule.span_le.2 fun x hx => mem_span_of_le_of_mem_span h _ ?_
  · exact hab ▸ Submodule.subset_span hx
  · exact hab ▸ Submodule.subset_span hx

theorem mem_of_mem_span_of_subset_closed (R : Subalgebra R₀ K) (T G : Set K) (h0 : (0 : K) ∈ T) (hadd : ∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) (hmul : ∀ r ∈ R, ∀ x ∈ T, r * x ∈ T)
    (hG : G ⊆ T) : ∀ x ∈ Submodule.span R G, x ∈ T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hG hx
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x hx y hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact hmul r r.2 x hx
end

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K]

theorem mul_mem_nonunitsIn (R : Subalgebra vk.integer K) {a b : K} (ha : a ∈ R) (hb : b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : a * b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  refine ⟨R.mul_mem ha hb.1, fun ⟨_, h0, hi⟩ => hb.2 ⟨hb.1, right_ne_zero_of_mul h0, ?_⟩⟩
  have : b⁻¹ = a * (a * b)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul h0), one_mul]
  rw [this]; exact R.mul_mem ha hi

theorem zero_mem_nonunitsIn (ξ : Subalgebra vk.integer K) : (0 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩

theorem add_mem_nonunitsIn [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {ξ : Subalgebra vk.integer K} (hl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ) {a b : K} (ha : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ)
    (hb : b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) : a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
  rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.span_nonunitsIn hl]
  exact Submodule.add_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isUnitIn_restrictSubalgebra_iff (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (x : L.FormField) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) x ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (map_ne_zero L.incl).2 h2, ?_⟩
    rw [← map_inv₀]; exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (map_ne_zero L.incl).1 h2, ?_⟩
    show L.incl x⁻¹ ∈ R
    rw [map_inv₀]; exact h3

theorem mem_nonunitsIn_restrictSubalgebra_iff (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (x : L.FormField) : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) ↔ L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R :=
  ⟨fun h => ⟨h.1, fun hu => h.2 ((isUnitIn_restrictSubalgebra_iff L R x).2 hu)⟩, fun h => ⟨h.1, fun hu => h.2 ((isUnitIn_restrictSubalgebra_iff L R x).1 hu)⟩⟩

theorem mem_iff_mem_span_image_restrictSet {L : FunctionFieldForm g K} {R : Subalgebra g.vE.integer K} {S : Set K} (hS : IsIdealDefinedOverForm L R S) (x : K) :
    x ∈ S ↔ x ∈ Submodule.span R (L.incl '' L.restrictSet S) := by
  constructor
  · intro h; rw [hS] at h; exact h
  · intro h; rw [hS]; exact h

theorem isIdealDefinedOverForm_self (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : IsIdealDefinedOverForm L R (R : Set K) := by
  ext x
  constructor
  · intro hx
    show x ∈ (Submodule.span R (L.incl '' L.restrictSet (R : Set K)) : Set K)
    have h := Submodule.smul_mem (Submodule.span R (L.incl '' L.restrictSet (R : Set K))) (⟨x, hx⟩ : R)
      (Submodule.subset_span ⟨1, show L.incl 1 ∈ (R : Set K) by rw [map_one]; exact R.one_mem, rfl⟩)
    rwa [Subalgebra.smul_def, smul_eq_mul, map_one, mul_one] at h
  · intro hx
    refine mem_of_mem_span_of_subset_closed R (R : Set K) _ R.zero_mem (fun _ ha _ hb => R.add_mem ha hb) (fun _ hr _ ha => R.mul_mem hr ha) ?_ x hx
    rintro _ ⟨y, hy, rfl⟩; exact hy

theorem inclusion_mem_span_image (L : FunctionFieldForm g K) {S' : Subalgebra L.valuation.integer L.FormField} {W : Subalgebra g.vE.integer K} (h : ∀ x ∈ S', L.incl x ∈ W) {a : Set L.FormField} {x : L.FormField}
    (hx : x ∈ Submodule.span S' a) : L.incl x ∈ Submodule.span W (L.incl '' a) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    have := Submodule.smul_mem _ (⟨L.incl r, h r r.2⟩ : W) hx
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem span_image_inclusion_eq_of_span_eq (L : FunctionFieldForm g K) {S' : Subalgebra L.valuation.integer L.FormField} {W : Subalgebra g.vE.integer K} (h : ∀ x ∈ S', L.incl x ∈ W) {a b : Set L.FormField}
    (hab : Submodule.span S' a = Submodule.span S' b) : Submodule.span W (L.incl '' a) = Submodule.span W (L.incl '' b) := by
  apply le_antisymm <;> refine Submodule.span_le.2 ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact inclusion_mem_span_image L h (hab ▸ Submodule.subset_span hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact inclusion_mem_span_image L h (hab ▸ Submodule.subset_span hx)

theorem mulInvSpan_image_inclusion_eq_extendIdeal (h6 : FractionalColonHasForm.{u}) (L : FunctionFieldForm g K) {W : Subalgebra g.vE.integer K} (hV : IsVertical g W) (hP : IsPointDefinedOverForm L W) (s : Finset L.FormField) :
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan W (L.incl '' (s : Set L.FormField)) = L.extendIdeal W (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan (L.restrictSubalgebra W) (s : Set L.FormField)) := by
  apply Set.Subset.antisymm
  · refine (Submodule.span_le.2 ?_ : Submodule.span W _ ≤ Submodule.span W (L.incl '' Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan (L.restrictSubalgebra W) (s : Set L.FormField)))
    rintro _ ⟨_, ⟨d, hd, rfl⟩, z, hz, rfl⟩
    have hzc : z ∈ fractionalColon (W : Set K) (L.extendIdeal W (s : Set L.FormField)) := fun j hj =>
      mem_of_mem_span_of_subset_closed W {j | z * j ∈ W} _ (by show z * 0 ∈ W; rw [mul_zero]; exact W.zero_mem)
        (fun a ha b hb => by show z * (a + b) ∈ W; rw [mul_add]; exact W.add_mem ha hb)
        (fun r hr a ha => by show z * (r * a) ∈ W; rw [mul_left_comm]; exact W.mul_mem hr ha) (fun x hx => hz x hx) j hj
    have hlev := h6 kk g K L W (Or.inr ⟨hV, hP⟩) (W : Set K) s (isIdealDefinedOverForm_self L W)
    have hz' := (mem_iff_mem_span_image_restrictSet hlev z).1 hzc
    have key : ∀ z ∈ Submodule.span W (L.incl '' L.restrictSet (fractionalColon (W : Set K) (L.extendIdeal W (s : Set L.FormField)))),
        z * L.incl d ∈ Submodule.span W (L.incl '' Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan (L.restrictSubalgebra W) (s : Set L.FormField)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z₀, hz₀, rfl⟩ := hx
        rw [← map_mul]
        refine Submodule.subset_span ⟨_, Submodule.subset_span ⟨d, hd, z₀, fun d' hd' => ?_, rfl⟩, rfl⟩
        show L.incl (z₀ * d') ∈ W
        rw [map_mul]
        exact hz₀ _ (Submodule.subset_span ⟨d', hd', rfl⟩)
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
        have := Submodule.smul_mem _ r hx
        rwa [Subalgebra.smul_def, smul_eq_mul] at this
    exact key z hz'
  · refine (Submodule.span_le.2 ?_ : Submodule.span W (L.incl '' Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan (L.restrictSubalgebra W) (s : Set L.FormField)) ≤ Submodule.span W _)
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Submodule.span (L.restrictSubalgebra W) {x | ∃ δ ∈ (s : Set L.FormField), ∃ z : L.FormField, (∀ δ' ∈ (s : Set L.FormField), z * δ' ∈ L.restrictSubalgebra W) ∧ x = z * δ} := hx
    refine Submodule.span_le.2 ?_ (inclusion_mem_span_image L (S' := L.restrictSubalgebra W) (W := W) (fun _ h => h) hx')
    rintro _ ⟨_, ⟨d, hd, z, hz, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨L.incl d, ⟨d, hd, rfl⟩, L.incl z, ?_, map_mul _ _ _⟩
    rintro _ ⟨d', hd', rfl⟩
    rw [← map_mul]; exact hz d' hd'

theorem dominates_restrictSubalgebra (L : FunctionFieldForm g K) {R R₀ : Subalgebra g.vE.integer K} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R₀) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (L.restrictSubalgebra R) (L.restrictSubalgebra R₀) :=
  ⟨fun _ hx => h.1 hx, fun x hx => (mem_nonunitsIn_restrictSubalgebra_iff L R x).2 (h.2 ((mem_nonunitsIn_restrictSubalgebra_iff L R₀ x).1 hx))⟩

theorem isVertical_of_dominates {R R₀ : Subalgebra g.vE.integer K} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R₀) (hv : IsVertical g R) : IsVertical g R₀ :=
  ⟨R₀.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer), fun hu => hv.2 ⟨h.1 hu.1, hu.2.1, h.1 hu.2.2⟩⟩

variable {TargetResidueField : Type u} [Field TargetResidueField] [Algebra g.Eb TargetResidueField] (L : FunctionFieldForm g K) (LT : FunctionFieldForm g TargetResidueField) {ξ : Subalgebra g.vE.integer K} (ρ : ξ →ₐ[g.vE.integer] TargetResidueField)

theorem isIdealDefinedOverForm_nonunitsIn_of_isChart (h6 : KernelHasForm.{u}) (hE : L.E = LT.E) (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ) (tie : ∀ x : L.restrictSubalgebra ξ, ∃ y : LT.FormField, LT.incl y = ρ (L.restrictSubalgebraHom ξ x))
    {A : Subalgebra g.vE.integer K} (hA : IsChartDefinedOverForm L A) (hAξ : A ≤ ξ) : IsIdealDefinedOverForm L A {x | x ∈ A ∧ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ} := by
  let φ : A →ₐ[g.vE.integer] (⊤ : Subalgebra g.vE.integer TargetResidueField) :=
    (ρ.comp (Subalgebra.inclusion hAξ)).codRestrict ⊤ (fun _ => Algebra.mem_top)
  have h := h6 kk g K TargetResidueField L LT hE A ⊤ φ hA (fun x => tie ⟨x, hAξ x.2⟩)
  have he : {x | x ∈ A ∧ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ} = {x | ∃ h : x ∈ A, φ ⟨x, h⟩ = 0} := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Subtype.ext ((hρ.2 ⟨x, hAξ h1⟩).2 h2.2)⟩
    · rintro ⟨h1, h0⟩
      exact ⟨h1, hAξ h1, (hρ.2 ⟨x, hAξ h1⟩).1 (congrArg Subtype.val h0)⟩
  rw [he]; exact h

theorem closureIdeal_eq_extendIdeal (h6 : KernelHasForm.{u}) (hE : L.E = LT.E) (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ)
    (tie : ∀ x : L.restrictSubalgebra ξ, ∃ y : LT.FormField, LT.incl y = ρ (L.restrictSubalgebraHom ξ x)) {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hX : IsCoveredByFormCharts L X)
    (hl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) (hRξ : R ≤ ξ) :
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R = L.extendIdeal R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ) (L.restrictSubalgebra R)) := by
  obtain ⟨s, -, hs, rfl⟩ := hX
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hR
  obtain ⟨-, hAR, hfr⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hRA
  have hlev := isIdealDefinedOverForm_nonunitsIn_of_isChart L LT ρ h6 hE hρ tie (hs A hAs).2 (hAR.trans hRξ)
  apply Set.Subset.antisymm
  · rintro f ⟨hfR, hfξ⟩
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr f hfR
    have haN : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
      have := mul_mem_nonunitsIn ξ (hRξ hbU.1) (hfξ hRξ)
      rwa [mul_div_cancel₀ _ hbU.2.1] at this
    have h1 := (mem_iff_mem_span_image_restrictSet hlev a).1 ⟨ha, haN⟩
    have h2 : a ∈ Submodule.span R (L.incl '' Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ) (L.restrictSubalgebra R)) := by
      refine Submodule.span_mono (Set.image_mono ?_) (mem_span_of_le_of_mem_span hAR _ h1)
      rintro x ⟨hxA, hxN⟩
      exact ⟨hAR hxA, fun _ => (mem_nonunitsIn_restrictSubalgebra_iff L ξ x).2 hxN⟩
    have h3 := Submodule.smul_mem _ (⟨b⁻¹, hbU.2.2⟩ : R) h2
    rw [Subalgebra.smul_def, smul_eq_mul] at h3
    rw [div_eq_inv_mul]; exact h3
  · intro f hf
    refine mem_of_mem_span_of_subset_closed R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R) _ ⟨R.zero_mem, fun _ => zero_mem_nonunitsIn ξ⟩ ?_ ?_ ?_ f hf
    · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
      exact ⟨R.add_mem hx hy, fun h => add_mem_nonunitsIn hl (hx' h) (hy' h)⟩
    · rintro r hr x ⟨hx, hx'⟩
      exact ⟨R.mul_mem hr hx, fun h => mul_mem_nonunitsIn ξ (h hr) (hx' h)⟩
    · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨hx, fun _ => (mem_nonunitsIn_restrictSubalgebra_iff L ξ x).1 (hx' fun z hz => hRξ hz)⟩
end
end Desingularization.SemistableReduction.LevelIdeals.FormSpace
