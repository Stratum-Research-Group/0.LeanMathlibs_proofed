import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RankOneBaseAxioms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts

section
variable {F₀ F : Type*} [CommRing F₀] [Field F] [Algebra F₀ F]

theorem isIntegral_mono {S T : Subalgebra F₀ F} (h : S ≤ T) {x : F} (hx : IsIntegral S x) : IsIntegral T x := by
  have := hx.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id F) (by ext; rfl)
  simpa using this

theorem isIntegral_of_mem_adjoin_isIntegral (A : Subalgebra F₀ F) {x : F} (hx : x ∈ Algebra.adjoin F₀ {y : F | IsIntegral A y}) :
    IsIntegral A x := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact hy
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap F₀ A r)
  | add y z _ _ hy hz => exact hy.add hz
  | mul y z _ _ hy hz => exact hy.mul hz
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
variable {R R' : Subalgebra g.vE.integer K} {x : L.FormField}

theorem isUnitIn_restrictSubalgebra_iff : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) x ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero L.incl).2 h2, by rw [← map_inv₀]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero L.incl).1 h2, by show L.incl x⁻¹ ∈ R; rw [map_inv₀]; exact h3⟩

theorem mem_nonunitsIn_restrictSubalgebra_iff : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) ↔ L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R :=
  ⟨fun h => ⟨h.1, fun hu => h.2 ((isUnitIn_restrictSubalgebra_iff L).2 hu)⟩, fun h => ⟨h.1, fun hu => h.2 ((isUnitIn_restrictSubalgebra_iff L).1 hu)⟩⟩

theorem restrictSubalgebra_mono (h : R ≤ R') : L.restrictSubalgebra R ≤ L.restrictSubalgebra R' := fun _ hx => h hx

theorem dominates_restrictSubalgebra (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R' R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (L.restrictSubalgebra R') (L.restrictSubalgebra R) :=
  ⟨restrictSubalgebra_mono L h.1, fun _ hx => (mem_nonunitsIn_restrictSubalgebra_iff L).2 (h.2 ((mem_nonunitsIn_restrictSubalgebra_iff L).1 hx))⟩

theorem isLocalSubalgebra_restrictSubalgebra (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra (L.restrictSubalgebra R) := fun x hx => by
  rcases h (L.incl x) hx with h1 | h1
  · exact Or.inl ((isUnitIn_restrictSubalgebra_iff L).2 h1)
  · exact Or.inr ((isUnitIn_restrictSubalgebra_iff L).2 (by rw [map_sub, map_one]; exact h1))

theorem isIntegral_inclusion_of_isIntegral_restrictSubalgebra {y : L.FormField} (hy : IsIntegral (L.restrictSubalgebra R) y) : IsIntegral R (L.incl y) :=
  hy.map_of_comp_eq (L.restrictSubalgebraHom R) L.incl (by ext; rfl)

theorem isIntegral_inclusion_of_forall_mem {B : Subalgebra L.valuation.integer L.FormField} (h : ∀ b ∈ B, L.incl b ∈ R) {y : L.FormField} (hy : IsIntegral B y) :
    IsIntegral R (L.incl y) :=
  isIntegral_inclusion_of_isIntegral_restrictSubalgebra L (isIntegral_mono (show B ≤ L.restrictSubalgebra R from h) hy)

theorem baseChangeSubalgebra_le {B : Subalgebra L.valuation.integer L.FormField} (h : ∀ b ∈ B, L.incl b ∈ R) : L.baseChangeSubalgebra B ≤ R :=
  Algebra.adjoin_le (by rintro _ ⟨b, hb, rfl⟩; exact h b hb)

theorem baseChangeSubalgebra_mono {B B' : Subalgebra L.valuation.integer L.FormField} (h : B ≤ B') : L.baseChangeSubalgebra B ≤ L.baseChangeSubalgebra B' :=
  Algebra.adjoin_mono (Set.image_mono h)

theorem inclusion_mem_baseChangeSubalgebra {B : Subalgebra L.valuation.integer L.FormField} {b : L.FormField} (hb : b ∈ B) : L.incl b ∈ L.baseChangeSubalgebra B :=
  Algebra.subset_adjoin ⟨b, hb, rfl⟩

end
end Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts
