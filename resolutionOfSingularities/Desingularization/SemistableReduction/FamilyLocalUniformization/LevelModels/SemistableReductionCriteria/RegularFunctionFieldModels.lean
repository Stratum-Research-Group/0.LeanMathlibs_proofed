import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.NormalizedBlowupOfCoherentIdeal
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def unitIdealSheaf (k K : Type u) [Field k] [Field K] [Algebra k K] : Desingularization.LogRegularModels.IdealSheaf k K := fun R => (R : Set K)

def BaseChangeSplitsIntoRegularFunctionFieldModels : Prop :=
  ∀ (k : Type u) [Field k] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O]
    (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb), Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
      Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) →
      ∃ (h : ℕ) (K : Fin h → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Algebra g.Eb (K i))
        (G : Fin h → Scheme.{u}) (_ : ∀ i, IsIntegral (G i)) (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
        (γ : ∀ i, G i ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))),
        (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) ∧ IsIso (Limits.Sigma.desc γ) ∧
        (∀ i, (Mg i).s = γ i ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) ∧
        ∀ i, ∀ x : G i, IsClosed ({x} : Set (G i)) → IsRegularLocalRing ((G i).presheaf.stalk x)

def HorizontalLogCoordinatesTransfer : Prop :=
  ∀ (k : Type u) [Field k] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (K : Type u) [Field K] [Algebra g.Eb K]
    (R : Subalgebra g.vE.integer K) (R' : Subalgebra g.Eb K), (R : Set K) = (R' : Set K) →
    Desingularization.LogRegularModels.IsLogRegular (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.unitIdealSheaf g.Eb K) R' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R

def ExistsIntegralModelsOfComponents : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb),
    Algebra.EssFiniteType k O → Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
      (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
      (G : Fin h → Scheme.{u}) [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
      (γ : ∀ i, G i ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))),
      (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → IsIso (Limits.Sigma.desc γ) →
      (∀ i, (Mg i).s = γ i ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) →
      (∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x)) →
      ∃ (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (L₁ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)),
        (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (X i)) ∧
        (∀ i, ∀ R ∈ X i, ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → ∃ x : G i, (R : Set (K i)) = ((Mg i).stalkSubalgebra x : Set (K i))) ∧
        ∀ (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)), (∀ i, L₁ i ≤ L i) → (∀ i, (L i).toDiscretelyValuedSubfield = L₀) →
          ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (j : O' →+* g.Eb),
            Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsValuationRingOfDiscretelyValuedSubfield g ι L₀ O' j → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ComponentFunctionFieldCorrespondence g f O' j h K X L

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
