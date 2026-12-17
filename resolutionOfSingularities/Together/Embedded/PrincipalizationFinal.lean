import Mathlib
import Desingularization.Statements
import Desingularization.Main
import Desingularization.EquivalentForms.QuasiExcellenceAndResolutionCorollaries
import Together.Embedded.PLeaves.FirstBlowup
import Together.Embedded.Principalization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Together.Embedded

open Desingularization

theorem locallyMonomialPrincipalizationOfMain : LocallyMonomialPrincipalizationOfMain.{u} :=
  locallyMonomialPrincipalizationOfMain_of finiteTypeQuasiExcellentTheorem residueFieldFiniteGenerationTheorem
    fFiniteFiniteGenerationTheorem blowupIsIsoOverInvertibleLocus

theorem locallyMonomialPrincipalizationPerfectFieldOfGeneral :
    LocallyMonomialPrincipalizationPerfectFieldOfGeneral.{u} :=
  locallyMonomialPrincipalizationPerfectFieldOfGeneral_of finiteTypeQuasiExcellentTheorem
    residueFieldFiniteGenerationTheorem fFiniteFiniteGenerationTheorem
    fun K _ _ => isQuasiExcellentRing_perfectField K

theorem locallyMonomialPrincipalization :
    ∀ X : Scheme.{u}, QEF X → IsReduced X →
      ∀ (I : X.IdealSheafData) (E : TopologicalSpace.Closeds X),
        interior (I.support : Set X) = ∅ → interior (E : Set X) = ∅ →
        ∃ (B : TopologicalSpace.Closeds X) (X₁ W : Scheme.{u}) (π₁ : X₁ ⟶ X) (J : X₁.IdealSheafData)
          (π₂ : W ⟶ X₁),
          (B : Set X) = (I.support : Set X) ∪ (E : Set X) ∪ singularLocus X ∧
          IsLocallyMonomialPrincipalization I E B π₁ J π₂ :=
  locallyMonomialPrincipalizationOfMain strictLogResolutionTheorem blowupExistenceTheorem blowupChartsTheorem
    blowupProperTheorem

theorem locallyMonomialPrincipalizationPerfectField :
    ∀ (k : Type u) [Field k] [PerfectField k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
      [LocallyOfFiniteType p] [QuasiCompact p], IsReduced X →
      ∀ (I : X.IdealSheafData) (E : TopologicalSpace.Closeds X),
        interior (I.support : Set X) = ∅ → interior (E : Set X) = ∅ →
        ∃ (B : TopologicalSpace.Closeds X) (X₁ W : Scheme.{u}) (π₁ : X₁ ⟶ X) (J : X₁.IdealSheafData)
          (π₂ : W ⟶ X₁),
          (B : Set X) = (I.support : Set X) ∪ (E : Set X) ∪ singularLocus X ∧
          IsLocallyMonomialPrincipalization I E B π₁ J π₂ :=
  locallyMonomialPrincipalizationPerfectFieldOfGeneral locallyMonomialPrincipalization

end Together.Embedded
