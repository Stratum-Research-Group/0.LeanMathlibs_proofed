import Mathlib
import Desingularization.Statements
import Desingularization.Main
import Desingularization.EquivalentForms.QuasiExcellenceAndResolutionCorollaries
import Together.Embedded.EmbeddedResolutionProof

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded

open Desingularization ProofOfE

theorem embeddedResolutionBySequencePerfectFieldOfGeneral :
    EmbeddedResolutionBySequencePerfectFieldOfGeneral.{u} :=
  embeddedResolutionBySequencePerfectFieldOfGeneral_of finiteTypeQuasiExcellentTheorem
    residueFieldFiniteGenerationTheorem fFiniteFiniteGenerationTheorem
    fun K _ _ => isQuasiExcellentRing_perfectField K

theorem embeddedResolutionBySequenceOfMain :
    EmbeddedResolutionBySequenceOfMain.{u} :=
  embeddedResolutionBySequenceOfMain_of finiteTypeQuasiExcellentTheorem residueFieldFiniteGenerationTheorem
    fFiniteFiniteGenerationTheorem

theorem embeddedResolutionBySequence :
    ∀ M : Scheme.{u}, QEF M → IsRegular M →
      ∀ E X Z : TopologicalSpace.Closeds M,
        IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal E) →
        (Z : Set M) ⊆ X → (X : Set M) ⊆ closure ((X : Set M) \ (Z : Set M)) →
        (∀ x ∈ (X : Set M), x ∉ (Z : Set M) → GoodAt E X x) →
        ∃ s : BlowupSequence M, s.CentersOver (Z : Set M) ∧ IsEmbeddedResolution E X Z s.topMap :=
  embeddedResolutionBySequenceOfMain strictLogResolutionTheorem blowupExistenceTheorem
    blowupChartsTheorem blowupProperTheorem

theorem embeddedResolutionBySequencePerfectField :
    ∀ (k : Type u) [Field k] [PerfectField k] (M : Scheme.{u}) (p : M ⟶ Spec (CommRingCat.of k))
      [LocallyOfFiniteType p] [QuasiCompact p], IsRegular M →
      ∀ E X Z : TopologicalSpace.Closeds M,
        IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal E) →
        (Z : Set M) ⊆ X → (X : Set M) ⊆ closure ((X : Set M) \ (Z : Set M)) →
        (∀ x ∈ (X : Set M), x ∉ (Z : Set M) → GoodAt E X x) →
        ∃ s : BlowupSequence M, s.CentersOver (Z : Set M) ∧ IsEmbeddedResolution E X Z s.topMap :=
  embeddedResolutionBySequencePerfectFieldOfGeneral embeddedResolutionBySequence

theorem embeddedResolutionOffSingularLocus :
    ∀ (k : Type u) [Field k] [PerfectField k] (M : Scheme.{u}) (p : M ⟶ Spec (CommRingCat.of k))
      [LocallyOfFiniteType p] [QuasiCompact p], IsRegular M →
      ∀ X : TopologicalSpace.Closeds M,
        ∃ Z : TopologicalSpace.Closeds M, (Z : Set M) = embeddedSingularLocus X ∧
          ∃ s : BlowupSequence M, s.CentersOver (Z : Set M) ∧ IsEmbeddedResolution ⊥ X Z s.topMap :=
  embeddedResolutionOffSingularLocusOfMain_of finiteTypeQuasiExcellentTheorem residueFieldFiniteGenerationTheorem
    fFiniteFiniteGenerationTheorem (fun K _ _ => isQuasiExcellentRing_perfectField K) singularLocusClosedTheorem
    strictLogResolutionTheorem blowupExistenceTheorem blowupChartsTheorem blowupProperTheorem

end Together.Embedded
