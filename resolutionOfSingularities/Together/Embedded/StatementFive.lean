import Mathlib
import Desingularization.Statements
import Together.Embedded.Statement

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Together.Embedded

open Desingularization

def EmbeddedResolutionBySequenceTheorem : Prop :=
  ∀ M : Scheme.{u}, QEF M → IsRegular M →
    ∀ E X Z : TopologicalSpace.Closeds M,
      IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal E) →
      (Z : Set M) ⊆ X → (X : Set M) ⊆ closure ((X : Set M) \ (Z : Set M)) →
      (∀ x ∈ (X : Set M), x ∉ (Z : Set M) → GoodAt E X x) →
      ∃ s : BlowupSequence M, s.CentersOver (Z : Set M) ∧ IsEmbeddedResolution E X Z s.topMap

def EmbeddedResolutionBySequencePerfectField : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (M : Scheme.{u}) (p : M ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [QuasiCompact p], IsRegular M →
    ∀ E X Z : TopologicalSpace.Closeds M,
      IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal E) →
      (Z : Set M) ⊆ X → (X : Set M) ⊆ closure ((X : Set M) \ (Z : Set M)) →
      (∀ x ∈ (X : Set M), x ∉ (Z : Set M) → GoodAt E X x) →
      ∃ s : BlowupSequence M, s.CentersOver (Z : Set M) ∧ IsEmbeddedResolution E X Z s.topMap

def EmbeddedResolutionBySequenceOfMain : Prop :=
  StrictLogResolutionTheorem.{u} → BlowupExistenceTheorem.{u} → BlowupChartsTheorem.{u} →
    BlowupProperTheorem.{u} → EmbeddedResolutionBySequenceTheorem.{u}

def EmbeddedResolutionBySequencePerfectFieldOfGeneral : Prop :=
  EmbeddedResolutionBySequenceTheorem.{u} → EmbeddedResolutionBySequencePerfectField.{u}

end Together.Embedded
