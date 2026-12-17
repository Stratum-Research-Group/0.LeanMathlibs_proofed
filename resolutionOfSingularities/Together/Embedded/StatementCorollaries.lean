import Mathlib
import Desingularization.Statements
import Together.Embedded.Statement
import Together.Embedded.StatementFive

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Together.Embedded

open Desingularization

noncomputable def embeddedSingularLocus {M : Scheme.{u}} (X : TopologicalSpace.Closeds M) : Set M :=
  (Scheme.IdealSheafData.vanishingIdeal X).subschemeι.base ''
    Desingularization.singularLocus (Scheme.IdealSheafData.vanishingIdeal X).subscheme

def EmbeddedResolutionOffSingularLocus : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (M : Scheme.{u}) (p : M ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [QuasiCompact p], IsRegular M →
    ∀ X : TopologicalSpace.Closeds M,
      ∃ Z : TopologicalSpace.Closeds M, (Z : Set M) = embeddedSingularLocus X ∧
        ∃ s : BlowupSequence M, s.CentersOver (Z : Set M) ∧ IsEmbeddedResolution ⊥ X Z s.topMap

def EmbeddedResolutionOffSingularLocusOfMain : Prop :=
  StrictLogResolutionTheorem.{u} → BlowupExistenceTheorem.{u} → BlowupChartsTheorem.{u} →
    BlowupProperTheorem.{u} → EmbeddedResolutionOffSingularLocus.{u}

end Together.Embedded
