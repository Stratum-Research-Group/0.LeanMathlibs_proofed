import Mathlib
import Foliation.EquivariantResolution.LiftInductionStatements
import Foliation.EquivariantResolution.BlowupLiftStatements
import Foliation.EquivariantResolution.PreservedIdealSheafStatement
import Foliation.EquivariantResolution.DivisorReductionStatements
import ResolutionCharZero.Resolution.Extract
import ResolutionCharZero.Resolution.KollarPrincipalization

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

def IsLiftOfOpenCoverSource : Prop :=
  ∀ (k : Type u) [Field k] (X Y : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (q : Y ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ X) (θ : SchemeDerivation k X p) (Θ : SchemeDerivation k Y q),
    (∀ y : Y, ∃ (Z : Scheme.{u}) (j : Z ⟶ Y) (_ : IsOpenImmersion j) (r : Z ⟶ Spec (CommRingCat.of k))
      (θZ : SchemeDerivation k Z r), y ∈ Set.range j.base ∧ θZ.IsLift j Θ ∧ θZ.IsLift (j ≫ g) θ) →
    Θ.IsLift g θ

def ExistsLiftWithPullbackStructMap : Prop :=
  ∀ (k : Type u) [Field k] (X Y : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) (θ : SchemeDerivation k X p) (θY : SchemeDerivation k Y q),
    θY.IsLift f θ → ∃ θ' : SchemeDerivation k Y (f ≫ p), θ'.der = θY.der

def VanishingIdealOfComponentsPreserved : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (θ : SchemeDerivation k X p) (Z : TopologicalSpace.Closeds X),
    (∀ x ∈ (Z : Set X), ∃ C ∈ irreducibleComponents X, x ∈ C ∧ C ⊆ (Z : Set X)) →
    θ.Preserves (Scheme.IdealSheafData.vanishingIdeal Z)

def IsLiftOfGlobalSectionsAffine : Prop :=
  ∀ (k : Type u) [Field k] (X Y : Scheme.{u}) [IsAffine X] [IsAffine Y] (p : X ⟶ Spec (CommRingCat.of k))
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) (θ : SchemeDerivation k X p) (θY : SchemeDerivation k Y q),
    (∀ a : Γ(X, ⊤), θY.der ⟨⊤, isAffineOpen_top Y⟩ (f.appTop a) = f.appTop (θ.der ⟨⊤, isAffineOpen_top X⟩ a)) →
    θY.IsLift f θ

def ClosedInAffineSpaceDerivationExtends : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) [IsAffine Y] (n : Type u) (e : Y ⟶ affineSpaceIdx k n)
    [IsClosedImmersion e] (θ : SchemeDerivation k Y (e ≫ affineSpaceIdxStruct k n)),
    ∃ θA : SchemeDerivation k (affineSpaceIdx k n) (affineSpaceIdxStruct k n), θ.IsLift e θA

def LiftsAlongPrune : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (s : BlowupSeq X) (p : X ⟶ Spec (CommRingCat.of k))
    (θ : SchemeDerivation k X p), LiftsAlongBlowupSeq s p θ → LiftsAlongBlowupSeq s.prune p θ

def DerivationsLiftAlongExtraction : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [IsAffine Y] (pY : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) (h : S.IsExtractionBlowup),
    (∀ i, i ≤ S.len → AlgebraicGeometry.IsNoetherian (S.level i)) →
    (∀ θa : SchemeDerivation k S.ambient S.ambientStruct, θa.Preserves (Scheme.Hom.ker S.emb) →
      LiftsAlongBlowupSeq S.ambientSeq S.ambientStruct θa) →
    ∀ θ : SchemeDerivation k Y pY, LiftsAlongBlowupSeq (S.prunedSeq h) pY θ

end Foliation.EquivariantResolution
