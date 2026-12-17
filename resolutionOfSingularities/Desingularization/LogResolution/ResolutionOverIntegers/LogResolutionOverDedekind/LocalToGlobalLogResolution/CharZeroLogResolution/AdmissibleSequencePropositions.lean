import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleBlowupSequence
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.IdealBlowupSequence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LogResolutionByBlowupDefs
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

def SmoothOfRegularOfCharZero : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f],
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) → Smooth f

def AdmissibleSequenceSmooth : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) (ι : Type) (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData)
    (t : BlowupSequenceState X ι), IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t →
      Smooth (t.π ≫ p) ∧ LocallyOfFiniteType (t.π ≫ p) ∧ QuasiCompact (t.π ≫ p) ∧ (IsSeparated p → IsSeparated (t.π ≫ p))

def ExistsPrincipalTransform : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (X' : Scheme.{u}) (f : X' ⟶ X) (C : X.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf f C →
    Smooth (C.subschemeι ≫ p) → ∀ H : X.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor H →
      ∃ H' : X'.IdealSheafData, IsPrincipalTransform f C H H' ∧ Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor H'

def PrincipalTransformUnique : Prop :=
  ∀ (X' X : Scheme.{u}) (f : X' ⟶ X) (C : X.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf f C →
    (∀ x' : X', IsDomain (X'.presheaf.stalk x')) → ∀ (H : X.IdealSheafData) (H₁ H₂ : X'.IdealSheafData),
      IsPrincipalTransform f C H H₁ → IsPrincipalTransform f C H H₂ → H₁ = H₂

def AdmissibleSequenceIsEffectiveCartier : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) (ι : Type) (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData)
    (t : BlowupSequenceState X ι), IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t → (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (M i)) →
      (∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) →
      (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (t.M i)) ∧ ∀ D ∈ t.Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D

def AdmissibleSequenceCarriesDivisors : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) (ι ι' : Type) (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData)
    (t : BlowupSequenceState X ι), IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t → ∀ N₀ : ι' → X.IdealSheafData, (∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (N₀ j)) →
      ∃ N' : ι' → t.W.IdealSheafData,
        IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial (Sum.elim M N₀) Ex) (⟨t.W, t.π, Sum.elim t.M N', t.Ex⟩ : BlowupSequenceState X (ι ⊕ ι'))

def AdmissibleSequenceRebase : Prop :=
  ∀ (k : Type u) [Field k] (X W : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (π : W ⟶ X) (Z : Set X) (Z' : Set W)
    (ι : Type) (M : ι → W.IdealSheafData) (Ex : List W.IdealSheafData) (t : BlowupSequenceState W ι), Z' ⊆ π.base ⁻¹' Z →
    IsReachableByAdmissibleBlowups (π ≫ p) Z' (BlowupSequenceState.initial M Ex) t →
      IsReachableByAdmissibleBlowups p Z (⟨W, π, M, Ex⟩ : BlowupSequenceState X ι) (⟨t.W, t.π ≫ π, t.M, t.Ex⟩ : BlowupSequenceState X ι)

def AdmissibleSequenceIsBlowup : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (Z : Set X) (ι : Type) (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) (t : BlowupSequenceState X ι),
    IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t → ∃ a : X.IdealSheafData, Desingularization.Blowup.IsBlowupAlongIdealSheaf t.π a ∧ (a.support : Set X) ⊆ Z

def AdmissibleBlowupsPreserveSncOffCenters : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) (ι : Type) (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData)
    (t : BlowupSequenceState X ι), IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t → ∀ w : t.W, t.π.base w ∉ Z →
      (IsSimpleNormalCrossingsBoundaryAt t.M t.Ex w ↔ IsSimpleNormalCrossingsBoundaryAt M Ex (t.π.base w)) ∧
      ∀ D : Set X, (IsSimpleNormalCrossingsAt t.W (t.π.base ⁻¹' D) w ↔ IsSimpleNormalCrossingsAt X D (t.π.base w))

def SupportTransformEqPreimage : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) (ι : Type) (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData)
    (t : BlowupSequenceState X ι), IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t → Z ⊆ boundarySupport M Ex → boundarySupport t.M t.Ex = t.π.base ⁻¹' boundarySupport M Ex

def IsSimpleNormalCrossingsAtOfSncBoundary : Prop :=
  ∀ (X : Scheme.{u}) (ι : Type) (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) (x : X), IsSimpleNormalCrossingsBoundaryAt M Ex x →
    IsSimpleNormalCrossingsAt X (boundarySupport M Ex) x

def IsOpenSncBoundaryLocus : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (ι : Type) [Finite ι] (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData),
    (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (M i)) → (∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) → IsOpen {x | IsSimpleNormalCrossingsBoundaryAt M Ex x}

def IsOpenSncPairLocus : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (D : Set X), IsClosed D → IsOpen {x | IsSimpleNormalCrossingsAt X D x}

def ExistsIrreducibleComponentList : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X] (B : Set X), IsClosed B → ∃ (q : ℕ) (V : Fin q → TopologicalSpace.Closeds X), IsIrreducibleComponentList B V

def IsEffectiveCartierOfIrreducibleComponent : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (D : X.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D →
    ∀ (q : ℕ) (V : Fin q → TopologicalSpace.Closeds X), IsIrreducibleComponentList (D.support : Set X) V →
      ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Scheme.IdealSheafData.vanishingIdeal (V j))

def SncComponentsOfSimpleNormalCrossingsAt : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (Bd : Set X) (q : ℕ) (V : Fin q → TopologicalSpace.Closeds X), IsIrreducibleComponentList Bd V →
    ∀ x, IsSimpleNormalCrossingsAt X Bd x → IsSimpleNormalCrossingsBoundaryAt (fun j => Scheme.IdealSheafData.vanishingIdeal (V j)) [] x

def SncOfIsSimpleNormalCrossingsPosition : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (L : List X.IdealSheafData), Desingularization.LogResolution.CharZeroEmbeddedResolution.InStrictNormalCrossingPosition p L →
      ∀ x, IsSimpleNormalCrossingsBoundaryAt (fun j : Fin L.length => L.get j) [] x

def IsSimpleNormalCrossingsPositionOfSnc : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (L : List X.IdealSheafData), (∀ D ∈ L, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) →
      (∀ x, IsSimpleNormalCrossingsBoundaryAt (fun j : Fin L.length => L.get j) [] x) → Desingularization.LogResolution.CharZeroEmbeddedResolution.InStrictNormalCrossingPosition p L

def StrictTransformIsPrincipalTransform : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (X' : Scheme.{u}) (f : X' ⟶ X) (C : X.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf f C →
    Smooth (C.subschemeι ≫ p) → ∀ L : List X.IdealSheafData, Desingularization.LogResolution.CharZeroEmbeddedResolution.HasStrictNormalCrossingsWith p C L → ∀ H ∈ L, Desingularization.LogResolution.CharZeroEmbeddedResolution.IsSmoothDivisor p H →
      IsPrincipalTransform f C H (Desingularization.Blowup.strictTransform f C H)

def PrincipalizationWithSncBoundary : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (I : X.IdealSheafData), interior (I.support : Set X) = ∅ →
    ∀ (ι : Type) [Finite ι] (E : ι → X.IdealSheafData), (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (E i)) → (∀ x, IsSimpleNormalCrossingsBoundaryAt E [] x) →
    ∀ (κ : Type) [Finite κ] (F : κ → X.IdealSheafData), (∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (F j)) →
    ∃ t : BlowupSequenceState X (ι ⊕ κ), IsReachableByAdmissibleBlowups p (I.support : Set X) (BlowupSequenceState.initial (Sum.elim E F) []) t ∧
      (∀ w, IsSimpleNormalCrossingsBoundaryAt (fun i => t.M (Sum.inl i)) t.Ex w) ∧ (∀ w, Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsInvertibleAt (I.comap t.π) w) ∧
      t.π.base ⁻¹' (I.support : Set X) = (⋃ j : Fin t.Ex.length, ((t.Ex.get j).support : Set t.W)) ∧
      ∀ j, F j = I → t.M (Sum.inr j) = ⊤

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
