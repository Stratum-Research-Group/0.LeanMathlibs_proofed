import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
import Desingularization.LogResolution.SimpleNormalCrossings.StrictLogResolution
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

def IsSimpleNormalCrossingsBoundaryAt {X : Scheme.{u}} {ι : Type} (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) (x : X) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncAt ⊤ (Sum.elim M (fun j : Fin Ex.length => Ex.get j)) x

def nonSimpleNormalCrossingsLocus {X : Scheme.{u}} {ι : Type} (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) : Set X :=
  {x | ¬ IsSimpleNormalCrossingsBoundaryAt M Ex x}

def boundarySupport {X : Scheme.{u}} {ι : Type} (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) : Set X :=
  (⋃ i, ((M i).support : Set X)) ∪ ⋃ j : Fin Ex.length, ((Ex.get j).support : Set X)

open Classical in
def IsPrincipalTransform {X' X : Scheme.{u}} (f : X' ⟶ X) (C H : X.IdealSheafData) (H' : X'.IdealSheafData) : Prop :=
  ∀ x' : X', stalkIdeal (H.comap f) x' =
    (if stalkIdeal H (f.base x') ≤ stalkIdeal C (f.base x') then stalkIdeal (C.comap f) x' else ⊤) * stalkIdeal H' x'

structure BlowupSequenceState (X : Scheme.{u}) (ι : Type) where
  W : Scheme.{u}
  π : W ⟶ X
  M : ι → W.IdealSheafData
  Ex : List W.IdealSheafData

def BlowupSequenceState.initial {X : Scheme.{u}} {ι : Type} (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) : BlowupSequenceState X ι :=
  ⟨X, 𝟙 X, M, Ex⟩

def IsAdmissibleBlowupStep {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι : Type}
    (s t : BlowupSequenceState X ι) : Prop :=
  ∃ (C : s.W.IdealSheafData) (f : t.W ⟶ s.W), Desingularization.Blowup.IsBlowupAlongIdealSheaf f C ∧ Smooth (C.subschemeι ≫ s.π ≫ p) ∧
    (C.support : Set s.W) ⊆ s.π.base ⁻¹' Z ∧ t.π = f ≫ s.π ∧ (∀ i, IsPrincipalTransform f C (s.M i) (t.M i)) ∧
    ∃ Ex' : List t.W.IdealSheafData, List.Forall₂ (IsPrincipalTransform f C) s.Ex Ex' ∧ t.Ex = Ex' ++ [C.comap f]

def IsReachableByAdmissibleBlowups {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι : Type} :
    BlowupSequenceState X ι → BlowupSequenceState X ι → Prop :=
  Relation.ReflTransGen (IsAdmissibleBlowupStep p Z)

def EmbeddedResolutionOfDivisorsCharZero : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (ι : Type) [Finite ι] (B : ι → X.IdealSheafData),
    (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (B i)) →
    ∃ t : BlowupSequenceState X ι, IsReachableByAdmissibleBlowups p (nonSimpleNormalCrossingsLocus B []) (BlowupSequenceState.initial B []) t ∧ ∀ w, IsSimpleNormalCrossingsBoundaryAt t.M t.Ex w

def LogResolutionOfBoundaryCharZero : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f],
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) →
    ∀ Bd Z : Set X, IsClosed Bd → IsClosed Z → Z ⊆ Bd → interior Bd = ∅ → (∀ x, x ∉ Z → IsSimpleNormalCrossingsAt X Bd x) →
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ X), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧ (a.support : Set X) ⊆ Z ∧
      (∀ x, IsSimpleNormalCrossingsAt X Bd x → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsInvertibleAt a x) ∧ ∀ w : W, IsSimpleNormalCrossingsAt W (ρ.base ⁻¹' Bd) w

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
