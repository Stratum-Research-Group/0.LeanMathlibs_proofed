import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.FiniteTypeLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.CompleteLocalLogResolutionDefs
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def ExistsSurjPowerSeriesModP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → ∀ [CharP (ResidueField A) p], IsFrobeniusFinite p (ResidueField A) →
    ∃ (κ : Type u) (_ : Field κ) (_ : CharP κ p) (m : ℕ) (φ : PowerSeriesRing κ m →+* A ⧸ Ideal.span {(p : A)}), (frobenius κ p).Finite ∧
      Function.Surjective φ ∧ ∀ i, φ (MvPowerSeries.X i) ∈ (maximalIdeal A).map (Ideal.Quotient.mk (Ideal.span {(p : A)}))

def ExistsBlowupIsEffectiveCartier : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X] [IsIntegral X] (T : Set X), IsClosed T → T ≠ Set.univ → ∀ (c : ℕ)
    (I : Fin c → X.IdealSheafData), (∀ j x, x ∉ T → IsInvertibleAt (I j) x) →
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ X), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧ (a.support : Set X) ⊆ T ∧
      ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((I j).comap ρ)

def IsSncAtOfIsLocallySncUnionAt : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (E : X.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E → ∀ (m : ℕ)
    (D : Fin m → TopologicalSpace.Closeds X) (x : X), IsLocallySncUnionAt X (E.support : Set X) D x →
    IsSncAt E (fun i => Scheme.IdealSheafData.vanishingIdeal (D i)) x ∧
      IsSncAt ⊤ (fun i => Scheme.IdealSheafData.vanishingIdeal (D i)) x

def ExistsComponentsSncOfIsSncAt : Prop :=
  ∀ (W : Scheme.{u}) [IsNoetherian W] (E : W.IdealSheafData) (m : ℕ) (dd : Fin m → W.IdealSheafData), (∀ w, IsSncAt E dd w) →
    ∃ (q : ℕ) (V : Fin q → TopologicalSpace.Closeds W), (∀ j, IsIrreducible (V j : Set W)) ∧
      (⋃ j, (V j : Set W)) = E.support ∧
      ∀ w : W, IsStrictNormalCrossingsFamilyAt W (Fin.append V
        (fun i => ⟨closure (((dd i).support : Set W) \ (E.support : Set W)), isClosed_closure⟩)) w

def ExistsBlowupIsSncOverPowerSeries : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p], (frobenius κ p).Finite → ∀ (m : ℕ) (Y : Scheme.{u})
    [IsNoetherian Y] (f : Y ⟶ Spec (CommRingCat.of (PowerSeriesRing κ m))) [LocallyOfFiniteType f] (E : Y.IdealSheafData),
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E →
    (∀ i : Fin m, (Desingularization.Blowup.specIdealSheaf (Ideal.span {(MvPowerSeries.X i : PowerSeriesRing κ m)})).comap f ≤ E) →
    ∀ (c : ℕ) (dd : Fin c → Y.IdealSheafData), (∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (dd j)) →
    (∀ y, y ∉ E.support → IsSncAt E dd y) → ∀ V : Y.Opens, (∀ y ∈ V, IsSncAt E dd y ∧ IsSncAt ⊤ dd y) →
    ∃ (a : Y.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ Y), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧ (a.support : Set Y) ⊆ E.support ∧
      (∀ y ∈ V, IsInvertibleAt a y) ∧ ∀ w : W, ρ.base w ∈ E.support → IsSncAt (E.comap ρ) (comapFamily dd ρ) w

def ExistsLogResolutionOverPowerSeries : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p], (frobenius κ p).Finite → ∀ (m₀ : ℕ) (X : Scheme.{u})
    [IsNoetherian X] (f : X ⟶ Spec (CommRingCat.of (PowerSeriesRing κ m₀))) [LocallyOfFiniteType f], IsIntegral X →
    ∀ (E : X.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E →
    (∀ i : Fin m₀, (Desingularization.Blowup.specIdealSheaf (Ideal.span {(MvPowerSeries.X i : PowerSeriesRing κ m₀)})).comap f ≤ E) →
    ∀ (m : ℕ) (D : Fin m → TopologicalSpace.Closeds X), (∀ i, closure ((D i : Set X) \ (E.support : Set X)) = D i) →
      (∀ x : X, x ∉ E.support → IsStrictNormalCrossingsFamilyAt X D x) →
    ∀ (V : X.Opens), (∀ x ∈ V, IsLocallySncUnionAt X (E.support : Set X) D x) →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (ν : W ⟶ X),
        (J.support : Set X) ⊆ E.support ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf ν J ∧ IsIso (ν ∣_ V) ∧ IsNormalCrossingsWithStrictTransforms ν (E.support : Set X) D

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
