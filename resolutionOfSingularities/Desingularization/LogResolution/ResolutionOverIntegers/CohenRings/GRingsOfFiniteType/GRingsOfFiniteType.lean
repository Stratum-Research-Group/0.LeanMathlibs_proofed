import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

def HasFrobeniusFiniteResidueFields (A : Type u) [CommRing A] : Prop :=
  ∀ (P : Ideal A) [P.IsPrime] (p : ℕ) [Fact p.Prime] [CharP P.ResidueField p], IsFrobeniusFinite p P.ResidueField

def FiniteTypeIsGRingOfFrobeniusFinite : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B],
    IsNoetherianRing A → IsGRing A → HasFrobeniusFiniteResidueFields A → IsGRing B

def FiniteTypeIsQuasiExcellentOfFrobeniusFinite : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B],
    IsQuasiExcellentCommRing A → HasFrobeniusFiniteResidueFields A → IsQuasiExcellentCommRing B

def IsRegularAlgOfLocalization : Prop :=
  ∀ (A R C : Type u) [CommRing A] [CommRing R] [CommRing C] [Algebra A R] [Algebra R C] [Algebra A C]
    [IsScalarTower A R C] (M : Submonoid A) [IsLocalization M R], IsRegularAlgebra R C → IsRegularAlgebra A C

def IsRegularAlgBaseChange : Prop :=
  ∀ (A R C : Type u) [CommRing A] [CommRing R] [CommRing C] [Algebra A R] [Algebra A C]
    [Algebra.EssFiniteType A R], IsRegularAlgebra A C → IsRegularAlgebra R (R ⊗[A] C)

def IsRegularAlgLocalizationTarget : Prop :=
  ∀ (R S S' : Type u) [CommRing R] [CommRing S] [CommRing S'] [Algebra R S] [Algebra S S'] [Algebra R S']
    [IsScalarTower R S S'] (M : Submonoid S) [IsLocalization M S'], IsRegularAlgebra R S → IsRegularAlgebra R S'

def IsRegularAlgComp : Prop :=
  ∀ (A B C : Type u) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] [IsNoetherianRing C], IsRegularAlgebra A B → IsRegularAlgebra B C → IsRegularAlgebra A C

def EssFiniteTypeOverCompleteIsGRingFrobeniusFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type u) [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    [CharP (ResidueField C) p], IsAdicComplete (maximalIdeal C) C → IsFrobeniusFinite p (ResidueField C) →
    ∀ (D : Type u) [CommRing D] [Algebra C D] [Algebra.EssFiniteType C D], IsGRing D

def FiniteTypeOverPowerSeriesIsGRingCharZero : Prop :=
  ∀ (κ : Type u) [Field κ] [CharZero κ] (m : ℕ) (D : Type u) [CommRing D] [Algebra (MvPowerSeries (Fin m) κ) D]
    [Algebra.FiniteType (MvPowerSeries (Fin m) κ) D], IsGRing D

def EssFiniteTypeOverCompleteIsGRingCharZero : Prop :=
  ∀ (C : Type u) [CommRing C] [IsLocalRing C] [IsNoetherianRing C] [CharZero (ResidueField C)],
    IsAdicComplete (maximalIdeal C) C →
    ∀ (D : Type u) [CommRing D] [Algebra C D] [Algebra.EssFiniteType C D], IsGRing D

def CompletionEquivCompletionTensorLocalization : Prop :=
  ∀ (A R : Type u) [CommRing A] [CommRing R] [IsLocalRing R] [Algebra A R] [IsNoetherianRing A]
    [Algebra.EssFiniteType A R] (P : Ideal A) [P.IsPrime],
    (maximalIdeal R).comap (algebraMap A R) = P →
    ∃ (Q' : Ideal (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))) (_ : Q'.IsPrime),
      Q'.comap (algebraMap R (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))) = maximalIdeal R ∧
      ∃ e : CohenStructureAndGRings.LocalCompletion R ≃+* CohenStructureAndGRings.LocalCompletion (Localization.AtPrime Q'),
        ∀ r : R, e (algebraMap R (CohenStructureAndGRings.LocalCompletion R) r) =
          algebraMap (Localization.AtPrime Q') (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime Q'))
            (algebraMap (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) (Localization.AtPrime Q')
              (algebraMap R (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) r))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange
