import Mathlib
import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Curves.LocalToGlobal

def IsHenselization (C H : Type u) [CommRing C] [IsLocalRing C] [CommRing H] [Algebra C H] : Prop :=
  HenselianLocalRing H ∧ IsLocalHom (algebraMap C H) ∧
    ∀ (B : Type u) [CommRing B] [HenselianLocalRing B] [Algebra C B], IsLocalHom (algebraMap C B) →
      ∃! ψ : H →ₐ[C] B, IsLocalHom (ψ : H →+* B)

def HenselianLocalIndEtaleIsHenselization : Prop :=
  ∀ (C H : Type u) [CommRing C] [IsLocalRing C] [CommRing H] [HenselianLocalRing H] [Algebra C H]
    [IsLocalHom (algebraMap C H)],
    Algebra.LocalIndEtale C H →
    Function.Bijective (IsLocalRing.ResidueField.map (algebraMap C H)) →
    IsHenselization C H

def EssEtaleOfUnramifiedRegularSameDim : Prop :=
  ∀ (C C' : Type u) [CommRing C] [CommRing C'] [IsRegularLocalRing C] [IsRegularLocalRing C']
    [Algebra C C'] [IsLocalHom (algebraMap C C')] [Algebra.EssFiniteType C C'],
    ringKrullDim C = ringKrullDim C' →
    (IsLocalRing.maximalIdeal C).map (algebraMap C C') = IsLocalRing.maximalIdeal C' →
    Module.Finite (IsLocalRing.ResidueField C) (IsLocalRing.ResidueField C') →
    Algebra.IsSeparable (IsLocalRing.ResidueField C) (IsLocalRing.ResidueField C') →
    Algebra.EssentiallyEtale C C'

def HenselizationOfNormalIsNormal : Prop :=
  ∀ (C H : Type u) [CommRing C] [IsLocalRing C] [IsDomain C] [IsIntegrallyClosed C] [CommRing H]
    [Algebra C H],
    IsHenselization C H →
    IsDomain H ∧ IsIntegrallyClosed H ∧ Algebra.IsAlgebraic C H ∧ Function.Injective (algebraMap C H)

end Foliation.Curves.LocalToGlobal
