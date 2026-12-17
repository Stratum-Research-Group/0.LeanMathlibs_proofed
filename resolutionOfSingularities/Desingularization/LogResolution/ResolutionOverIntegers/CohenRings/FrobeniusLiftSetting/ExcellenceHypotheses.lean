import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CohenStructureHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.RegularParametersPBasis
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def FiniteTypeQuasiExcellent (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra Λ B] [Algebra.FiniteType Λ B], CohenStructureAndGRings.IsQuasiExcellentCommRing B

def FiniteNormalization (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (B : Type u) [CommRing B] [IsDomain B] [Algebra Λ B] [Algebra.FiniteType Λ B],
    Module.Finite B (integralClosure B (FractionRing B))

def NormalCompletion (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra Λ B] [Algebra.FiniteType Λ B] (P : Ideal B) [P.IsPrime],
    IsDomain (Localization.AtPrime P) → IsIntegrallyClosed (Localization.AtPrime P) →
      IsDomain (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) ∧ IsIntegrallyClosed (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))

def ReducedCompletion (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra Λ B] [Algebra.FiniteType Λ B] (P : Ideal B) [P.IsPrime],
    IsReduced (Localization.AtPrime P) → IsReduced (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))

abbrev RegularLocusOpen (Λ : Type u) [CommRing Λ] : Prop := CohenStructureAndGRings.HasOpenRegularLocusOfFiniteType Λ

def KunzQuasiExcellence (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [CharP R p], (frobenius R p).Finite → CohenStructureAndGRings.IsQuasiExcellentCommRing R

def PBasisOfRegularLocalRing (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (κ R : Type u) [Field κ] [CharP κ p] [CommRing R] [Algebra κ R] [IsLocalRing R] [CharP R p]
    [CharP (ResidueField R) p] (d c : ℕ) (u : Fin d → R) (W : Fin c → R),
    RegularParametersPBasis.RegularParametersAndResiduePBasis p κ R d c u W → IsPBasisOfRing p (Fin.append u W)

def PBasisSpreadsOut (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (A : Type u) [CommRing A] [CharP A p] [IsNoetherianRing A] (P : Ideal A) [P.IsPrime] (D : ℕ) (t : Fin D → A),
    (frobenius A p).Finite → IsPBasisOfRing p (fun i => algebraMap A (Localization.AtPrime P) (t i)) →
    ∃ g ∉ P, IsPBasisOfRing p (fun i => algebraMap A (Localization.Away g) (t i))

def KunzRegularity (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [CharP R p] (d : ℕ) (t : Fin d → R), IsPBasisOfRing p t →
    ∀ (P : Ideal R) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P)

def FlatPAdicLiftExists (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R : Type u) [CommRing R] [CharP R p] (d : ℕ) (t : Fin d → R), IsPBasisOfRing p t →
    ∃ (S : Type u) (_ : CommRing S), IsSMulRegular S (p : S) ∧ IsAdicComplete (Ideal.span {(p : S)}) S ∧
      Nonempty (S ⧸ Ideal.span {(p : S)} ≃+* R)

def PuncturedSpectrumJacobson : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (P : Ideal A), P.IsPrime → P ≠ maximalIdeal A →
    P = sInf {Q : Ideal A | Q.IsPrime ∧ P ≤ Q ∧ Q ≠ maximalIdeal A ∧
      ∀ Q' : Ideal A, Q'.IsPrime → Q ≤ Q' → Q' = Q ∨ Q' = maximalIdeal A}

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
