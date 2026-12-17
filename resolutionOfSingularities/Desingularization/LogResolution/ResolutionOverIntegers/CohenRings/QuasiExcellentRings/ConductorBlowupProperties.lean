import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

def NormalizationIsoNearRegularPoint : Prop :=
  ∀ (Y : Scheme.{u}) [IsNoetherian Y], IsReduced Y →
    ∀ (ι : Type u) [Finite ι] (X : ι → Scheme.{u}) (ν : ∀ i, X i ⟶ Y), (∀ i, IsFinite (ν i)) →
      IsNormalizationFamily ν → ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) →
        ∃ U : Y.Opens, y ∈ U ∧ IsIso ((Sigma.desc ν) ∣_ U)

def SigmaDescIsFinite : Prop :=
  ∀ (ι : Type u) [Finite ι] (Y : Scheme.{u}) (X : ι → Scheme.{u}) (ν : ∀ i, X i ⟶ Y),
    (∀ i, IsFinite (ν i)) → IsFinite (Sigma.desc ν)

def SigmaBlowupIsBlowup : Prop :=
  ∀ (ι : Type u) [Finite ι] (X W : ι → Scheme.{u}) (ρ : ∀ i, W i ⟶ X i)
    (MM : ∀ i, (X i).IdealSheafData), (∀ i, Desingularization.Blowup.IsBlowupAlongIdealSheaf (ρ i) (MM i)) →
    ∃ M : (∐ X).IdealSheafData, (∀ i, M.comap (Sigma.ι X i) = MM i) ∧
      Desingularization.Blowup.IsBlowupAlongIdealSheaf (Limits.Sigma.map ρ) M

def SigmaIsEffectiveCartierOfComap : Prop :=
  ∀ (ι : Type u) [Finite ι] (W : ι → Scheme.{u}) (E : (∐ W).IdealSheafData),
    (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (E.comap (Sigma.ι W i))) → Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E

def NormalizationStalkSurjectiveAtNormal : Prop :=
  ∀ (Y : Scheme.{u}) [IsNoetherian Y], IsReduced Y →
    ∀ (ι : Type u) [Finite ι] (X : ι → Scheme.{u}) (ν : ∀ i, X i ⟶ Y), (∀ i, IsFinite (ν i)) →
      IsNormalizationFamily ν → ∀ (U : Y.affineOpens) (y : Y) (hy : y ∈ U.1),
        IsDomain (Y.presheaf.stalk y) → IsIntegrallyClosed (Y.presheaf.stalk y) →
        ∀ b : Γ(∐ X, Sigma.desc ν ⁻¹ᵁ U.1), ∃ t ∉ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal, ∃ a : Γ(Y, U.1),
          ((Sigma.desc ν).app U.1).hom t * b = ((Sigma.desc ν).app U.1).hom a

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
