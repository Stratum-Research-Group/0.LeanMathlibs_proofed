import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ClosedSubvarietyEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryParametersVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def powDivisibleLocus (M : ℕ) (π nn : IdealSheaf k K) (W X : PointSpace k K) : PointSpace k K :=
  {R | R ∈ W ∧ pullback X (idealPow π M) R ⊆ pullback X nn R}
end

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def HasStructureNearOfNormalizedBlowupSnc : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (KY : Type u) [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] (FN : EquivariantBoundaryVariety Λ KY 0),
    (∀ R ∈ normalizedBlowup FN.X FN.π, IsStrictNormalCrossingsPrincipal (pullback FN.X FN.π) R) → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.HasStructureNearEveryPoint FN

def ExistsAdmissibleIdealSncAndPrincipal : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (KY : Type u) [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] (FY : EquivariantBoundaryVariety Λ KY 0) (FN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BoundaryContainsParametersVariety Λ KY 0 p t), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsQuasiProjective FY.X →
    FN.X = FY.X → (∀ R ∈ FY.X, FN.π R ⊆ FY.π R) → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.HasStructureNearEveryPoint FN.toEquivariantBoundaryVariety → ∀ M : ℕ, 0 < M →
    ∃ J₂ : IdealSheaf Λ KY, FN.IsAdmissibleIdeal FN.X J₂ ∧ ∀ R ∈ normalizedBlowup FY.X J₂, IsStrictNormalCrossingsPrincipal (pullback FY.X FN.π) R ∧
      IsPrincipalAt (pullback FY.X FY.π) R ∧ IsPrincipalAt (pullback FY.X (idealAdd (idealPow FY.π M) FN.π)) R

def PowDivisibleLocusIsOpenAndSnc : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (KY : Type u) [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] (FY FN : EquivariantBoundaryVariety Λ KY 0),
    FN.X = FY.X → (∀ R ∈ FY.X, FN.π R ⊆ FY.π R) → ∀ (M : ℕ) (J₂ : IdealSheaf Λ KY), 0 < M → FN.IsAdmissibleIdeal FN.X J₂ →
    (∀ R ∈ normalizedBlowup FY.X J₂, IsStrictNormalCrossingsPrincipal (pullback FY.X FN.π) R ∧ IsPrincipalAt (pullback FY.X FY.π) R) →
    IsOpenSubspace (powDivisibleLocus M FY.π FN.π (normalizedBlowup FY.X J₂) FY.X) (normalizedBlowup FY.X J₂) ∧
      ∀ R ∈ powDivisibleLocus M FY.π FN.π (normalizedBlowup FY.X J₂) FY.X, IsStrictNormalCrossingsPrincipal (pullback FY.X FY.π) R

def IsAdmissibleAddPowAndContainsPowDivisibleLocus : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (KY : Type u) [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] (FY FN : EquivariantBoundaryVariety Λ KY 0),
    FN.X = FY.X → (∀ R ∈ FY.X, FN.π R ⊆ FY.π R) → ∀ (M a : ℕ) (J₂ : IdealSheaf Λ KY), 0 < M → 0 < a →
    FN.IsAdmissibleIdeal FN.X J₂ → (∀ R ∈ FY.X, idealPow FN.π a R ⊆ J₂ R) →
    FY.IsAdmissibleIdeal FY.X (idealAdd J₂ (idealPow FY.π (M * a))) ∧
      powDivisibleLocus M FY.π FN.π (normalizedBlowup FY.X J₂) FY.X ⊆ normalizedBlowup FY.X (idealAdd J₂ (idealPow FY.π (M * a)))

def ExistsOpenNormPowLtIdealNorm : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (KY : Type u) [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] (FY FN : EquivariantBoundaryVariety Λ KY 0),
    FN.X = FY.X → (∀ R ∈ FY.X, FN.π R ⊆ FY.π R) →
    ∀ w ∈ FY.normSphere, 0 < idealNorm FY.X FN.π w → ∃ M : ℕ, 0 < M ∧ ∃ U : Set (LocalSeminorm Λ KY), @IsOpen _ FY.topology U ∧ w ∈ U ∧
      ∀ w' ∈ U ∩ FY.normSphere, idealNorm FY.X (idealPow FY.π M) w' < idealNorm FY.X FN.π w'

def IsCentredInPowDivisibleLocusOfNormLt : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (KY : Type u) [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] (FY FN : EquivariantBoundaryVariety Λ KY 0),
    FN.X = FY.X → (∀ R ∈ FY.X, FN.π R ⊆ FY.π R) → ∀ (M : ℕ) (J₂ : IdealSheaf Λ KY), 0 < M → FN.IsAdmissibleIdeal FN.X J₂ →
    (∀ R ∈ normalizedBlowup FY.X J₂, IsPrincipalAt (pullback FY.X FN.π) R ∧ IsPrincipalAt (pullback FY.X (idealAdd (idealPow FY.π M) FN.π)) R) →
    ∀ w ∈ FY.tube FY.X, idealNorm FY.X (idealPow FY.π M) w < idealNorm FY.X FN.π w →
      ∃ R ∈ powDivisibleLocus M FY.π FN.π (normalizedBlowup FY.X J₂) FY.X, w.IsCentredAt R

def HasStructureNearPointsWithIdealNormPos : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (KY : Type u) [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] (FY : EquivariantBoundaryVariety Λ KY 0) (FN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BoundaryContainsParametersVariety Λ KY 0 p t), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsQuasiProjective FY.X →
    FY.p = p → FN.X = FY.X → (∀ R ∈ FY.X, FN.π R ⊆ FY.π R) → (∀ R ∈ normalizedBlowup FY.X FN.π, IsStrictNormalCrossingsPrincipal (pullback FY.X FN.π) R) →
    ∀ w ∈ FY.normSphere, 0 < idealNorm FY.X FN.π w → ∃ σ : SncModelStructure FY, σ.TubeIsNhd {w}

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus
