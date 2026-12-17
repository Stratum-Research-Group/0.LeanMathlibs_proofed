import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K} (T : CubeTower B.F)

def BaseIsStrictNormalCrossings : Prop := ∀ R ∈ (T.X' 0).F.X, IsStrictNormalCrossingsPrincipal (StablePrincipalization.pulledBoundaryIdeal (T.X' 0)) R

def StableIdealNormConstantOnBall : Prop :=
  ∀ J : IdealSheaf Λ (T.Kf 0), IsStableOnCube V t B T 0 J → ∀ P ∈ boundaryPoints (Vp := V) (t := t) (T.X' 0).F (T.X' 0).F.X, ∀ Q,
    InBall (p := p) (π := StablePrincipalization.pulledBoundaryIdeal (T.X' 0)) (U := (T.X' 0).F.X) (AlgHom.id Λ (T.Kf 0)) P Q
      (untiltIdealNorm (T.X' 0).F.X (T.X' 0).F.π P ^ B.N).toNNReal true →
    untiltIdealNorm (T.X' 0).F.X J Q = untiltIdealNorm (T.X' 0).F.X J P

def ExistsAdmissibleIdealOfFunction : Prop :=
  ∀ (η : LocalSeminorm Λ (T.Kf 0)) (A : Subalgebra Λ (T.Kf 0)) (h : T.Kf 0), η ∈ (T.X' 0).F.tube (T.X' 0).F.X → η.R = ⊤ →
    idealNorm (T.X' 0).F.X (T.X' 0).F.π η < 1 → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ (T.X' 0).F.X →
    (∃ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, η.IsCentredAt R) → h ∈ A → h ≠ 0 → 0 < η.v h →
    ∃ J₀ : IdealSheaf Λ (T.Kf 0), (T.X' 0).F.IsAdmissibleIdeal (T.X' 0).F.X J₀ ∧
      ∀ R ∈ (T.X' 0).F.X, η.IsCentredAt R → h ∈ J₀ R ∧ ∀ f ∈ J₀ R, η.v f ≤ η.v h

def BaseDimFinite : Prop := ∃ n : ℕ, (Algebra.trdeg Λ (T.Kf 0) + 1 : Cardinal) = n

def DimAddPDegreeBounded : Prop :=
  ∃ n : ℕ, ∀ R ∈ (T.X' 0).F.X, (1 : T.Kf 0) ∉ StablePrincipalization.pulledBoundaryIdeal (T.X' 0) R → ∃ δ ≤ n, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R δ

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def SmallDefectInputsOnAllBases : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B →
      BaseIsStrictNormalCrossings T ∧ StableIdealNormConstantOnBall V t T ∧ ExistsAdmissibleIdealOfFunction T ∧ BaseDimFinite T ∧ DimAddPDegreeBounded (p := p) T
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
