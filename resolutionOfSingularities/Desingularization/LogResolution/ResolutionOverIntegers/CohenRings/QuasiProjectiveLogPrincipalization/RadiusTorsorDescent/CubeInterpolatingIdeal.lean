import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

def RadiusExponentDominatesDimAddPDegree {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (p : ℕ) [Fact p.Prime] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)
    (c r₀ : ℕ) : Prop :=
  ∀ W, F.IsBlowupModel W → ∀ R ∈ W, (1 : K) ∉ pullback F.X F.π R → ∀ δ : ℕ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R δ → 4 * (δ + c) + 1 ≤ r₀

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K} (T : CubeTower B.F)

def CubeInterpolatingIdealExists (i : ℕ) : Prop :=
  ∀ (r₀ : ℕ) (s₁ s' Jc : IdealSheaf Λ (T.Kf (i+1))) (Vt V' : PointSpace Λ (T.Kf (i+1))) (K₀ N₀ : Set (LocalSeminorm Λ (T.Kf (i+1)))),
    0 < r₀ → RadiusExponentDominatesDimAddPDegree p (T.X' (i+1)).F 2 r₀ →
    IsStableOnCube V t B T (i+1) s₁ → IsStableOnCube V t B T (i+1) s' →
    IsOpenSubspace Vt (normalizedBlowup (T.X' (i+1)).F.X s₁) → StablePrincipalization.IsChainDomain V t (some B.N) (T.X' (i+1)) Vt →
    IsOpenSubspace V' (normalizedBlowup (T.X' (i+1)).F.X s') → StablePrincipalization.IsChainDomain V t (some B.N) (T.X' (i+1)) V' → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver V' Vt →
    (∀ R ∈ V', IsPrincipalAt (pullback (T.X' (i+1)).F.X s₁) R) →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal (T.X' (i+1)).F V' Jc →
    (∀ P ∈ boundaryPoints (Vp := V) (t := t) (T.X' (i+1)).F V',
      StablePrincipalization.IsJacobianNormAt V t (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) Vt V' P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V' Jc P)) →
    @IsCompact _ (T.X' (i+1)).F.topology K₀ → @IsOpen _ (T.X' (i+1)).F.topology N₀ → K₀ ⊆ N₀ →
    N₀ ∩ (T.X' (i+1)).F.normSphere ⊆ (T.X' (i+1)).F.tube V' →
    (∀ w ∈ N₀ ∩ (T.X' (i+1)).F.normSphere, Real.exp (-1) < idealNorm V' Jc w ^ (2 * r₀)) →
    ∃ XX : IdealSheaf Λ (T.Kf (i+2)), IsStableOnCube V t B T (i+2) XX ∧
      ∃ N : Set (LocalSeminorm Λ (T.Kf (i+1))), @IsOpen _ (T.X' (i+1)).F.topology N ∧ K₀ ⊆ N ∧
      ∀ u ∈ (T.X' (i+2)).F.normSphere, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf (i+1)) u ∈ N →
        Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+2)).F XX (pullToExtension (T.X' (i+1)).F.X s₁) u ∧
        (Real.log (idealNorm (T.X' (i+2)).F.X (cubeVariableIdeal T (i+1)) u) < -7/8 →
          Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+2)).F XX (pullToExtension (T.X' (i+1)).F.X s') u ∧
          Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+2)).F (pullToExtension (T.X' (i+1)).F.X s') XX u) ∧
        (-1/8 < Real.log (idealNorm (T.X' (i+2)).F.X (cubeVariableIdeal T (i+1)) u) →
          Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+2)).F XX (pullToExtension (T.X' (i+1)).F.X s₁) u ∧
          Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+2)).F (pullToExtension (T.X' (i+1)).F.X s₁) XX u)
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def CubeInterpolatingIdealExistsOnAllBases : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, CubeInterpolatingIdealExists V t T i
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
