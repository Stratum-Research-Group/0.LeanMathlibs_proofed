import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K} (T : CubeTower B.F)

def InterpolatingStableIdealExists (i : ℕ) : Prop :=
  ∀ w ∈ (T.X' 0).F.normSphere, ∃ Ψ : IdealSheaf Λ (T.Kf 0), IsStableOnCube V t B T 0 Ψ ∧
    (∀ u ∈ (T.X' (i+1)).F.normSphere, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ) (StablePrincipalization.pullbackAlongTower T (i+1) Ψ) u) ∧
    ∀ (tI : IdealSheaf Λ (T.Kf (i+1))) (K₀ : Set (LocalSeminorm Λ (T.Kf (i+1)))), IsStableOnCube V t B T (i+1) tI →
      @IsCompact _ (T.X' (i+1)).F.topology K₀ → K₀ ⊆ (T.X' (i+1)).F.normSphere →
      (∀ u ∈ K₀, ∀ J, IsStableOnCube V t B T 0 J → idealNorm (T.X' 0).F.X J (StablePrincipalization.restrictToBase T (i+1) u) = idealNorm (T.X' 0).F.X J w) →
      (∃ N₀ : Set (LocalSeminorm Λ (T.Kf (i+1))), @IsOpen _ (T.X' (i+1)).F.topology N₀ ∧ K₀ ⊆ N₀ ∧
        ∀ u ∈ N₀ ∩ (T.X' (i+1)).F.normSphere, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F tI (StablePrincipalization.pullbackAlongTower T (i+1) Ψ) u) →
      ∃ al be : ℝ, -1 < al ∧ al < be ∧ be < 0 ∧ ∃ XX : IdealSheaf Λ (T.Kf (i+2)), IsStableOnCube V t B T (i+2) XX ∧
        ∃ N : Set (LocalSeminorm Λ (T.Kf (i+1))), @IsOpen _ (T.X' (i+1)).F.topology N ∧ K₀ ⊆ N ∧
        ∀ u ∈ (T.X' (i+2)).F.normSphere, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf (i+1)) u ∈ N →
          Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+2)).F XX (StablePrincipalization.pullbackAlongTower T (i+2) Ψ) u ∧
          (Real.log (idealNorm (T.X' (i+2)).F.X (cubeVariableIdeal T (i+1)) u) < al →
            Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+2)).F XX (pullToExtension (T.X' (i+1)).F.X tI) u ∧
            Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+2)).F (pullToExtension (T.X' (i+1)).F.X tI) XX u) ∧
          (be < Real.log (idealNorm (T.X' (i+2)).F.X (cubeVariableIdeal T (i+1)) u) →
            Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+2)).F XX (StablePrincipalization.pullbackAlongTower T (i+2) Ψ) u ∧
            Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+2)).F (StablePrincipalization.pullbackAlongTower T (i+2) Ψ) XX u)
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def InterpolatingStableIdealExistsAll : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, InterpolatingStableIdealExists V t T i
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
