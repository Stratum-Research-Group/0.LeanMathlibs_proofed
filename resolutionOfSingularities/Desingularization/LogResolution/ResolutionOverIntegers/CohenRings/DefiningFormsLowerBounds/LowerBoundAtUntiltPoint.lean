import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsUnitJacobianMinor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UniformCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.EquivariantResolutionOfWindows
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (PointOverResidue formIdeal pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift (IsDualToCoordinates)
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def LowerBoundAtUntiltPoint : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ D : Fin (e + m) → Derivation ℤ Λ Λ, IsDualToCoordinates s t D →
  ∀ (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (c : ℕ) (fd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DefiningForms S c) (XT : BlowupTorsorTower S) (j : ℕ) (hj : j < c) (H : BundledBoundaryVariety.{u} Λ p t j)
    (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (C : Set (LocalSeminorm Λ S.K)), IsInductionLevel fd XT j H ym xm C →
  ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ 1 → ∀ (b : Fin (S.N + 1)) (a' : ℕ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.CokernelBoundNearBoundary Λ p s t ym b a' →
  ∀ w₀ ∈ C, IsCentredInChart S w₀ b → ExistsMinorValuationGtWithNormPLtPow φ D S fd b δ₀ w₀ →
  ∀ w' ∈ XT.lifts j w₀, ∀ wH : LocalSeminorm Λ H.K, wH.R ∈ H.F.X → PointOverResidue xm.η xm.ρ wH w' →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O), IsAdmissibleUntiltField Λ κ V →
  ∀ P : UntiltPoint V Λ H.K t, P.LiesOver wH →
    ∃ z : ym.η, (z : S.KY) = MvPolynomial.aeval S.s (fd.P ⟨j, hj⟩) / S.s b ^ fd.d ∧ ym.ρ z ≠ 0 ∧
      ∀ fI : IdealSheaf Λ H.K, (∀ R ∈ H.F.X, (∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s b ∧ ym.ρ y ∈ R) →
        fI R = spanIn R {ym.ρ z}) →
      BallGrowthGe H.F.π H.F.X fI P (Real.exp (-1) ^ (a' + 1) * δ₀)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.EquivariantResolutionOfWindows
