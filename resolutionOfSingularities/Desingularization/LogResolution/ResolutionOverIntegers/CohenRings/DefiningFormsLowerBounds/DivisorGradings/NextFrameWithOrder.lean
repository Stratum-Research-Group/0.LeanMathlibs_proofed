import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
universe u

section
variable {Λ : Type u} [CommRing Λ]

def OrderHypothesisBelowOne (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] {m : ℕ} (t : Fin m → Λ) {j : ℕ}
    (H : BundledBoundaryVariety Λ p t j) (fI : IdealSheaf Λ H.K) (M' : ℕ) (wH : LocalSeminorm Λ H.K) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderHypotheses p κ t H fI M' wH ∧ idealNorm H.F.X H.F.π wH < 1

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsNextFrameWithOrder : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (j : ℕ) (H : BundledBoundaryVariety.{u} Λ p t j) (N r₀ M' : ℕ),
  Algebra.trdeg Λ H.K = N → 4 * (N + m + e + 2) + 1 ≤ r₀ → Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections H.F) →
  (∀ R ∈ H.F.X, IsStrictNormalCrossingsPrincipal (pullback H.F.X H.F.π) R) →
  ∀ fI : IdealSheaf Λ H.K, IsCoherentIdeal H.F.X fI → H.F.G.IsHomogeneousIdeal H.F.X fI → (∀ R ∈ H.F.X, ∃ g, g ≠ 0 ∧ fI R = spanIn R {g}) →
  ∀ CW : Set (LocalSeminorm Λ H.K), (∀ wH ∈ CW, OrderHypothesisBelowOne p κ t H fI M' wH) →
  ∃ (Hp : BundledBoundaryVariety.{u} Λ p t (j + 1)) (_ : Algebra H.K Hp.K) (_ : IsScalarTower Λ H.K Hp.K) (Tp : Hp.K),
    IsRadiusTorsorFrame H.F H.F.X H.F.π unitIdeal r₀ Tp Hp.F ∧ RadiusTorsorHypotheses H.F H.F.X H.F.π unitIdeal ∧
    ∃ JJ : IdealSheaf Λ Hp.K, Hp.F.IsAdmissibleIdeal Hp.F.X JJ ∧ (∀ x ∈ normalizedBlowup Hp.F.X JJ, IsStrictNormalCrossingsPrincipal (pullback Hp.F.X Hp.F.π) x) ∧
      ∀ wH ∈ CW, ∀ wHp : LocalSeminorm Λ Hp.K, wHp.R ∈ Hp.F.X → wHp.RestrictsTo wH →
        wHp.v Tp ^ r₀ = idealNorm H.F.X H.F.π wH → IsMonomialTimesVanishingParameter Hp (normalizedBlowup Hp.F.X JJ) (pullToExtension H.F.X fI) wHp

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
