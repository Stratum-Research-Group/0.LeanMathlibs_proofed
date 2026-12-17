import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GenericClosedMove
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormRestricted
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm.LaurentPowerSeries (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (n l : ℕ) : Type u :=
  (Fin l →₀ ℤ) →₀ MvPowerSeries (Fin n) (WittVector p O)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm.PolydiscPoint (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (n l : ℕ) : Type u :=
  (Fin n → O) × (MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) × (Fin l → Oˣ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm.laurentNormAt (V : PerfectCompleteValuation p O) {n l : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (F : LaurentPowerSeries p O n l) (q : PolydiscPoint p O n l) : ℝ≥0 :=
  untiltNorm V (q.2.1 (distinguishedPowerSeries π₀ h))
    (F.sum fun J g => q.2.1 g * ((∏ i, (Units.map (WittVector.teichmuller p) (q.2.2 i)) ^ (J i) :
      (WittVector p O)ˣ) : WittVector p O))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm.laurentGaussNorm (V : PerfectCompleteValuation p O) {n l : ℕ} (π₀ ρ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (F : LaurentPowerSeries p O n l) : ℝ≥0 :=
  F.support.sup fun J => gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ (F J))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm.LaurentGaussNormEqSupOpenPolydisc (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ ρ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (l : ℕ) (F : LaurentPowerSeries p O n l),
    V.v π₀ < 1 → ρ ≠ 0 → V.v ρ < 1 →
    IsLUB ((fun q => laurentNormAt V π₀ h F q) ''
        {q : PolydiscPoint p O n l | IsOpenUnitBallPoint V q.1 q.2.1 ∧ ballRadius V q.1 < V.v ρ ∧ ∀ i, V.v ((q.2.2 i : O) - 1) < 1})
      (laurentGaussNorm V π₀ ρ h F)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm.ExistsGenericPolydiscPointLaurent (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ ρ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (ι : Type u) (l : ℕ) (Fs : ι → LaurentPowerSeries p O n l),
    V.v π₀ < 1 → ρ ≠ 0 → V.v ρ < 1 → Cardinal.mk ι < Cardinal.mk (ResClasses V) →
    ∃ q : PolydiscPoint p O n l, IsOpenUnitBallPoint V q.1 q.2.1 ∧ ballRadius V q.1 ≤ V.v ρ ∧
      ∀ i, laurentNormAt V π₀ h (Fs i) q = laurentGaussNorm V π₀ ρ h (Fs i)
end

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm.ClosedMovesArePolydiscPoints [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X,
    ∃ (n : ℕ) (π₀ ρ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (F : K' → LaurentPowerSeries p O n l),
      V.v π₀ < 1 ∧ ρ ≠ 0 ∧ V.v ρ < 1 ∧
      (∀ Q, IsMove (some N) X' P Q false → ∃ q : PolydiscPoint p O n l, IsOpenUnitBallPoint V q.1 q.2.1 ∧ ballRadius V q.1 ≤ V.v ρ ∧
        ∀ f, IsRegularOnClosedMoves V N X' P f → Q.seminorm f = laurentNormAt V π₀ h (F f) q) ∧
      (∀ q : PolydiscPoint p O n l, IsOpenUnitBallPoint V q.1 q.2.1 → ballRadius V q.1 ≤ V.v ρ →
        (∀ f, IsRegularOnClosedMoves V N X' P f → f ≠ 0 → laurentNormAt V π₀ h (F f) q ≠ 0) →
        ∃ Q, IsMove (some N) X' P Q false ∧ Q.R = ⊤ ∧ ∀ f, IsRegularOnClosedMoves V N X' P f → Q.seminorm f = laurentNormAt V π₀ h (F f) q) ∧
      (∀ q : PolydiscPoint p O n l, IsOpenUnitBallPoint V q.1 q.2.1 → ballRadius V q.1 < V.v ρ → (∀ i, V.v ((q.2.2 i : O) - 1) < 1) →
        ∃ Q, IsMove (some N) X' P Q true ∧ ∀ f, IsRegularOnClosedMoves V N X' P f → Q.seminorm f = laurentNormAt V π₀ h (F f) q) ∧
      (∀ f, IsRegularOnClosedMoves V N X' P f → f ≠ 0 → laurentGaussNorm V π₀ ρ h (F f) ≠ 0)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
