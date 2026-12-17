import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ExistenceOfResolution.IntLocalizationAtPrime.BlowupHypotheses.BlowupHypotheses
import Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.DominatingValuationSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.SameGeometricCenter
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.EquivarianceOverIntLocalizations.EquivarianceAtPrime
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HypothesesOverIntLocalizations.ChartAndModelHypotheses
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.OpenMovesAndPolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.IntegerLocalization.IntLocalizationAtPrimeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.NormInvariance
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.NormInvariantUnderCentreMoves : Prop := (∃ M : Submonoid ℤ, IsLocalization M k) → ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V →
  ∀ (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N? : Option ℕ) (l : ℕ) (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'), F₀.p = p → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ N? →
  ∀ (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K') (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (R : Subalgebra k K'), X'.F.IsAdmissibleIdeal X'.F.X J → P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F X'.F.X →
    R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup X'.F.X J → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R → (∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q R) →
    ∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J Q = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J P

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.norm_invariant_under_all_centre_moves (hMP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.NormInvariantUnderCentreMoves k) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SameGeometricCentreOfOpenMove k) (hloc : ∃ M : Submonoid ℤ, IsLocalization M k)
    (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
    [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)] (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V)
    (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N? : Option ℕ) (l : ℕ) (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (hp : F₀.p = p) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ N?)
    (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K') (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (R : Subalgebra k K') (hJ : X'.F.IsAdmissibleIdeal X'.F.X J) (hP : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F X'.F.X)
    (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup X'.F.X J) (hcR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) (hall : ∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q R) :
    ∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HasSameGeometricCenter P Q R :=
  hC hloc K K' p O V hAC hCy F₀ N? l X' hp hb J P R hJ hP hR hcR
    (hMP hloc K K' p O V hAC hCy F₀ N? l X' hp hb J P R hJ hP hR hcR hall)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.moveCentre_localizationInt (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SameGeometricCentreOfOpenMove (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.sameGeometricCenterOfOpenMove_of_openMovesEqUnitBallPoints (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.openMovesEqUnitBallPoints_of_existsAmbientToricChartAwayAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HypothesesOverIntLocalizations.existsAmbientToricChartAwayAt_of_intLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) p ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.isLocalization_primeCompl p _⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.IntLocalizationAtPrime.unramifiedPerfectResidueAtPrimes_intLocalizationAtPrime p)))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HypothesesOverIntLocalizations.existsPosNormOfCenter_of_intLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) p ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.isLocalization_primeCompl p _⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.IntLocalizationAtPrime.unramifiedPerfectResidueAtPrimes_intLocalizationAtPrime p))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.NormInvariance
