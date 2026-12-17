import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.UnitRatioOfChartMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.FaithfulZeroSectionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ValuationLiftHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ZeroSectionChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.isRegularLocalRing_atPrime_comap_zeroSectionAway (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionRegularOfChartRegular.{u}) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartEquationNeZeroAndQuotientRegular Λ p κ red s t φ)
    {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K'] [IsScalarTower Λ K K']
    {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t} {N : ℕ} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
    (hStd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.StandingHypotheses p F₀ X' V Vp N) {R : Subalgebra Λ K'} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R)
    (hb : (1 : K') ∉ pullback X'.F.X X'.F.π R) {S₁ : Type u} [CommRing S₁] (G₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p D.B N S₁) (g₀ : S₁)
    (hg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial G₀ g₀ = 1) (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime (u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg))) := by
  have h2 := hC hW K K' F₀ N X' V O Vp hStd R D hb
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.isRegularLocalRing_atPrime_away_of_comap _ _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.comap_zeroSectionQuotient_eq_comap_comap_zeroSectionAway D G₀ g₀ hg u) (hR p D.c.C D.cB.C D.B N G₀ h2.1 h2.2 u)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.liftIsFractionAtZeroSectionOfFaithful_of_liftMemValuation (hV : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftMemValuationAndCoordinateValuationEqOfFaithful Λ p κ red s t φ) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionRegularOfChartRegular.{u}) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartEquationNeZeroAndQuotientRegular Λ p κ red s t φ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftIsFractionAtZeroSectionOfFaithful Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hN hBase hAC hSF hStd hDEN R D hb S₁ _ G₀ g₀ hg hdom T hψ hv h hh u _
  have := hdom
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.exists_lift_eq_fraction_of_mem_subalgebra D G₀ g₀ hg T
    (hV hW K K' F₀ N X' V O Vp hN hBase hAC hSF hStd hDEN R D hb S₁ G₀ g₀ hg T hψ hv)
    (fun u _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.isRegularLocalRing_atPrime_comap_zeroSectionAway Λ p κ red s t φ hW hR hC hStd D hb G₀ g₀ hg u) h hh u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.liftCoordinateIsUnitRatioOfFaithful_of_liftMemValuation (hV : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftMemValuationAndCoordinateValuationEqOfFaithful Λ p κ red s t φ) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionRegularOfChartRegular.{u}) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartEquationNeZeroAndQuotientRegular Λ p κ red s t φ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftCoordinateIsUnitRatioAtZeroSectionOfFaithful Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hN hBase hAC hSF hStd hDEN R D hb S₁ _ G₀ g₀ hg _ T hψ hv i hi
  have := hW.noeth
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.chartMap_coord_ne_zero_and_exists_unit_ratio D G₀ g₀ hg T hψ hv
    (hV hW K K' F₀ N X' V O Vp hN hBase hAC hSF hStd hDEN R D hb S₁ G₀ g₀ hg T hψ hv)
    (fun u _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.isRegularLocalRing_atPrime_comap_zeroSectionAway Λ p κ red s t φ hW hR hC hStd D hb G₀ g₀ hg u) i hi

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
