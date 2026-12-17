import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ZeroSectionAwayFractions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ZeroSection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.DvrValuationOfNotIntegralOverIdeal
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompletionIdealRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.AdicLimitCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionFraction Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.isRegularLocalRing_atPrime_away_of_comap {O : Type u} [CommRing O] (g : O) (Q : Ideal (Localization.Away g)) [Q.IsPrime]
    (J : Ideal O) [J.IsPrime] (hJ : J = Q.comap (algebraMap O (Localization.Away g)))
    (hreg : IsRegularLocalRing (Localization.AtPrime J)) : IsRegularLocalRing (Localization.AtPrime Q) := by
  subst hJ
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers g) Q).toRingEquiv

section

variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {t : Fin mt → k} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N : ℕ} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
  {V : PointSpace k K'} {R : Subalgebra k K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.comap_zeroSectionQuotient_eq_comap_comap_zeroSectionAway (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) {S₁ : Type u} [CommRing S₁] (G₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p D.B N S₁) (g₀ : S₁)
    (hg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial G₀ g₀ = 1) (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) :
    u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionQuotient G₀) = (u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg)).comap (algebraMap _ _) := by
  rw [Ideal.comap_comap]
  congr 1
  apply Ideal.Quotient.ringHom_ext
  ext z
  simp only [RingHom.comp_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionQuotient_mk, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway_algebraMap_mk]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.chartPrime (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) : Ideal D.c.A :=
  u.comap D.c.fch.ι

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.instIsPrimeChartPrime
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime] :
    (chartPrime D u).IsPrime := Ideal.comap_isPrime _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.mem_nonUnitsIn_localizationAt_chartPrime_iff (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime]
    (a : D.c.A) : (a : K') ∈ nonUnitsIn (localizationAt D.c.A (chartPrime D u)) ↔ D.c.fch.ι a ∈ u := by
  have h := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_localizationAt_iff (p := chartPrime D u) inferInstance a
  exact ⟨fun hn => not_not.1 fun hb => hn.2 (h.2 hb),
    fun hy => ⟨Algebra.subset_adjoin (Or.inl a.2), fun hU => h.1 hU hy⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime
