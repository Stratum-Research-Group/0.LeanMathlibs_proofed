import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GradedExpansionData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraReductionSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.LocalTranslationOfNaturalChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.AdditivityRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NaturalLiftPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NaturalLiftHasPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.AdditiveReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveSimilarity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NearIffReductionEq
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftAdditivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.InvolutionOfAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal

universe u

theorem existsGradedExpansionDataOfKerLe (k : Type u) [CommRing k] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ExistsGradedExpansionDataOfKerLe k := by
  intro K K' _ _ _ _ _ _ p _ κ _ _ red mt t F₀ N l X' V O _ _ _ Vp hHB hN hAC hSF R D hmono hxs hrig hc r'
  obtain ⟨τL, hnat, ht0, hfix, hfixu⟩ :=
    exists_localTranslation_fixesUnusedVars p D.c.n D.cB.n l r' D.c.S D.cB.S D.c.C D.cB.C D.B N D.S₁ D.G hN
  have hpt : MoveIsPointWithReduction Vp D.B N τL :=
    pointsOfNaturalLiftOfBaseInvariant Vp D.c.n D.cB.n l r' D.c.S D.cB.S hAC D.c.C D.cB.C D.B N D.S₁ D.G τL hN
      hnat hfix (hasPointLifts Vp D.c.C D.cB.C D.B N D.S₁ D.G)
  have hred : AdditivityOnReductions Vp τL :=
    additiveReductionOfMoveSimilarity Vp D.c.n D.cB.n l r' D.c.S D.cB.S hAC (nearIffReductionEq Vp _ _) (moveLiftAdditive Vp _ _)
      (moveRespectsSimilarity Vp _ _) (moveLiftExists Vp _ _) D.c.C D.cB.C D.B N τL hN hmono hfixu hrig hpt
  obtain ⟨_, _, _, _, _, hB⟩ := hHB
  have ek : IsSurjectiveReductionWithKernel p red t := ⟨hB.red_surj, hB.red_ker.trans hB.maxl⟩
  have hFT : (residueFieldToQuotient p ek hc).FiniteType := by
    have : Algebra.FiniteType k D.c.A := (Subalgebra.fg_iff_finiteType _).mp D.c.chart.1
    have h0 : ((reductionModPMonomial D.c).comp (algebraMap k D.c.A)).FiniteType :=
      RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ (ReductionSurjectivity.reduction_surjective D.c))
        (RingHom.finiteType_algebraMap.mpr inferInstance)
    have e : (residueFieldToQuotient p ek hc).comp red = (reductionModPMonomial D.c).comp (algebraMap k D.c.A) :=
      RingHom.liftOfSurjective_comp _ _ _
    rw [← e] at h0
    exact RingHom.FiniteType.of_comp_finiteType h0
  have hadd : AdditivityRing τL :=
    additivityRing_of_additivityOnReductions Vp hAC hSF D.c.C (residueFieldToQuotient p ek hc) hFT D.dom D.domx τL hred
  have hinv : ExistsNegInvolution τL := involutionOfAdditivity p D.c.n D.cB.n r' D.c.S D.c.C τL ht0 hadd
  exact ⟨{ toNaturalChartAtPoint := D, mono := hmono, xsR := hxs, τL := τL, isNat := hnat, t0 := ht0, expansion_fixes_base := hfix,
           fixu := hfixu, tinv := hinv, add := hadd, pt := hpt, rigid := hrig }, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
