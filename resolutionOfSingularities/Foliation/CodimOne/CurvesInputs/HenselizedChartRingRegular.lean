import Foliation.CodimOne.CurvesInputs.ChartRingLocalIndEtale
import Foliation.Curves.LocalToGlobal.IndEtaleRegularFact
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationImageHenselian
import Foliation.CodimOne.CurvesInputs.EssentiallyEtaleKappaPrimeLocalization
import Foliation.CodimOne.CurvesInputs.KappaPrimeChartLocalization
import Foliation.CodimOne.CurvesInputs.RegularLocalChartLocalization
import Foliation.CodimOne.CurvesInputs.ChartVariablesPolynomialAlgebra
import Foliation.CodimOne.CurvesInputs.LiftedRationalFunctionField
import Foliation.CodimOne.CurvesInputs.LiftedChartCoordinates
import Foliation.CodimOne.CurvesInputs.LiftedCenterConjugates
import Foliation.CodimOne.CurvesInputs.LiftedMonomialsInSetting
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.ParametersAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.ChartRingIsHenselization
import Foliation.CodimOne.CurvesInputs.AMIsHenselization
import Foliation.CodimOne.CurvesInputs.PolynomialsOverValuationRingNormal
import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
import Foliation.CodimOne.CurvesInputs.HenselizationLocalIndEtale

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Curves.LocalToGlobal.StrictHenselianSetting IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

theorem henselizedChartRing_isRegularLocalRing (hS : S.IsStandardRings) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : Curves.LocalToGlobal.RegularSystemOfParametersAlgebraicIndependent.{u})
    (hEx : Curves.LocalToGlobal.ExistsHenselizationOfNormalLocalDomain.{u}) (hIR : Curves.LocalToGlobal.RegularOfLocalIndEtaleOverRegular.{u}) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    ∃ _ : IsRegularLocalRing (S.chartScaledHenselization c M),
      Ideal.span {a : S.chartScaledHenselization c M | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
        ∃ i, (a : E) = S.scaledParam M i} = IsLocalRing.maximalIdeal (S.chartScaledHenselization c M) ∧
      ringKrullDim (S.chartScaledHenselization c M) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞) := by
  have hle := chartPolynomialLocalization_le_R hS h7 hc hM
  have hInd := R_localIndEtale_over_chartPolynomialLocalization hS hL1 h7 hReg hEx hc hM hle
  obtain ⟨-, -, hPreg, hPspan, hPdim⟩ := chartPolynomialLocalization_isRegularLocalDomain_of_isStdRg hS hL1 h7 hReg hc hM
  letI : Algebra (S.chartPolynomialLocalization c M) (S.chartScaledHenselization c M) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  obtain ⟨instH, -⟩ := (r_le_Oc_isHenselianLocalAt_of_isStdRg hS c hc hM).2.2
  haveI : IsLocalRing (S.chartScaledHenselization c M) := instH.toIsLocalRing
  obtain ⟨hRreg, hRdim⟩ := hIR (S.chartPolynomialLocalization c M) (S.chartScaledHenselization c M) hInd
  have hmap := Curves.Local.Uniformization.map_maximalIdeal_of_localIndEtale hInd
  refine ⟨hRreg, ?_, by rw [hRdim, hPdim]⟩
  rw [← hmap, ← hPspan, Ideal.map_span]
  congr 1
  ext a
  constructor
  · intro ha
    rcases ha with ⟨i, hi⟩ | ⟨p, hp⟩ | ⟨i, hi⟩
    · exact ⟨⟨_, chartVariables_mem_chartPolynomialLocalization_of_isStdRg hS h7 hc hM (.inl i)⟩, Or.inl ⟨i, rfl⟩, Subtype.ext hi.symm⟩
    · exact ⟨⟨_, chartVariables_mem_chartPolynomialLocalization_of_isStdRg hS h7 hc hM (.inr (.inl p))⟩, Or.inr (Or.inl ⟨p, rfl⟩),
        Subtype.ext hp.symm⟩
    · exact ⟨⟨_, chartVariables_mem_chartPolynomialLocalization_of_isStdRg hS h7 hc hM (.inr (.inr i))⟩, Or.inr (Or.inr ⟨i, rfl⟩),
        Subtype.ext hi.symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact hb

end Foliation.CodimOne.CurvesInputs
