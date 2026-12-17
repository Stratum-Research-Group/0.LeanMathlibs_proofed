import Desingularization.FunctorialResolution.LocalBlowupTower.FirstStageExistence
import Desingularization.FunctorialResolution.LocalBlowupTower.InvariantIdeal
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution

open Ingredients LocalBlowupTower

theorem locally_canonical_of_tower_hypotheses (hCS : BlowupTowerChartsGlue.{u}) (hPos : BlowupTowerLengthsPositive.{u}) (hCC : BlowupTowerIdealsInvariant.{u})
    (hF : NormalizedBlowupFactorization.{u}) (hKK : ResidualIdealOfIntegralDependence.{u}) (hCSt : ChartStalkLocalization.{u}) (hCL : IdealSheafLeOfCover.{u}) (hBC : NormalizedBlowupLocalBaseChange.{u})
    (hRN : NormalizationDescIsIsoOfBirational.{u}) (hCond : NormalizationPushPullPowMul.{u}) (hMul : NormalizedBlowupMulEffectiveCartier.{u}) (hEI : ExtendedIdealInvariant.{u})
    (hEC : IsEffectiveCartierOfStalkwisePrincipal.{u}) : LocallyCanonicalOfCanonicalChain.{u} := by
  unfold LocallyCanonicalOfCanonicalChain LocalCanonicalChainsExist AllRulesHaveInvariantLocalCenters
    HasInvariantLocalCenters
  intro hchain k _ _ p _ _ j R V ξ hξ
  obtain ⟨W, hW, a, w, haw, 𝔞, m, cc, mn, nnG, mJ, JG, hD⟩ := hchain k p j R V ξ hξ
  have hData : BlowupTowerData R W hW w 𝔞 m cc mn nnG mJ JG := hD
  obtain ⟨Nj, Z, ν, σ, K2, KK₀, n', c0, hFS⟩ :=
    exists_first_stage hCS hPos hCC hF hKK hCSt hCL hEC p R W hW w 𝔞 m cc mn nnG mJ JG hData
  obtain ⟨J, hJres, hJinv⟩ :=
    exists_invariant_ideal_of_first_stage hBC hRN hCond hMul hEI hEC p R W hW w hD.1 𝔞 hD.2.2.1
      Nj Z ν σ K2 KK₀ n' c0 hFS
  exact ⟨W, a, w, haw, J, hJres, hJinv⟩

end Desingularization.FunctorialResolution
