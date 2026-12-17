import Foliation.Curves.Local.Uniformization.LocalUniformizationFromDescent
import Foliation.Curves.Local.BoundedCase.InputStatementProofs
import Foliation.Curves.Local.BoundedCase.GoodChartOfNormalisation
import Foliation.Curves.Local.NormalModule.InfiniteBreadthBlockStatementsHold
import Foliation.Curves.Local.NormalModule.DenseBlockBase
import Foliation.Curves.Local.ThickTowers.AdaptedChart
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.Algebra.UnramifiedOverNormalEtale
import Foliation.Algebra.InertiaFieldCriterion
import Foliation.Algebra.EssentiallyEtaleTrans
import Foliation.Curves.Local.BoundedCase.DenseCaseProofs

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations BoundedCase

theorem forallScaledGoodChartExists_of_denseCases
    (hDC : ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
      (K : IntermediateField k Ω) (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)),
      DenseCaseExists K F D) :
    ForallScaledGoodChartExists.{u} := by
  intro k Ω _ _ _ _ K F hstd D hD
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -, -, -, -, h4, h5, -, h7, -, -, -, -, -, -, -, -, -, h14,
    h15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hstd
  exact scaledGoodChartExists_of_inputs hstd D hD hD1 hB h4 h5 h7 h14 h15 (phiBaseFieldEqInfFrameCoeffs K F) (adaptedTowerExists K F)
    (ThickTowers.adaptedChart_exists K F) (integralTranscendenceBasisExists K F) (maxThickChartExists K F) (coeffValuationBoundExists K F)
    (topFieldEqOfNoDenseBlock K F) (continuousExtensionOfBounded K F)
    (fun S hS hc2 => S.isInfiniteBreadthBlock hS hc2)
    (fun S hS C hC hc2 => S.unboundedCaseGoodChartExists_of_isStandard hS (S.isInfiniteBreadthBlock hS hc2) C hC hc2)
    (hDC K F (normalise F D))

theorem localUniformizationAfterFiniteGaloisExtension_of_denseCases_of_essComp
    (hDC : ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
      (K : IntermediateField k Ω) (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)),
      DenseCaseExists K F D)
    (hComp : Algebra.EssentiallyEtaleTrans.{u}) : Statement.RankOne.LocalUniformizationAfterFiniteGaloisExtension.{u} :=
  localUniformizationAfterFiniteGaloisExtension_of_scaledGoodChart_unramified (forallScaledGoodChartExists_of_denseCases hDC) Algebra.unramifiedOverNormalIsEssentiallyEtale Algebra.unramifiedIffLeInertiaField hComp

theorem localUniformizationAfterFiniteGaloisExtension_of_denseCases
    (hDC : ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
      (K : IntermediateField k Ω) (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)),
      DenseCaseExists K F D) : Statement.RankOne.LocalUniformizationAfterFiniteGaloisExtension.{u} :=
  localUniformizationAfterFiniteGaloisExtension_of_denseCases_of_essComp hDC Algebra.essentiallyEtaleTrans

theorem forall_denseCaseExists : ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (K : IntermediateField k Ω) (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)),
    DenseCaseExists K F D :=
  fun K F D => denseCaseExists K F D

theorem localUniformizationAfterFiniteGaloisExtension : Statement.RankOne.LocalUniformizationAfterFiniteGaloisExtension.{u} :=
  localUniformizationAfterFiniteGaloisExtension_of_denseCases forall_denseCaseExists

end Foliation.Curves.Local.Uniformization
