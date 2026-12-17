import Foliation.Curves.Local.BoundedCase.GoodChartDenseBlock
import Foliation.Curves.Local.BoundedCase.RequirementDescent

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def DenseCaseExists (K : IntermediateField k Ω) (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) :
    Prop :=
  IsStandardFramedSetup K F → RestrictsToNonzeroDerivation K D → IsNormalised F D → IsBoundedDerivation D →
  ∀ A : AdaptedTowerData F (continuousExtension D), IsAdaptedTower A → ∀ (n : ℕ) (z : Fin n → Ω), 0 < n →
    (∀ l, z l ∈ K) → (∀ l, ‖z l‖ ≤ 1) → AlgebraicIndependent (towerField F A.tower) z →
    (∀ a ∈ K, IsAlgebraic (IntermediateField.adjoin (towerField F A.tower) (Set.range z)) a) →
    ∃ (n' : ℕ) (z' : Fin n' → Ω), 0 < n' ∧ IsMaxThickTowerWithDenseBlock K F A.tower z' (A.tower.snoc z') ∧
      Nonempty (DenseCase K F D A.tower z')

variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem goodChartExists_of_normalised (hstd : IsStandardFramedSetup K F) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (hD : RestrictsToNonzeroDerivation K D)
    (hN : IsNormalised F D)

    (hD1 : ValueGroupAndRankBounds K F) (hB : TowerFieldsBasicFacts K F) (h4 : FiniteSetInBlockRingOfFine K F) (h5 : BlockRingHenselisationOverHenselianBase K F) (h7 : ChartRingsRegularHenselisation K F)
    (h14 : ChartDerivationsMonomialAndBounded K F) (h15 : MaxThickTowerDerivationStructure K F)

    (hL2 : PhiBaseFieldEqInfFrameCoeffs K F) (hD8 : AdaptedTowerExists K F) (hT : ExistsGoodChartOfAdaptedTower K F)

    (hD2 : IntegralTranscendenceBasisExists K F) (hD3 : MaxThickChartExists K F) (hD5 : CoeffValuationBoundExists K F) (hL1z : TopFieldEqOfNoDenseBlock K F) (hL7 : ContinuousExtensionOfBounded K F)
    (hL1 : ∀ S : NormalModule.DenseBlockData F, S.IsStandard → 0 < S.trdeg → S.IsInfiniteBreadthBlock)
    (hP1 : ∀ S : NormalModule.DenseBlockData F, S.IsStandard → ∀ C, S.UnboundedCaseGoodChartExists C)

    (hDC : DenseCaseExists K F D) :
    GoodChartExists K F D := by
  by_cases hbd : IsBoundedDerivation D
  · obtain ⟨A, hA⟩ := exists_isAdapted_of_isBoundedDerivation hstd hD hN hbd hL7 hL2 hD8
    obtain ⟨n, z, hzK, hzO, hzi, hzs⟩ := hD2 hstd A.tower A.isMaxThick A.elem_mem
    rcases Nat.eq_zero_or_pos n with hn | hn
    ·
      obtain ⟨Rf, hRf⟩ := hD3 hstd A.tower A.isMaxThick
      let S : NormalModule.DenseBlockData F := ⟨D, A.tower, n, z, Rf⟩
      have hS : S.IsStandard := ⟨hstd, hD.apply_mem, hD.exists_apply_ne_zero, A.isMaxThick, A.elem_mem, hzK, hzi, hzs, hRf⟩
      exact goodChartExists_of_top_eq_ka hstd hD hbd hL7 hT A hA (hL1z S hS hn)
    ·
      obtain ⟨n', z', hn', hTw, ⟨B⟩⟩ := hDC hstd hD hN hbd A hA n z hn hzK hzO hzi hzs
      exact goodChartExists_of_denseCase hstd (topRequirementReducesToFiniteSet hB h4 h5 h7) hn' hTw B
  · exact goodChartExists_of_not_isBoundedDerivation hstd D hD hbd hD1 h14 h15 hD2 hL1 hL1z hD3 hD5 hP1

end Foliation.Curves.Local.BoundedCase
