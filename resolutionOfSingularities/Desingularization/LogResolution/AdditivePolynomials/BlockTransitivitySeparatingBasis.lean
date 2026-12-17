import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.UniformizationStates.OrthoPBasis
import Desingularization.LogResolution.AdditivePolynomials.SeparatingPBasis
import Desingularization.LogResolution.AdditivePolynomials.BlockTransitivity
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity

theorem isometriesTransitiveOnBlocksOfSeparatingBasis {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hV : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hH : FiberSystems.FiberSystemHomogeneous k) (hT : TangentModelsDifferByTriangularAut k p) (hP : IsometriesPermuteFibersOfSeparatingBasis k p) : IsometriesTransitiveOnBlocksOfSeparatingBasis k p := by
  intro K P _ _ _ _ _ v G η hvff hth hv hsm n t j hj S hBig ht
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨x, hx, hxb⟩ := Desingularization.LogResolution.AnalyticFrames.FrobeniusPBasis.exists_isPBasis_intermediateField_of_pow_mem (p := p) hj ht S.M S.a S.pow_mem
    (fun m => S.base_mem ⟨Fin.castLE hj m, m.2⟩)
  have hsmM : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (η.comp S.M.val)) :=
    ⟨(Cardinal.mk_le_mk_of_subset (by rintro _ ⟨y, rfl⟩; exact ⟨(y : K), rfl⟩)).trans_lt hsm.1,
      hsm.2⟩
  have hfib : FiberSystems.IsFiberSystem ⊥ x (η.comp S.M.val) S.Φ :=
    (hV S.M P n (η.comp S.M.val) S.Φ S.vc hsmM).1 x hx
  obtain ⟨hC, hpt⟩ := hH S.M P n ⊥ x (η.comp S.M.val) S.Φ hBig (relSeparable_bot_of_isSepBasis hx) hfib hsmM
  refine ⟨isometriesTransitiveOnBlocks_of_isometriesPermuteFibers hT hP v G η hvff hth hv hsm t hj S hBig ht, hasConstantNorm_jacobian_baseCoordinate S hj x hxb hC, hasBoundedCoeffs_baseCoordinate S hj,
    fun a ha => ?_⟩
  obtain ⟨g, τ, Ψa, hg, hgη, -⟩ := hpt a ha
  exact ⟨g, hg, fun h => hgη h⟩

end Desingularization.LogResolution.AnalyticFrames
