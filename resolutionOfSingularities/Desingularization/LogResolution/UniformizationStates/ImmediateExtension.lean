import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.UniformizationStates.MonomialExponentValuation
import Desingularization.LogResolution.UniformizationStates.TaylorStarData
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.SpectralValuation
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.AbhyankarInequality.RankTrdegRestrict
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

theorem existsAlgClosedIsometricEmbedding {k : Type u} [Field k] : ExistsAlgClosedIsometricEmbedding k := by
  intro K _ _ v
  classical
  by_cases hv : ∃ x, v x ≠ 0 ∧ v x ≠ 1
  · obtain ⟨Ω, _, _, w, ι, hι⟩ := Henselization.SpectralValuation.exists_isAlgClosed_extension_valuation v hv
    let _ : Algebra k Ω := (ι.comp (algebraMap k K)).toAlgebra
    exact ⟨Ω, inferInstance, inferInstance, inferInstance, w,
      { ι with commutes' := fun c => rfl }, hι⟩
  · push Not at hv
    refine ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance, 1,
      IsScalarTower.toAlgHom k K (AlgebraicClosure K), fun a => ?_⟩
    by_cases ha : a = 0
    · subst ha; simp
    · have h1 : v a = 1 := hv a ((Valuation.ne_zero_iff v).2 ha)
      rw [h1]
      refine Valuation.one_apply_of_ne_zero ?_
      simpa using ha

end Desingularization.LogResolution.AlgClosedValuedFields
