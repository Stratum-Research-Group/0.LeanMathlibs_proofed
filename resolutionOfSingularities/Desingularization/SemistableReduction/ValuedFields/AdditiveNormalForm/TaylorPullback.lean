import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.PullbackProperties
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.ConstantCoefficient
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.GaussNormMul
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.GaussNormValuationSubring
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.EvaluationNorm
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.BaseFieldMembership
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
open Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CoefficientBound

theorem taylorPullback_of_prime {p : ℕ} [Fact p.Prime] : taylorPullback.{u} p := norm_taylor_le

theorem pullbackProperties_of_prime {p : ℕ} [Fact p.Prime] : PullbackProperties.{u} p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ _ _ σ _ _ z hz zb hl
    exact norm_le_of_coeff_le σ z hz zb hl
  · intro N _ _ _ K K1 n z h hK hN hsep
    exact norm_coeff_le_of_monomial N K K1 n z h hK hN hsep
  · intro N _ _ _ _ K'' Kc j e u s z hu hus hKc hz
    exact ⟨norm_constantCoeff_le N K'' Kc j e u s z hu hus hKc hz, gaussNorm_mul N K'' j e u s hu hus⟩
  · intro C M _ _ _ _ f σ _ _ z hf hz hsph himm
    exact norm_eval_le f z hf hz hsph himm

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
