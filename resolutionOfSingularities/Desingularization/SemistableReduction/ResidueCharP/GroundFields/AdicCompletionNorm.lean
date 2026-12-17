import Mathlib
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.AdicCompletionValuedField
import Desingularization.SemistableReduction.ResidueCharP.GroundFields.DiscreteNormedCompletion
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
universe u
open WithZero WithZeroMulInt IsDedekindDomain Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.AdicCompletionValuedField

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

attribute [local instance] adicCompletionRankOne adicCompletionNontriviallyNormedField

lemma adicCompletion_norm_algebraMap_le_one (a : O) : ‖algebraMap (FractionRing O) (AdicCompletionFractionRing O) (algebraMap O (FractionRing O) a)‖ ≤ 1 := by
  rw [adicCompletion_norm_le_one_iff, algebraMap_fractionRing_adicCompletion, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact (maximalIdealHeightOneSpectrum O).valuation_le_one a

lemma adicCompletion_norm_algebraMap_lt_one_iff (a : O) : ‖algebraMap (FractionRing O) (AdicCompletionFractionRing O) (algebraMap O (FractionRing O) a)‖ < 1 ↔
    a ∈ IsLocalRing.maximalIdeal O := by
  rw [adicCompletion_norm_lt_one_iff, algebraMap_fractionRing_adicCompletion, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact (maximalIdealHeightOneSpectrum O).valuation_lt_one_iff_mem a

lemma exists_eq_of_adicCompletion_norm_le_one (f : FractionRing O) (hf : ‖algebraMap (FractionRing O) (AdicCompletionFractionRing O) f‖ ≤ 1) :
    ∃ a : O, algebraMap O (FractionRing O) a = f := by
  rw [adicCompletion_norm_le_one_iff, algebraMap_fractionRing_adicCompletion, HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hf
  exact HeightOneSpectrum.mem_integers_of_valuation_le_one (R := O) (K := FractionRing O) f
    (fun w => by rw [eq_maximalIdealHeightOneSpectrum O w]; exact hf)

lemma adicCompletion_norm_irreducible_eq_exp_neg_one {ϖ : O} (hϖ : Irreducible ϖ) :
    ‖algebraMap (FractionRing O) (AdicCompletionFractionRing O) (algebraMap O (FractionRing O) ϖ)‖ = Real.exp (-1) := by
  rw [algebraMap_fractionRing_adicCompletion, adicCompletion_norm_eq_valuation_toReal, valuation_algebraMap_irreducible_eq_exp_neg_one O hϖ, withZeroExp_toReal_eq_exp]
  norm_num

def discreteNormedCompletionOfDvr (ϖ : O) (hϖ : Irreducible ϖ) : DiscreteNormedCompletion (FractionRing O) where
  K := AdicCompletionFractionRing O
  instNontriviallyNormedFieldField := adicCompletionNontriviallyNormedField O
  um := instIsUltrametricDistAdicCompletion O
  cs := by exact inferInstance
  ι := algebraMap (FractionRing O) (AdicCompletionFractionRing O)
  t := algebraMap O (FractionRing O) ϖ
  h3 := by exact adicCompletion_norm_irreducible_eq_exp_neg_one O hϖ
  h5 := exists_adicCompletion_norm_eq_exp O

section
variable (ϖ : O) (hϖ : Irreducible ϖ)

theorem discreteNormedCompletionOfDvr_uniformizer : (discreteNormedCompletionOfDvr O ϖ hϖ).t = algebraMap O (FractionRing O) ϖ := rfl

theorem discreteNormedCompletionOfDvr_norm_le_one (a : O) : ‖(discreteNormedCompletionOfDvr O ϖ hϖ).ι (algebraMap O (FractionRing O) a)‖ ≤ 1 :=
  adicCompletion_norm_algebraMap_le_one O a

theorem discreteNormedCompletionOfDvr_norm_lt_one_iff (a : O) : ‖(discreteNormedCompletionOfDvr O ϖ hϖ).ι (algebraMap O (FractionRing O) a)‖ < 1 ↔
    a ∈ IsLocalRing.maximalIdeal O :=
  adicCompletion_norm_algebraMap_lt_one_iff O a

theorem exists_eq_of_discreteNormedCompletionOfDvr_norm_le_one (f : FractionRing O) (hf : ‖(discreteNormedCompletionOfDvr O ϖ hϖ).ι f‖ ≤ 1) :
    ∃ a : O, algebraMap O (FractionRing O) a = f :=
  exists_eq_of_adicCompletion_norm_le_one O f hf

end

end Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
