import Mathlib
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.RatFuncCompleteValuedField
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField
universe u
open WithZero WithZeroMulInt
open scoped RatFunc

section
variable (kk : Type u) [Field kk]

def expOneNonneg : ℝ≥0 := ⟨Real.exp 1, (Real.exp_pos 1).le⟩

lemma one_lt_expOneNonneg : 1 < expOneNonneg := by
  rw [← NNReal.coe_lt_coe]
  exact Real.one_lt_exp_iff.mpr one_pos

lemma expOneNonneg_ne_zero : expOneNonneg ≠ 0 := ne_zero_of_lt one_lt_expOneNonneg

lemma coe_expOneNonneg_zpow (n : ℤ) : ((expOneNonneg ^ n : ℝ≥0) : ℝ) = Real.exp n := by
  rw [NNReal.coe_zpow]
  show Real.exp 1 ^ n = Real.exp n
  rw [← Real.rpow_intCast, Real.exp_one_rpow]

lemma withZeroExp_toReal_eq_exp (n : ℤ) : ((toNNReal expOneNonneg_ne_zero (WithZero.exp n) : ℝ≥0) : ℝ) = Real.exp n := by
  rw [toNNReal_neg_apply expOneNonneg_ne_zero (WithZero.exp_ne_zero), coe_expOneNonneg_zpow]
  rw [WithZero.log_exp]

def ratFuncAlgHomLaurentSeries : RatFunc kk →ₐ[kk] LaurentSeries kk :=
  { algebraMap (RatFunc kk) (LaurentSeries kk) with
    commutes' := fun c => by
      show algebraMap (RatFunc kk) (LaurentSeries kk) (algebraMap kk (RatFunc kk) c) = _
      rw [IsScalarTower.algebraMap_apply kk (Polynomial kk) (RatFunc kk),
        ← IsScalarTower.algebraMap_apply (Polynomial kk) (RatFunc kk) (LaurentSeries kk),
        LaurentSeries.algebraMap_apply]
      simp }

lemma laurentSeries_valuation_single_one : (Valued.v : Valuation (LaurentSeries kk) ℤᵐ⁰) (HahnSeries.single 1 1) = WithZero.exp (-1) := by
  simpa using LaurentSeries.valuation_single_zpow (K := kk) 1

@[instance_reducible]
def laurentSeriesRankOne : (Valued.v : Valuation (LaurentSeries kk) ℤᵐ⁰).RankOne where
  hom' := (toNNReal expOneNonneg_ne_zero).comp MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := (toNNReal_strictMono one_lt_expOneNonneg).comp MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := ⟨HahnSeries.single 1 1, by rw [laurentSeries_valuation_single_one]; exact WithZero.exp_ne_zero,
    by rw [laurentSeries_valuation_single_one]; decide⟩

attribute [local instance] laurentSeriesRankOne

@[instance_reducible]
def laurentSeriesNontriviallyNormedField : NontriviallyNormedField (LaurentSeries kk) := Valued.toNontriviallyNormedField (LaurentSeries kk) ℤᵐ⁰

attribute [local instance] laurentSeriesNontriviallyNormedField

instance instIsUltrametricDistLaurentSeries : IsUltrametricDist (LaurentSeries kk) := Valued.instIsUltrametricDist (LaurentSeries kk) ℤᵐ⁰

instance instCompleteSpaceLaurentSeries : CompleteSpace (LaurentSeries kk) := LaurentSeries.instLaurentSeriesComplete

end

end Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField
