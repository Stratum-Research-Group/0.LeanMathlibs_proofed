import Mathlib
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.CompleteValuedFieldWithParameter
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.LaurentSeriesValuedField
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.AdicCompletionValuedField
universe u
open WithZero WithZeroMulInt IsDedekindDomain

section
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

def maximalIdealHeightOneSpectrum : HeightOneSpectrum O :=
  ⟨IsLocalRing.maximalIdeal O, (IsLocalRing.maximalIdeal.isMaximal O).isPrime,
    IsDiscreteValuationRing.not_a_field (R := O)⟩

abbrev AdicCompletionFractionRing := (maximalIdealHeightOneSpectrum O).adicCompletion (FractionRing O)

lemma eq_maximalIdealHeightOneSpectrum (w : HeightOneSpectrum O) : w = maximalIdealHeightOneSpectrum O :=
  HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal w.isMaximal)

lemma valuation_algebraMap_irreducible_eq_exp_neg_one {ϖ : O} (hϖ : Irreducible ϖ) :
    Valued.v ((algebraMap O (FractionRing O) ϖ : FractionRing O) : AdicCompletionFractionRing O) = WithZero.exp (-1) := by
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap]
  exact (maximalIdealHeightOneSpectrum O).intValuation_singleton hϖ.ne_zero
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ)

@[instance_reducible]
def adicCompletionRankOne : (Valued.v : Valuation (AdicCompletionFractionRing O) ℤᵐ⁰).RankOne where
  hom' := (toNNReal expOneNonneg_ne_zero).comp MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := (toNNReal_strictMono one_lt_expOneNonneg).comp MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    exact ⟨((algebraMap O (FractionRing O) ϖ : FractionRing O) : AdicCompletionFractionRing O),
      by rw [valuation_algebraMap_irreducible_eq_exp_neg_one O hϖ]; exact WithZero.exp_ne_zero, by rw [valuation_algebraMap_irreducible_eq_exp_neg_one O hϖ]; decide⟩

attribute [local instance] adicCompletionRankOne

@[instance_reducible]
def adicCompletionNontriviallyNormedField : NontriviallyNormedField (AdicCompletionFractionRing O) := Valued.toNontriviallyNormedField (AdicCompletionFractionRing O) ℤᵐ⁰

attribute [local instance] adicCompletionNontriviallyNormedField

lemma adicCompletion_norm_eq_valuation_toReal (f : AdicCompletionFractionRing O) :
    ‖f‖ = ((toNNReal expOneNonneg_ne_zero (Valued.v f) : ℝ≥0) : ℝ) := by
  show ((toNNReal expOneNonneg_ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict f)) : ℝ≥0) : ℝ) = _
  rw [Valuation.embedding_restrict]

instance instIsUltrametricDistAdicCompletion : IsUltrametricDist (AdicCompletionFractionRing O) := Valued.instIsUltrametricDist (AdicCompletionFractionRing O) ℤᵐ⁰

lemma adicCompletion_norm_le_one_iff (f : AdicCompletionFractionRing O) : ‖f‖ ≤ 1 ↔ Valued.v f ≤ 1 :=
  Valued.toNormedField.norm_le_one_iff (L := AdicCompletionFractionRing O) (Γ₀ := ℤᵐ⁰)

lemma adicCompletion_norm_lt_one_iff (f : AdicCompletionFractionRing O) : ‖f‖ < 1 ↔ Valued.v f < 1 :=
  Valued.toNormedField.norm_lt_one_iff (L := AdicCompletionFractionRing O) (Γ₀ := ℤᵐ⁰)

lemma exists_adicCompletion_norm_eq_exp (f : AdicCompletionFractionRing O) (hf : f ≠ 0) : ∃ n : ℤ, ‖f‖ = Real.exp n := by
  have h0 : Valued.v f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
  refine ⟨WithZero.log (Valued.v f), ?_⟩
  rw [adicCompletion_norm_eq_valuation_toReal, ← withZeroExp_toReal_eq_exp, WithZero.exp_log h0]

lemma algebraMap_fractionRing_adicCompletion (x : FractionRing O) : algebraMap (FractionRing O) (AdicCompletionFractionRing O) x = (x : AdicCompletionFractionRing O) := by
  simp [HeightOneSpectrum.algebraMap_adicCompletion]

variable {kk : Type u} [Field kk] [Algebra kk O]

def fractionRingAlgHomAdicCompletion : FractionRing O →ₐ[kk] AdicCompletionFractionRing O := IsScalarTower.toAlgHom kk (FractionRing O) (AdicCompletionFractionRing O)

lemma fractionRingAlgHomAdicCompletion_apply (x : FractionRing O) : fractionRingAlgHomAdicCompletion O (kk := kk) x = (x : AdicCompletionFractionRing O) := algebraMap_fractionRing_adicCompletion O x

lemma norm_fractionRingAlgHomAdicCompletion_le_one (a : O) : ‖fractionRingAlgHomAdicCompletion O (kk := kk) (algebraMap O (FractionRing O) a)‖ ≤ 1 := by
  rw [adicCompletion_norm_le_one_iff, fractionRingAlgHomAdicCompletion_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact (maximalIdealHeightOneSpectrum O).valuation_le_one a

lemma norm_fractionRingAlgHomAdicCompletion_lt_one_iff (a : O) : ‖fractionRingAlgHomAdicCompletion O (kk := kk) (algebraMap O (FractionRing O) a)‖ < 1 ↔
    a ∈ IsLocalRing.maximalIdeal O := by
  rw [adicCompletion_norm_lt_one_iff, fractionRingAlgHomAdicCompletion_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact (maximalIdealHeightOneSpectrum O).valuation_lt_one_iff_mem a

lemma exists_algebraMap_eq_of_norm_le_one (f : FractionRing O) (hf : ‖fractionRingAlgHomAdicCompletion O (kk := kk) f‖ ≤ 1) :
    ∃ a : O, algebraMap O (FractionRing O) a = f := by
  rw [adicCompletion_norm_le_one_iff, fractionRingAlgHomAdicCompletion_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hf
  have := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := O) (K := FractionRing O) f
    (fun w => by rw [eq_maximalIdealHeightOneSpectrum O w]; exact hf)
  exact this

lemma norm_fractionRingAlgHomAdicCompletion_irreducible {ϖ : O} (hϖ : Irreducible ϖ) :
    ‖fractionRingAlgHomAdicCompletion O (kk := kk) (algebraMap O (FractionRing O) ϖ)‖ = Real.exp (-1) := by
  rw [fractionRingAlgHomAdicCompletion_apply, adicCompletion_norm_eq_valuation_toReal, valuation_algebraMap_irreducible_eq_exp_neg_one O hϖ, withZeroExp_toReal_eq_exp]
  norm_num

lemma adicCompletion_norm_algebraMap_eq_one (c : kk) (hc : c ≠ 0) : ‖algebraMap kk (AdicCompletionFractionRing O) c‖ = 1 := by
  have hle : ∀ d : kk, ‖algebraMap kk (AdicCompletionFractionRing O) d‖ ≤ 1 := by
    intro d
    rw [← (fractionRingAlgHomAdicCompletion O (kk := kk)).commutes d, IsScalarTower.algebraMap_apply kk O (FractionRing O)]
    exact norm_fractionRingAlgHomAdicCompletion_le_one O _
  have hm : ‖algebraMap kk (AdicCompletionFractionRing O) c‖ * ‖algebraMap kk (AdicCompletionFractionRing O) c⁻¹‖ = 1 := by
    rw [← norm_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, norm_one]
  have h1 := hle c
  have h2 := hle c⁻¹
  have h3 := norm_nonneg (algebraMap kk (AdicCompletionFractionRing O) c)
  have h4 := norm_nonneg (algebraMap kk (AdicCompletionFractionRing O) c⁻¹)
  nlinarith

lemma exists_adicCompletion_norm_sub_algebraMap_lt_one (hsurj : Function.Surjective (algebraMap kk (IsLocalRing.ResidueField O)))
    (f : AdicCompletionFractionRing O) (hf : ‖f‖ ≤ 1) : ∃ c : kk, ‖f - algebraMap kk (AdicCompletionFractionRing O) c‖ < 1 := by
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp
    (HeightOneSpectrum.denseRange_algebraMap (K := FractionRing O) (maximalIdealHeightOneSpectrum O)) f 1 one_pos
  rw [dist_eq_norm] at hg
  have hg' : algebraMap (FractionRing O) (AdicCompletionFractionRing O) g = fractionRingAlgHomAdicCompletion O (kk := kk) g := rfl
  rw [hg'] at hg
  have hgn : ‖fractionRingAlgHomAdicCompletion O (kk := kk) g‖ ≤ 1 := by
    have e : fractionRingAlgHomAdicCompletion O (kk := kk) g = f + -(f - fractionRingAlgHomAdicCompletion O (kk := kk) g) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max f _).trans (max_le hf (by rw [norm_neg]; exact hg.le))
  obtain ⟨a, rfl⟩ := exists_algebraMap_eq_of_norm_le_one O g hgn
  obtain ⟨c, hc⟩ := hsurj (IsLocalRing.residue O a)
  refine ⟨c, ?_⟩
  have e1 : algebraMap kk (IsLocalRing.ResidueField O) c = IsLocalRing.residue O (algebraMap kk O c) := by
    rw [IsScalarTower.algebraMap_apply kk O (IsLocalRing.ResidueField O)]; rfl
  have hm : a - algebraMap kk O c ∈ IsLocalRing.maximalIdeal O := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← hc, e1, sub_self]
  have hk : algebraMap kk (AdicCompletionFractionRing O) c =
      fractionRingAlgHomAdicCompletion O (kk := kk) (algebraMap O (FractionRing O) (algebraMap kk O c)) := by
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
  have hlt := (norm_fractionRingAlgHomAdicCompletion_lt_one_iff O (kk := kk) (a - algebraMap kk O c)).mpr hm
  rw [map_sub, map_sub] at hlt
  have e2 : f - algebraMap kk (AdicCompletionFractionRing O) c =
      (f - fractionRingAlgHomAdicCompletion O (kk := kk) (algebraMap O _ a)) + (fractionRingAlgHomAdicCompletion O (kk := kk) (algebraMap O _ a) -
        fractionRingAlgHomAdicCompletion O (kk := kk) (algebraMap O (FractionRing O) (algebraMap kk O c))) := by
    rw [hk]; ring
  rw [e2]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hg hlt)

def adicCompletionValuedField (ϖ : O) (hϖ : Irreducible ϖ)
    (hsurj : Function.Surjective (algebraMap kk (IsLocalRing.ResidueField O))) :
    CompleteValuedFieldWithParameter kk (FractionRing O) where
  K := AdicCompletionFractionRing O
  instNontriviallyNormedField := adicCompletionNontriviallyNormedField O
  um := instIsUltrametricDistAdicCompletion O
  cs := by exact inferInstance
  instAlgebra := inferInstance
  ι := by exact fractionRingAlgHomAdicCompletion O
  t := algebraMap O (FractionRing O) ϖ
  h1 := adicCompletion_norm_algebraMap_eq_one O
  h2 := exists_adicCompletion_norm_sub_algebraMap_lt_one O hsurj
  h3 := by exact norm_fractionRingAlgHomAdicCompletion_irreducible O hϖ
  h5 := exists_adicCompletion_norm_eq_exp O

section
variable (ϖ : O) (hϖ : Irreducible ϖ)
  (hsurj : Function.Surjective (algebraMap kk (IsLocalRing.ResidueField O)))

theorem adicCompletionValuedField_parameter : (adicCompletionValuedField O ϖ hϖ hsurj).t = algebraMap O (FractionRing O) ϖ := rfl

theorem adicCompletionValuedField_norm_embedding_le_one (a : O) : ‖(adicCompletionValuedField O ϖ hϖ hsurj).ι (algebraMap O (FractionRing O) a)‖ ≤ 1 :=
  norm_fractionRingAlgHomAdicCompletion_le_one O a

theorem adicCompletionValuedField_norm_embedding_lt_one_iff (a : O) : ‖(adicCompletionValuedField O ϖ hϖ hsurj).ι (algebraMap O (FractionRing O) a)‖ < 1 ↔
    a ∈ IsLocalRing.maximalIdeal O :=
  norm_fractionRingAlgHomAdicCompletion_lt_one_iff O a

theorem adicCompletionValuedField_exists_algebraMap_eq (f : FractionRing O) (hf : ‖(adicCompletionValuedField O ϖ hϖ hsurj).ι f‖ ≤ 1) :
    ∃ a : O, algebraMap O (FractionRing O) a = f :=
  exists_algebraMap_eq_of_norm_le_one O f hf

end

end

end Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.AdicCompletionValuedField
