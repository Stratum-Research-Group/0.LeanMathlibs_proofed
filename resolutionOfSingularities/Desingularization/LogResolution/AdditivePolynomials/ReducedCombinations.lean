import Desingularization.LogResolution.AdditivePolynomials.BaseCombination
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

lemma reduction_sub {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (hf1 : HasIntegralCoeffs f) (hg1 : HasIntegralCoeffs g) :
    reduction (f - g) = reduction f - reduction g := by
  ext I
  rw [MvPolynomial.coeff_sub, coeff_reduction (isRestricted_sub hf hg), coeff_reduction hf, coeff_reduction hg, map_sub,
    residue_sub (hf1 I) (hg1 I)]

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  {S : ExpansionData k P η M m} [CompleteSpace P] {A : Subfield P} (hA : S.IsSmallSubfield A)
include hA

lemma reduction_mul_expansion (ρ σ : S.BaseCombination) (hρ : ‖ρ.value‖ ≤ 1) (hσ : ‖σ.value‖ ≤ 1) :
    reduction (ρ.mul σ).expansion = reduction ρ.expansion * reduction σ.expansion := by
  have h := (ρ.mul σ).isRestricted_expansion
  rw [BaseCombination.mul_expansion] at h ⊢
  exact reduction_mul ρ.isRestricted_expansion σ.isRestricted_expansion (ρ.hasIntegralCoeffs_expansion hA hρ) (σ.hasIntegralCoeffs_expansion hA hσ) h

lemma reduction_sub_expansion (ρ σ : S.BaseCombination) (hρ : ‖ρ.value‖ ≤ 1) (hσ : ‖σ.value‖ ≤ 1) :
    reduction (ρ.sub σ).expansion = reduction ρ.expansion - reduction σ.expansion := by
  rw [BaseCombination.sub_expansion]
  exact reduction_sub ρ.isRestricted_expansion σ.isRestricted_expansion (ρ.hasIntegralCoeffs_expansion hA hρ) (σ.hasIntegralCoeffs_expansion hA hσ)

lemma reduction_linearCombination_expansion {d : ℕ} (x : Fin d → P) (hx : ∀ i, x i ∈ S.K') (hx1 : ∀ i, ‖x i‖ ≤ 1)
    (ρ : Fin d → S.BaseCombination) (hρ : ∀ i, ‖(ρ i).value‖ ≤ 1) :
    reduction (BaseCombination.linearCombination x hx ρ).expansion = ∑ i, MvPolynomial.C (residue (x i)) * reduction (ρ i).expansion := by
  rw [BaseCombination.linearCombination_expansion, reduction_sum _ _ (fun i _ => isRestricted_smul _ (ρ i).isRestricted_expansion)
    (fun i _ => hasIntegralCoeffs_smul (hx1 i) ((ρ i).hasIntegralCoeffs_expansion hA (hρ i)))]
  exact Finset.sum_congr rfl fun i _ => reduction_smul (hx1 i) (ρ i).isRestricted_expansion ((ρ i).hasIntegralCoeffs_expansion hA (hρ i))

def reducedUnitBallCombinations (S : ExpansionData k P η M m) : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :=
  {q | ∃ ρ : S.BaseCombination, ‖ρ.value‖ ≤ 1 ∧ reduction ρ.expansion = q}

omit hA in
lemma one_mem_reducedUnitBallCombinations : (1 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∈ reducedUnitBallCombinations S := by
  refine ⟨BaseCombination.one S, by rw [BaseCombination.one_value, norm_one], ?_⟩
  rw [BaseCombination.one_expansion, show (1 : MvPowerSeries (Fin m) P) = C 1 from rfl, reduction_C, residue_one, map_one]

lemma mul_mem_reducedUnitBallCombinations {a b : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ reducedUnitBallCombinations S) (hb : b ∈ reducedUnitBallCombinations S) : a * b ∈ reducedUnitBallCombinations S := by
  obtain ⟨ρ, hρ, rfl⟩ := ha
  obtain ⟨σ, hσ, rfl⟩ := hb
  refine ⟨ρ.mul σ, ?_, reduction_mul_expansion hA ρ σ hρ hσ⟩
  rw [BaseCombination.mul_value, norm_mul]
  nlinarith [norm_nonneg ρ.value, norm_nonneg σ.value]

lemma mul_mem_span_reducedUnitBallCombinations {a b : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedUnitBallCombinations S))
    (hb : b ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedUnitBallCombinations S)) : a * b ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedUnitBallCombinations S) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact mul_mem_reducedUnitBallCombinations hA hx hy

theorem mem_span_reducedUnitBallCombinations (q : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) : q ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedUnitBallCombinations S) := by
  set B := (Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedUnitBallCombinations S)).toSubalgebra (Submodule.subset_span one_mem_reducedUnitBallCombinations)
    fun a b ha hb => mul_mem_span_reducedUnitBallCombinations hA ha hb
  have hX : ∀ l, (MvPolynomial.X l : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∈ B := by
    intro l
    obtain ⟨r, h, F, q, hq, hXl⟩ := S.exists_X_eq_sum_smul_frameRow hA l
    show _ ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedUnitBallCombinations S)
    have hit : ∀ t, HasIntegralCoeffs (S.frameRow F.h' F.A t) := fun t =>
      (⟨F.D, F.A t, F.h', F.hA t⟩ : S.BaseCombination).hasIntegralCoeffs_expansion hA (F.orth.1 t)
    have hred : (MvPolynomial.X l : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) =
        ∑ t, MvPolynomial.C (residue (q t)) * reduction (S.frameRow F.h' F.A t) := by
      rw [← reduction_X (P := P), hXl]
      rw [reduction_sum _ _ (fun t _ => isRestricted_smul _ (S.isRestricted_frameRow _ _ t))
        (fun t _ => hasIntegralCoeffs_smul (hq t) (hit t))]
      exact Finset.sum_congr rfl fun t _ => reduction_smul (hq t) (S.isRestricted_frameRow _ _ t) (hit t)
    rw [hred]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨F.D, F.A t, F.h', F.hA t⟩, F.orth.1 t, rfl⟩)
  have hle : Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P)
      (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P))) ≤ B :=
    Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact hX l)
  rw [MvPolynomial.adjoin_range_X] at hle
  exact hle (Algebra.mem_top)

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion
