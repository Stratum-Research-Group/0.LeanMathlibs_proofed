import Desingularization.SemistableReduction.LevelSubgroups.RestrictedExpansionData
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : RestrictedExpansionData k P η M m)

lemma isRestricted_sum_smul_expansion {r : ℕ} (c : Fin r → P) (h : Fin r → M) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ s, c s • S.ex (h s)) :=
  isRestricted_sum _ _ fun s _ => isRestricted_smul _ (S.restr _)

lemma isBounded_sum_smul_expansion {r : ℕ} (c : Fin r → P) (h : Fin r → M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • S.ex (h s)) :=
  isBounded_of_isRestricted (S.isRestricted_sum_smul_expansion c h)

lemma constantCoeff_sum_smul_expansion {r : ℕ} (c : Fin r → P) (h : Fin r → M) :
    constantCoeff (∑ s, c s • S.ex (h s)) = ∑ s, c s * η (h s) := by
  rw [map_sum]; simp [S.const]

lemma norm_sum_mul_le_supNorm_sum_smul_expansion {r : ℕ} (c : Fin r → P) (h : Fin r → M) :
    ‖∑ s, c s * η (h s)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • S.ex (h s)) := by
  have key := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (S.isBounded_sum_smul_expansion c h) 0
  rwa [coeff_zero_eq_constantCoeff_apply, S.constantCoeff_sum_smul_expansion] at key

variable [CompleteSpace P]

theorem supNorm_sum_smul_expansion_eq {A : Subfield P} (hK'A : S.K' ≤ A) (hexA : ∀ h I, coeff I (S.ex h) ∈ A)
    (hsmall : max #(residueSubfield A) ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ S.K')
    (h : Fin r → M) : Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • S.ex (h s)) = ‖∑ s, c s * η (h s)‖ := by
  refine le_antisymm ?_ (S.norm_sum_mul_le_supNorm_sum_smul_expansion c h)
  refine supNorm_le_of_bound_on_openPolydisc hsmall (fun ρ hρ0 _ => ?_) (S.isRestricted_sum_smul_expansion c h) (fun I => ?_) fun z hz => ?_
  · obtain ⟨x, hx, hxn⟩ := S.hval ρ hρ0.le
    exact ⟨x, hK'A hx, hxn⟩
  · rw [map_sum]
    exact A.sum_mem fun s _ => by
      rw [map_smul, smul_eq_mul]
      exact A.mul_mem (hK'A (hc s)) (hexA _ _)
  · rw [eval_sum_smul c (fun s => S.ex (h s)) (fun s => S.restr _) fun l => (hz l).le]
    exact S.norm_sum_mul_evalAt_expansion_le hz c hc h

theorem sum_smul_expansion_eq_zero_of_card_lt {A : Subfield P} (hK'A : S.K' ≤ A) (hexA : ∀ h I, coeff I (S.ex h) ∈ A)
    (hsmall : max #(residueSubfield A) ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ S.K')
    (h : Fin r → M) (h0 : ∑ s, c s * η (h s) = 0) : ∑ s, c s • S.ex (h s) = 0 := by
  have key := S.supNorm_sum_smul_expansion_eq hK'A hexA hsmall c hc h
  rw [h0, norm_zero] at key
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (S.isBounded_sum_smul_expansion c h) key

end RestrictedExpansionData

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
