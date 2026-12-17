import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ExtensionData
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExtensionData k P η M m)

lemma isRestricted_linear {r : ℕ} (c : Fin r → P) (h : Fin r → M) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (∑ s, c s • S.ex (h s)) :=
  isRestricted_sum _ _ fun s _ => isRestricted_smul _ (S.restr _)

lemma hasBoundedCoeffs_linear {r : ℕ} (c : Fin r → P) (h : Fin r → M) : IsBounded (∑ s, c s • S.ex (h s)) :=
  hasBoundedCoeffs_of_isRestricted (S.isRestricted_linear c h)

lemma constantCoeff_linear {r : ℕ} (c : Fin r → P) (h : Fin r → M) :
    constantCoeff (∑ s, c s • S.ex (h s)) = ∑ s, c s * η (h s) := by
  rw [map_sum]; simp [S.const]

lemma le_supNorm_linear {r : ℕ} (c : Fin r → P) (h : Fin r → M) :
    ‖∑ s, c s * η (h s)‖ ≤ supNorm (∑ s, c s • S.ex (h s)) := by
  have := norm_coeff_le_supNorm (S.hasBoundedCoeffs_linear c h) 0
  rwa [coeff_zero_eq_constantCoeff_apply, S.constantCoeff_linear] at this

variable [CompleteSpace P]

theorem supNorm_linear_eq {A : Subfield P} (hK'A : S.K' ≤ A) (hexA : ∀ h I, coeff I (S.ex h) ∈ A)
    (hsmall : max #(residueFieldMap A) ℵ₀ < #(residue P)) {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ S.K')
    (h : Fin r → M) : supNorm (∑ s, c s • S.ex (h s)) = ‖∑ s, c s * η (h s)‖ := by
  refine le_antisymm ?_ (S.le_supNorm_linear c h)
  refine supNorm_le_of_isOpen hsmall (fun ρ hρ0 _ => ?_) (S.isRestricted_linear c h) (fun I => ?_) fun z hz => ?_
  · obtain ⟨x, hx, hxn⟩ := S.hval ρ hρ0.le; exact ⟨x, hK'A hx, hxn⟩
  · rw [map_sum]
    exact A.sum_mem fun s _ => by rw [map_smul, smul_eq_mul]; exact A.mul_mem (hK'A (hc s)) (hexA _ _)
  · rw [isLinearMap_eval c (fun s => S.ex (h s)) (fun s => S.restr _) fun l => (hz l).le]
    exact S.norm_linear_le hz c hc h

theorem linear_eq_zero {A : Subfield P} (hK'A : S.K' ≤ A) (hexA : ∀ h I, coeff I (S.ex h) ∈ A)
    (hsmall : max #(residueFieldMap A) ℵ₀ < #(residue P)) {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ S.K')
    (h : Fin r → M) (h0 : ∑ s, c s * η (h s) = 0) : ∑ s, c s • S.ex (h s) = 0 := by
  have := S.supNorm_linear_eq hK'A hexA hsmall c hc h
  rw [h0, norm_zero] at this
  exact eq_zero_of_supNorm_eq_zero (S.hasBoundedCoeffs_linear c h) this

end ExtensionData

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
