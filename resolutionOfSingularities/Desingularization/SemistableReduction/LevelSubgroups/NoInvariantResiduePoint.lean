import Desingularization.SemistableReduction.LevelSubgroups.UnitDecompositionOfReductions
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : RestrictedExpansionData k P η M m) [CompleteSpace P]

theorem exists_sum_mul_sub_close_to_one_of_no_invariant_point {A : Subfield P} (hA : S.IsSmallSubfield A) {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ)
    (hnf : ∀ u : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P, ∃ (r : ℕ) (c : Fin r → S.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ S.K') ∧
      ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 ∧
      MvPolynomial.eval u (reduction (∑ s, (δ (c s) : P) • S.ex (h s))) ≠
        MvPolynomial.eval u (reduction (∑ s, (c s : P) • S.ex (h s)))) :
    ∃ (s : ℕ) (a b : Fin s → S.AA), (∀ i, ‖(a i : P)‖ ≤ 1 ∧ ‖(b i : P)‖ ≤ 1) ∧
      ‖∑ i, (a i : P) * ((δ (b i) : P) - b i) - 1‖ < 1 := by
  have hnf' : ∀ u : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P, ∃ σ : S.CoeffFieldCombination, ‖σ.value‖ ≤ 1 ∧
      MvPolynomial.eval u (reduction (σ.mapCoeffs hδ).expansion) ≠ MvPolynomial.eval u (reduction σ.expansion) := by
    intro u
    obtain ⟨r, c, h, hc, h1, hne⟩ := hnf u
    refine ⟨⟨r, fun s => c s, h, hc⟩, h1, ?_⟩
    have e1 : (CoeffFieldCombination.mapCoeffs hδ (⟨r, fun s => (c s : P), h, hc⟩ : S.CoeffFieldCombination)).expansion = ∑ s, (δ (c s) : P) • S.ex (h s) := by
      show ∑ s, applyOrZero δ (c s : P) • S.ex (h s) = _
      simp only [applyOrZero_coe]
    rw [e1]; exact hne
  obtain ⟨d, lm, ρ, σ, h1, h1eq⟩ := one_mem_differenceSums hA hδ hnf'
  set w : Fin d → S.CoeffFieldCombination := fun i => (ρ i).mul (((σ i).mapCoeffs hδ).sub (σ i)) with hwdef
  have hmapy : ∀ i, ‖((σ i).mapCoeffs hδ).value‖ ≤ 1 := fun i => by
    rw [CoeffFieldCombination.mapCoeffs_value, norm_applyOrZero hδ (σ i).value_mem_actionRing]; exact (h1 i).2
  have hsuby : ∀ i, ‖(((σ i).mapCoeffs hδ).sub (σ i)).value‖ ≤ 1 := fun i => by
    rw [CoeffFieldCombination.sub_value, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hmapy i) (by rw [norm_neg]; exact (h1 i).2))
  have hw1 : ∀ i, ‖(w i).value‖ ≤ 1 := fun i => by
    simp only [w]; rw [CoeffFieldCombination.mul_value, norm_mul]
    nlinarith [norm_nonneg (ρ i).value, norm_nonneg (((σ i).mapCoeffs hδ).sub (σ i)).value, (h1 i).1, hsuby i]
  have hwred : ∀ i, reduction (w i).expansion = reduction (ρ i).expansion * (reduction ((σ i).mapCoeffs hδ).expansion - reduction (σ i).expansion) := fun i => by
    simp only [w]
    rw [reduction_mul_expansion hA _ _ (h1 i).1 (hsuby i), reduction_sub_expansion hA _ _ (hmapy i) (h1 i).2]
  have h1' : (1 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = ∑ i, lm i • reduction (w i).expansion := by
    rw [h1eq]; exact Finset.sum_congr rfl fun i _ => by rw [hwred]; rfl
  obtain ⟨x, hxK, hx1, hxr⟩ := exists_residue_sum_eq_one_of_one_eq_sum_reduction hA w hw1 lm h1'
  have hab : ∀ i, x i * (ρ i).value ∈ S.AA := fun i => S.AA.mul_mem (S.K'_AA _ (hxK i)) (ρ i).value_mem_actionRing
  refine ⟨d, fun i => ⟨x i * (ρ i).value, hab i⟩, fun i => ⟨(σ i).value, (σ i).value_mem_actionRing⟩, fun i => ⟨?_, (h1 i).2⟩, ?_⟩
  · show ‖x i * (ρ i).value‖ ≤ 1
    rw [norm_mul]; nlinarith [hx1 i, (h1 i).1, norm_nonneg (x i), norm_nonneg (ρ i).value]
  · have hsum : ∑ i, ((⟨x i * (ρ i).value, hab i⟩ : S.AA) : P) *
        ((δ ⟨(σ i).value, (σ i).value_mem_actionRing⟩ : P) - (σ i).value) = ∑ i, x i * (w i).value := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w]
      rw [CoeffFieldCombination.mul_value, CoeffFieldCombination.sub_value, CoeffFieldCombination.mapCoeffs_value, applyOrZero, dif_pos (σ i).value_mem_actionRing]; ring
    rw [hsum]
    have hle : ‖∑ i, x i * (w i).value‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
        rw [norm_mul]; nlinarith [hx1 i, hw1 i, norm_nonneg (x i), norm_nonneg (w i).value]
    exact (residue_eq_residue_iff hle (by rw [norm_one])).1 (by rw [hxr, residue_one])

end RestrictedExpansionData

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
