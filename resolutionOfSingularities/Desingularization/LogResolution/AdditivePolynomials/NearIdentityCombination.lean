import Desingularization.LogResolution.AdditivePolynomials.ResidueLift
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m) [CompleteSpace P]

theorem exists_norm_sum_sub_one_lt_one_of_forall_eval_ne {A : Subfield P} (hA : S.IsSmallSubfield A) {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ)
    (hnf : ∀ u : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P, ∃ (r : ℕ) (c : Fin r → S.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ S.K') ∧
      ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 ∧
      MvPolynomial.eval u (reduction (∑ s, (δ (c s) : P) • S.ex (h s))) ≠
        MvPolynomial.eval u (reduction (∑ s, (c s : P) • S.ex (h s)))) :
    ∃ (s : ℕ) (a b : Fin s → S.AA), (∀ i, ‖(a i : P)‖ ≤ 1 ∧ ‖(b i : P)‖ ≤ 1) ∧
      ‖∑ i, (a i : P) * ((δ (b i) : P) - b i) - 1‖ < 1 := by
  have hnf' : ∀ u : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P, ∃ σ : S.BaseCombination, ‖σ.value‖ ≤ 1 ∧
      MvPolynomial.eval u (reduction (σ.map hδ).expansion) ≠ MvPolynomial.eval u (reduction σ.expansion) := by
    intro u
    obtain ⟨r, c, h, hc, h1, hne⟩ := hnf u
    refine ⟨⟨r, fun s => c s, h, hc⟩, h1, ?_⟩
    have e1 : (BaseCombination.map hδ (⟨r, fun s => (c s : P), h, hc⟩ : S.BaseCombination)).expansion = ∑ s, (δ (c s) : P) • S.ex (h s) := by
      show ∑ s, applyOrZero δ (c s : P) • S.ex (h s) = _
      simp only [applyOrZero_coe]
    rw [e1]; exact hne
  obtain ⟨d, lm, ρ, σ, h1, h1eq⟩ := one_mem_twistDifferenceSet hA hδ hnf'
  set w : Fin d → S.BaseCombination := fun i => (ρ i).mul (((σ i).map hδ).sub (σ i)) with hwdef
  have hmapy : ∀ i, ‖((σ i).map hδ).value‖ ≤ 1 := fun i => by
    rw [BaseCombination.map_value, norm_applyOrZero hδ (σ i).value_mem_ambientRing]; exact (h1 i).2
  have hsuby : ∀ i, ‖(((σ i).map hδ).sub (σ i)).value‖ ≤ 1 := fun i => by
    rw [BaseCombination.sub_value, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hmapy i) (by rw [norm_neg]; exact (h1 i).2))
  have hw1 : ∀ i, ‖(w i).value‖ ≤ 1 := fun i => by
    simp only [w]; rw [BaseCombination.mul_value, norm_mul]
    nlinarith [norm_nonneg (ρ i).value, norm_nonneg (((σ i).map hδ).sub (σ i)).value, (h1 i).1, hsuby i]
  have hwred : ∀ i, reduction (w i).expansion = reduction (ρ i).expansion * (reduction ((σ i).map hδ).expansion - reduction (σ i).expansion) := fun i => by
    simp only [w]
    rw [reduction_mul_expansion hA _ _ (h1 i).1 (hsuby i), reduction_sub_expansion hA _ _ (hmapy i) (h1 i).2]
  have h1' : (1 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = ∑ i, lm i • reduction (w i).expansion := by
    rw [h1eq]; exact Finset.sum_congr rfl fun i _ => by rw [hwred]; rfl
  obtain ⟨x, hxK, hx1, hxr⟩ := exists_baseField_lift_residue_eq_one hA w hw1 lm h1'
  have hab : ∀ i, x i * (ρ i).value ∈ S.AA := fun i => S.AA.mul_mem (S.K'_AA _ (hxK i)) (ρ i).value_mem_ambientRing
  refine ⟨d, fun i => ⟨x i * (ρ i).value, hab i⟩, fun i => ⟨(σ i).value, (σ i).value_mem_ambientRing⟩, fun i => ⟨?_, (h1 i).2⟩, ?_⟩
  · show ‖x i * (ρ i).value‖ ≤ 1
    rw [norm_mul]; nlinarith [hx1 i, (h1 i).1, norm_nonneg (x i), norm_nonneg (ρ i).value]
  · have hsum : ∑ i, ((⟨x i * (ρ i).value, hab i⟩ : S.AA) : P) *
        ((δ ⟨(σ i).value, (σ i).value_mem_ambientRing⟩ : P) - (σ i).value) = ∑ i, x i * (w i).value := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w]
      rw [BaseCombination.mul_value, BaseCombination.sub_value, BaseCombination.map_value, applyOrZero, dif_pos (σ i).value_mem_ambientRing]; ring
    rw [hsum]
    have hle : ‖∑ i, x i * (w i).value‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
        rw [norm_mul]; nlinarith [hx1 i, hw1 i, norm_nonneg (x i), norm_nonneg (w i).value]
    exact (residue_eq_residue_iff hle (by rw [norm_one])).1 (by rw [hxr, residue_one])

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion
