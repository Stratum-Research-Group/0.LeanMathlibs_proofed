import Desingularization.SemistableReduction.LevelSubgroups.UnitBallResidueSubfield
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  {S : RestrictedExpansionData k P η M m} [CompleteSpace P] {A : Subfield P} (hA : S.IsSmallSubfield A)
include hA

lemma single_mem_baseField {d : ℕ} (i j : Fin d) : (Pi.single i (1 : P) : Fin d → P) j ∈ S.K' := by
  classical
  by_cases h : j = i
  · subst h; simp [S.K'.one_mem]
  · simp [Pi.single_apply, h, S.K'.zero_mem]

theorem linearIndependent_reduction_expansion {d : ℕ} (z : Fin d → S.CoeffFieldCombination) (hz1 : ∀ i, ‖(z i).value‖ ≤ 1)
    (hli : LinearIndependent (unitBallResidueSubfield S.K') (fun i => residue (z i).value)) :
    LinearIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (fun i => reduction (z i).expansion) := by
  classical
  have hor := isOrthonormal_of_linearIndependent_residue z hz1 hli
  set ρ : Fin d → S.CoeffFieldCombination := fun i => CoeffFieldCombination.linearCombination (Pi.single i 1) (single_mem_baseField hA i) z
  have hy : ∀ i, (ρ i).value = (z i).value := fun i => by
    simp only [ρ, CoeffFieldCombination.linearCombination_value, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have he : ∀ i, (ρ i).expansion = (z i).expansion := fun i => by
    simp only [ρ, CoeffFieldCombination.linearCombination_expansion, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  set hh := (CoeffFieldCombination.linearCombination (fun _ => (0 : P)) (fun _ => S.K'.zero_mem) z).h
  have key : ∀ (q : Fin d → P) i, ‖q i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i, q i • (z i).expansion) := by
    intro q i
    have hor' : IsOrthonormal S.K' (fun k => ∑ s, (ρ k).c s * η (hh s)) := by
      have e : (fun k => ∑ s, (ρ k).c s * η (hh s)) = fun k => (z k).value := funext fun k => hy k
      rw [e]; exact hor
    have := S.norm_le_supNorm_of_isOrthonormal hA hh (fun i => (ρ i).c) (fun i s => (ρ i).hc s) hor' q i
    have e2 : (∑ k, q k • ∑ s, (ρ k).c s • S.ex (hh s)) = ∑ k, q k • (z k).expansion :=
      Finset.sum_congr rfl fun k _ => by rw [← he k]; rfl
    exact this.trans_eq (congrArg Desingularization.NonarchimedeanAnalysis.supNorm e2)
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hgi
  choose q hq1 hq using fun j => exists_norm_le_one_residue_eq (g j)
  set f := ∑ j, q j • (z j).expansion
  have hfr : Desingularization.NonarchimedeanAnalysis.IsRestricted f := isRestricted_sum _ _ fun j _ => isRestricted_smul _ (z j).isRestr_expansion
  have hfi : IsIntegralSeries f := isIntegralSeries_sum _ _ fun j _ => isIntegralSeries_smul (hq1 j) ((z j).isIntegralSeries_expansion hA (hz1 j))
  have hred : reduction f = 0 := by
    rw [reduction_sum _ _ (fun j _ => isRestricted_smul _ (z j).isRestr_expansion)
      (fun j _ => isIntegralSeries_smul (hq1 j) ((z j).isIntegralSeries_expansion hA (hz1 j)))]
    rw [← hg]
    exact Finset.sum_congr rfl fun j _ => by
      rw [reduction_smul (hq1 j) (z j).isRestr_expansion ((z j).isIntegralSeries_expansion hA (hz1 j)), hq, MvPolynomial.C_mul']
  have hlt := supN_lt_one hA hfr ((reduction_eq_zero_iff hfr hfi).1 hred)
  have hqi : ‖q i‖ = 1 := (residue_ne_zero_iff (hq1 i)).1 (by rw [hq]; exact hgi)
  have := key q i
  rw [hqi] at this
  linarith

theorem reduction_expansion_eq_sum_of_residue_eq (ρ : S.CoeffFieldCombination) (hρ1 : ‖ρ.value‖ ≤ 1) {d : ℕ} (z : Fin d → S.CoeffFieldCombination) (hz1 : ∀ i, ‖(z i).value‖ ≤ 1)
    (β : Fin d → unitBallResidueSubfield S.K') (h : residue ρ.value = ∑ t, (β t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) * residue (z t).value) :
    reduction ρ.expansion = ∑ t, (β t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) • reduction (z t).expansion := by
  choose b hbK hb1 hb using fun t => (mem_unitBallResidueSubfield.1 (β t).2)
  set σ := CoeffFieldCombination.linearCombination b hbK z
  have hσ1 : ‖σ.value‖ ≤ 1 := by
    rw [CoeffFieldCombination.linearCombination_value]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun t _ => by
      rw [norm_mul]; nlinarith [hb1 t, hz1 t, norm_nonneg (b t), norm_nonneg (z t).value]
  have hd : ‖(ρ.sub σ).value‖ < 1 := by
    rw [CoeffFieldCombination.sub_value]
    have := (residue_eq_residue_iff hρ1 hσ1).1 (by
      rw [h, CoeffFieldCombination.linearCombination_value, residue_sum _ _ fun t _ => by
        rw [norm_mul]; nlinarith [hb1 t, hz1 t, norm_nonneg (b t), norm_nonneg (z t).value]]
      exact Finset.sum_congr rfl fun t _ => by rw [residue_mul (hb1 t) (hz1 t), hb])
    exact this
  have hsub1 : ‖(ρ.sub σ).value‖ ≤ 1 := hd.le
  have h0 : reduction (ρ.sub σ).expansion = 0 := by
    refine (reduction_eq_zero_iff (ρ.sub σ).isRestr_expansion ((ρ.sub σ).isIntegralSeries_expansion hA hsub1)).2 fun I => ?_
    refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_of_isRestricted (ρ.sub σ).isRestr_expansion) I) ?_
    rw [(ρ.sub σ).supN_expansion hA]; exact hd
  rw [reduction_sub_expansion hA ρ σ hρ1 hσ1, sub_eq_zero, reduction_linearCombination_expansion hA b hbK hb1 z hz1] at h0
  rw [h0]
  exact Finset.sum_congr rfl fun t _ => by rw [hb, MvPolynomial.C_mul']

end RestrictedExpansionData

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
