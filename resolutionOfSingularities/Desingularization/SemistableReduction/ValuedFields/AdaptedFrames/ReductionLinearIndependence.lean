import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ResidueOrthogonality
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  {S : ExtensionData k P η M m} [CompleteSpace P] {A : Subfield P} (hA : S.Smallness A)
include hA

lemma single_mem_kernel {d : ℕ} (i j : Fin d) : (Pi.single i (1 : P) : Fin d → P) j ∈ S.K' := by
  classical
  by_cases h : j = i
  · subst h; simp [S.K'.one_mem]
  · simp [Pi.single_apply, h, S.K'.zero_mem]

theorem linearIndependent_reduction {d : ℕ} (z : Fin d → S.Representation) (hz1 : ∀ i, ‖(z i).coordinate‖ ≤ 1)
    (hli : LinearIndependent (residueField S.K') (fun i => residueElement (z i).coordinate)) :
    LinearIndependent (residue P) (fun i => reducedSeries (z i).basisElement) := by
  classical
  have hor := orthogonal_of_linearIndependent z hz1 hli
  set ρ : Fin d → S.Representation := fun i => Representation.linearMap (Pi.single i 1) (single_mem_kernel hA i) z
  have hy : ∀ i, (ρ i).coordinate = (z i).coordinate := fun i => by
    simp only [ρ, Representation.linear_y, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have he : ∀ i, (ρ i).basisElement = (z i).basisElement := fun i => by
    simp only [ρ, Representation.linear_e, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  set hh := (Representation.linearMap (fun _ => (0 : P)) (fun _ => S.K'.zero_mem) z).h
  have key : ∀ (q : Fin d → P) i, ‖q i‖ ≤ supNorm (∑ i, q i • (z i).basisElement) := by
    intro q i
    have hor' : IsOrthogonal S.K' (fun k => ∑ s, (ρ k).c s * η (hh s)) := by
      have e : (fun k => ∑ s, (ρ k).c s * η (hh s)) = fun k => (z k).coordinate := funext fun k => hy k
      rw [e]; exact hor
    have := S.isOrthogonal hA hh (fun i => (ρ i).c) (fun i s => (ρ i).hc s) hor' q i
    have e2 : (∑ k, q k • ∑ s, (ρ k).c s • S.ex (hh s)) = ∑ k, q k • (z k).basisElement :=
      Finset.sum_congr rfl fun k _ => by rw [← he k]; rfl
    exact this.trans_eq (congrArg supNorm e2)
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hgi
  choose q hq1 hq using fun j => reduction_surjective (g j)
  set f := ∑ j, q j • (z j).basisElement
  have hfr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f := isRestricted_sum _ _ fun j _ => isRestricted_smul _ (z j).restrict
  have hfi : IsIntegralElement f := isIntegral_sum _ _ fun j _ => isIntegral_smul (hq1 j) ((z j).isIntegral hA (hz1 j))
  have hred : reducedSeries f = 0 := by
    rw [seriesReduction_sum _ _ (fun j _ => isRestricted_smul _ (z j).restrict)
      (fun j _ => isIntegral_smul (hq1 j) ((z j).isIntegral hA (hz1 j)))]
    rw [← hg]
    exact Finset.sum_congr rfl fun j _ => by
      rw [seriesReduction_smul (hq1 j) (z j).restrict ((z j).isIntegral hA (hz1 j)), hq, MvPolynomial.C_mul']
  have hlt := supNorm_lt_one hA hfr ((seriesReduction_eq_zero_iff hfr hfi).1 hred)
  have hqi : ‖q i‖ = 1 := (reduction_ne_zero_iff (hq1 i)).1 (by rw [hq]; exact hgi)
  have := key q i
  rw [hqi] at this
  linarith

theorem reduction_relation (ρ : S.Representation) (hρ1 : ‖ρ.coordinate‖ ≤ 1) {d : ℕ} (z : Fin d → S.Representation) (hz1 : ∀ i, ‖(z i).coordinate‖ ≤ 1)
    (β : Fin d → residueField S.K') (h : residueElement ρ.coordinate = ∑ t, (β t : residue P) * residueElement (z t).coordinate) :
    reducedSeries ρ.basisElement = ∑ t, (β t : residue P) • reducedSeries (z t).basisElement := by
  choose b hbK hb1 hb using fun t => (mem_residue.1 (β t).2)
  set σ := Representation.linearMap b hbK z
  have hσ1 : ‖σ.coordinate‖ ≤ 1 := by
    rw [Representation.linear_y]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun t _ => by
      rw [norm_mul]; nlinarith [hb1 t, hz1 t, norm_nonneg (b t), norm_nonneg (z t).coordinate]
  have hd : ‖(ρ.sub σ).coordinate‖ < 1 := by
    rw [Representation.sub_y]
    have := (reduction_eq_iff hρ1 hσ1).1 (by
      rw [h, Representation.linear_y, reduction_sum _ _ fun t _ => by
        rw [norm_mul]; nlinarith [hb1 t, hz1 t, norm_nonneg (b t), norm_nonneg (z t).coordinate]]
      exact Finset.sum_congr rfl fun t _ => by rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators.reduction_mul (hb1 t) (hz1 t), hb])
    exact this
  have hsub1 : ‖(ρ.sub σ).coordinate‖ ≤ 1 := hd.le
  have h0 : reducedSeries (ρ.sub σ).basisElement = 0 := by
    refine (seriesReduction_eq_zero_iff (ρ.sub σ).restrict ((ρ.sub σ).isIntegral hA hsub1)).2 fun I => ?_
    refine lt_of_le_of_lt (norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (ρ.sub σ).restrict) I) ?_
    rw [(ρ.sub σ).supNorm_e hA]; exact hd
  rw [reduction_sub hA ρ σ hρ1 hσ1, sub_eq_zero, reduction_linear hA b hbK hb1 z hz1] at h0
  rw [h0]
  exact Finset.sum_congr rfl fun t _ => by rw [hb, MvPolynomial.C_mul']

end ExtensionData

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
