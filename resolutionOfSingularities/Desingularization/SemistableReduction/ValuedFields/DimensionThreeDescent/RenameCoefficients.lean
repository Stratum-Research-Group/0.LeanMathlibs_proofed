import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.EvaluationBounds
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.PerfectClosureCompletion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AffineSemistableModels MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} {T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j} (F : OrthogonalFrame T) (Δ : ReductionData F)

lemma x_sum (a : Fin Δ.Fr.m) :
    ∑ l, (Δ.Fr.M a l : P) * η (F.h (Fin.cast Δ.em l)) = F.x (Fin.cast Δ.em a) := by
  rw [F.x_eq]
  exact Fintype.sum_equiv (finCongr Δ.em) _ _ fun l => by rw [Δ.M_eq]; rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}
  (Y : ChartDatum p η t j hj κ) (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F)

lemma coeff_rename_equiv {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ) (q : MvPolynomial σ R)
    (β : τ →₀ ℕ) : (MvPolynomial.rename e q).coeff β = q.coeff (β.mapDomain e.symm) := by
  have hβ : (β.mapDomain e.symm).mapDomain e = β := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  conv_lhs => rw [← hβ]
  exact MvPolynomial.coeff_rename_mapDomain _ e.injective _ _

theorem exists_y :
    ∃ Yp : Fin (n - j) → MvPolynomial (Fin Δ.Fr.m) Y.T.K', (∀ l β, ‖(Yp l).coeff β‖ ≤ 1) ∧
      ∀ (G : MvPolynomial (Fin (n - j)) Y.T.K') β, ‖G.coeff β‖ ≤
        ‖MvPolynomial.eval₂ Y.T.K'.subtype (fun l => MvPolynomial.eval₂ Y.T.K'.subtype
          (fun a => ∑ l', (Δ.Fr.M a l' : P) * η (F.h (Fin.cast Δ.em l'))) (Yp l)) G‖ := by
  haveI : CompleteSpace P := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates.completeSpace_of_sphericallyComplete Y.T.big.sph
  obtain ⟨ys, hys1, hys2⟩ := Y.T.indep
  choose W hWc hW using fun l => span_representatives Y (hys1 l).1
  have hW1 : ∀ l, ‖(W l : P)‖ ≤ 1 := by
    intro l
    have := (hys1 l).2 0
    rwa [coeff_zero_eq_constantCoeff_apply, ← hW l, constantCoeff_psi] at this
  have hWA : ∀ l, (W l : P) ∈ Y.T.ambientAlgebra := fun l => subset_closure (hWc l)
  choose Q hQ1 hQ2 using fun l => trunc_spec F (hWA l) (hW1 l)
  let e : Fin F.M ≃ Fin Δ.Fr.m := (finCongr Δ.em).symm
  refine ⟨fun l => MvPolynomial.rename e (Q l), fun l β => ?_, ?_⟩
  · rw [coeff_rename_equiv]; exact hQ1 l _
  · have hin : ∀ l, MvPolynomial.eval₂ Y.T.K'.subtype
        (fun a => ∑ l', (Δ.Fr.M a l' : P) * η (F.h (Fin.cast Δ.em l'))) (MvPolynomial.rename e (Q l)) =
        MvPolynomial.eval₂ Y.T.K'.subtype F.x (Q l) := by
      intro l
      rw [MvPolynomial.eval₂_rename]
      congr 1
      funext a
      simp only [Function.comp_apply]
      rw [x_sum F Δ]
      congr 1
    simp_rw [hin]
    refine linearIndependent_transfer Y.T.K' (fun l => (W l : P)) _ hW1 (fun l => ?_) (linearIndependent_w Y ys hys2 W hW)
    rw [norm_sub_rev]; exact hQ2 l

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius
