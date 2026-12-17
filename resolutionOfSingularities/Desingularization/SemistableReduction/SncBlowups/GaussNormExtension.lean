import Desingularization.SemistableReduction.SncBlowups.CoefficientPolynomial
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsLiftToGaussExtension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.CubeTranslations.NormOneLocalization
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}
  {η η₁ : Desingularization.LogRegularModels.SeminormPoint k K} {η' η₁' : Desingularization.LogRegularModels.SeminormPoint k K'} {R : Subalgebra k K} {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ}

theorem toFun_eq_gaussNorm_of_isGaussExtension {σ : Type} (hη : η.R = ⊤) (hη₁ : η₁.R = ⊤) (hR' : η'.R = ⊤) (hR₁' : η₁'.R = ⊤)
    (hc : ∀ a, 0 < c a ∧ c a < 1) (hcen : η.HasCenter R) (hG : IsGaussExtension i v c η η') (hG₁ : IsGaussExtension i v c η₁ η₁')
    (τ : SeriesAlgHom k K σ) (τ' : SeriesAlgHom k K' σ) (hk : PreservesCoeffs τ R) (hga : ∀ f ∈ R, η₁.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η (τ f))
    (hE : ExtendsFixing i v τ τ') {g : K'} (hg : g ∈ Algebra.adjoin k (i '' (R : Set K) ∪ Set.range v)) :
    η₁'.v g = Desingularization.SemistableReduction.BallPresentations.gaussNorm η' (τ' g) := by
  obtain ⟨P, hP, rfl⟩ := exists_eval₂_eq_of_mem_adjoin i v R g hg
  have hc' : ∀ a, 0 < c a ∧ c a ≤ 1 := fun a => ⟨(hc a).1, (hc a).2.le⟩
  have h0 : ∀ a, 0 ≤ c a := fun a => (hc a).1.le
  have hvc : (fun a => η'.v (v a)) = c := funext hG.2.2.1
  have hvc₁ : (fun a => η₁'.v (v a)) = c := funext hG₁.2.2.1
  have hcP : ∀ e d, (coeffPolynomial τ P e).coeff d ∈ R := fun e d => by
    rw [coeffPolynomial_coeff]
    exact hk _ (hP d) e
  have hb' : BddAbove (Set.range fun e =>
      η'.v (coeff e (τ' (MvPolynomial.eval₂ (i : K →+* K') v P)))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨e, rfl⟩
    simp only
    rw [coeff_eval₂_eq_eval₂_coeffPolynomial τ τ' hE]
    exact toFun_le_one_of_mem_adjoin hG hc' hR' hcen _ (eval₂_mem_adjoin i v _ (hcP e))
  have hbτ : ∀ f ∈ R, BddAbove (Set.range fun e => η.v (coeff e (τ f))) := fun f hf => by
    refine ⟨1, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact (hcen.2 _ (hk f hf e)).1
  apply le_antisymm
  · refine toFun_eval₂_le hR₁' i v P _ (Real.iSup_nonneg fun e => η'.nonneg _) fun d => ?_
    rw [← hG₁.1.2, hvc₁, hga _ (hP d)]
    show (⨆ e, η.v (coeff e (τ (P.coeff d)))) * radiusPow c d ≤ ⨆ e, η'.v (coeff e (τ' _))
    rw [Real.iSup_mul_of_nonneg (radiusPow_nonneg h0 d)]
    refine ciSup_le fun e => ?_
    have := hG.2.2.2 (coeffPolynomial τ P e) (fun d => mem_ring_of_ring_eq_top hη _) d
    rw [coeffPolynomial_coeff] at this
    refine this.trans ?_
    rw [← coeff_eval₂_eq_eval₂_coeffPolynomial τ τ' hE]
    exact le_ciSup hb' e
  · refine ciSup_le fun e => ?_
    rw [coeff_eval₂_eq_eval₂_coeffPolynomial τ τ' hE]
    refine toFun_eval₂_le hR' i v _ _ (η₁'.nonneg _) fun d => ?_
    rw [← hG.1.2, hvc, coeffPolynomial_coeff]
    calc η.v (coeff e (τ (P.coeff d))) * radiusPow c d ≤ Desingularization.SemistableReduction.BallPresentations.gaussNorm η (τ (P.coeff d)) * radiusPow c d :=
          mul_le_mul_of_nonneg_right (le_ciSup (hbτ _ (hP d)) e) (radiusPow_nonneg h0 d)
      _ = η₁.v (P.coeff d) * radiusPow c d := by rw [hga _ (hP d)]
      _ ≤ _ := by
        have := hG₁.2.2.2 P (fun d => mem_ring_of_ring_eq_top hη₁ _) d
        rw [hG₁.1.2] at this
        rw [hG₁.1.2]
        exact this

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsLiftToGaussExtension
