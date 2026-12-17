import Desingularization.SemistableReduction.PolydiscInvariance.AdjoinEvaluationBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.TorusLaw
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'} {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ}

theorem exists_minimal_isLocalSubalgebra_hasCenter (hg : IsGaussExtension i v c η η') (hc : ∀ a, 0 < c a ∧ c a ≤ 1) (hR : η.R = ⊤) (hR' : η'.R = ⊤)
    (R₀ : Subalgebra k K) (hcen : η.HasCenter R₀) (hM : CubeTranslations.MaximalIdealNormBounded η R₀) :
    ∃ R₀' : Subalgebra k K', Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v) ≤ R₀' ∧ IsLocalSubalgebra R₀' ∧
      η'.HasCenter R₀' ∧ CubeTranslations.MaximalIdealNormBounded η' R₀' ∧
      ∀ R : Subalgebra k K', η'.HasCenter R → i '' (R₀ : Set K) ⊆ R → (∀ a, v a ∈ R) → R₀' ≤ R := by
  have hc0 : ∀ a, 0 ≤ c a := fun a => (hc a).1.le
  have hc1 : ∀ a, c a ≤ 1 := fun a => (hc a).2
  set B := Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v)
  have hB : ∀ x ∈ B, η'.v x ≤ 1 := by
    intro x hx
    obtain ⟨P, hP, rfl⟩ := exists_mvPolynomial_eval₂_of_mem_adjoin i v R₀ hx
    refine toFun_eval₂_le_of_coeff_mul_radiusPow_le hg hR' hc0 P 1 zero_le_one fun d => ?_
    have h1 := (hcen.2 _ (hP d)).1
    have h2 := radiusPow_le_one hc0 hc1 d
    have h3 := η.nonneg (P.coeff d)
    nlinarith [radiusPow_nonneg hc0 d]
  refine ⟨unitDenominatorSubalgebra η' B hR' hB, le_unitDenominatorSubalgebra hR' hB, isLocalSubalgebra_unitDenominatorSubalgebra hR' hB, hasCenter_unitDenominatorSubalgebra hR' hB, ?_, ?_⟩
  · apply maximalIdealNormBounded_unitDenominatorSubalgebra hR' hB
    obtain ⟨c₀, hc₀1, hc₀⟩ := hM
    obtain ⟨c₁, hc₁1, hc₁0, hc₁⟩ := exists_lt_one_forall_le (Finset.univ : Finset (Fin s)) c
    refine ⟨max c₀ c₁, max_lt hc₀1 hc₁1, fun x hx hx1 => ?_⟩
    obtain ⟨P, hP, rfl⟩ := exists_mvPolynomial_eval₂_of_mem_adjoin i v R₀ hx
    refine toFun_eval₂_le_of_coeff_mul_radiusPow_le hg hR' hc0 P _ (le_max_of_le_right hc₁0) fun d => ?_
    have hterm := hg.2.2.2 P (fun d => by rw [hR]; trivial) d
    have hlt : η.v (P.coeff d) * radiusPow c d < 1 := lt_of_le_of_lt hterm hx1
    have h1 := (hcen.2 _ (hP d)).1
    have h2 := radiusPow_le_one hc0 hc1 d
    have h3 := η.nonneg (P.coeff d)
    have h4 := radiusPow_nonneg hc0 d
    by_cases hv1 : η.v (P.coeff d) < 1
    · have hnu : P.coeff d ∈ Desingularization.LogRegularModels.nonUnits R₀ := ⟨hP d, ((hcen.2 _ (hP d)).2).1 hv1⟩
      have := hc₀ _ hnu
      have : η.v (P.coeff d) * radiusPow c d ≤ c₀ := by nlinarith
      exact this.trans (le_max_left _ _)
    · have he : η.v (P.coeff d) = 1 := le_antisymm h1 (not_lt.1 hv1)
      rw [he, one_mul] at hlt ⊢
      exact (radiusPow_le_of_lt_one hc0 hc1 (fun a ha => hc₁ a (Finset.mem_univ a) ha) d hlt).trans
        (le_max_right _ _)
  · intro R hR hiR hvR
    refine unitDenominatorSubalgebra_le hR' hB hR ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ (hx | ⟨a, rfl⟩)
    · exact hiR hx
    · exact hvR a

end Desingularization.SemistableReduction.CubeTranslations.TorusLaw
