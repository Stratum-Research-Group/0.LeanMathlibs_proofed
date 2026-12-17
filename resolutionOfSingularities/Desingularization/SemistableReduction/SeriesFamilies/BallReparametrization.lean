import Desingularization.SemistableReduction.SeriesFamilies.Reparametrization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallPresentations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k]

theorem forall_exists_isBallTranslation_isGroupLaw (hB : DeformationExtensionProperties k) : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : SeriesAlgHom k K σ), IsPureTranscendentalBasis i ![T] → IsDeformation τ₀ → TranslatesCoords τ₀ x ε X 1 → IsSeparablyGenerated k x →
    ∃ (p : LocalPresentation k K') (e : Fin p.N ≃ σ), IsBallTranslation i x ε T p e ∧ (∀ a, p.ε a = ε (e a)) ∧ p.IsGroupLaw := by
  intro K K' _ _ _ _ i T σ _ x ε τ₀ hv hm ht hs
  exact exists_isBallTranslation_of_translatesCoords hB i T x ε τ₀ hv hm ht hs

theorem forall_isSeparablyGenerated_sumElim : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type}
    (x : σ → K), IsPureTranscendentalBasis i ![T] → IsSeparablyGenerated k x → IsSeparablyGenerated k (Sum.elim (fun a => i (x a)) (fun _ : Unit => T)) := by
  intro K K' _ _ _ _ i T σ x hv hs
  exact isSeparablyGenerated_sumElim_map i T x hv hs

theorem coeff_expand_of_deformationExtensionProperties (hB : DeformationExtensionProperties k) : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : SeriesAlgHom k K σ) (p : LocalPresentation k K') (e : Fin p.N ≃ σ), IsDeformation τ₀ → TranslatesCoords τ₀ x ε X 1 →
    IsSeparablyGenerated k x → IsBallTranslation i x ε T p e → ∀ f d,
      coeff d (p.τ (i f)) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) := by
  intro K K' _ _ _ _ i T σ _ x ε τ₀ p e hm ht hs hb f d
  exact coeff_expand_eq_pow_degree_mul hB i T x ε τ₀ p e hm ht hs hb f d

theorem forall_isBallPresentation_iff_exists_logCoord : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') (π : Desingularization.LogRegularModels.IdealSheaf k K)
    (y : Subalgebra k K) (p : LocalPresentation k K'), IsBallPresentation i π y ![T] T p ↔
      ∃ (c : Desingularization.LogRegularModels.LogCoordinates y (π y)) (e : Fin p.N ≃ _), IsBallTranslation i (logChartCoords c.e c.y c.W) (logChartFlags c.r c.c c.d) T p e := by
  intro K K' _ _ _ _ i T π y p
  exact isBallPresentation_iff_exists_logCoord i T π y p

theorem exists_isReparametrization_of_deformationExtensionProperties (hB : DeformationExtensionProperties k) : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') (π : Desingularization.LogRegularModels.IdealSheaf k K)
    (y : Subalgebra k K) (z : Subalgebra k K') {σ σ' : Type} [Fintype σ] [Fintype σ'] (x : σ → K) (ε : σ → Bool) τ₀
    (x' : σ' → K) (ε' : σ' → Bool) τ₀' (p p' : LocalPresentation k K') e e', IsPureTranscendentalBasis i ![T] → IsLogCoordSystem π y x ε τ₀ → IsLogCoordSystem π y x' ε' τ₀' →
    IsBallTranslation i x ε T p e → IsBallTranslation i x' ε' T p' e' → y.map i ≤ z → T ∈ z →
    ∃ c, IsReparametrization z c ∧ ∀ f, p'.τ f = subst c (p.τ f) := by
  intro K K' _ _ _ _ i T π y z σ σ' _ _ x ε τ₀ x' ε' τ₀' p p' e e' hv hL hL' hb hb' hyz hT
  exact exists_isReparametrization_expand_eq_subst hB i T π y z x ε τ₀ x' ε' τ₀' p p' e e' hv hL hL' hb hb' hyz hT

end Desingularization.SemistableReduction.BallFamilies.BallPresentations
