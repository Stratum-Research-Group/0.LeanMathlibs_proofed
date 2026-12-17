import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallReparametrization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k]

theorem forall_exists_isGroupLaw_ball_expansion (hB : PowerSeriesHomExtensionLaws k) : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom k K σ), IsAlgIndepGenerators i ![T] → IsConstantCoeffSection τ₀ → Translates τ₀ x ε X 1 → GeneratesOverPthPowers k x →
    ∃ (p : LocalPresentation k K') (e : Fin p.N ≃ σ), IsBallTranslation i x ε T p e ∧ (∀ a, p.ε a = ε (e a)) ∧ p.IsGroupLaw := by
  intro K K' _ _ _ _ i T σ _ x ε τ₀ hv hm ht hs
  exact exists_isGroupLaw_ball_expansion hB i T x ε τ₀ hv hm ht hs

theorem forall_generatesOverPthPowers_sumElim : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type}
    (x : σ → K), IsAlgIndepGenerators i ![T] → GeneratesOverPthPowers k x → GeneratesOverPthPowers k (Sum.elim (fun a => i (x a)) (fun _ : Unit => T)) := by
  intro K K' _ _ _ _ i T σ x hv hs
  exact generatesOverPthPowers_sumElim i T x hv hs

theorem forall_coeff_expansion_eq_pow_degree_mul (hB : PowerSeriesHomExtensionLaws k) : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom k K σ) (p : LocalPresentation k K') (e : Fin p.N ≃ σ), IsConstantCoeffSection τ₀ → Translates τ₀ x ε X 1 →
    GeneratesOverPthPowers k x → IsBallTranslation i x ε T p e → ∀ f d,
      coeff d (p.τ (i f)) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) := by
  intro K K' _ _ _ _ i T σ _ x ε τ₀ p e hm ht hs hb f d
  exact coeff_expansion_eq_pow_degree_mul hB i T x ε τ₀ p e hm ht hs hb f d

theorem forall_isBallPresentation_iff_exists_isBallTranslation : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') (π : IdealSheaf k K)
    (y : Subalgebra k K) (p : LocalPresentation k K'), IsBallPresentation i π y ![T] T p ↔
      ∃ (c : LogCoordinates y (π y)) (e : Fin p.N ≃ _), IsBallTranslation i (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) T p e := by
  intro K K' _ _ _ _ i T π y p
  exact isBallPresentation_iff_exists_isBallTranslation i T π y p

theorem forall_exists_isReparametrization_expansion_eq_subst (hB : PowerSeriesHomExtensionLaws k) : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') (π : IdealSheaf k K)
    (y : Subalgebra k K) (z : Subalgebra k K') {σ σ' : Type} [Fintype σ] [Fintype σ'] (x : σ → K) (ε : σ → Bool) τ₀
    (x' : σ' → K) (ε' : σ' → Bool) τ₀' (p p' : LocalPresentation k K') e e', IsAlgIndepGenerators i ![T] → IsLogCoordinateSystem π y x ε τ₀ → IsLogCoordinateSystem π y x' ε' τ₀' →
    IsBallTranslation i x ε T p e → IsBallTranslation i x' ε' T p' e' → y.map i ≤ z → T ∈ z →
    ∃ c, IsReparametrization z c ∧ ∀ f, p'.τ f = subst c (p.τ f) := by
  intro K K' _ _ _ _ i T π y z σ σ' _ _ x ε τ₀ x' ε' τ₀' p p' e e' hv hL hL' hb hb' hyz hT
  exact exists_isReparametrization_expansion_eq_subst hB i T π y z x ε τ₀ x' ε' τ₀' p p' e e' hv hL hL' hb hb' hyz hT

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
