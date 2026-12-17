import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ChangeOfParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallTranslations
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem forall_exists_ballLocalPresentation_of_essFiniteType (hB : PowerSeriesExtensionProperties vk) (hE : ExtensionMapsFieldOfDefinitionToPowerSeries vk) : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom vk K σ), IsPureTranscendentalGeneratedBy i ![T] → IsDeformationMap τ₀ → IsTranslationBy τ₀ x ε X 1 → IsSeparablyGenerated vk x →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ₀ → Algebra.EssFiniteType k K → Algebra.EssFiniteType k K' →
    ∃ (p : LocalPresentation vk K') (e : Fin p.N ≃ σ), IsBallTranslation i x ε T p e ∧ (∀ a, p.ε a = ε (e a)) ∧ p.HasGroupLaw := by
  intro K K' _ _ _ _ i T σ _ x ε τ₀ hv hm ht hs hlv _ _
  exact exists_ballLocalPresentation_of_mapsFieldOfDefinition hB hE i T x ε τ₀ hv hm ht hs hlv

theorem forall_isSeparablyGenerated_sumElim : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type}
    (x : σ → K), IsPureTranscendentalGeneratedBy i ![T] → IsSeparablyGenerated vk x → IsSeparablyGenerated vk (Sum.elim (fun a => i (x a)) (fun _ : Unit => T)) := by
  intro K K' _ _ _ _ i T σ x hv hs
  exact isSeparablyGenerated_sumElim i T x hv hs

theorem forall_coeff_expansion_eq (hB : PowerSeriesExtensionProperties vk) : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom vk K σ) (p : LocalPresentation vk K') (e : Fin p.N ≃ σ), IsDeformationMap τ₀ → IsTranslationBy τ₀ x ε X 1 →
    IsSeparablyGenerated vk x → IsBallTranslation i x ε T p e → ∀ f d,
      coeff d (p.τ (i f)) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) := by
  intro K K' _ _ _ _ i T σ _ x ε τ₀ p e hm ht hs hb f d
  exact coeff_expansion_eq hB i T x ε τ₀ p e hm ht hs hb f d

theorem forall_isBallPresentation_iff : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') (π : IdealSheaf vk K)
    (y : Subalgebra vk.integer K) (p : LocalPresentation vk K'), IsBallPresentation i π y ![T] T p ↔
      ∃ (c : LogCoordinates y (π y)) (e : Fin p.N ≃ _), IsBallTranslation i (logCoords c.e c.y c.W) (logCoordIsMonomial c.r c.c c.d) T p e := by
  intro K K' _ _ _ _ i T π y p
  exact isBallPresentation_iff i T π y p

theorem forall_exists_isChangeOfParameters (hB : PowerSeriesExtensionProperties vk) (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) (hMS : CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel vk) : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') (π : IdealSheaf vk K)
    (y : Subalgebra vk.integer K) (z : Subalgebra vk.integer K') {σ σ' : Type} [Fintype σ] [Fintype σ'] (x : σ → K) (ε : σ → Bool) τ₀
    (x' : σ' → K) (ε' : σ' → Bool) τ₀' (p p' : LocalPresentation vk K') e e', IsPureTranscendentalGeneratedBy i ![T] →
    Algebra.EssFiniteType k K → Algebra.EssFiniteType k K' → IsLogCoordSystem π y x ε τ₀ → IsLogCoordSystem π y x' ε' τ₀' →
    IsBallTranslation i x ε T p e → IsBallTranslation i x' ε' T p' e' → y.map (i.restrictScalars vk.integer) ≤ z → T ∈ z →
    ∃ c, IsChangeOfParameters z c ∧ ∀ f, p'.τ f = subst c (p.τ f) := by
  intro K K' _ _ _ _ i T π y z σ σ' _ _ x ε τ₀ x' ε' τ₀' p p' e e' hv hEK _ hL hL' hb hb' hyz hT
  exact exists_isChangeOfParameters hB hEK hTL hMS i T π y z x ε τ₀ x' ε' τ₀' p p' e e' hv hL hL' hb hb' hyz hT

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallTranslations
