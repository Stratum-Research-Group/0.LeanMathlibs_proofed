import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GroupLawTranslation
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem TranslationGroupLaw.algHom_eq_of_isSeparablyGenerated : ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {σ ι : Type} (x : ι → K) (φ ψ : K →ₐ[k] MvPowerSeries σ L),
    IsSeparablyGenerated vk x → (∀ f, constantCoeff (φ f) = constantCoeff (ψ f)) → (∀ i, φ (x i) = ψ (x i)) → φ = ψ :=
  fun x φ ψ h1 h2 h3 => TranslationGroupLaw.eq_of_constantCoeff_eq_of_isSeparablyGenerated x φ ψ h1 h2 h3

theorem TranslationGroupLaw.exists_isDeformationMap_of_algebraicIndependent : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ ι : Type} (i : K →ₐ[k] K') (v : ι → K')
    (ψ : K →ₐ[k] MvPowerSeries σ K') (w : ι → MvPowerSeries σ K'), AlgebraicIndependent i.fieldRange v →
    IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ → (∀ f, constantCoeff (ψ f) = i f) →
    (∀ a, constantCoeff (w a) = v a) → ∃ τ : PowerSeriesHom vk K' σ, IsDeformationMap τ ∧ (∀ f, τ (i f) = ψ f) ∧ ∀ a, τ (v a) = w a :=
  fun i v ψ w h1 h2 h3 h4 => TranslationGroupLaw.exists_powerSeriesHom_extending i v ψ w h1 h2 h3 h4

theorem TranslationGroupLaw.algHom_ext_of_adjoin_eq_top : ∀ {K L : Type u} [Field K] [Algebra k K] [CommRing L] [IsDomain L] [Algebra k L] (S : Set K) (φ ψ : K →ₐ[k] L),
    IntermediateField.adjoin k S = ⊤ → (∀ f ∈ S, φ f = ψ f) → φ = ψ :=
  fun S φ ψ h1 h2 => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationGroupLaw.algHom_ext_of_adjoin_eq_top S φ ψ h1 h2

theorem TranslationGroupLaw.eq_subst_of_isTranslationBy : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' ι : Type} [Finite σ] (q : PowerSeriesHom vk K σ) (τ : PowerSeriesHom vk K σ') (x : σ → K) (ε : σ → Bool)
    (v : ι → K) (T : K) (g : σ → MvPowerSeries σ' K), IsDeformationMap q → IsDeformationMap τ → IsSeparablyGenerated vk (Sum.elim x v) →
    IsTranslationBy q x ε X T → (∀ b, q (v b) = C (v b) ∧ τ (v b) = C (v b)) → (∀ i, constantCoeff (g i) = 0) →
    (∀ i, τ (x i) = if ε i then C (x i) * (1 + C T * g i) else C (x i) + C T * g i) → ∀ f, τ f = subst g (q f) :=
  fun q τ x ε v T g => TranslationGroupLaw.powerSeriesHom_eq_subst_of_isTranslationBy q τ x ε v T g

theorem TranslationGroupLaw.hasGroupLaw_of_isTranslationBy (hA : CoeffSpanProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {ι : Type} (p : LocalPresentation vk K) (x : Fin p.N → K) (v : ι → K),
    IsSeparablyGenerated vk (Sum.elim x v) → IsTranslationBy p.τ x p.ε X p.T → (∀ b, p.τ (v b) = C (v b)) → p.HasGroupLaw :=
  fun p x v => TranslationGroupLaw.hasGroupLaw_of_isSeparablyGenerated hA p x v

end Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion
