import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.SeriesExtensionRingHom
import Desingularization.SemistableReduction.SeriesFamilies.GroupLawOfTranslation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem DeformationExtension.forall_algHom_ext_of_isSeparablyGenerated : ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {σ ι : Type} (x : ι → K) (φ ψ : K →ₐ[k] MvPowerSeries σ L),
    IsSeparablyGenerated k x → (∀ f, constantCoeff (φ f) = constantCoeff (ψ f)) → (∀ i, φ (x i) = ψ (x i)) → φ = ψ :=
  fun x φ ψ h1 h2 h3 => DeformationExtension.algHom_ext_of_isSeparablyGenerated x φ ψ h1 h2 h3

theorem DeformationExtension.forall_exists_isDeformation_extending : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ ι : Type} (i : K →ₐ[k] K') (v : ι → K')
    (ψ : K →ₐ[k] MvPowerSeries σ K') (w : ι → MvPowerSeries σ K'), AlgebraicIndependent i.fieldRange v →
    IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ → (∀ f, constantCoeff (ψ f) = i f) →
    (∀ a, constantCoeff (w a) = v a) → ∃ τ : SeriesAlgHom k K' σ, IsDeformation τ ∧ (∀ f, τ (i f) = ψ f) ∧ ∀ a, τ (v a) = w a :=
  fun i v ψ w h1 h2 h3 h4 => DeformationExtension.exists_isDeformation_extending i v ψ w h1 h2 h3 h4

theorem DeformationExtension.forall_algHom_ext_of_adjoin_eq_top : ∀ {K L : Type u} [Field K] [Algebra k K] [CommRing L] [IsDomain L] [Algebra k L] (S : Set K) (φ ψ : K →ₐ[k] L),
    IntermediateField.adjoin k S = ⊤ → (∀ f ∈ S, φ f = ψ f) → φ = ψ :=
  fun S φ ψ h1 h2 => DeformationExtension.algHom_ext_of_adjoin_eq_top S φ ψ h1 h2

theorem DeformationExtension.forall_eq_subst_of_translatesCoords : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' ι : Type} [Finite σ] (q : SeriesAlgHom k K σ) (τ : SeriesAlgHom k K σ') (x : σ → K) (ε : σ → Bool)
    (v : ι → K) (T : K) (g : σ → MvPowerSeries σ' K), IsDeformation q → IsDeformation τ → IsSeparablyGenerated k (Sum.elim x v) →
    TranslatesCoords q x ε X T → (∀ b, q (v b) = C (v b) ∧ τ (v b) = C (v b)) → (∀ i, constantCoeff (g i) = 0) →
    (∀ i, τ (x i) = if ε i then C (x i) * (1 + C T * g i) else C (x i) + C T * g i) → ∀ f, τ f = subst g (q f) :=
  fun q τ x ε v T g => DeformationExtension.eq_subst_of_translatesCoords q τ x ε v T g

theorem DeformationExtension.forall_isGroupLaw_of_translatesCoords (hA : CoeffSpanProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {ι : Type} (p : LocalPresentation k K) (x : Fin p.N → K) (v : ι → K),
    IsSeparablyGenerated k (Sum.elim x v) → TranslatesCoords p.τ x p.ε X p.T → (∀ b, p.τ (v b) = C (v b)) → p.IsGroupLaw :=
  fun p x v => DeformationExtension.isGroupLaw_of_translatesCoords hA p x v

end Desingularization.SemistableReduction.BallFamilies
