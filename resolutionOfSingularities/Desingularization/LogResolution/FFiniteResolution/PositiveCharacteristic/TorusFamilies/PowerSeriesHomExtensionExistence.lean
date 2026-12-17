import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SeriesExtensionHom
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GroupLawOfTranslates
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem PowerSeriesHomExtension.eq_of_generatesOverPthPowers : ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {σ ι : Type} (x : ι → K) (φ ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ L),
    GeneratesOverPthPowers k x → (∀ f, constantCoeff (φ f) = constantCoeff (ψ f)) → (∀ i, φ (x i) = ψ (x i)) → φ = ψ :=
  fun x φ ψ h1 h2 h3 => PowerSeriesHomExtension.ext_of_generatesOverPthPowers x φ ψ h1 h2 h3

theorem PowerSeriesHomExtension.exists_powerSeriesHom_extending : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ ι : Type} (i : K →ₐ[k] K') (v : ι → K')
    (ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K') (w : ι → MvPowerSeries σ K'), AlgebraicIndependent i.fieldRange v →
    IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ → (∀ f, constantCoeff (ψ f) = i f) →
    (∀ a, constantCoeff (w a) = v a) → ∃ τ : PowerSeriesHom k K' σ, IsConstantCoeffSection τ ∧ (∀ f, τ (i f) = ψ f) ∧ ∀ a, τ (v a) = w a :=
  fun i v ψ w h1 h2 h3 h4 => PowerSeriesHomExtension.exists_isConstantCoeffSection_extending i v ψ w h1 h2 h3 h4

theorem PowerSeriesHomExtension.algHom_ext_of_adjoin_eq_top : ∀ {K L : Type u} [Field K] [Algebra k K] [CommRing L] [IsDomain L] [Algebra k L] (S : Set K) (φ ψ : K →ₐ[k] L),
    IntermediateField.adjoin k S = ⊤ → (∀ f ∈ S, φ f = ψ f) → φ = ψ :=
  fun S φ ψ h1 h2 => PowerSeriesHomExtension.eq_of_adjoin_eq_top_of_eqOn S φ ψ h1 h2

theorem PowerSeriesHomExtension.eq_subst_of_translates : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' ι : Type} [Finite σ] (q : PowerSeriesHom k K σ) (τ : PowerSeriesHom k K σ') (x : σ → K) (ε : σ → Bool)
    (v : ι → K) (T : K) (g : σ → MvPowerSeries σ' K), IsConstantCoeffSection q → IsConstantCoeffSection τ → GeneratesOverPthPowers k (Sum.elim x v) →
    Translates q x ε X T → (∀ b, q (v b) = C (v b) ∧ τ (v b) = C (v b)) → (∀ i, constantCoeff (g i) = 0) →
    (∀ i, τ (x i) = if ε i then C (x i) * (1 + C T * g i) else C (x i) + C T * g i) → ∀ f, τ f = subst g (q f) :=
  fun q τ x ε v T g => PowerSeriesHomExtension.apply_eq_subst_apply_of_translates q τ x ε v T g

theorem PowerSeriesHomExtension.isGroupLaw_of_translates (hA : PowerSeriesMapProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {ι : Type} (p : LocalPresentation k K) (x : Fin p.N → K) (v : ι → K),
    GeneratesOverPthPowers k (Sum.elim x v) → Translates p.τ x p.ε X p.T → (∀ b, p.τ (v b) = C (v b)) → p.IsGroupLaw :=
  fun p x v => PowerSeriesHomExtension.isGroupLaw_of_generatesOverPthPowers_of_translates hA p x v

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
