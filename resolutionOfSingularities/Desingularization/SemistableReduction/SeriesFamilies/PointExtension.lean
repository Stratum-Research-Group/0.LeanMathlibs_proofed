import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.PointOfSeminorm
import Desingularization.SemistableReduction.SeriesFamilies.GenericTranslateOfGaussNorm
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem eq_on_localization_of_eq : ∀ {K : Type u} [Field K] [Algebra k K] {R ξ : Subalgebra k K} {ν ν' : K → ℝ}, ξ ∈ Desingularization.LogRegularModels.spec R → IsNonarchimedeanMulSeminorm ξ ν → IsNonarchimedeanMulSeminorm ξ ν' →
    (∀ f ∈ R, ν f = ν' f) → ∀ f ∈ ξ, ν f = ν' f :=
  eqOn_of_mem_spec_of_eqOn (k := k)

theorem exists_point_extending : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {ν : K → ℝ}, IsNonarchimedeanMulSeminorm R ν → ∃ η : Desingularization.LogRegularModels.SeminormPoint k K, η.R ∈ Desingularization.LogRegularModels.spec R ∧
    (∀ f ∈ R, η.v f = ν f) ∧ ∃ ξ ∈ Desingularization.LogRegularModels.spec R, η.HasCenter ξ ∧ ∀ f ∈ R, Desingularization.LogRegularModels.IsUnitIn ξ f ↔ ν f = 1 :=
  exists_point_of_isNonarchimedeanMulSeminorm (k := k)

theorem point_ext_of_eq_on : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {η η' : Desingularization.LogRegularModels.SeminormPoint k K}, η.R ∈ Desingularization.LogRegularModels.spec R → η'.R ∈ Desingularization.LogRegularModels.spec R →
    (∀ f ∈ R, η.v f = η'.v f) → η = η' :=
  point_eq_of_mem_spec_of_eqOn (k := k)

theorem isGenericTranslate_of_gaussNorm_eq : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {z ξ : Subalgebra k K} {w η : Desingularization.LogRegularModels.SeminormPoint k K} (τ : K → MvPowerSeries σ K),
    IsNoetherianRing z → PreservesCoeffs τ z → w.HasCenter z → η.HasCenter ξ → ξ ∈ Desingularization.LogRegularModels.spec z → (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm w (τ f)) → IsGenericTranslate τ z ξ :=
  isGenericTranslate_of_eq_gaussNorm (k := k)
end Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints
