import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.QuotientValuationPoint
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GenericTranslate
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem eq_on_of_mem_spec_of_eq_on : ∀ {K : Type u} [Field K] [Algebra k K] {R ξ : Subalgebra k K} {ν ν' : K → ℝ}, ξ ∈ spec R → IsNonarchimedeanMulSeminorm ξ ν → IsNonarchimedeanMulSeminorm ξ ν' →
    (∀ f ∈ R, ν f = ν' f) → ∀ f ∈ ξ, ν f = ν' f :=
  isNonarchimedeanMulSeminorm_ext_of_mem_spec (k := k)

theorem exists_seminormPoint_extending : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {ν : K → ℝ}, IsNonarchimedeanMulSeminorm R ν → ∃ η : SeminormPoint k K, η.R ∈ spec R ∧
    (∀ f ∈ R, η.v f = ν f) ∧ ∃ ξ ∈ spec R, η.HasCenterOn ξ ∧ ∀ f ∈ R, IsUnitIn ξ f ↔ ν f = 1 :=
  exists_seminormPoint_of_isNonarchimedeanMulSeminorm (k := k)

theorem seminormPoint_eq_of_eq_on_of_mem_spec : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {η η' : SeminormPoint k K}, η.R ∈ spec R → η'.R ∈ spec R →
    (∀ f ∈ R, η.v f = η'.v f) → η = η' :=
  eq_of_support_mem_spec_of_toFun_eq_on (k := k)

theorem isGenericTranslate_of_eq_gaussNorm : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {z ξ : Subalgebra k K} {w η : SeminormPoint k K} (τ : K → MvPowerSeries σ K),
    IsNoetherianRing z → Preserves τ z → w.HasCenterOn z → η.HasCenterOn ξ → ξ ∈ spec z → (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (τ f)) → IsGenericTranslate τ z ξ :=
  isGenericTranslate_of_hasCenter (k := k)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints
