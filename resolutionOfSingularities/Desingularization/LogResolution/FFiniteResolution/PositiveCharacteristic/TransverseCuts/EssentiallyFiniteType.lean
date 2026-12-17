import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ResiduePBasisLifts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegreeTrdegFormula
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem essFiniteType_of_mem_spec {A ξ : Subalgebra k K} (hA : A.FG) (hξ : ξ ∈ spec A) : Algebra.EssFiniteType k ξ := by
  have hB := subalgebraSpec_properties k
  have h : A ≤ ξ := (hB.spec_iff.1 hξ).2.1
  obtain ⟨p, _, -, -, hloc⟩ := hB.atPrime h hξ
  letI : Algebra A ξ := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower k A ξ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  haveI : Algebra.EssFiniteType A ξ := Algebra.EssFiniteType.of_isLocalization ξ p.primeCompl
  exact Algebra.EssFiniteType.comp k A ξ

theorem essFiniteType_of_isResidueMap {R ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hR : IsEssentiallyFiniteType R) (hξ : ξ ∈ spec R) (hρ : IsResidueMap ξ ρ) :
    Algebra.EssFiniteType k K' := by
  obtain ⟨A, hA, -, hRA⟩ := hR
  haveI := essFiniteType_of_mem_spec hA ((subalgebraSpec_properties k).trans hRA hξ)
  exact Algebra.EssFiniteType.of_surjective ρ hρ.1

theorem essFiniteType_of_isEssentiallyFiniteType {R : Subalgebra k K} (hR : IsEssentiallyFiniteType R) : Algebra.EssFiniteType k K := by
  obtain ⟨A, hA, hf, -⟩ := hR
  exact Desingularization.LogResolution.FFiniteRings.PDegree.essFiniteType_of_fg_of_isFractionSubalgebra hA hf
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
