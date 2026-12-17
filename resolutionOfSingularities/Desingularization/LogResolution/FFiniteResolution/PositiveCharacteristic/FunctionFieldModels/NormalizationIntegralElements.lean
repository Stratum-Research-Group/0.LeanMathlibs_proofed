import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

theorem mem_normalization_of_isIntegral (A : Subalgebra k K) (x : K) (hx : IsIntegral (GlobalPresentations.normalization A) x) :
    x ∈ GlobalPresentations.normalization A := by
  refine Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.2 ?_
  letI : Algebra A (GlobalPresentations.normalization A) :=
    (Subalgebra.inclusion fun y hy => Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.2
      (isIntegral_algebraMap (R := A) (x := (⟨y, hy⟩ : A)))).toRingHom.toAlgebra
  haveI : IsScalarTower A (GlobalPresentations.normalization A) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral A (GlobalPresentations.normalization A) :=
    ⟨fun y => (isIntegral_algebraMap_iff (B := K)).1
      (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.1 y.2)⟩
  exact isIntegral_trans x hx

theorem eq_of_mem_spec_of_dominates {R R' : Subalgebra k K} (hR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) (h : R' ∈ GlobalPresentations.spec R)
    (hd : GlobalPresentations.Dominates R' R) : R' = R := by
  refine le_antisymm (fun y hy => ?_) hd.1
  obtain ⟨-, -, hy'⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 h
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hy' y hy
  have hbR : IsUnitIn R b := by
    by_contra hn
    exact (hd.2 ⟨hb, hn⟩).2 hu
  rw [div_eq_mul_inv]
  exact mul_mem ha hbR.2.2

theorem mem_of_isIntegral_of_isIntegrallyClosed {R : Subalgebra k K} (hF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsFractionSubalgebra R) (h : IsIntegrallyClosed R)
    (x : K) (hx : IsIntegral R x) : x ∈ R := by
  haveI := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isFractionRing_of_isFractionSubalgebra hF
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 hx
  exact y.2

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels
