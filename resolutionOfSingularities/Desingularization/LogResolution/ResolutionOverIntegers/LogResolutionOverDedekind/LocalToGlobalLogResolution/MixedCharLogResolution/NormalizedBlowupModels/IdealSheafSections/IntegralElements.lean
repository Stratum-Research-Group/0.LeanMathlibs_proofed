import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses

theorem mem_normalization_of_isIntegral (A : Subalgebra k K) (x : K) (hx : IsIntegral (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) x) :
    x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A := by
  refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_normalization.2 ?_
  letI : Algebra A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) :=
    (Subalgebra.inclusion fun y hy => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_normalization.2
      (isIntegral_algebraMap (R := A) (x := (⟨y, hy⟩ : A)))).toRingHom.toAlgebra
  haveI : IsScalarTower A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) :=
    ⟨fun y => (isIntegral_algebraMap_iff (B := K)).1
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_normalization.1 y.2)⟩
  exact isIntegral_trans x hx

theorem eq_of_mem_spec_of_dominates {R R' : Subalgebra k K} (hR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra R) (h : R' ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R)
    (hd : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' R) : R' = R := by
  refine le_antisymm (fun y hy => ?_) hd.1
  obtain ⟨-, -, hy'⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_iff.1 h
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hy' y hy
  have hbR : IsUnitIn R b := by
    by_contra hn
    exact (hd.2 ⟨hb, hn⟩).2 hu
  rw [div_eq_mul_inv]
  exact mul_mem ha hbR.2.2

theorem mem_of_isIntegral_of_isIntegrallyClosed {R : Subalgebra k K} (hF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField R) (h : IsIntegrallyClosed R)
    (x : K) (hx : IsIntegral R x) : x ∈ R := by
  haveI := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isFractionRing_of_isFractionField hF
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 hx
  exact y.2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel
