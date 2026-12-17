import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IdealSheafSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts

theorem one_mem_spanIn_of_isUnitIn_mem {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {T : Set K}
    {a : K} (ha : a ∈ spanIn R T) (hu : IsUnitIn R a) : (1 : K) ∈ spanIn R T := by
  have e1 : (1 : K) = (⟨a⁻¹, hu.2.2⟩ : R) • a := by
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact (inv_mul_cancel₀ hu.2.1).symm
  rw [e1]
  exact Submodule.smul_mem _ _ ha

theorem not_mem_of_one_mem_closedSubsetIdeal {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}}
    [IsIntegral S] (M : FunctionFieldModel S k K) (B : Closeds S) (y : S) (h : (1 : K) ∈ M.closedSubsetIdeal B (M.point y)) : y ∉ B := by
  intro hy
  apply LogRegularFrames.not_mem_support_of_one_mem_idealOfSheaf M _ y h
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact hy

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer
