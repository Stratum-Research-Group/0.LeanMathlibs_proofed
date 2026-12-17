import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegralHomogeneousComponents
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum

universe u

theorem normalizationIsHomogeneous (k : Type u) [CommRing k] : NormalizationIsHomogeneous k := by
  intro K K' _ _ _ _ _ _ F₀ l X' A hA hB
  classical
  intro x hx
  have hxI : IsIntegral A x := GradedNormalization.mem_normalization_iff.1 hx
  obtain ⟨r, rfl⟩ := GradedNormalization.exists_coeRingHom_eq_of_mem_iSup X'.F.G (hB _ hxI)
  rw [GradedNormalization.coeRingHom_eq_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  refine Submodule.mem_iSup_of_mem m ?_
  refine Submodule.mem_inf.2 ⟨(r m).2, ?_⟩
  exact GradedNormalization.mem_normalization_iff.2 (GradedNormalization.isIntegral_coe_apply_of_isIntegral X'.F.G hA r hxI m)

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
