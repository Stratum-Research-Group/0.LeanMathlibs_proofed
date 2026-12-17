import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels
import Desingularization.Ultralimits.UltralimitField
import Desingularization.Ultralimits.DeterminantNearOne
universe u
namespace Desingularization.LogResolution.FiberSystems

theorem existsUltralimit : ExistsUltralimit.{u} := by
  intro ι H _ _ U
  exact ⟨Desingularization.Ultralimits.UltralimitNorm.UltralimitField H U, inferInstance, inferInstance, Desingularization.Ultralimits.UltralimitNorm.boundedSubring H, Desingularization.Ultralimits.UltralimitNorm.toUltralimitField H U,
    Desingularization.Ultralimits.UltralimitNorm.toUltralimitField_surjective H U, fun x => Iff.rfl, fun x => Desingularization.Ultralimits.UltralimitNorm.tendsto_norm_toUltralimitField U x⟩

theorem existsLimitLatticeOfBoundedDet : ExistsLimitLatticeOfBoundedDet.{u} := by
  intro j P _ _ hP A B c hc hAB hrec hdet
  have h : Desingularization.Ultralimits.UltralimitNorm.IntegralMatrixProductSeq A B c :=
    ⟨hc, fun n a b => (hAB n a b).1, fun n a b => (hAB n a b).2, hrec, hdet⟩
  exact h.exists_mul_inv_integral_norm_det_near_one hP.sph hP.onto

end Desingularization.LogResolution.FiberSystems
