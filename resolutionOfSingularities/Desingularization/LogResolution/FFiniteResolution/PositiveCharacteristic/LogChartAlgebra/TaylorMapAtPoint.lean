import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace TaylorRescaling
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_of_mul_eq {σ : Type} (R : Subalgebra k K) (F G H : MvPowerSeries σ K) (hG : HasCoeffsIn R G)
    (hH : HasCoeffsIn R H) (hu : IsUnitIn R (constantCoeff G)) (hFG : F * G = H) : HasCoeffsIn (R : Set K) F := by
  let G' : MvPowerSeries σ R := fun d => ⟨coeff d G, hG d⟩
  let H' : MvPowerSeries σ R := fun d => ⟨coeff d H, hH d⟩
  have hg0 : constantCoeff G ≠ 0 := hu.2.1
  let u : Rˣ := ⟨⟨constantCoeff G, hu.1⟩, ⟨(constantCoeff G)⁻¹, hu.2.2⟩,
    Subtype.ext (by simp [mul_inv_cancel₀ hg0]), Subtype.ext (by simp [inv_mul_cancel₀ hg0])⟩
  have hGc : constantCoeff G' = u := by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff 0 G = constantCoeff G
    rw [coeff_zero_eq_constantCoeff_apply]
  have hmG : map R.val.toRingHom G' = G := by
    ext d; rw [coeff_map]; rfl
  have hmH : map R.val.toRingHom H' = H := by
    ext d; rw [coeff_map]; rfl
  have hF : F = map R.val.toRingHom (H' * invOfUnit G' u) := by
    have h1 : G * map R.val.toRingHom (invOfUnit G' u) = 1 := by
      rw [← hmG, ← map_mul, mul_invOfUnit G' u hGc, map_one]
    rw [map_mul, hmH, ← hFG, mul_assoc, h1, mul_one]
  intro d
  rw [hF, coeff_map]
  exact (coeff d (H' * invOfUnit G' u)).2

end TaylorRescaling

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
