import Foliation.AllRanks.Local.TowerCharts.ResidueCoordinatesInBaseField
import Foliation.AllRanks.Local.TowerCharts.ChartConclusionPartsWithoutDensity

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts

theorem galoisTowerAndAction_of_rationalChartSetting {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] [Field E] [Algebra k E] {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D} (h : RationalChartSetting n ρ D C) :
    GaloisTowerAndAction D C := by
  obtain ⟨hV, -, hR⟩ := h
  have hR' := hR
  obtain ⟨hCh, hA, hB, hQ, hS4⟩ := hR'
  refine ⟨⟨ktil_finiteDimensional hV hA hB, ktil_isGalois hV hA hB hS4⟩, exists_div_R_of_mem_chartGaloisExtension hV hCh hA hB hS4, ?_⟩
  intro τ
  refine ⟨fun j => τ.commutes ⟨C.transcendenceBasis j, tt_mem_K hV hR j⟩, fun i => algHom_xPrimeE_eq_root_mul (τ : E →ₐ[D.K] E) hA i,
    fun i => algHom_sigmaE_eq_root_mul (τ : E →ₐ[D.K] E) hV hA hS4 i, fun p => algHom_uE_eq (τ : E →ₐ[D.K] E) hV hA hB hS4 p⟩

theorem galoisTowerAndActionHolds : GaloisTowerAndActionHolds.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => galoisTowerAndAction_of_rationalChartSetting h

theorem galoisTowerAndActionHoldsDense : GaloisTowerAndActionHoldsDense.{u} := galoisTowerAndActionHoldsDense_of_holds galoisTowerAndActionHolds

end Foliation.AllRanks.Local.TowerCharts
