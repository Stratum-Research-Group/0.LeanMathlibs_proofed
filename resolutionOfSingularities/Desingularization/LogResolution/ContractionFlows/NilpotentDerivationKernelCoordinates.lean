import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.IntegralCoordinatesExistence
import Desingularization.LogResolution.ContractionFlows.KernelCoordinates
import Desingularization.LogResolution.ContractionFlows.MinCoordOrder
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows

theorem existsKernelCoordinatesOfOrder_of_nilpotentDerivationHasSlice {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hHN : FiberSystems.HasseDerivNormAtOriginEqSupNorm k) (hNS : Desingularization.NonarchimedeanAnalysis.NilpotentDerivationHasSlice.{u} p) : ExistsKernelCoordinatesOfOrder k p := by
  intro j P _ _ _ β T i ord hBig hβ hjac hhom hT hord
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : IsAlgClosed P := hBig.ac
  obtain ⟨⟨T0, _, hT0⟩, hrest⟩ := hHN j P β hBig hβ hjac hhom
  have huniq : ∀ T', IsTaylorExpansionInCoords β T' → T' = T :=
    fun T' hT' => (hT0 T' hT').trans (hT0 T hT).symm
  have H : HasseDerivativeAlong.TaylorMapHypotheses β T p :=
    ⟨hT, huniq, hβ, (hrest T hT).2, hBig.onto, hNS⟩
  let lev : ∀ N, HasseDerivativeAlong.LevelData T i p N := fun N => (HasseDerivativeAlong.nonempty_levelData H i N).some
  obtain ⟨N₀, hst⟩ := HasseDerivativeAlong.exists_norm_coeff_hasseDerivAlong_le_pow H i ord hord lev
  obtain ⟨e, he, hβe⟩ := HasseDerivativeAlong.exists_isIntegralCoordinates_of_hasStableDerivBound H i N₀ (lev N₀) hst
  obtain ⟨c, hc⟩ := HasseDerivativeAlong.exists_isKernelCoordinates_of_isIntegralCoordinates hBig.onto e (lev N₀).m₀ he hβe
  exact ⟨N₀, c, hc⟩

end Desingularization.LogResolution.ArtinSchreierFlows
