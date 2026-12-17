import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.FreeOfDistinguishedCoord
import Desingularization.SemistableReduction.PthRootSeries.KernelCoordinatesOfIntegralSystem
import Desingularization.SemistableReduction.PthRootSeries.MinCoordOrder
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs

theorem existsKernelCoordinates_of_hasseDerivNormAtOrigin {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hHN : UniversalPolydiscs.HasseDerivNormAtOrigin k) (hNS : Desingularization.NonarchimedeanAnalysis.NilpotentDerivationHasSlice.{u} p) : ExistsKernelCoordinates k p := by
  intro j P _ _ _ β T i ord hBig hβ hjac hhom hT hord
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : IsAlgClosed P := hBig.ac
  obtain ⟨⟨T0, _, hT0⟩, hrest⟩ := hHN j P β hBig hβ hjac hhom
  have huniq : ∀ T', IsTaylorExpansionInCoords β T' → T' = T :=
    fun T' hT' => (hT0 T' hT').trans (hT0 T hT).symm
  have H : HasseDerivativeAlong.TaylorMapHypotheses β T p :=
    ⟨hT, huniq, hβ, (hrest T hT).2, hBig.onto, hNS⟩
  let lev : ∀ N, HasseDerivativeAlong.LevelCoordinates T i p N := fun N => (HasseDerivativeAlong.nonempty_levelCoordinates H i N).some
  obtain ⟨N₀, hst⟩ := HasseDerivativeAlong.eventually_norm_coeff_hasseDerivAlong_le H i ord hord lev
  obtain ⟨e, he, hβe⟩ := HasseDerivativeAlong.exists_isIntegralCoordinateSystem_subst_free_of_distinguished H i N₀ (lev N₀) hst
  obtain ⟨c, hc⟩ := HasseDerivativeAlong.exists_isKernelCoordinates_of_isIntegralCoordinateSystem hBig.onto e (lev N₀).m₀ he hβe
  exact ⟨N₀, c, hc⟩

end Desingularization.SemistableReduction.ArtinSchreierDiscs
