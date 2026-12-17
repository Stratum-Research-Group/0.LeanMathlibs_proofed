import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.LimitOfApproximations
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SwapVariables
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.NormalizedOrder
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting

theorem isPthPower_of_forall_partialDeriv_eq_zero {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hHN : HullDynamics.hullNeighborhood k) (hNS : AdditiveCurves.nilpotentSlice.{u} p) : ValuationCriterion k p := by
  intro j P _ _ _ β T i ord hBig hβ hjac hhom hT hord
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : IsAlgClosed P := hBig.ac
  obtain ⟨⟨T0, _, hT0⟩, hrest⟩ := hHN j P β hBig hβ hjac hhom
  have huniq : ∀ T', IsBoundedTaylorSeries β T' → T' = T := fun T' hT' => (hT0 T' hT').trans (hT0 T hT).symm
  have H : HasseDerivatives.ExtensionHypotheses β T p :=
    ⟨hT, huniq, hβ, (hrest T hT).2, hBig.onto, hNS⟩
  let lev : ∀ N, HasseDerivatives.LevelData T i p N := fun N => (HasseDerivatives.isScalarTower H i N).some
  obtain ⟨N₀, hst⟩ := HasseDerivatives.order_invariant H i ord hord lev
  obtain ⟨e, he, hβe⟩ := HasseDerivatives.exists_limit H i N₀ (lev N₀) hst
  obtain ⟨c, hc⟩ := HasseDerivatives.coord_valuation_eq hBig.onto e (lev N₀).m₀ he hβe
  exact ⟨N₀, c, hc⟩

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
