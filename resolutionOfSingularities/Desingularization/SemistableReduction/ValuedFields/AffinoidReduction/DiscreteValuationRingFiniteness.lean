import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.MaximalCompleteness
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.FieldTaylorExpansion
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ThetaBases

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem dvr_finiteness {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hRel : definingRelation k p) (hChartTargetRing : chartTargetRing k p .inv) (hChartPropertyDatum : chartPropertyDatum k p .inv) (hSK : separableSubfield k p)
    (hGlobalFrame : GlobalFrames.ExistsGlobalFrame k p) (hLR : GlobalFrames.ExistsReduction k p) (hFH : GlobalFrames.HasPropertyOfFinite k p) (hW : DimensionThree.ExistsWindow.{u} p)
    (hT : HullDynamics.towerOfExtensions.{u} p) (hUE : HullDynamics.universalExtension.{u}) (hBE : HullDynamics.largeExtension.{u} k) : FiniteDomain k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hFr hsj Y _hD F Δ hΔ
  obtain ⟨-, -, -, h4, h5, h6⟩ := hChartTargetRing K P v η n t s j hj hv hFr hsj Y
  obtain ⟨G⟩ := hGlobalFrame j P Y.T.big
  obtain ⟨β, hβ, hChartProperty⟩ := hChartPropertyDatum K P v η n t s j hj hv hFr hsj Y G
  obtain ⟨r, b₃, hB3⟩ := hRel K P η n 0 j (n - j) Y.T hFr.vff.1
  have hsep := hSK K P v η n t s j hj hv hFr hsj Y F r b₃ hB3
  have hFr' := isFramed Y G h4 h6 β hβ F Δ.b b₃ Δ.b_sep hB3.sep
  have hWin := exists_solution Y G hW h4 h6 β hβ F Δ hΔ b₃
  have hS1 := separable_at_one Y G hBE hUE h4 h5 h6 β hβ F Δ b₃ hsep
  obtain ⟨c, hc, hSc⟩ := hLR j P G β hChartProperty F.M (Δ.r + r) (thetaModule Y G F) (thetaBasis Y G Δ.b b₃) hFr' hWin hS1
  have hFib := hFH j P G β hChartProperty F.M (Δ.r + r) (thetaModule Y G F) (thetaBasis Y G Δ.b b₃) c hFr' hWin hc hSc
  have hβ' : (fun m => (β m : series j P)) = Y.β' := funext hβ
  rw [hβ'] at hFib
  exact finite_pairs hT Y.T.big Y.S hj Y.st hFib

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
