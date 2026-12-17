import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.IterateEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

theorem taylor_comp {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : GlobalFrame p j P) (δ : Fin j → G.O) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (δ m : series j P))
    (hdisp : ∀ m, supNorm ((δ m : series j P) - X m) ≤ ρ) (f g : G.O)
    (hg : (g : series j P) = comparison (fun m => (δ m : series j P)) (f : series j P)) :
    comparison (fun m => G.taylor (G.ψ (δ m)) - C (G.ψ (G.u m))) (G.taylor (G.ψ f)) = G.taylor (G.ψ g) := by
  have hgw : residueComparison G δ (isAdmissible_of_norm_le hδ hdisp) hρ0 hρ1 f = g := Subtype.ext hg.symm
  have e := evalAt_eq G hρ0 hρ1 hδ hdisp f
  rw [fstComponent_apply, sndComponent_apply, hgw] at e
  exact e

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
