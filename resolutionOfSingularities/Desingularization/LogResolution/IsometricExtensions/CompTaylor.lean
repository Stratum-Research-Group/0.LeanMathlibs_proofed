import Desingularization.LogResolution.IsometricExtensions.TaylorThenSubstDeckEq
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem comp_taylor_eq_taylor_of_eq_comp {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) (f g : G.O)
    (hg : (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => G.taylor (G.ψ (δ m)) - C (G.ψ (G.u m))) (G.taylor (G.ψ f)) = G.taylor (G.ψ g) := by
  have hgw : substBoundedRingHom G δ (isAdmissibleSubst_of_supNorm_sub_X_le hδ hdisp) hρ0 hρ1 f = g := Subtype.ext hg.symm
  have e := taylorThenSubstDeck_eq_substThenTaylor G hρ0 hρ1 hδ hdisp f
  rw [taylorThenSubstDeck_apply, substThenTaylor_apply, hgw] at e
  exact e

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
