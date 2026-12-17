import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.TwistedRingHom
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.TwistedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.TwistedPrime
section

universe u

section

section
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [IsDomain O]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
variable {n : ℕ} (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading kb Kb n) (τ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint Vp kb Kb) (χ : (Fin n → ℤ) → FractionRing O)
variable (B : Subalgebra kb Kb) (hB : G.IsHomogeneous B) (hBP : B ≤ τ.R)
  (hχ : ∀ l m, χ (l + m) = χ l * χ m) (hχ0 : χ 0 = 1)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.twistedPrime : Ideal B := RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.twistedRingHom G τ χ B hB hBP hχ hχ0)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.instIsPrimeTwistedPrime : (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.twistedPrime G τ χ B hB hBP hχ hχ0).IsPrime := RingHom.ker_isPrime _

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.TwistedPrime
