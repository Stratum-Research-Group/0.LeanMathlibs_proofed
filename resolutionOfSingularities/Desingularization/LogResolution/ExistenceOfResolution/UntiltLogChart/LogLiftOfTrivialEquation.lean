import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.LogLiftOfSmallerChart
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinateConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftOfTrivialEquation
section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsLogLiftRefiningChart (k : Type u) [CommRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsLogLiftRefiningChart k := by
  intro hepi K _ _ _ j F U U' c c' R R' hR hR' hRR' hdomu hAR' h1 hmono
  obtain ⟨c'', L, h1', h2, h3, hg, hFT, hn⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.exists_logLift_of_le.{u, u} k K j F U U' c c' R R' hR hR' hRR' hdomu hAR' h1 hmono
  exact ⟨c'', L, h1', h2, h3, fun _ hg' => hg hg',
    fun ⟨f, _⟩ ⟨f', hf'⟩ => hFT f f' hf' (fun B _ g1 g2 => hepi B g1 g2), hn⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsLogLiftOfTrivialEquation (kb : Type u) [CommRing kb] : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsLogLiftOfTrivialEquation kb := by
  intro K _ _ _ j F U U' c c' R R' _ hg' hR hR' hRR' hdomu hAR' h1 hmono
  obtain ⟨c'', L, h1', h2, h3, hg, hFT, hn⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.exists_logLift_of_le.{u, 0} kb K j F U U' c c' R R' hR hR' hRR' hdomu hAR' h1 hmono
  exact ⟨c'', L, hg hg', h1', h2, h3,
    fun hf' => hFT (Int.castRingHom c.S) (Int.castRingHom c'.S) hf'
      (fun B _ g1 g2 => RingHom.ext_int g1 g2), hn⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftOfTrivialEquation
