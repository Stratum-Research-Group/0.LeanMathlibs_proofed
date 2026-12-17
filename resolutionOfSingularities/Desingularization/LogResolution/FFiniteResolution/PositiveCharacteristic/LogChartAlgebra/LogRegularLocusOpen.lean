import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.UnitFaceProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.OpennessOfLogRegularLocus
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

theorem exists_basicOpen_isLogRegular {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : SubalgebraSpecProperties k) (hGC : LogChartOnBasicOpen k)
    (hCG : LogChartPointHasLogCoord k) {π : IdealSheaf k K} {A R : Subalgebra k K} (hA : IsAffineChart A)
    (hS : ∃ S : Set K, S.Finite ∧ IsGeneratedOn A π S) (hR : R ∈ spec A) (hg : IsLogRegular π R) :
    ∃ s ∈ A, IsUnitIn R s ∧ IsAffineChart (localizationAway A s) ∧ R ∈ spec (localizationAway A s) ∧
      ∀ R0 ∈ spec (localizationAway A s), R0 ∈ spec A ∧ IsLogRegular π R0 := by
  obtain ⟨C⟩ := hg
  obtain ⟨s, hs, hu, a₀, hL⟩ := hGC K π A R hA hR hS C
  have hs0 : s ≠ 0 := hu.2.1
  obtain ⟨hc, hsp⟩ := hB.away_chart hA hs hs0
  refine ⟨s, hs, hu, hc, ?_, fun R0 h0 => ⟨?_, ?_⟩⟩
  · rw [hsp]; exact ⟨hR, hu⟩
  · rw [hsp] at h0; exact h0.1
  · obtain ⟨C', -⟩ := hCG K π _ _ _ _ _ _ _ _ _ hL R0 h0; exact ⟨C'⟩

theorem isOpenIn_setOf_isLogRegular {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : SubalgebraSpecProperties k) (hGC : LogChartOnBasicOpen k)
    (hCG : LogChartPointHasLogCoord k) (hMo : ModelProperties k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {W : BirationalSpace k K} (hW : F.IsNormalizedBlowup W) :
    IsOpenIn {R ∈ W | IsLogRegular (pullback F.X F.π) R} W := by
  obtain ⟨-, hInv, -, ⟨hI, -, -⟩, -⟩ := hMo.var hW
  refine ⟨fun R h => h.1, fun R hR => ?_⟩
  obtain ⟨A, hA, -, hRA, hAW⟩ := hInv R hR.1
  obtain ⟨S, hSf, hSA, -, hSp⟩ := hI A hA hAW
  obtain ⟨s, -, -, hc, hRs, hall⟩ := exists_basicOpen_isLogRegular hB hGC hCG hA ⟨S, hSf, hSA, hSp⟩ hRA hR.2
  exact ⟨localizationAway A s, hc, hRs, fun R0 h0 => ⟨hAW (hall R0 h0).1, (hall R0 h0).2⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.OpennessOfLogRegularLocus
