import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorsorBlowupHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.TorsorBlowupLifting
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
universe u

variable (k : Type u) [CommRing k]

theorem tubeLiftsToTorsor (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hM : ModelProperties k) (hp : ValuativePointProperties k) (hTC : RadiusTorsorChartsCover k) :
    TubeLiftsToTorsor k := by
  intro K K' _ _ _ _ _ _ _ _ j F W Vt Nn Dd r T F' mp hS w hw
  obtain ⟨hW, hVt, hne, hinv, -, hr, htors, hisT, -, -, -⟩ := hS
  obtain ⟨htr, hadj, hX, hπ, -, -, -, -⟩ := hisT
  obtain ⟨hwX, h1π, Rc, hRc, hc⟩ := hw
  obtain ⟨hWv, -, -, -, -, hiff⟩ := hM.var hW
  have hwW : w.R ∈ W := ((hiff w.R).2 ⟨hwX, h1π⟩).1
  have hwV : w.R ∈ Vt := OpenFrame.point_mem_of_isCentredAt_of_isOpenSubspace hB hV hWv hVt hRc hc hwW
  obtain ⟨A, m₁, m₂, hD, hRcA⟩ :=
    hTC K j F W Vt Nn Dd r ⟨hW, hVt, hne, hinv, hr, htors⟩ Rc hRc
  obtain ⟨hA, -, hAV, hm1A, hm2A, -, -, hgen⟩ := id hD
  have hARc : A ≤ Rc := (hB.spec_iff.1 hRcA).2.1
  have hAR : A ≤ w.R := hARc.trans hc.1
  have hwA : w.R ∈ spec A := hV.chart_mem hWv (hAV.trans hVt.1) hwW hAR
  have hA1 : ∀ a ∈ A, w.v a ≤ 1 := fun a ha => (hc.2 a (hARc ha)).1
  have h1pull : (1 : K) ∈ pullback F.X F.π w.R :=
    Submodule.subset_span ⟨w.R, hwX, RadiusTorsor.dominates_refl _, h1π⟩
  have hone : ∀ {I : IdealSheaf k K} {m₀ : K}, (∃ m ∈ boundaryMonoid (pullback F.X F.π) w.R, I w.R = spanIn w.R {m}) →
      I w.R = spanIn w.R {m₀} → m₀ ∈ w.R → IsUnitIn w.R m₀ := by
    intro I m₀ hex hI hm0
    obtain ⟨m, hm, hIm⟩ := hex
    obtain ⟨-, n, hn⟩ := hm.2.2 h1pull
    rw [one_pow, ← hIm, hI] at hn
    exact isUnitIn_of_one_mem_spanIn hm0 hn
  have hu1 : IsUnitIn w.R m₁ := hone ((htors.2.2.2.2.2 w.R hwV).1) (hgen w.R hwA).1 (hAR hm1A)
  have hu2 : IsUnitIn w.R m₂ := hone ((htors.2.2.2.2.2 w.R hwV).2) (hgen w.R hwA).2 (hAR hm2A)
  obtain ⟨w', hw'C, hres, Rw, hRw, hcen⟩ :=
    exists_lift_mem_spec_radiusTorsorChart hB hp w htr hadj hA hwA hA1 hr hm1A hm2A hu1 hu2
  have hw'X : w'.R ∈ F'.X := by
    rw [hX]
    exact ⟨A, m₁, m₂, hD, hw'C⟩
  refine ⟨w', ⟨hw'X, ?_, Rw, by rw [hX]; exact ⟨A, m₁, m₂, hD, hRw⟩, hcen⟩, hres⟩
  rw [hπ _ hw'X]
  refine Submodule.subset_span ⟨1, ⟨w.R, hwV, ?_, h1pull⟩, map_one _⟩
  rw [← hres.1]
  exact RadiusTorsor.dominates_refl _

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.TorsorBlowupLifting
