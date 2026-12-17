import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FaceSpecGoodChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FaceSpecPositiveOrthant
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceIdeal Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LogStratifiedSpace

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem faceStrataIrreducible : FaceStrataIrreducible.{u} p := by
  intro K _ _ _ F nD D V h R hR C G hG hface
  by_cases h1 : (1 : K) ∈ pullback F.X F.π R
  · have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := inferInstance
    obtain ⟨⟨hpt, hC⟩, -⟩ := h.2.2.2.2 R hR
    rcases hC with ⟨-, hsnc, -⟩ | ⟨A, r, Q, e, α, β, -, hRA, -, hb, hnu⟩
    · obtain ⟨C₀, hs⟩ := hsnc
      have hπR : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R ⊆ R :=
        Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.isCoherentIdeal_apply_subset h.2.2.1 (BoundaryIdealCoherence.isCoherentIdeal_boundaryIdealWithDivisors h) hR
      exact exists_spec_face_of_isPositiveOrthant hpt hπR C₀ hs C G hG hface
    · exfalso
      rw [(hb R hRA).1] at h1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
      have hc' : (c : K) * unitMonomial e α = 1 := hc
      have hne : unitMonomial e α ≠ 0 := Units.ne_zero _
      refine hnu.2 ⟨hnu.1, hne, ?_⟩
      have hci : (unitMonomial e α)⁻¹ = c := (eq_inv_of_mul_eq_one_left hc').symm
      rw [hci]
      exact c.2
  · exact FaceIdeal.exists_spec_face_of_isGoodChartSpace h hR h1 C G hG hface

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
