import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorTailReindexing
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalIdealOperations
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalityTransfer

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem sncOfLogBlowupNearComponents : ExistsPointCentredOnComponent.{u} p → SncOfSncForSubdivisorLogBlowup.{u} p → SncOfLogBlowupNearComponents.{u} p := by
  intro hC hK3 K _ _ _ F hF m D hDD _hDS W V₀ V₁ V₂ C hW hWsnc hV₂snc hV₂pr hW₂ hLog hV₀W hV₀V₁ hNear hCD
    R hR h1
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  by_cases hon : ∃ O ∈ D 0, R ≤ O
  swap
  · exact isSncWithDivisors_of_tail_off_first_component p K (pullback F.X F.π) D R (fun O hO h => hon ⟨O, hO, h⟩) (hWsnc R hR h1)
  obtain ⟨O, hO, hRO⟩ := hon
  obtain ⟨w, hwL, hwc, hwO⟩ := hC K F true hF D hDD W hW R hR h1 0 O hO hRO
  have hwC : w ∈ C := hCD w hwL ⟨O, hO, hwO⟩
  obtain ⟨-, U, -, hCU, hUL⟩ := hNear
  have hwt : w ∈ F.tube V₀ := hUL ⟨hCU hwC, hwL⟩
  obtain ⟨-, -, R', hR'V₀, hwc'⟩ := hwt
  obtain ⟨hWv, -, -, -, -, -⟩ := hM.var (K := K) hW
  have hRR' : R = R' := (hM.centre hW hwL.1).unique ⟨hR, hwc⟩ ⟨hV₀W.1 hR'V₀, hwc'⟩
  have hRV₀ : R ∈ V₀ := hRR' ▸ hR'V₀
  have hRV₁ : R ∈ V₁ := hV₀V₁.1 hRV₀
  obtain ⟨W₂, hW₂m, hV₂W₂⟩ := hW₂
  obtain ⟨hW₂v, -, hW₂mod, -, -, -⟩ := hM.var (K := K) hW₂m
  have hV₂ : ∀ R ∈ V₂, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback F.X F.π) D R := fun R hR => by
    by_cases h1' : (1 : K) ∈ pullback F.X F.π R
    · exact isSncWithDivisors_of_off_boundary p K F D hF hDD W₂ hW₂m R (hV₂W₂.1 hR) h1'
    · exact ⟨hV₂snc R hR h1', hV₂pr R hR⟩
  have hSub := isLogBlowup_of_isLogBlowup_tail p K (pullback F.X F.π) D V₂ V₁
  have hLog' := hSub.2.1.1 hLog
  obtain ⟨J, -, -, -, hV₁eq⟩ := hLog
  have hRn : R ∈ normalizedBlowup V₂ J := hV₁eq ▸ hRV₁
  obtain ⟨R₂, hR₂, j, -, -, A, -, -, hd⟩ := hRn
  have hloc : IsLocalSubalgebra R := isLocalSubalgebra_of_mem_of_isNormalVariety hB hWv hR
  have hR₂W₂ : R₂ ∈ W₂ := hV₂W₂.1 hR₂
  have hpr : IsPrincipalAt (pullback F.X F.π) R := by
    obtain ⟨g, hg⟩ := hV₂pr R₂ hR₂
    refine ⟨g, ?_⟩
    rw [← hI.pull_pull F.var hW₂v hW₂mod.1 hloc ⟨R₂, hR₂W₂, hd⟩, hI.pull_at hW₂v hR₂W₂ hloc hd, hg,
      spanIn_spanIn_of_le hd.1]
  have hsncR : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback F.X F.π) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D (Finset.univ.erase 0)) R :=
    (hSub.2.2 R).1 ⟨hWsnc R hR h1, hpr⟩
  exact (hK3 K F D hF hDD W₂ V₂ hW₂m hV₂W₂ hV₂ (Finset.univ.erase 0) V₁ hLog' R hRV₁ hsncR).1

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
