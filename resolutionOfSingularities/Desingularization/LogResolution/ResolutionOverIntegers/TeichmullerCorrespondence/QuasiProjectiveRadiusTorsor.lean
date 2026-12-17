import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RadiusTorsorSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem passesToRadiusTorsor_of_chartAxioms (k : Type u) [CommRing k] (hb : ChartAxioms k) (hv : VarietyProperties k) (hg : GradingProperties k) (hi : IdealSheafProperties k) (hm : ModelProperties k)
    (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hqo : PassesToOpenModel k) : PassesToRadiusTorsor k := by
  intro K _ _ _ j F J V' N D r K' _ _ _ _ T F' hQP hJ hOpen hne hinvV hr hN hD _ _ hT hTK hX hup hTd
  obtain ⟨F'', hX'', hG'', hπ'', -⟩ :=
    frameOfHomogeneousOpen_of_gradingProperties hb hv hg hi hm K j F (normalizedBlowup F.X J) V' ⟨J, hJ, rfl⟩ hOpen hne hinvV
  obtain ⟨Q⟩ := hqo K j F J V' F'' hQP hJ hOpen hne hinvV hX'' hG'' (fun R _ => by rw [hπ''])
  choose B hBch hBinv hBsp using Q.aff
  exact PassesToRadiusTorsor.nonempty_quasiProjectiveSections_radiusTorsorOfIdeals hb hg hv hk hnf hni F.G V' N D r hr hN hD T hT hTK F' hX hup hTd Q.s B Q.ne
    (fun a => by rw [← hG'']; exact Q.hom a) hBch (fun a => hG'' ▸ hBinv a)
    (fun a => by rw [hBsp a, hX'']) (fun R hR => Q.cover R (hX'' ▸ hR))

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
