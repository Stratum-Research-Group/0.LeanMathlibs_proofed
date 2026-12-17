import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ConductorBlowupProperties
import Desingularization.HironakaResolution.Blowup.BlowupBasic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem sigmaIsEffectiveCartierOfComap : SigmaIsEffectiveCartierOfComap.{u} := by
  intro ι _ W E hE z
  obtain ⟨⟨i, w⟩, rfl⟩ := (sigmaMk W).surjective z
  rw [sigmaMk_mk]
  obtain ⟨U, f, hwU, hf, hEU⟩ := hE i w
  let U' : (∐ W).affineOpens :=
    ⟨Sigma.ι W i ''ᵁ U.1, U.2.image_of_isOpenImmersion (Sigma.ι W i)⟩
  have hc := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion E (Sigma.ι W i) U
  rw [hEU] at hc
  let φ := ((Sigma.ι W i).appIso U.1).inv.hom
  have hsurj : Function.Surjective φ :=
    ((Sigma.ι W i).appIso U.1).symm.commRingCatIsoToRingEquiv.surjective
  refine ⟨U', φ f, ⟨w, hwU, rfl⟩,
    Desingularization.Blowup.map_mem_nonZeroDivisors_of_iso ((Sigma.ι W i).appIso U.1).symm hf, ?_⟩
  calc E.ideal U' = ((E.ideal U').comap φ).map φ :=
        (Ideal.map_comap_of_surjective φ hsurj _).symm
    _ = (Ideal.span {f}).map φ := by rw [hc]
    _ = Ideal.span {φ f} := by rw [Ideal.map_span, Set.image_singleton]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
