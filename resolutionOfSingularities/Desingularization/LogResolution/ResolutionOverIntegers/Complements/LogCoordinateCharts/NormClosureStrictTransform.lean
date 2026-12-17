import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ]

noncomputable def compositeResidueMap {L K' M : Type u} [Field L] [Algebra Λ L] [Field K'] [Algebra Λ K'] [Field M] [Algebra Λ M]
    {η ξ : Subalgebra Λ L} (h : ξ ≤ η) (ρ : η →ₐ[Λ] K') (ρX : imagePoint η ρ ξ →ₐ[Λ] M) : ξ →ₐ[Λ] M :=
  ρX.comp ((ρ.comp (Subalgebra.inclusion h)).codRestrict (imagePoint η ρ ξ)
    (fun x => ⟨⟨(x : L), h x.2⟩, x.2, rfl⟩))

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
