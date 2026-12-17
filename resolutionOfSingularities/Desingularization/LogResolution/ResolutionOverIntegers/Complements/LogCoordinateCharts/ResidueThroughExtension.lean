import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapLaurentMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FiberResidueMapSurjective
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] {D : DivisorData Λ} (P : DivisorPoint D)

theorem algebraMap_mem_fiberPoint {h : D.H.K} (hh : h ∈ D.xm.η) : algebraMap D.H.K D.Hp.K h ∈ P.ξ := by
  rw [← P.ξover] at hh
  exact hh

noncomputable def residueThroughExtension : D.xm.η →ₐ[Λ] D.XT.KT (D.j + 1) :=
  P.fiberResidueMap.comp (((IsScalarTower.toAlgHom Λ D.H.K D.Hp.K).comp D.xm.η.val).codRestrict P.ξ
    (fun x => algebraMap_mem_fiberPoint P x.2))

theorem residueThroughExtension_apply (x : D.xm.η) : residueThroughExtension P x = P.fiberResidueMap ⟨_, algebraMap_mem_fiberPoint P x.2⟩ := rfl

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
