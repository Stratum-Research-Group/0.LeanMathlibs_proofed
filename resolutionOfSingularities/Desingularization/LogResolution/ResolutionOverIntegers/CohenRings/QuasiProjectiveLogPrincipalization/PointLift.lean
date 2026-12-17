import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.LogPrincipalizationAllBases
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LiftSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms in
theorem pointLiftAllBases : PointLiftAllBases.{u} := by
  intro Λ _ K KY _ _ _ _ _ _ F FY e' w hw
  let e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY :=
    ⟨e'.η, e'.mem, e'.ρ, e'.surj, e'.ker, e'.pts, e'.π_eq, e'.π_pre, e'.off⟩
  obtain ⟨RY, hRYX, hle, himg, RY0, hRY0, h0, c0⟩ := exists_lift_of_mem_tube e hw.1
  have hl := isLocalSubalgebra_of_mem FY.var hRYX
  refine ⟨liftSeminorm e hle hl w himg,
    ⟨⟨hRYX, ?_, RY0, hRY0, (liftSeminorm_isCentredAt_iff e hle hl himg h0 (isLocalSubalgebra_of_mem FY.var hRY0)).2 c0⟩, ?_⟩,
    hle, himg.symm, fun x hx => liftSeminorm_toFun e hle hl himg x hx⟩
  · have h1 : (1 : K) ∈ F.π (imageSubalgebra e RY) := by
      rw [himg]
      exact hw.1.2.1
    exact (e.π_pre RY hRYX hle 1 (one_mem _)).2 (by rw [map_one]; exact h1)
  · rw [idealNorm_liftSeminorm e hle hl himg hRY0 h0 c0]
    exact hw.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
