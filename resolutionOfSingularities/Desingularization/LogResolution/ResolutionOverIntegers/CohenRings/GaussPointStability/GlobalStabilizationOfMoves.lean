import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GlobalStabilization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase boundaryTube)
universe u

variable (k : Type u) [CommRing k]

theorem globalStabilisation_of_closedMoveIffOfOpenMove [IsLocalRing k] (hM : ModelProperties k) (hGl : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm k) (hRefl : GaussPoint.OpenMoveRefl k) (hLoc : StableNormLocallyHomogeneousMax k)
    (hInv : ExistsHomogeneousIdealOfLocallyHomogeneousRoot k) (hCO : ClosedMoveIffOfOpenMove k) (hAt : StableNormEqClosedMoveSup k) (hOp : ClosedMoveSupEqOpenMoveSup k) : GlobalStabilisation k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hAC hCy hUnc F₀ N l X' hbase hbig J hJ
  have At := hAt K K' p O V κ red e mt s t φ hW hAC hCy F₀ N l X' hbase hbig J hJ
  have Op := hOp K K' p O V κ red e mt s t φ hW hAC hCy F₀ N l X' hbase hbig J hJ
  have Rf := hRefl K K' p O V κ red e mt s t φ hW hAC hCy F₀ N l X' hbase hbig
  have CO := hCO K K' p O V κ red e mt s t φ hW hAC hCy F₀ N l X' hbase hbig
  have Lc := hLoc K K' p O V κ red e mt s t φ hW hAC hCy F₀ N l X' hbase hbig J hJ
  have hpos : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X, 0 < supIdealNormOverClosedMoves V t N X' J w := by
    intro w hw
    obtain ⟨P, hP⟩ := hbig w hw
    have hPu := mem_untiltTube_of_liesOver hP hw
    rw [At w hw P hP, Op P hPu]
    have hle : untiltIdealNorm X'.F.X J P ≤ supIdealNormOnMoves V N X' J P true :=
      le_csSup ⟨1, fun r ⟨Q, _, hr⟩ => hr ▸ untiltIdealNorm_le_one X'.F.var hJ.1 Q⟩ ⟨P, Rf P hPu, rfl⟩
    have h0 : 0 < untiltIdealNorm X'.F.X J P := by
      rw [StableBump.untiltIdealNorm_eq_idealNorm_of_liesOver hP]
      exact hM.pos (hM.self X'.F).1 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.isOpenSubspace_self_of_isNormalVariety X'.F.var) hJ.1 hJ.2.2 hw.1
    linarith
  have hposZ : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube X'.F X'.F.X, 0 < supIdealNormOverClosedMoves V t N X' J w := fun w hw =>
    hpos w (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.mem_boundaryTube_of_mem_of_subset_space hM X'.F subset_rfl hw)
  obtain ⟨d, J1, hd, hJ1, hc1, hv1⟩ := hGl K' l X'.F X'.F.X (supIdealNormOverClosedMoves V t N X' J) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.isOpenSubspace_self_of_isNormalVariety X'.F.var) hposZ
    (fun R hR h1 => by
      obtain ⟨Ach, hA, -, hRA, hAX, d, T, hd, hT, hcos, hval⟩ := Lc R hR h1
      exact ⟨Ach, hA, hRA, hAX, d, T, hd, fun f hf => (hT f hf).1, hcos,
        fun w hw => hval w (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.mem_boundaryTube_of_mem_of_subset_space hM X'.F hAX hw)⟩)
  obtain ⟨D, Jst, hD, hQ, hvst⟩ := hInv K' l X'.F (supIdealNormOverClosedMoves V t N X' J) J1 d hd hJ1 hc1 hposZ hv1
    (fun R hR h1 => by
      obtain ⟨Ach, hA, hAi, hRA, hAX, d, T, hd, hT, -, hval⟩ := Lc R hR h1
      exact ⟨Ach, hA, hAi, hRA, hAX, d, T, hd, hT, fun w hw => hval w (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.mem_boundaryTube_of_mem_of_subset_space hM X'.F hAX hw)⟩)
  have hst : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X, idealNorm X'.F.X Jst w = supIdealNormOverClosedMoves V t N X' J w ^ D := fun w hw =>
    (hvst w (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.mem_boundaryTube_of_mem_space X'.F hw)).symm
  refine ⟨Jst, D, hD, ⟨hQ, hQ.1, hQ.2.1, hQ.2.2, ?_⟩, hst, ?_⟩
  · intro P hP Q hMove
    obtain ⟨wP, hwP⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V hCy P
    obtain ⟨wQ, hwQ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V hCy Q
    have hwPz := StableBump.mem_boundaryTube_of_liesOver hwP hP
    have hwQz := StableBump.mem_boundaryTube_of_liesOver hwQ hMove.2.1
    rw [StableBump.untiltIdealNorm_eq_idealNorm_of_liesOver hwP, StableBump.untiltIdealNorm_eq_idealNorm_of_liesOver hwQ, hst wQ hwQz, hst wP hwPz, At wQ hwQz Q hwQ,
      At wP hwPz P hwP]
    unfold supIdealNormOnMoves
    congr 2
    ext r
    constructor
    · rintro ⟨R, hR, rfl⟩; exact ⟨R, (CO P Q hMove R).1 hR, rfl⟩
    · rintro ⟨R, hR, rfl⟩; exact ⟨R, (CO P Q hMove R).2 hR, rfl⟩
  · intro w hw hconst
    obtain ⟨P, hP⟩ := hbig w hw
    have hPu := mem_untiltTube_of_liesOver hP hw
    rw [At w hw P hP, Op P hPu]
    unfold supIdealNormOnMoves
    have e : {r | ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q true ∧ r = untiltIdealNorm X'.F.X J Q} = {untiltIdealNorm X'.F.X J P} := by
      ext r
      constructor
      · rintro ⟨Q, hQ, rfl⟩; exact hconst P Q hP hQ
      · rintro rfl; exact ⟨P, Rf P hPu, rfl⟩
    rw [e, csSup_singleton, StableBump.untiltIdealNorm_eq_idealNorm_of_liesOver hP]

theorem globalStabilisation_of_closedBallEqOfMemOpenBall [IsLocalRing k] (hM : ModelProperties k) (hGl : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm k) (hRefl : GaussPoint.OpenMoveRefl k) (hPi : GaussPoint.BoundaryIdealStable k)
    (hLoc : StableNormLocallyHomogeneousMax k) (hInv : ExistsHomogeneousIdealOfLocallyHomogeneousRoot k) (hB : ClosedBallEqOfMemOpenBall k) (hAt : StableNormEqClosedMoveSup k) (hOp : ClosedMoveSupEqOpenMoveSup k) : GlobalStabilisation k :=
  globalStabilisation_of_closedMoveIffOfOpenMove k hM hGl hRefl hLoc hInv (closedMoveIffOfOpenMove_of_boundaryIdealStable k hPi hB (valuationEqOfIsTiltAt k)) hAt hOp

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves
