import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SupNormGaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableIdealGaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.IdealNormSupBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormGaussPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase boundaryTube)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {tB : Fin mt → k}
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eB : ℕ} {sB : Fin eB → k} {φB : k →+* k}
variable {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p tB} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormGaussPoint.bddAbove_untiltIdealNorm_isMove_of_liesOver {J : IdealSheaf k K'} (hJ : IsCoherentIdeal X'.F.X J) (w : LocalSeminorm k K') :
    BddAbove {t | ∃ P Q : UntiltPoint V k K' tB, P.LiesOver w ∧ IsMove (some N) X' P Q false ∧ t = untiltIdealNorm X'.F.X J Q} :=
  ⟨1, by rintro t ⟨-, Q, -, -, rfl⟩; exact ClosedOpenMoves.untiltIdealNorm_le_one X'.F.var hJ Q⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormGaussPoint.bddAbove_untiltIdealNorm_isMove {J : IdealSheaf k K'} (hJ : IsCoherentIdeal X'.F.X J) (P : UntiltPoint V k K' tB) (s : Bool) :
    BddAbove {t | ∃ Q : UntiltPoint V k K' tB, IsMove (some N) X' P Q s ∧ t = untiltIdealNorm X'.F.X J Q} :=
  ⟨1, by rintro t ⟨Q, -, rfl⟩; exact ClosedOpenMoves.untiltIdealNorm_le_one X'.F.var hJ Q⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormGaussPoint.closedMoveSup_eq_idealNorm_gaussPoint [IsLocalRing k] (H : GaussPoint.GaussPointAssumptions k) (hCO : GaussPointExistence.SupClosedMovesLeSupOpenMoves k) (hG : ClosedMoveSupremum.ExistsGeneratorsRegularOnClosedMoves k) (C : GaussPoint.StandingHypotheses red sB φB V N X')
    {J : IdealSheaf k K'} (hJ : X'.F.IsAdmissibleIdeal X'.F.X J) {w : LocalSeminorm k K'} (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X) {P : UntiltPoint V k K' tB}
    (hPw : P.LiesOver w) : ClosedOpenMoves.supIdealNormOnMoves V N X' J P false = idealNorm X'.F.X J (gaussPoint V tB N X' w) := by
  have hPX := GaussPoint.mem_untiltTube_of_mem_boundaryTube hPw hw
  have hIsMoveClosed := GaussPoint.isMove_closed_of_isMove_open (GaussPoint.StandingHypotheses.isMove_refl H C P hPX)
  obtain ⟨g, hgR, hg, -, Qg, hQg, hQgo⟩ := GaussPoint.exists_gauss_seminorm_of_mem_untiltTube H C hPX
  have hgX := GaussPoint.seminorm_eq_supOpenMoves_on_space H C hg
  rw [GaussPoint.gaussPoint_eq_of_isGaussPoint H hw (GaussPoint.isGaussPoint_of_isMove_closed H C hgR hgX hIsMoveClosed hPw)]
  obtain ⟨T, hT, hTJ⟩ := hG K K' p O V κ red eB mt sB tB φB C.wb C.ac C.cy F₀ N l X' C.b C.big J hJ P hPX
  obtain ⟨-, -, ⟨R, hR, hc⟩, -⟩ := id hPX
  have hQgJ : untiltIdealNorm X'.F.X J Qg = idealNorm X'.F.X J g := StableBump.untiltIdealNorm_eq_idealNorm_of_liesOver hQgo
  unfold ClosedOpenMoves.supIdealNormOnMoves
  apply le_antisymm
  · refine csSup_le ⟨_, P, hIsMoveClosed, rfl⟩ ?_
    rintro t ⟨Q, hQ, rfl⟩
    obtain ⟨t0, ht0, hle⟩ := (hTJ Q hQ).1
    calc untiltIdealNorm X'.F.X J Q ≤ Q.seminorm t0 := hle
      _ ≤ GaussPointExistence.supClosedMoves V N X' P t0 := ClosedMoveSupremum.seminorm_le_supClosedMoves (hT t0 ht0) hQ
      _ ≤ GaussPoint.supOpenMoves V N X' P t0 := hCO K K' p O V κ red eB mt sB tB φB C.wb C.ac C.cy F₀ N l X' C.b C.big P hPX t0 (hT t0 ht0)
      _ = g.v t0 := (hgX P hIsMoveClosed R hR hc t0 (hT t0 ht0 P hIsMoveClosed R hR hc)).symm
      _ = Qg.seminorm t0 := hQgo.2 t0
      _ ≤ untiltIdealNorm X'.F.X J Qg := (hTJ Qg hQg).2 t0 ht0
      _ = idealNorm X'.F.X J g := hQgJ
  · rw [← hQgJ]
    exact le_csSup (bddAbove_untiltIdealNorm_isMove hJ.1 P false) ⟨Qg, hQg, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormGaussPoint.supNorm_eq_idealNorm_gaussPoint [IsLocalRing k] (H : GaussPoint.GaussPointAssumptions k) (hCO : GaussPointExistence.SupClosedMovesLeSupOpenMoves k) (hG : ClosedMoveSupremum.ExistsGeneratorsRegularOnClosedMoves k) (C : GaussPoint.StandingHypotheses red sB φB V N X')
    {J : IdealSheaf k K'} (hJ : X'.F.IsAdmissibleIdeal X'.F.X J) {w : LocalSeminorm k K'} (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X) :
    supIdealNormOverClosedMoves V tB N X' J w = idealNorm X'.F.X J (gaussPoint V tB N X' w) := by
  obtain ⟨P, hPw⟩ := C.big w hw
  have hIsMoveClosed := GaussPoint.isMove_closed_of_isMove_open (GaussPoint.StandingHypotheses.isMove_refl H C P (GaussPoint.mem_untiltTube_of_mem_boundaryTube hPw hw))
  unfold supIdealNormOverClosedMoves
  apply le_antisymm
  · refine csSup_le ⟨_, P, P, hPw, hIsMoveClosed, rfl⟩ ?_
    rintro t ⟨P', Q, hP', hQ, rfl⟩
    rw [← closedMoveSup_eq_idealNorm_gaussPoint H hCO hG C hJ hw hP']
    exact le_csSup (bddAbove_untiltIdealNorm_isMove hJ.1 P' false) ⟨Q, hQ, rfl⟩
  · rw [← closedMoveSup_eq_idealNorm_gaussPoint H hCO hG C hJ hw hPw]
    exact csSup_le ⟨_, P, hIsMoveClosed, rfl⟩ fun t ⟨Q, hQ, ht⟩ =>
      le_csSup (bddAbove_untiltIdealNorm_isMove_of_liesOver hJ.1 w) ⟨P, Q, hPw, hQ, ht⟩
end

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormGaussPoint.idealNormLeSupNorm_of_openMoveRefl [IsLocalRing k] (hP : ValuativePointProperties k) (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hRefl : GaussPoint.OpenMoveRefl k) : StableBump.IdealNormLeSupNorm k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB tB φB hWB hAC hCy F₀ N X' hb hbig J hJ w hw
  exact StableExtension.idealNorm_le_supClosedMoves hP hRefl hWB hAC hCy hb hbig hJ.1 hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormGaussPoint.supNormEqIdealNormGaussPointOfCardLt_of_assumptions [IsLocalRing k] (H : GaussPoint.GaussPointAssumptions k) (hCO : GaussPointExistence.SupClosedMovesLeSupOpenMoves k) (hG : ClosedMoveSupremum.ExistsGeneratorsRegularOnClosedMoves k) : SupNormEqIdealNormGaussPointOfCardLt k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB tB φB hWB hAC hCy hUnc F₀ N X' hb hbig J hJ w hw
  exact supNorm_eq_idealNorm_gaussPoint H hCO hG ⟨hWB, hAC, hCy, hUnc, hb, hbig⟩ hJ hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormGaussPoint.supNormOpenMoveInvariantOfCardLt_of_assumptions [IsLocalRing k] (H : GaussPoint.GaussPointAssumptions k) (hCO : GaussPointExistence.SupClosedMovesLeSupOpenMoves k) (hG : ClosedMoveSupremum.ExistsGeneratorsRegularOnClosedMoves k) : SupNormOpenMoveInvariantOfCardLt k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB tB φB hWB hAC hCy hUnc F₀ N X' hb hbig J hJ P Q wP wQ hM hPw hQw
  have C : GaussPoint.StandingHypotheses red sB φB V N X' := ⟨hWB, hAC, hCy, hUnc, hb, hbig⟩
  have hwP := StableBump.mem_boundaryTube_of_liesOver hPw hM.1
  have hwQ := StableBump.mem_boundaryTube_of_liesOver hQw hM.2.1
  rw [supNorm_eq_idealNorm_gaussPoint H hCO hG C hJ hwQ, supNorm_eq_idealNorm_gaussPoint H hCO hG C hJ hwP]
  obtain ⟨g, hgR, hg, -, -⟩ := GaussPoint.exists_gauss_seminorm_of_mem_untiltTube H C hM.1
  have hgX := GaussPoint.seminorm_eq_supOpenMoves_on_space H C hg
  have hIsMoveClosed := GaussPoint.isMove_closed_of_isMove_open (GaussPoint.StandingHypotheses.isMove_refl H C P hM.1)
  rw [GaussPoint.gaussPoint_eq_of_isGaussPoint H hwP (GaussPoint.isGaussPoint_of_isMove_closed H C hgR hgX hIsMoveClosed hPw), GaussPoint.gaussPoint_eq_of_isGaussPoint H hwQ (GaussPoint.isGaussPoint_of_isMove_closed H C hgR hgX (GaussPoint.isMove_closed_of_isMove_open hM) hQw)]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormGaussPoint
