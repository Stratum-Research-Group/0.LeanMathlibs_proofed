import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveSup
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.IdealOfLocalRootsOfMaxNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableBumpConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableIdealGaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PiStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltPointChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase boundaryTube)
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.mem_piece_zero_of_rank_zero {k K : Type u} [CommRing k] [Field K] [Algebra k K] (G : TorusGrading k K 0) (x : K) : x ∈ G.pc 0 := by
  have hsup : (⨆ l, G.pc l) = G.pc 0 := by
    rw [iSup_unique]; congr 1; exact Subsingleton.elim _ _
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  rw [hsup] at ha hb
  have hbi := G.inv 0 b hb
  rw [neg_zero] at hbi
  have := G.mul 0 0 a b⁻¹ ha hbi
  rw [add_zero] at this
  rwa [div_eq_mul_inv]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.isMove_closed_of_open {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    [Algebra K K'] [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p]
    [PerfectRing O p] {V : PerfectCompleteValuation p O} {mt : ℕ} {tB : Fin mt → k} {F₀ : EquivariantBoundaryVariety k K 0} {N : ℕ}
    {X' : FrameOverBase F₀ 0 K'} {P Q : UntiltPoint V k K' tB} (h : IsMove (some N) X' P Q true) : IsMove (some N) X' P Q false := by
  obtain ⟨h1, h2, ⟨c, j, j', τ, τ', hl, hl', hs, hd⟩, -⟩ := h
  refine ⟨h1, h2, ⟨c, j, j', τ, τ', hl, hl', hs, ?_⟩, fun i => i.elim0⟩
  simp only [if_true, Bool.false_eq_true, if_false] at hd ⊢
  exact le_of_lt hd

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.supNormPowIsAdmissibleIdealNorm_of_openMoveRefl [IsLocalRing k] (hM : ModelProperties k) (hRefl : GaussPoint.OpenMoveRefl k) (hLoc : StableNormLocallyHomogeneousMax k) : StableBump.SupNormPowIsAdmissibleIdealNorm k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB tB φB hBaseWellBehaved hAC hCy F₀ N X' hbase hbig J hJ
  have Rf := hRefl K K' p O V κ red eB mt sB tB φB hBaseWellBehaved hAC hCy F₀ N 0 X' hbase hbig
  have Lc := hLoc K K' p O V κ red eB mt sB tB φB hBaseWellBehaved hAC hCy F₀ N 0 X' hbase hbig J hJ
  have hpos : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X, 0 < supIdealNormOverClosedMoves V tB N X' J w := by
    intro w hw
    obtain ⟨P, hP⟩ := hbig w hw
    have hPu := mem_untiltTube_of_liesOver hP hw
    have hle : untiltIdealNorm X'.F.X J P ≤ supIdealNormOverClosedMoves V tB N X' J w :=
      le_csSup ⟨1, fun t ⟨P', Q, _, _, ht⟩ => ht ▸ untiltIdealNorm_le_one X'.F.var hJ.1 Q⟩
        ⟨P, P, hP, isMove_closed_of_open (Rf P hPu), rfl⟩
    have h0 : 0 < untiltIdealNorm X'.F.X J P := by
      rw [StableBump.untiltIdealNorm_eq_idealNorm_of_liesOver hP]
      exact hM.pos (hM.self X'.F).1 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.isOpenSubspace_self_of_isNormalVariety X'.F.var) hJ.1 hJ.2.2 hw.1
    linarith
  have hposZ : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube X'.F X'.F.X, 0 < supIdealNormOverClosedMoves V tB N X' J w := fun w hw =>
    hpos w (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.mem_boundaryTube_of_mem_of_subset_space hM X'.F subset_rfl hw)
  obtain ⟨d, J1, hd, hJ1, hc1, hv1⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsIdealOfLocalRootsOfMaxNorm k (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBaseWellBehaved) (BlowupFoundationsOfFrobeniusLift.varietyProperties k hBaseWellBehaved) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBaseWellBehaved)
    (BlowupFoundationsOfFrobeniusLift.integralClosureProperties k hBaseWellBehaved) (BlowupFoundationsOfFrobeniusLift.valuativeCriterion k hBaseWellBehaved) (BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hBaseWellBehaved) K' 0 X'.F X'.F.X (supIdealNormOverClosedMoves V tB N X' J)
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.isOpenSubspace_self_of_isNormalVariety X'.F.var) hposZ
    (fun R hR h1 => by
      obtain ⟨Ach, hA, -, hRA, hAX, d, T, hd, hT, hcos, hval⟩ := Lc R hR h1
      exact ⟨Ach, hA, hRA, hAX, d, T, hd, fun f hf => (hT f hf).1, hcos,
        fun w hw => hval w (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.mem_boundaryTube_of_mem_of_subset_space hM X'.F hAX hw)⟩)
  refine ⟨J1, d, hd, ⟨hJ1, fun A hA _ hAX => ?_, hc1⟩, fun w hw => (hv1 w (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.mem_boundaryTube_of_mem_space X'.F hw)).symm⟩
  obtain ⟨S, -, hSA, -, hS⟩ := hJ1 A hA hAX
  exact ⟨S, hSA, fun f _ => ⟨0, mem_piece_zero_of_rank_zero _ f⟩, hS⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall
