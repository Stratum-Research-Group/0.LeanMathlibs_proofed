import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitIdealEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitIdealEquivariance end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitIdealEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveEquivariance
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitIdealEquivariance
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveEquivariance.seminorm_one_of_isCenter {P : UntiltPoint V k K' t} {R : Subalgebra k K'} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) : P.seminorm 1 = 1 := by
  have h1 := h.2 1 R.one_mem
  have hu : IsUnitIn R (1 : K') := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  have hn : ¬ P.seminorm 1 < 1 := fun hlt => (h1.2.mp hlt) hu
  exact le_antisymm h1.1 (not_lt.mp hn)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveEquivariance.untiltIdealNorm_one {W : PointSpace k K'} {P : UntiltPoint V k K' t} (h : ∃ R ∈ W, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W (unitIdeal : IdealSheaf k K') P = 1 := by
  obtain ⟨R, hR, hc⟩ := h
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  apply IsGreatest.csSup_eq
  refine ⟨⟨R, hR, hc, 1, R.one_mem, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveEquivariance.seminorm_one_of_isCenter hc).symm⟩, ?_⟩
  rintro r' ⟨R', -, hc', f, hf, rfl⟩
  exact (hc'.2 f hf).1
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveEquivariance.stableOn_one {F₀ : EquivariantBoundaryVariety k K 0} (N? : Option ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t N? X' X'.F.X X'.F.X (unitIdeal : IdealSheaf k K') := by
  obtain ⟨h1, h2, h3⟩ := isAdmissibleIdeal_unitIdeal X'.F
  refine ⟨h1, h2, h3, fun P hP Q hQ => ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveEquivariance.untiltIdealNorm_one hQ.2.1.2.2.1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveEquivariance.untiltIdealNorm_one hP.2.2.1]
end

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveEquivariance.chartAxioms_and_of_isNoetherianRing [IsNoetherianRing k] :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k ∧ GradingProperties k ∧ VarietyProperties k ∧ IdealSheafProperties k := by
  have hb := chartAxioms_of_isNoetherianRing k
  have hg := gradingProperties_of_chartAxioms k hb
  have hv := varietyProperties_of_gradingProperties k hb hg
  exact ⟨hb, hg, hv, idealSheafProperties_of_varietyProperties hb hg hv⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveEquivariance.spaceEquivariant_of_openMovesHaveSameCenterAndMonomialNorm [IsLocalRing k] (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesHaveSameCenterAndMonomialNorm k) : GaussPoint.SpaceEquivariant k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBlowupModel hAC hCy F₀ N l X' hbase _
  have hp : F₀.p = p := F₀.pe
  haveI : IsNoetherianRing k := hBlowupModel.noeth
  obtain ⟨hb, hg, hv, hi⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveEquivariance.chartAxioms_and_of_isNoetherianRing k
  refine ⟨good_pullback_boundaryIdeal hb hg hv X', fun P hP Q hQ => ?_⟩
  obtain ⟨R, hR, hc⟩ := hP.2.2.1
  exact ⟨R, hR, hA K K' p O V κ red eB mt sB t φB hBlowupModel hAC hCy F₀ (some N) l X' hbase X'.F.X unitIdeal (Or.inl rfl) (isAdmissibleIdeal_unitIdeal X'.F)
    P R hP ((isOpenSubspace_normalizedBlowup_unitIdeal hb hv hi X'.F).1 hR) hc (fun Q' hQ' => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveEquivariance.stableOn_one (some N) X').2.2.2 P hP Q' hQ') Q hQ⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveEquivariance
