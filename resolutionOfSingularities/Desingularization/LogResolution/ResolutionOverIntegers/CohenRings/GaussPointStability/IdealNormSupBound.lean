import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase boundaryTube IsBase)
universe u

namespace StableExtension
section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem idealNorm_untiltPoint_le_one {mt : ℕ} {t : Fin mt → k} (hP : ValuativePointProperties k) (hCy : UntiltFieldIsValued V) {W : PointSpace k K'} (hW : IsNormalVariety W)
    {J : IdealSheaf k K'} (hJ : IsCoherentIdeal W J) (Q : UntiltPoint V k K' t) : untiltIdealNorm W J Q ≤ 1 := by
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V hCy Q
  rw [MoveCenter.untiltIdealNorm_eq_idealNorm hw]
  exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormIntegralClosure.idealNorm_le_one hP hW hJ w

theorem idealNorm_le_supClosedMoves [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mt : ℕ} {s : Fin e → k}
    {t : Fin mt → k} {φ : k →+* k} (hP : ValuativePointProperties k) (hRefl : GaussPoint.OpenMoveRefl k) (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ)
    (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
    (hB : IsBase F₀.toEquivariantBoundaryVariety (some N)) (hBig : TubeCoveredByUntiltPoints V t X'.F) {J : IdealSheaf k K'} (hJ : IsCoherentIdeal X'.F.X J)
    {w : LocalSeminorm k K'} (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X) : idealNorm X'.F.X J w ≤ supIdealNormOverClosedMoves V t N X' J w := by
  obtain ⟨P, hPw⟩ := hBig w hw
  have hPX : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X := GaussPoint.mem_untiltTube_of_mem_boundaryTube hPw hw
  have hmv : IsMove (some N) X' P P false :=
    GaussPoint.isMove_closed_of_isMove_open (hRefl K K' p O V κ red e mt s t φ hW hAC hCy F₀ N l X' hB hBig P hPX)
  rw [← MoveCenter.untiltIdealNorm_eq_idealNorm hPw]
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro r ⟨-, Q, -, -, rfl⟩
    exact idealNorm_untiltPoint_le_one hP hCy X'.F.var hJ Q
  · exact ⟨P, P, hPw, hmv, rfl⟩
end
end StableExtension
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
