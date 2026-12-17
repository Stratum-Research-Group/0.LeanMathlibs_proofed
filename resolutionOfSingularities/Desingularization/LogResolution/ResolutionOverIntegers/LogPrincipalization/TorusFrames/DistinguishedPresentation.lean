import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltFieldNormSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormLtOneIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.OpenBallLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltNormChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.AdmissiblePullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace UntiltNormLtOneIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra Λ (WittVector p O)]
variable {Vp : PerfectCompleteValuation p O}

theorem constantCoeff_eq_coeff_zero (x : WittVector p O) : WittVector.constantCoeff x = x.coeff 0 := rfl

theorem v_coeff_zero_lt_one_of_isDistinguished {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) : Vp.v (ξ.coeff 0) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  rw [← constantCoeff_eq_coeff_zero, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero, constantCoeff_eq_coeff_zero,
    WittVector.teichmuller_coeff_zero]
  exact ha

theorem untiltNorm_lt_one_iff {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (x : WittVector p O) :
    untiltNorm Vp ξ x < 1 ↔ Vp.v (x.coeff 0) < 1 :=
  ⟨LeadingTeichmuller.valuation_coeff_zero_lt_one_of_untiltNorm_lt_one Vp (ChartDistanceProperties.untiltNormIsValuation Vp) hξ x,
    LeadingTeichmuller.untiltNorm_lt_one_of_coeff_zero Vp (ChartDistanceProperties.untiltNormIsValuation Vp) hξ x⟩

theorem v_add_lt_one_iff {x y : O} (hy : Vp.v y < 1) : Vp.v (x + y) < 1 ↔ Vp.v x < 1 := by
  constructor
  · intro h
    have e : x = (x + y) + (-y) := by ring
    rw [e]
    exact lt_of_le_of_lt (Vp.v.map_add _ _) (max_lt h (by rwa [Valuation.map_neg]))
  · intro h
    exact lt_of_le_of_lt (Vp.v.map_add _ _) (max_lt h hy)

theorem untiltNorm_lt_one_iff_of_hasSameCenter {S : Type u} [CommRing S] {j j' : S →+* WittVector p O} (hHasSameCenter : HasSameCenter Vp j j')
    {ξ ξ' : WittVector p O}
    (hξ : IsDistinguished Vp ξ) (hξ' : IsDistinguished Vp ξ') (s : S) : untiltNorm Vp ξ' (j' s) < 1 ↔ untiltNorm Vp ξ (j s) < 1 := by
  rw [untiltNorm_lt_one_iff hξ', untiltNorm_lt_one_iff hξ]
  have e : (j' s).coeff 0 = (j s).coeff 0 + WittVector.constantCoeff (j' s - j s) := by
    rw [map_sub, constantCoeff_eq_coeff_zero, constantCoeff_eq_coeff_zero]; ring
  rw [e]
  exact v_add_lt_one_iff (hHasSameCenter s)

end

end UntiltNormLtOneIdeal
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
