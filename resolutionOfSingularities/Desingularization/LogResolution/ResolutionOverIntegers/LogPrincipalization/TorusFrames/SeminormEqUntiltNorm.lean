import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PowerSeriesQuotientEval
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.ChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.SameCenterUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltNormChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLinearDecomposition
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
universe u

namespace DistinguishedPowerSeriesLift
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PowerSeriesQuotientEval

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {n : ℕ}

theorem v_constantCoeff_sub_lt_one {ε : Fin n → O} {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint Vp ε ψ) (g : MvPowerSeries (Fin n) (WittVector p O)) :
    Vp.v (WittVector.constantCoeff (ψ g - MvPowerSeries.constantCoeff g)) < 1 := by
  set g' := g - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
    (MvPowerSeries.constantCoeff g) with hg'
  have hg0 : MvPowerSeries.constantCoeff g' = 0 := by
    rw [hg', map_sub, SchwarzLemmaLinearPart.constantCoeff_algebraMap, sub_self]
  obtain ⟨G, hG⟩ := SchwarzLemmaLinearPart.exists_eq_sum_X_mul_of_constantCoeff_eq_zero g' hg0
  have e : ψ g - MvPowerSeries.constantCoeff g = ψ g' := by
    rw [hg', map_sub, AlgHom.commutes]; rfl
  rw [e, hG.1, map_sum, map_sum]
  apply Vp.v.map_sum_lt one_ne_zero
  intro i _
  rw [map_mul, hψ.2 i, map_mul, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (Vp.le_one _)) (hψ.1 i)

theorem v_lt_one_iff_of_v_sub_lt_one {x y : O} (h : Vp.v (x - y) < 1) : Vp.v x < 1 ↔ Vp.v y < 1 := by
  constructor
  · intro hx
    have e : y = x - (x - y) := by ring
    rw [e]
    exact Valuation.map_sub_lt _ hx h
  · intro hy
    have e : x = (x - y) + y := by ring
    rw [e]
    exact Valuation.map_add_lt _ h hy

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra Λ (WittVector p O)]
variable {Vp : PerfectCompleteValuation p O} {n : ℕ}

noncomputable def liftLocalization (B : Subalgebra Λ K) (q : Ideal B) (hq : q.IsPrime) {S : Type u} [CommRing S]
    (θ : B →+* S) (hu : ∀ s : B, s ∉ q → IsUnit (θ s)) : localizationAt B q →+* S :=
  letI := algebraLocalizationAt B q
  haveI := isLocalization_localizationAt B q hq
  IsLocalization.lift (M := q.primeCompl) (g := θ) (fun y => hu y y.2)

theorem liftLocalization_apply (B : Subalgebra Λ K) (q : Ideal B) (hq : q.IsPrime) {S : Type u} [CommRing S]
    (θ : B →+* S) (hu : ∀ s : B, s ∉ q → IsUnit (θ s)) (b : B) :
    liftLocalization B q hq θ hu ⟨b, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2⟩ = θ b := by
  letI := algebraLocalizationAt B q
  haveI := isLocalization_localizationAt B q hq
  exact IsLocalization.lift_eq (M := q.primeCompl) (fun y => hu y y.2) b

theorem isDistinguished_distinguishedPowerSeries {π₀ : O} {h : MvPowerSeries (Fin n) (WittVector p O)} (hv : Vp.v π₀ < 1)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) : IsDistinguished Vp (ψ (distinguishedPowerSeries π₀ h)) := by
  rw [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes, AlgHom.commutes]
  exact isDistinguishedSubTeichmuller Vp π₀ _ hv

end

end DistinguishedPowerSeriesLift
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
