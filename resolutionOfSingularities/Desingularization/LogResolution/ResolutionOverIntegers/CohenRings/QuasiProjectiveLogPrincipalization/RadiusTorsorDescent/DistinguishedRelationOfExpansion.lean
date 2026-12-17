import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.FormalExpansionBallCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CoordinateDeviation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncInvariantOpen)
universe u

namespace DistinguishedBallCoordinates
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {n₀ : ℕ} (t : Fin n₀ → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

theorem ballCoordinatesExistWithDistinguishedRelation_of_expansion (hT : BallCoordinatesExistForFormalExpansion Vp t F) : BallCoordinatesExistWithDistinguishedRelation Vp t F := by
  intro hAC V W I hV hW hI hWo P hP r hr0 hr1 hball c c' h L j' τ' J' E hA hσ hlift hJ' hE0 hEq
  obtain ⟨ρ, hρ⟩ := Vp.exists_val r.toNNReal (Real.toNNReal_pos.mpr hr0)
    (by simpa using Real.toNNReal_le_toNNReal hr1)
  have hρ' : (Vp.v ρ : ℝ) = r := by
    rw [hρ]
    exact Real.coe_toNNReal r hr0.le
  obtain ⟨⟨J, hJ⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c.n c.S c.C (j'.comp L.Φ)
  obtain ⟨⟨τ, hτ, -⟩, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.logLiftFormalExpansionFunctorial Vp _ _ _ _ c.C c'.C L j' τ' J' J hlift.2.1 hJ' hJ
  obtain ⟨hh, hPhi⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.formalExpansionEquationIsDistinguishedSeries Vp c.n c.S c.C (j'.comp L.Φ) τ J hτ hJ
  obtain ⟨Θ, hΘ0, hΘ⟩ := hT hAC V W I hV hW hI hWo P hP r hr0 hr1 hball c c' h L j' τ' J' E
    hA hσ hlift hJ' hE0 hEq τ J hτ hJ ρ hρ'
  refine ⟨ρ, ∏ i, τ i ^ c.C.α i, hh, Θ, hρ', hτ.2.2, ?_, hΘ0, fun i => by
    rw [← hPhi]
    exact hΘ i⟩
  rw [← hPhi, hJ.1, RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul]
  exact Ideal.span_singleton_mul_left_unit (L.v_unit.map j') _

end
end DistinguishedBallCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
