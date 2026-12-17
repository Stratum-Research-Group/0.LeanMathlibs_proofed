import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BallExpansionChartMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LogChartConditionOfBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.BallExpansionCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion MvPowerSeries
universe u

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {n₀ : ℕ} (t : Fin n₀ → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

theorem exists_isUnit_rescaleByTeichmuller_map_monomial_eq {n : ℕ} {S : Type*} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {jj : S →+* (WittVector p O)} {τ : Fin n → O}
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C jj τ) (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C jj J) (ρv : Fin n → O) :
    ∃ U : MvPowerSeries (Fin n) (WittVector p O), IsUnit U ∧
      Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρv (J (∏ l, C.coord l ^ C.α l)) = algebraMap (WittVector p O) _ (WittVector.teichmuller p (∏ l, τ l ^ C.α l)) * U := by
  classical
  haveI := UntiltDomain.isDomain Vp
  choose H hH using fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_formalExpansion_coord_pow_eq_teichmuller_mul hτ hJ i
  have e1 : J (∏ l, C.coord l ^ C.α l) = algebraMap (WittVector p O) _ (WittVector.teichmuller p (∏ l, τ l ^ C.α l)) * ∏ l, H l := by
    rw [map_prod]
    simp only [map_pow]
    rw [Finset.prod_congr rfl (fun i _ => hH i), Finset.prod_mul_distrib]
    simp only [map_prod, map_pow]
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρv (∏ l, H l), ?_, by rw [e1, map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_algebraMap]⟩
  rw [isUnit_iff_constantCoeff, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_rescaleTeichmuller]
  obtain ⟨W, hW, hWe⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hτ
  have e2 := congrArg constantCoeff e1
  rw [hJ.1, hWe, map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_algebraMap] at e2
  have hπ0 : WittVector.teichmuller p (∏ l, τ l ^ C.α l) ≠ 0 := GaussNormMultiplicativity.teichmuller_ne_zero hτ.2.1
  rw [← mul_left_cancel₀ hπ0 e2]; exact hW

theorem ballChartCoordinatesExist_of_restricted (h0 : BallExpansionChartMapExists Vp t F) : BallExpansionChartMapWithCoordinateBound Vp t F := by
  classical
  intro hAC V W I hV hW hI hWo P hP r hr0 hr1 hball c c' L j' τ' hA hσ hlift τ J hτ hJ ρ hρ
  obtain ⟨ι, h1, h2⟩ := h0 hAC V W I hV hW hI hWo P hP r hr0 hr1 hball c c' L j' τ' hA hσ hlift τ J hτ hJ ρ hρ
  refine ⟨ι, h1, h2, ?_⟩
  intro i hi ε ψ g hψ hg
  obtain ⟨hh, hPhi⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.formalExpansionEquationIsDistinguishedSeries Vp c.n c.S c.C (j'.comp L.Φ) τ J hτ hJ
  set π₀ := ∏ l, τ l ^ c.C.α l with hπ₀
  set ρv : Fin c.n → O := fun _ => ρ with hρv
  have hΦb : rescaleByTeichmuller ρ (J (c.C.definingEquation p)) = distinguishedPowerSeries π₀ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρv hh) := by
    rw [hPhi]; exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_distinguishedPowerSeries ρv π₀ hh
  have hαi : 1 ≤ c'.C.α i := c'.C.α_pos i hi
  set y : c'.S := c'.C.coord i ^ (c'.C.α i - 1) * ∏ l ∈ Finset.univ.erase i, c'.C.coord l ^ c'.C.α l
  have hy : c'.C.coord i * (y * L.wπ) = L.Φ (∏ l, c.C.coord l ^ c.C.α l) := by
    rw [L.hπ, ← mul_assoc, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TeichmullerRescaledMonomial.mul_pow_sub_one_mul_prod_erase_eq_prod_pow _ _ i hαi]
  obtain ⟨m', hm'⟩ := Ideal.Quotient.mk_surjective (ι (Ideal.Quotient.mk _ (y * L.wπ)))
  obtain ⟨U, hU, hUe⟩ := exists_isUnit_rescaleByTeichmuller_map_monomial_eq Vp hτ hJ ρv
  have hmk : Ideal.Quotient.mk (Ideal.span {rescaleByTeichmuller ρ (J (c.C.definingEquation p))}) (g * m') =
      Ideal.Quotient.mk _ (algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * U) := by
    rw [map_mul, hg, hm', ← map_mul, ← map_mul, hy, h1, ← hUe]; rfl
  have hmem := Ideal.Quotient.eq.1 hmk
  rw [hΦb] at hmem
  have hπ0 : π₀ ≠ 0 := hτ.2.1
  obtain ⟨hmc, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.divisorOfTeichmullerMulUnitNormConst Vp c.n π₀ π₀ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρv hh) g m' U hτ.2.2 hπ0 hU hmem ε ψ hψ
  have hξ0 : constantCoeff (distinguishedPowerSeries π₀ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρv hh)) = (j'.comp L.Φ) (c.C.definingEquation p) := by
    rw [← hΦb]; show constantCoeff (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρv _) = _; rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_rescaleTeichmuller, hJ.1]
  have hd0 : IsDistinguished Vp (constantCoeff (distinguishedPowerSeries π₀ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρv hh))) := by
    rw [hξ0]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C (j'.comp L.Φ) τ hτ
  have hspan : Ideal.span {constantCoeff (distinguishedPowerSeries π₀ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρv hh))} = Ideal.span {j' (c'.C.definingEquation p)} := by
    rw [hξ0, RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul]
    exact Ideal.span_singleton_mul_left_unit (L.v_unit.map j') _
  have UN0 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd0
  obtain ⟨w', hw', hjw⟩ := hlift.2.1.1 i hi
  have hP1 : untiltNorm Vp (constantCoeff (distinguishedPowerSeries π₀ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρv hh))) (constantCoeff g) = Vp.v (τ' i) := by
    rw [UN0.2.2.2.2.2.2.1 (constantCoeff g) (j' (c'.C.coord i)) (by rw [hspan]; exact h2 _ g hg), hjw, UN0.2.1,
      UN0.1, UN0.2.2.2.2.2.2.2.2.2.1 w' hw', mul_one]
  have hdQ : IsDistinguished Vp (ψ (distinguishedPowerSeries π₀ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρv hh))) := OpenUnitBallEvaluation.isDistinguished_map_distinguishedPowerSeries Vp (isDistinguishedSubTeichmuller Vp) ψ π₀ _ hτ.2.2
  have UNQ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdQ
  have hQg : untiltNorm Vp (ψ (distinguishedPowerSeries π₀ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρv hh))) (ψ g) = Vp.v (τ' i) := by rw [hmc, hP1]
  have hQj : untiltNorm Vp (ψ (distinguishedPowerSeries π₀ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρv hh))) (-j' (c'.C.coord i)) = Vp.v (τ' i) := by
    rw [hjw, neg_mul_eq_mul_neg, UNQ.2.1, UNQ.1, UNQ.2.2.2.2.2.2.2.2.2.1 _ hw'.neg, mul_one]
  rw [hΦb, sub_eq_add_neg]
  refine le_trans (UNQ.2.2.1 _ _) ?_
  rw [hQg, hQj, max_self]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.BallExpansionCoordinates
