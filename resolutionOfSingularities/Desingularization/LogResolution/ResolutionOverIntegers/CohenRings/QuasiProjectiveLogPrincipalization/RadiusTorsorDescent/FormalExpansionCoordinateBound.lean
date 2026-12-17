import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BallExpansionChartMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartMapSubstitution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization MvPowerSeries
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal LiesOver IsSncInvariantOpen)
universe u

namespace BallExpansionCoordinates

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {n₀ : ℕ} (t : Fin n₀ → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

theorem rescaleByPolyradius_X {m : ℕ} (ρ : Fin m → O) (i : Fin m) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (X i : MvPowerSeries (Fin m) (WittVector p O)) =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * X i := by
  ext e
  classical
  rw [← MvPowerSeries.c_eq_algebraMap]
  simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius, coeff_rescale, coeff_X, coeff_C_mul]
  split_ifs with he
  · subst he; simp [Finsupp.prod_single_index]
  · simp

theorem ballCoordinatesExistForFormalExpansion_of_coordinateBound (hB : BallExpansionChartMapWithCoordinateBound Vp t F) : BallCoordinatesExistForFormalExpansion Vp t F := by
  classical
  intro hAC V W I hV hW hI hWo P hP r hr0 hr1 hball c c' _h L j' τ' J' E hA hσ hlift hJ' hE0 hEq τ J hτ hJ ρ hρ
  obtain ⟨ι, h1, h2, h3⟩ := hB hAC V W I hV hW hI hWo P hP r hr0 hr1 hball c c' L j' τ' hA hσ hlift τ J hτ hJ ρ hρ
  obtain ⟨hh, hPhi⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.formalExpansionEquationIsDistinguishedSeries Vp c.n c.S c.C (j'.comp L.Φ) τ J hτ hJ
  set π₀ := ∏ i, τ i ^ c.C.α i with hπ₀
  set ρv : Fin c.n → O := fun _ => ρ with hρv
  have hπ : Vp.v π₀ < 1 := hτ.2.2
  have hIeq : Ideal.span {rescaleByTeichmuller ρ (J (c.C.definingEquation p))} =
      Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρv (distinguishedPowerSeries π₀ hh)} := by
    rw [hPhi]; rfl
  have hcc : constantCoeff (distinguishedPowerSeries π₀ hh) = j' L.v * j' (c'.C.definingEquation p) := by
    rw [← hPhi, hJ.1, RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul]
  have hspan : Ideal.span {constantCoeff (distinguishedPowerSeries π₀ hh)} = Ideal.span {j' (c'.C.definingEquation p)} := by
    rw [hcc]; exact Ideal.span_singleton_mul_left_unit (L.v_unit.map j') _
  let σ : c'.S →+* (MvPowerSeries (Fin c.n) (WittVector p O) ⧸
      Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρv (distinguishedPowerSeries π₀ hh)}) :=
    (Ideal.quotEquivOfEq hIeq).toRingHom.comp (ι.comp (Ideal.Quotient.mk _))
  have hσmk : ∀ (s : c'.S) (g : MvPowerSeries (Fin c.n) (WittVector p O)),
      Ideal.Quotient.mk _ g = σ s → Ideal.Quotient.mk _ g = ι (Ideal.Quotient.mk _ s) := by
    intro s g hg
    apply (Ideal.quotEquivOfEq hIeq).injective
    rw [Ideal.quotEquivOfEq_mk, hg]; rfl
  have hσΦ : ∀ s : c.S, σ (L.Φ s) = Ideal.Quotient.mk _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρv (J s)) := by
    intro s
    change Ideal.quotEquivOfEq hIeq (ι (Ideal.Quotient.mk _ (L.Φ s))) = _
    rw [h1 s, Ideal.quotEquivOfEq_mk]; rfl
  have hσFF : σ (c'.C.definingEquation p) = 0 := by
    have : Ideal.Quotient.mk (Ideal.span {c'.C.definingEquation p}) (c'.C.definingEquation p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    change Ideal.quotEquivOfEq hIeq (ι (Ideal.Quotient.mk _ (c'.C.definingEquation p))) = 0
    rw [this, map_zero, map_zero]
  have hσcc : ∀ (s : c'.S) (g : MvPowerSeries (Fin c.n) (WittVector p O)),
      Ideal.Quotient.mk _ g = σ s →
      constantCoeff g - j' s ∈ Ideal.span {constantCoeff (distinguishedPowerSeries π₀ hh)} := by
    intro s g hg
    rw [hspan]; exact h2 s g (hσmk s g hg)
  have hσball : ∀ i ∈ c'.C.xs, ∀ (ε : Fin c.n → O)
      (ψ : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
      (g : MvPowerSeries (Fin c.n) (WittVector p O)), IsOpenUnitBallPoint Vp ε ψ →
      Ideal.Quotient.mk _ g = σ (c'.C.coord i) →
      untiltNorm Vp (ψ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρv (distinguishedPowerSeries π₀ hh))) (ψ g - j' (c'.C.coord i)) ≤ Vp.v (τ' i) := by
    intro i hi ε ψ g hψ hg
    have := h3 i hi ε ψ g hψ (hσmk _ g hg)
    rwa [hPhi] at this
  obtain ⟨Θ, hΘ0, hΘ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DistinguishedQuotientHausdorff.chartMapFactorsThroughSubst Vp c.n c'.n c'.S c'.C j' τ' J' π₀ ρv hh σ hπ
    hlift.2.1 hJ' hspan.symm hσFF hσcc hσball
  have ha : HasSubst Θ := hasSubst_of_constantCoeff_zero hΘ0
  refine ⟨Θ, hΘ0, fun i => ?_⟩
  rw [hIeq]
  have eL : substAlgHom ha (J' (L.Φ (c.C.coord i))) =
      algebraMap (WittVector p O) (MvPowerSeries (Fin c.n) (WittVector p O)) (j' (L.Φ (c.C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (c.C.logFactor i))) * subst Θ (E i) := by
    rw [hEq i, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, coe_substAlgHom ha]
  have eR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρv (J (c.C.coord i)) =
      algebraMap (WittVector p O) (MvPowerSeries (Fin c.n) (WittVector p O))
        ((j'.comp L.Φ) (c.C.coord i)) +
      algebraMap (WittVector p O) _ ((j'.comp L.Φ) (c.C.logFactor i)) *
        (algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρv i)) * X i) := by
    rw [hJ.2 i, map_add, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_algebraMap,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_algebraMap, rescaleByPolyradius_X]
  have e1 := hΘ (L.Φ (c.C.coord i))
  rw [hσΦ, ← coe_substAlgHom ha, eL, eR] at e1
  have e2 : algebraMap (WittVector p O) (MvPowerSeries (Fin c.n) (WittVector p O))
        (j' (L.Φ (c.C.logFactor i))) *
      (subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p ρ) * X i) ∈
      Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρv (distinguishedPowerSeries π₀ hh)} := by
    have := Ideal.Quotient.eq.1 e1
    convert this using 1
    simp only [RingHom.comp_apply, hρv]
    ring
  by_cases hi : i ∈ c.C.xs
  · obtain ⟨w, hw, hjw⟩ := hτ.1 i hi
    have hν : c.C.logFactor i = c.C.coord i := by simp [StrictLogChart.logFactor, hi]
    rw [hν] at e2
    change algebraMap (WittVector p O) _ ((j'.comp L.Φ) (c.C.coord i)) * _ ∈ _ at e2
    rw [hjw] at e2
    have e3 := Ideal.mul_mem_left _
      (algebraMap (WittVector p O) (MvPowerSeries (Fin c.n) (WittVector p O))
        (↑hw.unit⁻¹ : WittVector p O)) e2
    have hw' : algebraMap (WittVector p O) (MvPowerSeries (Fin c.n) (WittVector p O))
          (↑hw.unit⁻¹ : WittVector p O) *
        (algebraMap (WittVector p O) _ (WittVector.teichmuller p (τ i) * w) *
          (subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p ρ) * X i)) =
        algebraMap (WittVector p O) (MvPowerSeries (Fin c.n) (WittVector p O))
          (WittVector.teichmuller p (τ i)) *
        (subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p ρ) * X i) := by
      rw [← mul_assoc, ← map_mul, mul_comm (WittVector.teichmuller p (τ i)) w, ← mul_assoc,
        IsUnit.val_inv_mul, one_mul]
    rw [hw'] at e3
    have e4 := e3
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_distinguishedPowerSeries] at e4
    have hαi : c.C.α i ≠ 0 := by have := c.C.α_pos i hi; omega
    have hτ0 : τ i ≠ 0 := fun h0 => hτ.2.1 (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [h0, zero_pow hαi]))
    have hle : Vp.v π₀ ≤ Vp.v (τ i) := by
      have hd1 : τ i ∣ τ i ^ c.C.α i := dvd_pow_self (τ i) hαi
      have hd2 : τ i ^ c.C.α i ∣ ∏ l, τ l ^ c.C.α l :=
        Finset.dvd_prod_of_mem (fun l => τ l ^ c.C.α l) (Finset.mem_univ i)
      obtain ⟨c0, hc⟩ := hd1.trans hd2
      rw [hπ₀, hc, map_mul]
      exact mul_le_of_le_one_right bot_le (Vp.le_one c0)
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_distinguishedPowerSeries]
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.gaussQuotTeichmullerTorsionFree Vp c.n _ (τ i) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρv hh) _ hπ hτ0 hle e4
  · have hν : c.C.logFactor i = 1 := by simp [StrictLogChart.logFactor, hi]
    simpa only [hν, map_one, one_mul] using e2

end BallExpansionCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
