import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.FromZerosOnLines
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.BallPointScaling
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.DistinguishedDivisorCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.SmallRoots
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.UnivariateCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.WeierstrassFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.NormalizedZeros
section

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_zero_of_normalized (hPD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.DistinguishedDivisorExists.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (π₀ ρ a : O)
    (hπ : V.v π₀ < 1) (h g g' k : MvPowerSeries (Fin 1) (WittVector p O))
    (hdec : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller ρ g = algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * g' +
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) * k) (n : ℕ) (hn1 : 0 < n)
    (hnu : IsUnit (PowerSeries.coeff n (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) g')))
    (hlow : ∀ i < n, ¬ IsUnit (PowerSeries.coeff i (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) g'))) :
    ∃ (ε : Fin 1 → O) (ψ : MvPowerSeries (Fin 1) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ g) = 0 := by
  set g'' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) g' with hg''
  have hcl : ∀ i < n, V.v ((PowerSeries.coeff i g'').coeff 0) < 1 :=
    fun i hi => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.valuation_coeff_zero_lt_one V (hlow i hi)
  set r0 : NNReal := max (1/2) (max (V.v π₀)
    ((Finset.range n).sup fun i => V.v ((PowerSeries.coeff i g'').coeff 0))) with hr0
  have hr1 : r0 < 1 := by
    refine max_lt (by norm_num) (max_lt hπ ?_)
    rw [Finset.sup_lt_iff (by norm_num)]
    exact fun i hi => hcl i (Finset.mem_range.1 hi)
  have hrpos : 0 < r0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨ϖ, hϖ⟩ := V.exists_val r0 hrpos hr1.le
  have hϖpos : 0 < V.v ϖ := by rw [hϖ]; exact hrpos
  have hϖ0 : ϖ ≠ 0 := fun h0 => by rw [h0, map_zero] at hϖpos; exact lt_irrefl _ hϖpos
  have hϖ1 : V.v ϖ < 1 := by rw [hϖ]; exact hr1
  set I := Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O))
    with hI
  have : IsAdicComplete I (WittVector p O) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.isAdicComplete_span_p_teichmuller V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V) ϖ hϖ0 hϖ1
  have hlowI : ∀ i < n, PowerSeries.coeff i g'' ∈ I := fun i hi => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.mem_span_p_teichmuller V _ ϖ (by
    rw [hϖ]
    exact le_trans (Finset.le_sup (f := fun i => V.v ((PowerSeries.coeff i g'').coeff 0))
      (Finset.mem_range.2 hi)) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hnI : PowerSeries.coeff n g'' ∉ I := fun hmem => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.not_isUnit_of_mem_span_p_teichmuller V ϖ hϖ1 hmem hnu
  have hord : (g''.map (Ideal.Quotient.mk I)).order = n := by
    rw [PowerSeries.order_eq_nat]
    constructor
    · rw [PowerSeries.coeff_map]
      intro h0
      exact hnI (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    · intro i hi
      rw [PowerSeries.coeff_map]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hlowI i hi)
  have hmap0 : g''.map (Ideal.Quotient.mk I) ≠ 0 := by
    intro h0
    rw [h0, PowerSeries.order_zero] at hord
    exact ENat.top_ne_natCast _ hord
  have hW : g''.IsWeierstrassDivisorAt I := by
    unfold PowerSeries.IsWeierstrassDivisorAt
    rw [hord, ENat.toNat_natCast]
    exact hnu
  obtain ⟨P, u, hPm, hPn, hPlow, hgPu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_weierstrass_factorization hmap0 hW
  rw [hord, ENat.toNat_natCast] at hPn
  have HD := hW.isWeierstrassDivisionAt_div_mod (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller ρ h))
  set q1 := hW.div (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller ρ h)) with hq1
  set r1 := hW.mod (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller ρ h)) with hr1def
  set r := Polynomial.C (p : WittVector p O) -
    Polynomial.C (WittVector.teichmuller p π₀) * r1 with hrdef
  have hPhi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) =
      (r : PowerSeries (WittVector p O)) + (P : PowerSeries (WittVector p O)) *
        (-(PowerSeries.C (WittVector.teichmuller p π₀)) * u * q1) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_distinguishedPowerSeries, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries, map_sub, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, HD.2, hgPu]
    simp only [hrdef, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C]
    rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring
  obtain ⟨ξ, τ, hξ, hPξ, hrξ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_distinguished_root hPD V hAC π₀ hπ P r r1 hPm n hPn hn1 hrdef
  have hτ1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_small_root V hξ ϖ hϖpos hϖ1 P hPm n hPn hn1 (fun i hi => hPlow i (hPn ▸ hi)) τ hPξ
  obtain ⟨ψ', hψ'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPoint V 1 (fun _ => τ) (fun _ => hτ1)
  set χ := ψ'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling.scaleAlgHom ρ) with hχdef
  have hχ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.isBallPoint_comp_scale V ρ τ hτ1 ψ' hψ'
  set ψ2 := ψ'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O)).symm.toAlgHom with hψ2def
  have hψ2X := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.comp_univariateEquiv_symm_X V τ ψ' hψ'
  have hψ2 : ∀ F, ψ2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) F) = ψ' F := fun F => by
    rw [hψ2def, AlgHom.comp_apply]
    change ψ' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O)).symm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) F)) = ψ' F
    rw [AlgEquiv.symm_apply_apply]
  have hpoly : ∀ Q : Polynomial (WittVector p O),
      ψ2 (Q : PowerSeries (WittVector p O)) = Q.eval (WittVector.teichmuller p τ) := fun Q => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.algHom_polynomial_coe, hψ2X, Polynomial.coe_aeval_eq_eval]
  have hχΦ : χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) ∈ Ideal.span {ξ} := by
    have e : χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) = ψ2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h))) := by
      rw [hψ2, hχdef, AlgHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling.scaleAlgHom_apply]
    rw [e, hPhi, map_add, map_mul, hpoly, hpoly]
    exact Ideal.add_mem _ hrξ (Ideal.mul_mem_right _ _ hPξ)
  have hξ' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.isDistinguished_apply_perturbation V π₀ h hπ χ
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hχΦ
  have hcu : IsUnit c := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd V ξ (χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) c hξ hξ' (by rw [← hc, mul_comm])
  have hspan : Ideal.span {χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)} = Ideal.span {ξ} := by
    rw [← hc]
    exact Ideal.span_singleton_mul_left_unit hcu _
  have hχg : χ g ∈ Ideal.span {ξ} := by
    have e1 : χ g = WittVector.teichmuller p a * ψ' g' + χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) * ψ' k := by
      simp only [hχdef, AlgHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling.scaleAlgHom_apply, hdec, map_add, map_mul,
        AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have e2 : ψ' g' = P.eval (WittVector.teichmuller p τ) * ψ2 u := by
      rw [← hψ2, ← hg'', hgPu, map_mul, hpoly]
    rw [e1, e2]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hPξ))
      (Ideal.mul_mem_right _ _ hχΦ)
  refine ⟨fun _ => ρ * τ, χ, hχ, ?_⟩
  rw [← hspan] at hχg
  exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ').2.2.2.2.1 _).2 hχg

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.NormalizedZeros
