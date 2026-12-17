import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.ChartTransport
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.MaximalIdealMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.MonomialUnitMultiple
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.SupremumEqMonomial
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartDataAway
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltBoundaryGenerator
section
open IsLocalRing Classical
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_untilt_jacobian_chart_with_monomial_generator (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator V Λ kb := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb hset hsnc S' _ C' L Lb A' σ' z δ f₀ Del μ h1
  obtain ⟨-, -, -, -, -, -, -, hred, hRC, -, -, hMP, -⟩ := hset
  have hpk2 := h1.1
  have hzα := hpk2.2
  have hsup := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tilt_sup_eq_monomial V M hAC red hred D hRC T Tb hMP R C' L Lb A' σ' z δ f₀ hpk2.1
  obtain ⟨-, -, -, -, -, -, -, -, hzP, hpz, -, -, -, -, hδ, -, -, -, -, -, hz, hreg, hrsp⟩ := hpk2.1
  letI := hz
  haveI := hreg
  have hdom : IsDomain (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')})))) :=
    _root_.IsRegularLocalRing.isDomain _
  obtain ⟨hprime, hne⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.coordinates_prime_and_coprime C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z) hrsp
  have hβp := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.char_eq_zero (p := p) z
  have hrep : ∀ b, ∃ b₀ s₀ : S', IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s₀) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s₀ * b = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z b₀ :=
    fun b => by
      obtain ⟨b₀, s₀, hs₀, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.exists_fraction_representative (p := p) z hpz b
      exact ⟨b₀, s₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.isUnit_of_not_mem (p := p) z hpz hs₀, e⟩
  have hdiv : ∀ f ∈ Tb, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (∏ l, C'.coord l ^ δ l) ∣ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D f)) := fun f hf =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.monomial_dvd_of_value_le V C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z) hAC hF1 hβp hrep hprime hne _ δ hδ (fun τ' ht => by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem Tb (fun f => (V.v (τ' (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D f))) : ℝ)) hf
      rw [hsup τ' ht] at this
      exact_mod_cast this)
  obtain ⟨fo, hfo, wo, hwo, hgo⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.exists_unit_multiple_of_monomial V C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z) hAC hF1 hβp hrep hprime δ hδ
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.mem_maximalIdeal_of_mem (p := p) z hzα) Tb (fun f => L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D f)) hsup hdiv
  obtain ⟨U, rfl⟩ := hwo
  have hgo' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D fo)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (∏ l, C'.coord l ^ δ l) * ↑U := hgo
  have hxδ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (∏ l, C'.coord l ^ δ l) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D fo)) * ↑U⁻¹ := by
    rw [hgo', mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨σ₁, ρ₁, hσ₁, hc₁, hρ₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.lift_relation_mod_char (p := p) z hzP hpz hxδ
  have hρ₁z : ρ₁ ∉ z := by
    intro hm
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.mem_maximalIdeal_of_mem (p := p) z hm
    rw [hρ₁] at this
    exact (mem_maximalIdeal _).mp this ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.isUnit_of_not_mem (p := p) z hpz hσ₁).mul U⁻¹.isUnit)
  have hG : ∀ f ∈ Tb, ∃ σ ρ : S', σ ∉ z ∧ σ * L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D f) - L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D fo) * ρ ∈ Ideal.span {(p : S')} := by
    intro f hf
    obtain ⟨r, hr⟩ := hdiv f hf
    obtain ⟨σ, ρ, hσ, hc, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.lift_relation_mod_char (p := p) z hzP hpz (a := L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D f)) (b := L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D fo)) (w := ↑U⁻¹ * r)
      (by rw [hr, hxδ]; ring)
    exact ⟨σ, ρ, hσ, hc⟩
  choose! σf ρf hσf hcf using hG
  have hh : σ₁ * ρ₁ * ∏ f ∈ Tb, σf f ∉ z := by
    haveI := hzP
    intro hm
    rcases hzP.mem_or_mem hm with h' | h'
    · rcases hzP.mem_or_mem h' with h'' | h''
      · exact hσ₁ h''
      · exact hρ₁z h''
    · obtain ⟨f, hf, hfz⟩ := Ideal.IsPrime.prod_mem_iff.mp h'
      exact hσf f hf hfz
  obtain ⟨S'', _, _, hAw, C'', L'', Lb'', A'', σ'', hxs, hα, ht, hg, hΦ, -, hpk''⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.logChartData_localizationAway (p := p) Λ kb K Kb D T R S' C' L Lb A' σ' z δ f₀ hpk2 _ hh
  have hunit : ∀ d : S', d ∣ σ₁ * ρ₁ * ∏ f ∈ Tb, σf f → IsUnit (algebraMap S' S'' d) := fun d hd =>
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  refine ⟨S'', inferInstance, C'', L'', Lb'', A'', σ'', z.map (algebraMap S' S''), δ, f₀, algebraMap S' S'' Del, μ,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.untilt_jacobian_chart_localization V D T R C' L Lb A' σ' z δ f₀ Del μ h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.not_mem_map_of_away hzP _ hh) C'' L'' Lb'' A'' σ'' hxs hα ht hg hΦ
      hpk'', ?_⟩
  have hTb := hMP.2.1
  obtain ⟨U₁, hU₁⟩ := hunit σ₁ ⟨ρ₁ * ∏ f ∈ Tb, σf f, by ring⟩
  refine ⟨fo, hTb, hfo, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D fo, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing_spec D (hTb fo hfo)).symm,
    ⟨algebraMap S' S'' ρ₁ * ↑U₁⁻¹, ?_, ?_⟩, ?_⟩
  · exact ((hunit ρ₁ ⟨σ₁ * ∏ f ∈ Tb, σf f, by ring⟩).mul U₁⁻¹.isUnit).map _
  · rw [hΦ, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.chart_monomial_transport (algebraMap S' S'') C' C'' ht δ, Ideal.mem_span_singleton']
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hc₁
    refine ⟨-(↑U₁⁻¹ * algebraMap S' S'' c), ?_⟩
    have e := congrArg (algebraMap S' S'') hc
    simp only [map_mul, map_natCast, map_sub] at e
    have hUU : (↑U₁⁻¹ : S'') * algebraMap S' S'' σ₁ = 1 := by rw [← hU₁, Units.inv_mul]
    linear_combination (-(↑U₁⁻¹ : S'')) * e - algebraMap S' S'' (∏ l, C'.coord l ^ δ l) * hUU
  · intro f hf s hs
    obtain ⟨Uf, hUf⟩ := hunit (σf f) (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem σf hf) _)
    refine ⟨algebraMap S' S'' (ρf f) * ↑Uf⁻¹, ?_⟩
    have hs' : Ideal.Quotient.mk (Ideal.span {(p : D.S)}) s = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D f) :=
      hs.symm.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing_spec D (hTb f hf)).symm
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hs'
    obtain ⟨e₀, he₀⟩ := hs'
    obtain ⟨g, hg'⟩ := Ideal.mem_span_singleton'.mp (hcf f hf)
    have E1 := congrArg (fun x => algebraMap S' S'' (L.Φ x)) he₀
    simp only [map_mul, map_sub, map_natCast] at E1
    have E2 := congrArg (algebraMap S' S'') hg'
    simp only [map_mul, map_sub, map_natCast] at E2
    have hUU : (↑Uf⁻¹ : S'') * algebraMap S' S'' (σf f) = 1 := by rw [← hUf, Units.inv_mul]
    rw [hΦ, RingHom.comp_apply, RingHom.comp_apply, Ideal.mem_span_singleton']
    refine ⟨algebraMap S' S'' (L.Φ e₀) + ↑Uf⁻¹ * algebraMap S' S'' g, ?_⟩
    linear_combination E1 + (↑Uf⁻¹ : S'') * E2 + algebraMap S' S'' (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D f)) * hUU

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltBoundaryGenerator
