import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.MaximalIdealMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.MonomialUnitMultiple
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointFactorization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CenteredEmbedding
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ValuationSubring
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.UntiltPointFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotientEmbeddingUnique
section
section
open IsLocalRing
universe u

set_option synthInstance.maxHeartbeats 400000

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.monomial_ne_zero_of_regular_parameters {S' : Type u} [CommRing S'] {n : ℕ} (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') {B : Type u} [CommRing B] [IsLocalRing B]
    [IsRegularLocalRing B] (β : S' →+* B)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun k : Fin C'.xs.card => β (C'.coord (C'.xs.orderEmbOfFin rfl k)))) :
    β (∏ l, C'.coord l ^ C'.α l) ≠ 0 := by
  haveI := _root_.IsRegularLocalRing.isDomain B
  obtain ⟨hpr, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.coordinates_prime_and_coprime C' β h
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.2 (fun l _ => ?_)
  rw [map_pow]
  by_cases hl : l ∈ C'.xs
  · exact pow_ne_zero _ (hpr l hl).ne_zero
  · rw [C'.α_zero l hl, pow_zero]
    exact one_ne_zero

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.embedding_of_localized_quotient_unique (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.EmbeddingOfLocalizedQuotientUnique V Λ kb := by
  intro K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb S' _ C' L Lb A' σ' z δ f₀ Del μ hH hz ιK hιK ιC sg₁ sg₂
    hs₁ hs₂ hc₁ hc₂
  obtain ⟨hAC, -, hset, -, h1, h2, -⟩ := hH
  haveI : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.isDomain_valuationRing V
  obtain ⟨-, -, -, -, -, -, -, -, -, hpz, -, -, -, -, -, -, -, -, -, -, hz', hreg, hrsp⟩ := h1.1.1
  have hzα := h1.1.2
  haveI : IsRegularLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := hreg
  haveI hdom : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := _root_.IsRegularLocalRing.isDomain _
  have hbij := hset.2.1
  letI iKL : Algebra Kb (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) := ιK.toAlgebra
  letI iKC : Algebra Kb (FractionRing O) := ιC.toAlgebra
  let e := RingEquiv.ofBijective D.ιb hbij
  let ρ : D.S →+* Kb := (D.Rb.val.toRingHom).comp (e.symm.toRingHom.comp (Ideal.Quotient.mk _))
  have hρ : ∀ s : D.S, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (L.Φ s)) =
      algebraMap Kb (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (ρ s) := fun s =>
    (hιK (e.symm (Ideal.Quotient.mk _ s)) s (e.apply_symm_apply _)).symm
  have hrep : ∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ∃ y m : S', IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m * b = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z y :=
    fun b => by
      obtain ⟨b₀, s₀, hs₀, e'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.exists_fraction_representative z hpz b
      exact ⟨b₀, s₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.isUnit_of_not_mem z hpz hs₀, e'⟩
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltPointFactorization_of_isDomain V hAC D.n D.S S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) Kb (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) C' L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z) ρ
    (maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V) inferInstance (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.mem_valuationSubring_iff V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring_valuation_lt_one_iff V) hρ hrep (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.mem_maximalIdeal_of_mem z hzα)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.monomial_ne_zero_of_regular_parameters C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z) hrsp) h2.1
  have hcomm₁ : ∀ x : Kb, sg₁ (algebraMap Kb (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) x) = algebraMap Kb (FractionRing O) x :=
    fun x => by show sg₁ (ιK x) = ιC x; rw [← hs₁]; rfl
  have hcomm₂ : ∀ x : Kb, sg₂ (algebraMap Kb (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) x) = algebraMap Kb (FractionRing O) x :=
    fun x => by show sg₂ (ιK x) = ιC x; rw [← hs₂]; rfl
  let A₁ : FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) →ₐ[Kb] FractionRing O := { sg₁ with commutes' := hcomm₁ }
  let A₂ : FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) →ₐ[Kb] FractionRing O := { sg₂ with commutes' := hcomm₂ }
  have hA := key A₁ A₂
    (fun b => by obtain ⟨o, ho, -⟩ := hc₁ b; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.mem_valuationSubring_iff V _).2 ⟨o, ho⟩)
    (fun b hb => by
      obtain ⟨o, ho, hlt⟩ := hc₁ b
      change (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V).valuation (sg₁ _) < 1
      rw [ho, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring_valuation_lt_one_iff]; exact hlt hb)
    (fun b => by obtain ⟨o, ho, -⟩ := hc₂ b; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.mem_valuationSubring_iff V _).2 ⟨o, ho⟩)
    (fun b hb => by
      obtain ⟨o, ho, hlt⟩ := hc₂ b
      change (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V).valuation (sg₂ _) < 1
      rw [ho, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring_valuation_lt_one_iff]; exact hlt hb)
  exact RingHom.ext fun x => AlgHom.congr_fun hA x

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotientEmbeddingUnique
