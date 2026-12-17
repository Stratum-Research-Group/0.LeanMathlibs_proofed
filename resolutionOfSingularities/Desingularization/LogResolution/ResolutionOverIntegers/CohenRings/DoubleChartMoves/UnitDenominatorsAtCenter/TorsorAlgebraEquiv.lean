import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TorsorTransportConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ZeroSectionNeighborhoodDescent
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.ZeroSectionNeighborhoodMap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TorsorAlgebraEquiv

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

variable (p : ℕ) [Fact p.Prime] {n : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂]

theorem span_natCast_prod_pow_eq_map (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₂) (eS : S₁ ≃+* S₂)
    (ht : ∀ i, eS (C₁.coord i) = C₂.coord i) (hα : ∀ i, C₂.α i = C₁.α i) :
    Ideal.span {(p : S₂), ∏ i, C₂.coord i ^ C₂.α i} =
      (Ideal.span {(p : S₁), ∏ i, C₁.coord i ^ C₁.α i}).map (eS : S₁ →+* S₂) := by
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  simp [map_prod, ht, hα]

noncomputable def quotientPMonomialEquiv (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₂) (eS : S₁ ≃+* S₂)
    (ht : ∀ i, eS (C₁.coord i) = C₂.coord i) (hα : ∀ i, C₂.α i = C₁.α i) : QuotientPMonomial p C₁ ≃+* QuotientPMonomial p C₂ :=
  Ideal.quotientEquiv _ _ eS (span_natCast_prod_pow_eq_map p C₁ C₂ eS ht hα)

theorem quotientPMonomialEquiv_mk (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₂) (eS : S₁ ≃+* S₂)
    (ht : ∀ i, eS (C₁.coord i) = C₂.coord i) (hα : ∀ i, C₂.α i = C₁.α i) (s : S₁) :
    quotientPMonomialEquiv p C₁ C₂ eS ht hα (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (eS s) := rfl

noncomputable def mvPolynomialQuotientEquiv (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₂) (eS : S₁ ≃+* S₂)
    (ht : ∀ i, eS (C₁.coord i) = C₂.coord i) (hα : ∀ i, C₂.α i = C₁.α i) (σ : Type*) :
    MvPolynomial σ (QuotientPMonomial p C₁) ≃+* MvPolynomial σ (QuotientPMonomial p C₂) :=
  MvPolynomial.mapEquiv σ (quotientPMonomialEquiv p C₁ C₂ eS ht hα)

theorem mvPolynomialQuotientEquiv_C (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₂) (eS : S₁ ≃+* S₂)
    (ht : ∀ i, eS (C₁.coord i) = C₂.coord i) (hα : ∀ i, C₂.α i = C₁.α i) (σ : Type*) (a : QuotientPMonomial p C₁) :
    mvPolynomialQuotientEquiv p C₁ C₂ eS ht hα σ (MvPolynomial.C a) = MvPolynomial.C (quotientPMonomialEquiv p C₁ C₂ eS ht hα a) := by
  simp [mvPolynomialQuotientEquiv]

theorem mvPolynomialQuotientEquiv_X (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₂) (eS : S₁ ≃+* S₂)
    (ht : ∀ i, eS (C₁.coord i) = C₂.coord i) (hα : ∀ i, C₂.α i = C₁.α i) (σ : Type*) (v : σ) :
    mvPolynomialQuotientEquiv p C₁ C₂ eS ht hα σ (MvPolynomial.X v) = MvPolynomial.X v := by
  simp [mvPolynomialQuotientEquiv]

theorem mvPolynomialQuotientEquiv_torsorDenominator (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₂) (eS : S₁ ≃+* S₂)
    (ht : ∀ i, eS (C₁.coord i) = C₂.coord i) (hα : ∀ i, C₂.α i = C₁.α i) (J : Finset (Fin n)) (r' : ℕ) :
    mvPolynomialQuotientEquiv p C₁ C₂ eS ht hα _ (torsorDenominator p C₁ J r') = torsorDenominator p C₂ J r' := by
  simp only [torsorDenominator, map_mul, map_prod, mvPolynomialQuotientEquiv_X]

theorem map_powers_torsorDenominator (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₂) (eS : S₁ ≃+* S₂)
    (ht : ∀ i, eS (C₁.coord i) = C₂.coord i) (hα : ∀ i, C₂.α i = C₁.α i) (J : Finset (Fin n)) (r' : ℕ) :
    (Submonoid.powers (torsorDenominator p C₁ J r')).map (mvPolynomialQuotientEquiv p C₁ C₂ eS ht hα _).toMonoidHom =
      Submonoid.powers (torsorDenominator p C₂ J r') := by
  rw [Submonoid.map_powers]
  exact congrArg _ (mvPolynomialQuotientEquiv_torsorDenominator p C₁ C₂ eS ht hα J r')

noncomputable def torsorAlgebraEquiv (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₂) (eS : S₁ ≃+* S₂)
    (ht : ∀ i, eS (C₁.coord i) = C₂.coord i) (hα : ∀ i, C₂.α i = C₁.α i) (J : Finset (Fin n)) (r' : ℕ) :
    TorsorAlgebra p C₁ J r' ≃+* TorsorAlgebra p C₂ J r' :=
  IsLocalization.ringEquivOfRingEquiv (TorsorAlgebra p C₁ J r') (TorsorAlgebra p C₂ J r') (mvPolynomialQuotientEquiv p C₁ C₂ eS ht hα _)
    (map_powers_torsorDenominator p C₁ C₂ eS ht hα J r')

theorem torsorAlgebraEquiv_algebraMap (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S₂) (eS : S₁ ≃+* S₂)
    (ht : ∀ i, eS (C₁.coord i) = C₂.coord i) (hα : ∀ i, C₂.α i = C₁.α i) (J : Finset (Fin n)) (r' : ℕ)
    (x : MvPolynomial (↥J ⊕ Fin r') (QuotientPMonomial p C₁)) :
    torsorAlgebraEquiv p C₁ C₂ eS ht hα J r' (algebraMap _ _ x) = algebraMap _ _ (mvPolynomialQuotientEquiv p C₁ C₂ eS ht hα _ x) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ x

theorem existsTorsorAlgebraEquivOfChartEquiv (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ExistsTorsorAlgebraEquivOfChartEquiv.{u} p := by
  intro n₁ n₂ S₁ S₂ _ _ C₁ C₂ eS hn J₁ J₂ r' ht hα hJ
  subst hn
  have hJ' : J₁ = J₂ := Finset.ext fun i => hJ i
  subst hJ'
  have ht' : ∀ i, eS (C₁.coord i) = C₂.coord i := fun i => ht i
  have hα' : ∀ i, C₂.α i = C₁.α i := fun i => hα i
  refine ⟨torsorAlgebraEquiv p C₁ C₂ eS ht' hα' J₁ r', fun s => ?_, fun i hi hi' => ?_, fun e => ?_⟩
  · simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing, torsorAlgebraEquiv_algebraMap, mvPolynomialQuotientEquiv_C, quotientPMonomialEquiv_mk]
  · simp only [torsorVar, torsorAlgebraEquiv_algebraMap, mvPolynomialQuotientEquiv_X]
    rfl
  · simp only [torsorVar, torsorAlgebraEquiv_algebraMap, mvPolynomialQuotientEquiv_X]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TorsorAlgebraEquiv
