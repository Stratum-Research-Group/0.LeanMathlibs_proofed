import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.LocalizationAtPrimeKernelEquiv
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open IsLocalRing

universe u

set_option maxHeartbeats 2000000 in
theorem exists_localizationAtPrime_quotient_awayQuotient_equiv {P : Type u} [CommRing P] (I : Ideal P) (d : P) {D : Type u} [CommRing D]
    (g : Localization.Away (Ideal.Quotient.mk I d) →+* D) (hg : Function.Surjective g) (Q : Ideal D) [Q.IsPrime]
    (hbot : (RingHom.ker g).map (algebraMap _ (Localization.AtPrime (Q.comap g))) = ⊥) :
    ∃ Ψ : Localization.AtPrime Q ≃+* Localization.AtPrime ((Q.comap g).comap (toAwayQuotient I d)) ⧸
        I.map (algebraMap P (Localization.AtPrime ((Q.comap g).comap (toAwayQuotient I d)))),
      ∀ a : P, Ψ (algebraMap D (Localization.AtPrime Q) (g (toAwayQuotient I d a))) =
        Ideal.Quotient.mk _ (algebraMap P (Localization.AtPrime ((Q.comap g).comap (toAwayQuotient I d))) a) := by
  obtain ⟨E1, hE1⟩ := exists_localizationAtPrime_equiv_of_ker_map_eq_bot g hg Q hbot
  obtain ⟨E2, hE2⟩ := exists_localizationAtPrime_awayQuotient_equiv_quotient I d (Q.comap g)
  refine ⟨E1.trans E2, fun a => ?_⟩
  rw [RingEquiv.trans_apply, hE1, hE2]

set_option maxHeartbeats 2000000 in
theorem exists_localizationAtPrime_equiv_of_ideal_map_eq {P : Type u} [CommRing P] (I : Ideal P) (d : P) {D : Type u} [CommRing D]
    (g : Localization.Away (Ideal.Quotient.mk I d) →+* D) (hg : Function.Surjective g) (Q : Ideal D) [Q.IsPrime]
    (hbot : (RingHom.ker g).map (algebraMap _ (Localization.AtPrime (Q.comap g))) = ⊥)
    (θ : P →+* D) (hθ : ∀ a, θ a = g (toAwayQuotient I d a))
    (J' : Ideal (Localization.AtPrime ((Q.comap g).comap (toAwayQuotient I d))))
    (hJ' : I.map (algebraMap P (Localization.AtPrime ((Q.comap g).comap (toAwayQuotient I d)))) = J') :
    ∃ Ψ : Localization.AtPrime Q ≃+* Localization.AtPrime ((Q.comap g).comap (toAwayQuotient I d)) ⧸ J',
      ∀ a : P, Ψ (algebraMap D (Localization.AtPrime Q) (θ a)) =
        Ideal.Quotient.mk _ (algebraMap P (Localization.AtPrime ((Q.comap g).comap (toAwayQuotient I d))) a) := by
  obtain ⟨E, hE⟩ := exists_localizationAtPrime_quotient_awayQuotient_equiv I d g hg Q hbot
  refine ⟨E.trans (Ideal.quotEquivOfEq hJ'), fun a => ?_⟩
  rw [RingEquiv.trans_apply, hθ, hE, Ideal.quotEquivOfEq_mk]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
