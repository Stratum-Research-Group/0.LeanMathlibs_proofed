import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.DvrValuationOfNotIntegralOverIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LaurentPolynomialRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpen
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.SmoothLocusRegularStalk
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
universe u

open IsLocalRing

theorem nonempty_quotient_map_ringEquiv_localization {C L : Type u} [CommRing C] [CommRing L] [Algebra C L] (I : Ideal C) (Qb : Ideal (C ⧸ I))
    [Qb.IsPrime] [IsLocalization.AtPrime L (Qb.comap (Ideal.Quotient.mk I))] :
    Nonempty (L ⧸ I.map (algebraMap C L) ≃+* Localization.AtPrime Qb) := by
  obtain ⟨e₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLocusBasicOpen.nonempty_quotient_map_ker_ringEquiv_localization (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective Qb
  let e₁ : L ≃ₐ[C] Localization.AtPrime (Qb.comap (Ideal.Quotient.mk I)) :=
    IsLocalization.algEquiv (Qb.comap (Ideal.Quotient.mk I)).primeCompl _ _
  refine ⟨(Ideal.quotientEquiv (I.map (algebraMap C L))
    (I.map (algebraMap C (Localization.AtPrime (Qb.comap (Ideal.Quotient.mk I)))))
      e₁.toRingEquiv ?_).trans ((Ideal.quotEquivOfEq ?_).trans e₂)⟩
  · rw [Ideal.map_map]
    congr 1
    exact (e₁.toAlgHom.comp_algebraMap).symm
  · rw [Ideal.mk_ker]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
