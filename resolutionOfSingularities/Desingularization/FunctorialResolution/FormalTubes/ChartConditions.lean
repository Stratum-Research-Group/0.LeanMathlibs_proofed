import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.FittingConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartSubalgebra
universe u

open Polynomial

namespace Desingularization.FunctorialResolution.FormalTubes

def FittingExponentLocalizes : Prop :=
  ∀ (k B : Type u) [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (b : B) (F' : GenericallySmoothFamily k (Localization.Away b))
    (h : ℕ), F'.parameter = algebraMap B _ F.parameter → F'.relativeDimension = F.relativeDimension →
    (letI := polynomialAlgebraOf (k := k) F.parameter; F.parameter ^ h ∈ fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension) →
    (letI := polynomialAlgebraOf (k := k) F'.parameter
     F'.parameter ^ h ∈ fittingIdeal (Localization.Away b) (KaehlerDifferential k[X] (Localization.Away b)) F'.relativeDimension)

def ChartsFiniteTypeNormal : Prop :=
  ∀ (k B : Type u) [Field k] [PerfectField k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (A : Type u) [CommRing A]
    [Algebra k A] (E : EtaleCoordinateChart F A) (N M₄ M : ℕ) (δ : A),
    (letI : Algebra k (E.ambientChart N M₄ M δ) :=
      ((algebraMap A (E.ambientChart N M₄ M δ)).comp (algebraMap k A)).toAlgebra
     Algebra.FiniteType k (E.ambientChart N M₄ M δ)) ∧ IsIntegrallyClosed (E.ambientChart N M₄ M δ) ∧
    (letI : Algebra k (E.fittingChart δ) := ((algebraMap B (E.fittingChart δ)).comp (algebraMap k B)).toAlgebra
     Algebra.FiniteType k (E.fittingChart δ)) ∧ IsIntegrallyClosed (E.fittingChart δ)

def FittingChartEqNormalizedBlowup : Prop :=
  ∀ (k B : Type u) [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (A : Type u) [CommRing A] [Algebra k A]
    (E : EtaleCoordinateChart F A) (δ : A),
    (E.fittingChart δ : Subalgebra B (Localization.Away (F.parameter * E.restriction δ))) =
      (letI := polynomialAlgebraOf (k := k) F.parameter
       Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (Ideal.span {F.parameter} * fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension) (F.parameter * E.restriction δ))

end Desingularization.FunctorialResolution.FormalTubes
