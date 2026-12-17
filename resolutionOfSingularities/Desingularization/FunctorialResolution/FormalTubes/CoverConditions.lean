import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.Dilatation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartSubalgebra
universe u

open Polynomial

namespace Desingularization.FunctorialResolution.FormalTubes

variable {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}

noncomputable def normalizedDilatation (E : EtaleCoordinateChart F A) (M₄ : ℕ) : Subalgebra A (Localization.Away E.parameter) :=
  (integralClosure (dilatation E.parameter (E.vanishingIdeal M₄) M₄) (Localization.Away E.parameter)).restrictScalars A

noncomputable def newtonFittingIdeal (E : EtaleCoordinateChart F A) (M₄ M N : ℕ) : Ideal (normalizedDilatation E M₄) :=
  (E.newtonIdeal N ⊔ Ideal.span {E.parameter ^ M} * E.jacobianIdeal N).map (algebraMap A (normalizedDilatation E M₄))

def FittingChartPrimesCovered : Prop :=
  ∀ (k B A : Type u) [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] (F : GenericallySmoothFamily k B)
    (E : EtaleCoordinateChart F A) (N : ℕ), F.fittingExponent < N →
    letI := polynomialAlgebraOf (k := k) F.parameter
    ∀ j ∈ Ideal.span {F.parameter} * fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension,
    ∀ 𝔭 : Ideal (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (Ideal.span {F.parameter} * fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension) j),
      𝔭.IsPrime → algebraMap B _ F.parameter ∈ 𝔭 →
      ∃ (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords), (∀ i, g i ∈ E.vanishingIdeal N) ∧
        ∃ hx : algebraMap B (Localization.Away j) (F.parameter * E.restriction (E.jacobianDet g J)) * IsLocalization.Away.invSelf j ∈
          Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (Ideal.span {F.parameter} * fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension) j,
          (⟨_, hx⟩ : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra _ j) ∉ 𝔭

end Desingularization.FunctorialResolution.FormalTubes
