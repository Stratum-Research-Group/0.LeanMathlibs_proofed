import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.JetFrameRings
import Desingularization.FunctorialResolution.JetTubes.DilatedCoordinateChange.ChartIsomorphism
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes MvPolynomial

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem exists_smooth_chart_at_parameter : ∃ φ : MvPolynomial (Fin S.jetData.rank) (Localization.Away S.parameterVariable) →+*
      Localization.Away (MvPolynomial.X none : S.ParameterRing),
    (∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap S.ParameterPolynomialRing _ p)) = algebraMap S.ParameterRing _ (S.parameterSubstitution p)) ∧
    (∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j)))) ∧
    φ.Smooth ∧ Function.Surjective (PrimeSpectrum.comap φ) := by
  have _i1 := S.smooth_jetFrameRing
  have _i2 := S.isDomain_jetFrameRing
  have key := DilatedCoordinateChange.exists_chart_isomorphism k
    (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f)
    (Fin S.L) (Fin S.jetData.rank) (fun l => S.coefficientMap (MvPolynomial.X l)) S.M
  exact key

end JetSetup

end Desingularization.FunctorialResolution.JetTubes
