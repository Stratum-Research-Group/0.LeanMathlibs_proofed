import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.FormallyEtaleCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.QuotientConstants
open MvPolynomial

universe u

section

variable {S : Type u} [CommRing S] (e : S) (k : ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.map_C_span_singleton : (Ideal.map (C : S →+* MvPolynomial (Fin k) S) (Ideal.span {e})) = Ideal.span {C e} := by
  rw [Ideal.map_span, Set.image_singleton]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.quotientPolynomialEquiv : (MvPolynomial (Fin k) S ⧸ Ideal.span {(C e : MvPolynomial (Fin k) S)}) ≃+*
    MvPolynomial (Fin k) (S ⧸ Ideal.span {e}) :=
  (Ideal.quotEquivOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.map_C_span_singleton e k).symm).trans
    (quotientEquivQuotientMvPolynomial (σ := Fin k) (Ideal.span {e})).symm.toRingEquiv

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.quotientConstantMap : (S ⧸ Ideal.span {e}) →+* (MvPolynomial (Fin k) S ⧸ Ideal.span {(C e : MvPolynomial (Fin k) S)}) :=
  Ideal.quotientMap _ C (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    exact Ideal.subset_span rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.quotientConstantMap_mk (s : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.quotientConstantMap e k (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (C s) := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.QuotientConstants
