import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinedLocalizationCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] (A : Subalgebra Λ K) {S : Type u} [CommRing S] (σ : S →+* A) (h : K) (hs : S)
  (e₁ e₂ : ℕ) (z : Fin (e₁ + e₂) → K')

theorem le_adjoinInverse : A ≤ adjoinInverse A h := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_adjoinInverse : h⁻¹ ∈ adjoinInverse A h := Algebra.subset_adjoin (Or.inr rfl)

theorem awayMixedLaurentExtension_eq_laurentChart : awayMixedLaurentExtension A h z = laurentChart (adjoinInverse A h) z := rfl

noncomputable def toLocalizationAway : S →+* adjoinInverse A h := (Subalgebra.inclusion (le_adjoinInverse A h)).toRingHom.comp σ

noncomputable def polynomialToChartRing : MvPolynomial (Fin (e₁ + e₂)) S →+* laurentChart (adjoinInverse A h) z :=
  (evalCoordsInChart (adjoinInverse A h) z).comp (MvPolynomial.map (toLocalizationAway A σ h))

theorem coe_polynomialToChartRing (a : MvPolynomial (Fin (e₁ + e₂)) S) :
    (polynomialToChartRing A σ h e₁ e₂ z a : K') = evalCoords (adjoinInverse A h) z (MvPolynomial.map (toLocalizationAway A σ h) a) := rfl

theorem polynomialToChartRing_C (s : S) : (polynomialToChartRing A σ h e₁ e₂ z (C s) : K') = algebraMap K K' (σ s : K) := by
  rw [coe_polynomialToChartRing, map_C, evalCoords_C]; rfl

theorem polynomialToChartRing_X (i : Fin (e₁ + e₂)) : (polynomialToChartRing A σ h e₁ e₂ z (X i) : K') = z i := by
  rw [coe_polynomialToChartRing, map_X, evalCoords_X]

variable {A σ h hs e₁ e₂ z}

theorem isUnit_polynomialToChartRing_localizingElement (hsh : (σ hs : K) = h) (h0 : h ≠ 0) (hz : AlgebraicIndependent K z) :
    IsUnit (polynomialToChartRing A σ h e₁ e₂ z (localizingElement e₁ e₂ hs)) := by
  have e : polynomialToChartRing A σ h e₁ e₂ z (localizingElement e₁ e₂ hs) = polynomialToChartRing A σ h e₁ e₂ z (C hs) * evalCoordsInChart (adjoinInverse A h) z (unitVarsProd _ e₁ e₂) := by
    rw [localizingElement, map_mul]
    congr 1
    rw [polynomialToChartRing, RingHom.comp_apply, unitVarsProd, unitVarsProd, map_prod]
    simp only [map_X, map_prod]
  rw [e]
  refine IsUnit.mul ?_ (isUnit_evalCoordsInChart_unitVarsProd hz)
  refine IsUnit.of_mul_eq_one ⟨algebraMap K K' h⁻¹, algebraMap_mem_laurentChart _ z (inv_mem_adjoinInverse A h)⟩ (Subtype.ext ?_)
  rw [Subalgebra.coe_mul, polynomialToChartRing_C, hsh, Subalgebra.coe_one, ← map_mul, mul_inv_cancel₀ h0, map_one]

noncomputable def liftToChartRing (hsh : (σ hs : K) = h) (h0 : h ≠ 0) (hz : AlgebraicIndependent K z) :
    AdjoinedLocalization e₁ e₂ hs →+* laurentChart (adjoinInverse A h) z :=
  IsLocalization.Away.lift (localizingElement e₁ e₂ hs) (isUnit_polynomialToChartRing_localizingElement hsh h0 hz)

noncomputable def liftToExtensionField (hsh : (σ hs : K) = h) (h0 : h ≠ 0) (hz : AlgebraicIndependent K z) : AdjoinedLocalization e₁ e₂ hs →+* K' :=
  (laurentChart (adjoinInverse A h) z).val.toRingHom.comp (liftToChartRing hsh h0 hz)

theorem liftToChartRing_algebraMap (hsh : (σ hs : K) = h) (h0 : h ≠ 0) (hz : AlgebraicIndependent K z) (a : MvPolynomial (Fin (e₁ + e₂)) S) :
    liftToChartRing hsh h0 hz (algebraMap _ _ a) = polynomialToChartRing A σ h e₁ e₂ z a :=
  IsLocalization.Away.lift_eq _ _ a

theorem liftToExtensionField_toAdjoinedLocalization (hsh : (σ hs : K) = h) (h0 : h ≠ 0) (hz : AlgebraicIndependent K z) (s : S) :
    liftToExtensionField hsh h0 hz (toAdjoinedLocalization e₁ e₂ hs s) = algebraMap K K' (σ s : K) := by
  simp only [liftToExtensionField, toAdjoinedLocalization, RingHom.comp_apply, liftToChartRing_algebraMap]
  exact polynomialToChartRing_C A σ h e₁ e₂ z s

theorem liftToExtensionField_adjoinedVar (hsh : (σ hs : K) = h) (h0 : h ≠ 0) (hz : AlgebraicIndependent K z) (i : Fin (e₁ + e₂)) :
    liftToExtensionField hsh h0 hz (adjoinedVar e₁ e₂ hs i) = z i := by
  simp only [liftToExtensionField, adjoinedVar, RingHom.comp_apply, liftToChartRing_algebraMap]
  exact polynomialToChartRing_X A σ h e₁ e₂ z i

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
