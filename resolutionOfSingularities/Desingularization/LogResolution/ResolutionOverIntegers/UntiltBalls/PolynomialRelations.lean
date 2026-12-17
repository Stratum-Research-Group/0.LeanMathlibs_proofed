import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianEtaleQuotient

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open MvPolynomial

section
variable {k : Type*} [CommRing k] {n N : ℕ}
  (g : Fin N → MvPolynomial (Fin N ⊕ Fin n) k)

noncomputable def relationsOverPoly : Fin N → MvPolynomial (Fin N) (MvPolynomial (Fin n) k) :=
  fun i => sumAlgEquiv k (Fin N) (Fin n) (g i)

noncomputable def toQuotRelations : MvPolynomial (Fin N ⊕ Fin n) k →+* QuotRelations (relationsOverPoly g) :=
  (Ideal.Quotient.mk _).comp (sumAlgEquiv k (Fin N) (Fin n)).toRingEquiv.toRingHom

theorem toQuotRelations_apply (x : MvPolynomial (Fin N ⊕ Fin n) k) :
    toQuotRelations g x = Ideal.Quotient.mk _ (sumAlgEquiv k (Fin N) (Fin n) x) := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
