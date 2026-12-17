import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.QuotientFormalFiber
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

theorem isGeometricallyRegularFiber_localCompletion_iff_of_ringEquiv {A₁ A₂ : Type u} [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁]
    [CommRing A₂] [IsLocalRing A₂] (e : A₁ ≃+* A₂) (Q : Ideal A₂) [Q.IsPrime] :
    IsGeometricallyRegularFiber A₂ (CohenStructureAndGRings.LocalCompletion A₂) Q ↔ IsGeometricallyRegularFiber A₁ (CohenStructureAndGRings.LocalCompletion A₁) (Q.comap (e : A₁ →+* A₂)) := by
  letI : Algebra A₁ A₂ := (e : A₁ →+* A₂).toAlgebra
  exact isGeometricallyRegularFiber_iff_of_surjective (A := A₁) (A' := A₂) e.surjective Q

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
