import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
universe u

def IsDomainOfRegularLocal : Prop := ∀ (R : Type u) [CommRing R], IsRegularLocalRing R → IsDomain R

def MonoidPolyDomainKrullDim : Prop := ∀ (κ : Type u) [Field κ] {r : ℕ} (M : AddSubmonoid (Fin r → ℤ)) (c : ℕ), M.FG →
  IsDomain (MvPolynomial (Fin c) (AddMonoidAlgebra κ M)) ∧
  ringKrullDim (MvPolynomial (Fin c) (AddMonoidAlgebra κ M)) =
    ((Module.finrank ℤ (Submodule.span ℤ (M : Set (Fin r → ℤ))) + c : ℕ) : WithBot ℕ∞)

def MonomialFreeLocalizationRegular : Prop := ∀ (κ : Type u) [Field κ] {r : ℕ} (M : AddSubmonoid (Fin r → ℤ)) (c : ℕ), M.FG →
  ∀ (w : Ideal (MvPolynomial (Fin c) (AddMonoidAlgebra κ M))) [w.IsPrime],
  (∀ m : M, MvPolynomial.C (AddMonoidAlgebra.single m 1) ∉ w) → IsRegularLocalRing (Localization.AtPrime w)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
