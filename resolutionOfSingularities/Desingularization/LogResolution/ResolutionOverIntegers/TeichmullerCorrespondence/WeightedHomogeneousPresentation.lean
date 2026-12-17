import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JouanolouTrick
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

universe u

abbrev PresentationRing (Λ : Type u) [CommRing Λ] (r N : ℕ) := MvPolynomial (Fin r ⊕ Fin N) Λ

abbrev LocalizedQuotientRing {Λ : Type u} [CommRing Λ] {r N c : ℕ} (f : Fin c → PresentationRing Λ r N) (δ : PresentationRing Λ r N) :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range f)) δ)

noncomputable def toLocalizedQuotient {Λ : Type u} [CommRing Λ] {r N c : ℕ} (f : Fin c → PresentationRing Λ r N) (δ : PresentationRing Λ r N)
    (x : PresentationRing Λ r N) : LocalizedQuotientRing f δ :=
  algebraMap _ (LocalizedQuotientRing f δ) (Ideal.Quotient.mk (Ideal.span (Set.range f)) x)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
