import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

def HasMonicEquationOverFiniteFree (κ : Type u) [Field κ] {A : Type u} [CommRing A] [Algebra κ A] (I : Ideal A) (F : Type u)
    [NormedField F] : Prop :=
  ∀ (E : Type u) [CommRing E] [Algebra A E] [Algebra κ E] [IsScalarTower κ A E] [Module.Free A E] [Module.Finite A E]
    (g : (E →+* F) → F), IsHenselFunction κ (I.map (algebraMap A E)) g →
    ∃ (N : ℕ) (c : Fin N → (A →+* F) → F), (∀ i, IsHenselFunction κ I (c i)) ∧ ∀ π, IsAdmissible I π → ∀ z : F,
      (z ^ N + ∑ i : Fin N, c i π * z ^ (i : ℕ) = 0 ↔ ∃ χ : E →+* F, χ.comp (algebraMap A E) = π ∧ g χ = z)

end Desingularization.LogResolution.ThickLocalUniformization
