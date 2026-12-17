import Mathlib
namespace Desingularization.FunctorialResolution.SncCharts.Definitions
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.minimalPrimeCount {R : Type u} [CommRing R] (I : Ideal R) : ℕ := (I.minimalPrimes).ncard

def _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (R : Type u) [CommRing R] [IsLocalRing R] {r : ℕ} (I : Ideal R) (C : Fin r → Ideal R) : Prop :=
  IsNoetherianRing R ∧
  ∃ (m : ℕ) (z : Fin m → R), Ideal.span (Set.range z) = maximalIdeal R ∧ ringKrullDim R = m ∧
    ∃ (S : Finset (Fin m)) (σ : ∀ l, C l ≠ ⊤ → Fin m),
      I.radical = (Ideal.span {∏ i ∈ S, z i}).radical ∧
      (∀ l (h : C l ≠ ⊤), (C l).radical = (Ideal.span {z (σ l h)}).radical ∧ σ l h ∉ S) ∧
      ∀ l l' (h : C l ≠ ⊤) (h' : C l' ≠ ⊤), σ l h = σ l' h' → l = l'

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal {W : Scheme.{u}} (Z : Set W) : W.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure Z, isClosed_closure⟩

end

end Desingularization.FunctorialResolution.SncCharts.Definitions
