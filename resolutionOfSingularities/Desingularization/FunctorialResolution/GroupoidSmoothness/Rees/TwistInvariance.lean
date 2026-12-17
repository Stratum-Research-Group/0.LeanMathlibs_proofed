import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueAtArcs
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.FormalTubes

def FittingValueInvariantUnderTwist : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    (κ : Type u) [Field κ] [Algebra k κ] (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) (u : (HahnRing κ)ˣ), P.HasParameter t →
    (∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) →
    ∃ Pg : Q.FibrePoint (HahnRing κ), Pg.HasParameter ((u : HahnRing κ) * t) ∧
      (∀ a : A, Pg.eval (algebraMap A Q.bigradedAlgebra a) = P.eval (algebraMap A Q.bigradedAlgebra a)) ∧
      (∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν), Pg.eval (Q.generator hx) = ((u⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) ^ ν.2 * P.eval (Q.generator hx)) ∧
      ∀ (D : ℕ) {n n' : ℕ} {a₁ a₂ : K} (h₁ : a₁ ∈ Q.piece (n + 1, 0)) (h₂ : a₂ ∈ Q.piece (0, n' + 1))
        (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))) (hu' : IsUnit (Pg.eval (Q.generator h₁ * Q.generator h₂))),
        fittingValueAtArc k Pg h₁ h₂ hu' D = fittingValueAtArc k P h₁ h₂ hu D

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
