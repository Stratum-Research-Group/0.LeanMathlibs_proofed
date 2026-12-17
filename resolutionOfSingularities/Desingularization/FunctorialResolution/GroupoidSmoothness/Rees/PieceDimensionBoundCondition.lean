import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJetConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.FormalTubes

def RelativeDimensionOfPieceLe : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] (A K : Type u) [CommRing A]
    [CommRing K] [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A]
    [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K) (𝔞 : Ideal A) (a b e m : ℕ) (d : ℕ) (t : Fin d → A),
    1 ≤ a → 1 ≤ b → IsReesData Q (𝔞 ^ a * Q.baseIdeal ^ b) Q.baseIdeal → Q.baseIdeal.IsPrime → Algebra.Smooth k (A ⧸ Q.baseIdeal) →
    (MvPolynomial.aeval (fun i => Ideal.Quotient.mk Q.baseIdeal (t i)) : MvPolynomial (Fin d) k →ₐ[k] A ⧸ Q.baseIdeal).toRingHom.Etale →
    1 ≤ m → m ≤ p ^ e →
    (∃ f ∈ 𝔞, f ∈ nonZeroDivisors A) → (∃ g ∈ Q.baseIdeal, g ∈ nonZeroDivisors A) →
    ∀ (κ : powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A ⧸ Q.baseIdeal ^ m) (J : JetPresentation (powerSubalgebra k Q.baseIdeal (p ^ e))) (w : Fin J.rank → K),
      Q.IsJetBasis (p ^ e) m κ J w → Q.IsPresentedInDegree J.degreeBound → 1 ≤ J.degreeBound →
    ∀ (ei : K) (D : ℕ), ei ∈ Q.piece 0 → IsIdempotentElem ei → (∃ i, w i * ei = w i) →
      (∀ Qe : BigradedData A (Localization.Away ei), IsRestriction Q ei Qe → HasRelativeDimension k Qe D) →
      D ≤ J.rank + d

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
