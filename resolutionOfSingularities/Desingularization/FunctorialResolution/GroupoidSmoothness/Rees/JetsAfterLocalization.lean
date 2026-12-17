import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness

def ExistsJetAfterLocalization : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A] [Algebra.FiniteType k A]
    [IsReduced A] [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K) (e m n₁ : ℕ),
    Q.baseIdeal.IsPrime → Algebra.Smooth k (A ⧸ Q.baseIdeal) → (∀ ν, (Q.piece ν).FG) → m ≤ p ^ e →
    ∃ g : A, g ∉ Q.baseIdeal ∧
      letI : Algebra (Localization.Away g) (Localization.Away (algebraMap A K g)) :=
        (Localization.awayMap (algebraMap A K) g).toAlgebra
      ∀ (Q' : BigradedData (Localization.Away g) (Localization.Away (algebraMap A K g))),
        Q'.baseIdeal = Q.baseIdeal.map (algebraMap A (Localization.Away g)) →
        (∀ ν, Q'.piece ν = Submodule.span (Localization.Away g)
          (algebraMap K (Localization.Away (algebraMap A K g)) '' (Q.piece ν : Set K))) →
        ∀ κ' : powerSubalgebra k Q'.baseIdeal (p ^ e) →ₐ[k] Localization.Away g ⧸ Q'.baseIdeal ^ m,
          (∀ x, κ' ⟨_, pow_mem_frobeniusPowerSubalgebra k Q'.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) →
          ∃ (J : JetPresentation (powerSubalgebra k Q'.baseIdeal (p ^ e))) (w : Fin J.rank → Localization.Away (algebraMap A K g)),
            J.degreeBound = n₁ ∧ Q'.IsJetBasis (p ^ e) m κ' J w

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
