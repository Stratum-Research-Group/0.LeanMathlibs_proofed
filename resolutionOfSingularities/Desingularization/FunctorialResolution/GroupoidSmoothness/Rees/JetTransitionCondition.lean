import Desingularization.FunctorialResolution.GroupoidSmoothness.EtaleChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness

def ExistsJetTransitionForSmoothPair : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (e m : ℕ), 0 < m → m ≤ p ^ e →
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A]
    [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K) (𝔠 : Ideal A), IsReesData Q 𝔠 Q.baseIdeal → Q.baseIdeal.IsPrime →
  ∀ (κ : powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A ⧸ Q.baseIdeal ^ m),
    (∀ x : A, κ ⟨_, pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) →
  ∀ (J : JetPresentation (powerSubalgebra k Q.baseIdeal (p ^ e))) (w : Fin J.rank → K), Q.IsJetBasis (p ^ e) m κ J w → Q.IsPresentedInDegree J.degreeBound →
  ∀ (B KB : Type u) [CommRing B] [CommRing KB] [Algebra B KB] [Algebra k B] [Algebra.FiniteType k B]
    [IsReduced B] [IsLocalization (nonZeroDivisors B) KB] (a b : A →ₐ[k] B),
    (a : A →+* B).Smooth → (b : A →+* B).Smooth → Q.baseIdeal.map a = Q.baseIdeal.map b → 𝔠.map a = 𝔠.map b →
  ∀ (φa φb : K →+* KB), φa.comp (algebraMap A K) = (algebraMap B KB).comp a →
    φb.comp (algebraMap A K) = (algebraMap B KB).comp b →
  ∀ (QB : BigradedData B KB), IsReesData QB (𝔠.map a) (Q.baseIdeal.map a) →
  ∀ (l : ℕ) (β : Fin l → B) (aT bT : powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β)
    (can : powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →ₐ[k] B ⧸ (Q.baseIdeal.map a) ^ m)
    (aM bM : A ⧸ Q.baseIdeal ^ m →ₐ[k] B ⧸ (Q.baseIdeal.map a) ^ m),
    (∀ x : A, aM (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (a x)) →
    (∀ x : A, bM (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (b x)) →
    can.comp aT = aM.comp κ → can.comp bT = bM.comp κ →
    (letI : Algebra (powerSubalgebra k Q.baseIdeal (p ^ e)) (A ⧸ Q.baseIdeal ^ m) := κ.toRingHom.toAlgebra
     letI : Algebra (powerSubalgebra k Q.baseIdeal (p ^ e)) (powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β) := (aT : powerSubalgebra k Q.baseIdeal (p ^ e) →+* _).toAlgebra
     letI : Algebra (powerSubalgebra k Q.baseIdeal (p ^ e)) (B ⧸ (Q.baseIdeal.map a) ^ m) := (aM.toRingHom.comp κ.toRingHom).toAlgebra
     ∀ (aMS : A ⧸ Q.baseIdeal ^ m →ₐ[powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ (Q.baseIdeal.map a) ^ m)
       (canS : powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →ₐ[powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ (Q.baseIdeal.map a) ^ m),
       (∀ x, aMS x = aM x) → (∀ y, canS y = can y) →
       Function.Bijective (Algebra.TensorProduct.productMap aMS canS)) →
    (letI : Algebra (powerSubalgebra k Q.baseIdeal (p ^ e)) (A ⧸ Q.baseIdeal ^ m) := κ.toRingHom.toAlgebra
     letI : Algebra (powerSubalgebra k Q.baseIdeal (p ^ e)) (powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β) := (bT : powerSubalgebra k Q.baseIdeal (p ^ e) →+* _).toAlgebra
     letI : Algebra (powerSubalgebra k Q.baseIdeal (p ^ e)) (B ⧸ (Q.baseIdeal.map a) ^ m) := (bM.toRingHom.comp κ.toRingHom).toAlgebra
     ∀ (bMS : A ⧸ Q.baseIdeal ^ m →ₐ[powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ (Q.baseIdeal.map a) ^ m)
       (canS : powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →ₐ[powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ (Q.baseIdeal.map a) ^ m),
       (∀ x, bMS x = bM x) → (∀ y, canS y = can y) →
       Function.Bijective (Algebra.TensorProduct.productMap bMS canS)) →
    ∃ xT : FrameGroupoidRing k (powerSubalgebra k Q.baseIdeal (p ^ e)) J.rank →+* powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β,
      IsPointOf (J.basisChangeIdeal k) xT ∧ pointSource xT = (aT : powerSubalgebra k Q.baseIdeal (p ^ e) →+* _) ∧ pointTarget xT = (bT : powerSubalgebra k Q.baseIdeal (p ^ e) →+* _) ∧
      ∀ i, φa (w i) - ∑ s : {s // J.degree s = J.degree i},
          algebraMap B KB (quotientLift _ (can (pointMatrix xT s.1 i))) * φb (w s.1) ∈ (Q.baseIdeal.map a) ^ m • QB.piece (J.degree i)

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
