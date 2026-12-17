import LargeCharacteristic.Descent.GenericProjection
import LargeCharacteristic.Invariant.Genericity
import LargeCharacteristic.Descent.GenericPrimeR
import LargeCharacteristic.Descent.GenericInvAssembly

noncomputable section

namespace LargeCharacteristic

namespace Descent

namespace GenericData

open IsLocalRing

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B] (D : GenericData B)

theorem primeR_isPrime [D.P.IsPrime] (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z) :
    (D.primeR z).IsPrime := by
  exact D.genericPrimeR_isPrime z hz

theorem polyBasis_isPBasis [CharP D.A p] {ι : Type*} {b : ι → D.A} (hb : IsPBasis p b) :
    IsPBasis p (D.polyBasis b) := by
  exact D.genericPrimeR_polyBasis_isPBasis hb

theorem primeR_eq_span {ι : Type*} {b : ι → D.A} {Z : Set ι} (z : Ideal B)
    (hZ : z.map (Ideal.Quotient.mk D.P) = Ideal.span (b '' Z)) :
    D.primeR z = Ideal.span (D.polyBasis b '' (Sum.inl '' Z ∪ Set.range Sum.inr)) := by
  exact D.genericPrimeR_eq_span z hZ

theorem primeR_quotient_isPBasis [CharP D.A p] {ι : Type*} {b : ι → D.A} {Z : Set ι}
    (z : Ideal B) (hZ : z.map (Ideal.Quotient.mk D.P) = Ideal.span (b '' Z))
    (hC : IsPBasis p fun i : (Zᶜ : Set ι) => Ideal.Quotient.mk (Ideal.span (b '' Z)) (b i)) :
    IsPBasis p fun i : ((Sum.inl '' Z ∪ Set.range Sum.inr)ᶜ : Set (ι ⊕ Fin D.e)) =>
      Ideal.Quotient.mk (D.primeR z) (D.polyBasis b i) := by
  exact D.genericPrimeR_quotient_isPBasis z hZ hC

theorem ringKrullDim_primeR_le (hB : Algebra.FiniteType k B) [IsDomain B] [D.P.IsPrime]
    (hP : D.P.height = D.e) (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z)
    (hzE : EFTLocal k d (Localization.AtPrime z)) [(D.primeR z).IsPrime] :
    ringKrullDim (Localization.AtPrime (D.primeR z)) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
  exact D.genericPrimeR_ringKrullDim_le hP z hz hzE

theorem exists_not_mem_of_not_mem_primeR (q : Ideal B) (a : D.polyRing) (ha : a ∉ D.primeR q) :
    ∃ s : B, s ∉ q ∧ ∀ z : Ideal B, D.P ≤ z → a ∈ D.primeR z → s ∈ z := by
  exact D.genericPrimeR_exists_not_mem q a ha

theorem invAtPrime_le_inv (g : Gauge (d + 2)) (hg : g.Good p) (hB : Algebra.FiniteType k B)
    [IsDomain B] [D.P.IsPrime] (hP : D.P.height = D.e) [CharP D.A p] {ι : Type u} {b : ι → D.A}
    (hb : IsPBasis p b)
    (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z) (hzE : EFTLocal k d (Localization.AtPrime z))
    [(D.primeR z).IsPrime] (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) (hF : D.IsGrCharSystem hfin F) :
    invAtPrime p (D.polyBasis b) (D.primeR z) F g ≤ inv g (Localization.AtPrime z) := by
  exact D.genericInv_invAtPrime_le g hg hB hP hb z hz hzE hfin F hF

theorem invAtPrime_eq_inv (g : Gauge (d + 2)) (hg : g.Good p) (hB : Algebra.FiniteType k B)
    [IsDomain B] [D.P.IsPrime] (hP : D.P.height = D.e) [CharP D.A p] {ι : Type u} {b : ι → D.A}
    (hb : IsPBasis p b)
    (q : Ideal B) [q.IsPrime] (hq : D.P ≤ q) {O : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [Algebra k O] [Algebra B O] [IsScalarTower k B O]
    [IsLocalization.AtPrime O q] (hqE : EFTLocal k d O) (hμ : D.μ = mu O)
    (hlift : ∃ (f : ℕ) (u : Fin f → O),
      IsInvariantLift (mu O) (ideal g O) (centre g O) (fun i => algebraMap B O (D.x i))
        (fun j => algebraMap B O (D.Y j)) u (fun j => (D.n j : ℚ) / D.N))
    [(D.primeR q).IsPrime] (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) (hF : D.IsGrCharSystem hfin F) :
    invAtPrime p (D.polyBasis b) (D.primeR q) F g = inv g O := by
  exact D.genericInv_invAtPrime_eq g hg hB hP hb q hq hqE hlift hfin F hF

end GenericData

end Descent

end LargeCharacteristic

end
