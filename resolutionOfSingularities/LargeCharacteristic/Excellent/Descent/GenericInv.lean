import LargeCharacteristic.Descent.GenericInv
import LargeCharacteristic.Excellent.Descent.GenericPrimeR
import LargeCharacteristic.Excellent.Descent.GenericInvAssembly

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open LargeCharacteristic.Descent LargeCharacteristic.Descent.GenericData

namespace GenericData

open IsLocalRing

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B] (D : GenericData B)

theorem ringKrullDim_primeR_le [IsDomain B] [D.P.IsPrime]
    (hP : D.P.height = D.e) (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z)
    (hzE : ExcLocal k d (Localization.AtPrime z)) [(D.primeR z).IsPrime] :
    ringKrullDim (Localization.AtPrime (D.primeR z)) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
  exact genericPrimeR_ringKrullDim_le D hP z hz hzE

theorem invAtPrime_le_inv (g : Gauge (d + 2)) (hg : g.Good p) (hB : IsExcellentRing B)
    [IsDomain B] [D.P.IsPrime] (hP : D.P.height = D.e) [CharP D.A p] (hA : IsRegularRing D.A)
    (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z) (hzE : ExcLocal k d (Localization.AtPrime z))
    [(D.primeR z).IsPrime] (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) (hF : D.IsGrCharSystem hfin F) :
    excInvAtPrime F g (D.primeR z) ≤ inv g (Localization.AtPrime z) := by
  exact genericInv_invAtPrime_le D g hg hB hP hA z hz hzE hfin F hF

theorem invAtPrime_eq_inv (g : Gauge (d + 2)) (hg : g.Good p) (hB : IsExcellentRing B)
    [IsDomain B] [D.P.IsPrime] (hP : D.P.height = D.e) [CharP D.A p] (hA : IsRegularRing D.A)
    (q : Ideal B) [q.IsPrime] (hq : D.P ≤ q) {O : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [Algebra k O] [Algebra B O] [IsScalarTower k B O]
    [IsLocalization.AtPrime O q] (hqE : ExcLocal k d O) (hμ : D.μ = mu O)
    (hlift : ∃ (f : ℕ) (u : Fin f → O),
      IsInvariantLift (mu O) (ideal g O) (centre g O) (fun i => algebraMap B O (D.x i))
        (fun j => algebraMap B O (D.Y j)) u (fun j => (D.n j : ℚ) / D.N))
    [(D.primeR q).IsPrime] (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) (hF : D.IsGrCharSystem hfin F) :
    excInvAtPrime F g (D.primeR q) = inv g O := by
  exact genericInv_invAtPrime_eq D g hg hB hP hA q hq hqE hlift hfin F hF

end GenericData

end Descent

end LargeCharacteristic.Excellent

end
