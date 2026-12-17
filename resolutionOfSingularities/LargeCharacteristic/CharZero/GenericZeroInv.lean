import LargeCharacteristic.Excellent.Descent.GenericInv
import LargeCharacteristic.CharZero.Defs
import LargeCharacteristic.CharZero.GenericZeroInvChain

noncomputable section

universe u

open IsLocalRing LargeCharacteristic.Descent LargeCharacteristic.Descent.GenericData

namespace LargeCharacteristic.CharZero

theorem genericZeroInv_invAtPrime_le {k : Type u} [Field k] [CharZero k] {d : ℕ} {B : Type u}
    [CommRing B] [IsNoetherianRing B] [Algebra k B] (D : GenericData B) (g : Gauge (d + 2))
    (hg : GoodLarge g) (hB : IsExcellentRing B) [IsDomain B] [D.P.IsPrime]
    (hP : D.P.height = D.e) (hA : IsRegularRing D.A) (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z)
    (hzE : Excellent.ExcLocal k d (Localization.AtPrime z)) [(D.primeR z).IsPrime]
    (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) (hF : D.IsGrCharSystem hfin F) :
    Excellent.excInvAtPrime F g (D.primeR z) ≤ inv g (Localization.AtPrime z) :=
  LargeCharacteristic.Excellent.Descent.GenericData.genericZeroInv_le D g hg hB hP hA z hz hzE hfin F hF

theorem genericZeroInv_invAtPrime_eq {k : Type u} [Field k] [CharZero k] {d : ℕ} {B : Type u}
    [CommRing B] [IsNoetherianRing B] [Algebra k B] (D : GenericData B) (g : Gauge (d + 2))
    (hg : GoodLarge g) (hB : IsExcellentRing B) [IsDomain B] [D.P.IsPrime]
    (hP : D.P.height = D.e) (hA : IsRegularRing D.A) (q : Ideal B) [q.IsPrime] (hq : D.P ≤ q)
    {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O] [Algebra B O]
    [IsScalarTower k B O] [IsLocalization.AtPrime O q] (hqE : Excellent.ExcLocal k d O)
    (hμ : D.μ = mu O)
    (hlift : ∃ (f : ℕ) (u : Fin f → O),
      IsInvariantLift (mu O) (ideal g O) (centre g O) (fun i => algebraMap B O (D.x i))
        (fun j => algebraMap B O (D.Y j)) u (fun j => (D.n j : ℚ) / D.N))
    [(D.primeR q).IsPrime] (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) (hF : D.IsGrCharSystem hfin F) :
    Excellent.excInvAtPrime F g (D.primeR q) = inv g O :=
  LargeCharacteristic.Excellent.Descent.GenericData.genericZeroInv_eq D g hg hB hP hA q hq hqE hlift hfin F hF

end LargeCharacteristic.CharZero

end
