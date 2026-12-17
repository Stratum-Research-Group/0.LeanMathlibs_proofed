import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LevelIdealGluing
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
universe u

def idealFinProd {k K : Type u} [CommRing k] [Field K] [Algebra k K] : (n : ℕ) → (Fin n → IdealSheaf k K) → IdealSheaf k K
  | 0, _ => unitIdeal
  | n + 1, J => idealMul (J 0) (idealFinProd n (fun l => J l.succ))

theorem faithfulSMul_of_isScalarTower {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
    [Algebra K K'] [IsScalarTower k K K'] [h : FaithfulSMul k K] : FaithfulSMul k K' := by
  rw [faithfulSMul_iff_algebraMap_injective] at h ⊢
  rw [IsScalarTower.algebraMap_eq k K K']
  exact (algebraMap K K').injective.comp h

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem isCoherentIdeal_prod (hI : IdealSheafProperties k) [FaithfulSMul k K] {F : EquivariantBoundaryVariety k K j} :
    ∀ (n : ℕ) (J : Fin n → IdealSheaf k K), (∀ l, IsCoherentIdeal F.X (J l)) → IsCoherentIdeal F.X (idealFinProd n J)
  | 0, _, _ => (hI.ops F.idl F.idl).2.2.2.2
  | n + 1, J, hJ => (hI.ops (hJ 0) (isCoherentIdeal_prod hI n _ (fun l => hJ l.succ))).1

theorem principal_pullback_of_principal_pullback_prod (hI : IdealSheafProperties k) (hP : ValuativePointProperties k) [FaithfulSMul k K] {F : EquivariantBoundaryVariety k K j} {R Rx : Subalgebra k K}
    {w : LocalSeminorm k K} (c : w.IsCentredAt R) (hRx : Rx ∈ F.X) (hd : Dominates R Rx) :
    ∀ (n : ℕ) (J : Fin n → IdealSheaf k K), (∀ l, IsCoherentIdeal F.X (J l)) → IsPrincipalAt (pullback F.X (idealFinProd n J)) R →
      ∀ l, IsPrincipalAt (pullback F.X (J l)) R
  | 0, _, _, _, l => l.elim0
  | n + 1, J, hJ, hp, l => by
    have h2 := principal_pullback_of_principal_pullback_mul hI hP c hRx hd (hJ 0) (isCoherentIdeal_prod hI n _ (fun l => hJ l.succ)) hp
    exact Fin.cases h2.1 (fun l' => principal_pullback_of_principal_pullback_prod hI hP c hRx hd n _ (fun l => hJ l.succ) h2.2 l') l
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts
