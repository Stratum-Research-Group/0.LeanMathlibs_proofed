import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.DivisorialChartProperties
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

def QuotientByUnitFaceFree (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (π : IdealSheaf Λ K) {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) (V : PointSpace Λ K) (A : Subalgebra Λ K)
    {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → IsNormalVariety V → spec A ⊆ V → ToricAdicChart p A Q e α β →
  IsBoundaryCompatibleChart π D A e α β → (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → IsSncWithDivisors π D R) →
  ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R → IsCentredShrunk R A Q e →
  ∀ u ∈ spec A, R ≤ u → IsUnitIn u (unitMonomial e α) →
    ∃ (n : ℕ) (t : Fin n → Fin r → ℤ) (φ : Fin n → ((Fin r → ℤ) →+ ℤ)), (∀ i, t i ∈ Q) ∧
      (∀ i, Desingularization.LogResolution.BirationalAlgebra.ToricFans.IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) ∧ (∀ i, ∀ q ∈ Q, IsUnitIn u (unitMonomial e q) → φ i q = 0) ∧
      (∀ i j, φ i (t j) = if i = j then 1 else 0) ∧
      ∀ a ∈ Q, ∃ (c : Fin n → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ Q ∧ f₂ ∈ Q ∧ IsUnitIn u (unitMonomial e f₁) ∧
        IsUnitIn u (unitMonomial e f₂) ∧ a + f₂ = f₁ + ∑ i, c i • t i

def ExistsRegularToricPrimeAtUnitLocus (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (π : IdealSheaf Λ K) {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) (V : PointSpace Λ K) (A : Subalgebra Λ K)
    {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → IsNormalVariety V → spec A ⊆ V → ToricAdicChart p A Q e α β →
  IsBoundaryCompatibleChart π D A e α β → (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → IsSncWithDivisors π D R) →
  ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R → IsCentredShrunk R A Q e →
  ∀ u ∈ spec A, R ≤ u → IsUnitIn u (unitMonomial e α) →
    ∃ (c : ℕ) (𝔭 : Ideal (ToricPolynomialRing ULiftInt.{u} Q c)) (_ : 𝔭.IsPrime), IsRegularLocalRing (Localization.AtPrime 𝔭) ∧
      ∀ q (hq : q ∈ Q), (toricMonomial ULiftInt Q c ⟨q, hq⟩ ∉ 𝔭 ↔ IsUnitIn u (unitMonomial e q))

def ExistsRegularChartPrimeAtUnitLocus (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (π : IdealSheaf Λ K) {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) (V : PointSpace Λ K) (A : Subalgebra Λ K)
    {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → IsNormalVariety V → spec A ⊆ V → ∀ T : ToricAdicChart p A Q e α β,
  IsBoundaryCompatibleChart π D A e α β → (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → IsSncWithDivisors π D R) →
  ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R → IsCentredShrunk R A Q e →
  ∀ u ∈ spec A, R ≤ u → IsUnitIn u (unitMonomial e α) →
    ∃ (P : Ideal T.S) (_ : P.IsPrime), IsRegularLocalRing (Localization.AtPrime P) ∧
      ∀ q : Q, (T.T.χ (Multiplicative.ofAdd q) ∉ P ↔ IsUnitIn u (unitMonomial e (q : Fin r → ℤ)))

def IsRegularLocalRingDescendsFlat : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [IsNoetherianRing A] [IsNoetherianRing B],
    Module.Flat A B → IsRegularLocalRing B → IsRegularLocalRing A

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
