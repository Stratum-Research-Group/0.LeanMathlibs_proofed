import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
import Desingularization.LogResolution.LogChartAlgebra.StarSubdivisionNormalFan
import Desingularization.CommutativeAlgebra.FarkasWeyl
import Desingularization.LogResolution.LogChartAlgebra.LaurentMonomials
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u

structure EtaleChartStructure (k : Type u) [CommRing k] : Type (u + 1) where
  ok : ∀ {K : Type u} [Field K] [Algebra k K], IdealSheaf k K → Subalgebra k K → ∀ {r c d : ℕ},
    (Fin r → Kˣ) → AddSubmonoid (Fin r → ℤ) → (Fin c → K) → (Fin d → K) → (Fin r → ℤ) → Prop

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def IsToricLogChart (T : EtaleChartStructure k) (π : IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ) : Prop :=
  IsNormalAffineChart A ∧ Q.FG ∧ (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) ∧
  AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤ ∧ T.ok π A e Q y W a₀ ∧ (∀ a ∈ Q, laurentMonomial e a ∈ A) ∧
  a₀ ∈ Q ∧ (∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) ∧ ∀ R ∈ spec A, radicalIn R (π R) = radicalIn R {laurentMonomial e a₀}
end

variable (k : Type u) [CommRing k]

def LogChartComponentsAreFacets (T : EtaleChartStructure k) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π : IdealSheaf k K)
  (V : PointSpace k K) (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
  (W : Fin d → K) (a₀ : Fin r → ℤ), IsNormalVariety V → IsToricLogChart T π A e Q y W a₀ → spec A ⊆ V → ∀ R ∈ spec A,
  (∀ ξ ∈ components V π R, ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧
    (∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → φ a = 0) ∧ ∀ a, ord π ξ (laurentMonomial e a) = φ a) ∧
  (∀ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ → (∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → φ a = 0) →
    ∃ ξ ∈ components V π R, ∀ a, ord π ξ (laurentMonomial e a) = φ a) ∧
  (∀ ξ₁ ∈ components V π R, ∀ ξ₂ ∈ components V π R, (∀ a, ord π ξ₁ (laurentMonomial e a) = ord π ξ₂ (laurentMonomial e a)) → ξ₁ = ξ₂) ∧
  ∀ a, (∀ ξ ∈ components V π R, 0 ≤ ord π ξ (laurentMonomial e a)) → ∃ a₁ ∈ Q, ∃ a₂ ∈ Q, IsUnitIn R (laurentMonomial e a₂) ∧ a = a₁ - a₂

def LogChartFaceIsUnitFace (T : EtaleChartStructure k) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π : IdealSheaf k K)
  (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q F : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
  (W : Fin d → K) (a₀ : Fin r → ℤ), IsToricLogChart T π A e Q y W a₀ → F ≤ Q → (∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F) →
  ∀ R ∈ spec A, (∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a ∈ F) → ∃ R' ∈ spec A, R ≤ R' ∧ ∀ a ∈ Q, (IsUnitIn R' (laurentMonomial e a) ↔ a ∈ F)

def LogChartMonomialBlowupChart (T : EtaleChartStructure k) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π : IdealSheaf k K)
  (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
  (a₀ : Fin r → ℤ) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ), IsToricLogChart T π A e Q y W a₀ → Γ.Finite → Γ ⊆ Q → j ∈ Γ →
  ∃ M : AddSubmonoid (Fin r → ℤ), (M : Set (Fin r → ℤ)) = saturationClosure Q Γ j ∧ M.FG ∧
    normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j) = Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ M, f = laurentMonomial e a})

def LogChartSaturatedBaseChange (T : EtaleChartStructure k) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π π' : IdealSheaf k K)
  (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
  (W : Fin d → K) (a₀ : Fin r → ℤ), IsToricLogChart T π A e Q y W a₀ → Q ≤ Q' → Q'.FG →
  (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q' → a ∈ Q') →
  (∀ R ∈ spec (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})), radicalIn R (π' R) = radicalIn R {laurentMonomial e a₀}) →
  IsNormal (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})) ∧
  IsToricLogChart T π' (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})) e Q' y W a₀

def MonomialEqUnitMulLogCoordMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π : IdealSheaf k K) (R : Subalgebra k K),
  IsChartPoint R → ∀ C : LogCoordinates R (π R), ∀ m ∈ boundaryMonoid π R, ∃ a ∈ C.Q, IsUnitIn R (m / laurentMonomial C.e a)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
