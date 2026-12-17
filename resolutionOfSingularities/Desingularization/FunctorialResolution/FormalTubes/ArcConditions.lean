import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

def integralClosureOfIdeal {P : Type u} [CommRing P] (bb : Ideal P) : Set P :=
  {f | ∃ n : ℕ, ∃ c : ℕ → P, 0 < n ∧ (∀ i, c i ∈ bb ^ i) ∧ f ^ n + ∑ i ∈ Finset.range n, c (n - i) * f ^ i = 0}

def ValuativeCriterionIntegralClosure : Prop :=
  ∀ (k P : Type u) [Field k] [CommRing P] [Algebra k P] (T : P) (aa bb : Ideal P),
    IsNoetherianRing P → IsIntegrallyClosed P → Algebra.FiniteType k P → T ∈ nonZeroDivisors P →
    (∃ m : ℕ, T ^ m ∈ aa) → (∃ m : ℕ, T ^ m ∈ bb) →
    ((∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : HahnArc k κ P T, supNorm y aa ≤ supNorm y bb) ↔
      (aa : Set P) ⊆ integralClosureOfIdeal bb)

def IntegrallyClosedIdealsEqOfNorms : Prop :=
  ∀ (k P : Type u) [Field k] [CommRing P] [Algebra k P] (T : P) (aa bb : Ideal P),
    IsNoetherianRing P → IsIntegrallyClosed P → Algebra.FiniteType k P → T ∈ nonZeroDivisors P →
    (∃ m : ℕ, T ^ m ∈ aa) → (∃ m : ℕ, T ^ m ∈ bb) →
    integralClosureOfIdeal aa = (aa : Set P) → integralClosureOfIdeal bb = (bb : Set P) →
    (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : HahnArc k κ P T, supNorm y aa = supNorm y bb) → aa = bb

def HahnArcLiftExists : Prop :=
  ∀ (k P : Type u) [Field k] [CommRing P] [Algebra k P] (T : P),
    Algebra.FiniteType k P → T ∈ nonZeroDivisors P →
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
    ∀ z : P →ₐ[k] κ, z T = 0 → ∃ y : HahnArc k κ P T, ∀ a, residue (y.toAlgHom a) = z a

end Desingularization.FunctorialResolution.FormalTubes
