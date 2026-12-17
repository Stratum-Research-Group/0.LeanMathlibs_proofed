import Foliation.Curves.LocalToGlobal.StrictHenselianSetting

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

def ExistsStrictHenselizationInAlgClosure : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [Field E] [Algebra k E] [IsAlgClosed E]
    (O : Subalgebra k E) [IsLocalRing O] [IsIntegrallyClosed O] (κ : IntermediateField k Ω) (ρ : E → Ω),
    (∀ h ∈ O, ρ h ∈ κ) → (∀ a ∈ κ, ∃ h ∈ O, ρ h = a) →
    (∀ a ∈ O, ∀ b ∈ O, ρ (a + b) = ρ a + ρ b) → (∀ a ∈ O, ∀ b ∈ O, ρ (a * b) = ρ a * ρ b) →
    (∀ c : k, ρ (algebraMap k E c) = algebraMap k Ω c) →
    (∀ h : O, ρ h = 0 ↔ h ∈ IsLocalRing.maximalIdeal O) →
    ∃ (Osh : Subalgebra k E) (ev : E → Ω) (hle : O ≤ Osh),
      IsHenselianLocalAt Osh {h | ev h = 0} ∧
      @Algebra.LocalIndEtale O Osh _ _ (Subalgebra.inclusion hle).toRingHom.toAlgebra ∧
      (∃ _ : IsLocalRing Osh, Ideal.span ((Subalgebra.inclusion hle) '' (IsLocalRing.maximalIdeal O : Set O)) =
        IsLocalRing.maximalIdeal Osh) ∧
      (∀ a ∈ Osh, ∀ b ∈ Osh, ev (a + b) = ev a + ev b) ∧ (∀ a ∈ Osh, ∀ b ∈ Osh, ev (a * b) = ev a * ev b) ∧
      (∀ c : k, ev (algebraMap k E c) = algebraMap k Ω c) ∧
      (∀ h ∈ Osh, ev h ∈ algClosureInCompletion κ) ∧ (∀ a ∈ algClosureInCompletion κ, ∃ h ∈ Osh, ev h = a) ∧ ∀ h ∈ O, ev h = ρ h

def ExistsNonzeroDerivation : Prop :=
  ∀ (k F : Type u) [Field k] [CharZero k] [Field F] [Algebra k F],
    (⊤ : IntermediateField k F).FG → ¬ Algebra.IsAlgebraic k F → ∃ D : Derivation k F F, D ≠ 0

end Foliation.Curves.LocalToGlobal
