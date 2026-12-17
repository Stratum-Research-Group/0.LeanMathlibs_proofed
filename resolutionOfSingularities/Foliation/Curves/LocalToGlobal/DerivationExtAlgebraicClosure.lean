import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions
import Foliation.Algebra.DerivationAlgebraicExtension

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [Algebra k Ω]

theorem Ka_derivation_ext (K : IntermediateField k Ω) (D₁ D₂ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K))
    (h : ∀ a ∈ K, derivationToFun D₁ a = derivationToFun D₂ a) : D₁ = D₂ := by
  classical
  have hle : K ≤ algClosureInCompletion K := fun a ha => by
    show a ∈ (algebraicClosure K Ω).restrictScalars k
    rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : K)
  letI : Algebra K (algClosureInCompletion K) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower k K (algClosureInCompletion K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Algebra.IsAlgebraic K (algClosureInCompletion K) := by
    constructor
    intro y
    have hy : IsAlgebraic K (y : Ω) := by
      have h0 := y.2
      change (y : Ω) ∈ (algebraicClosure K Ω).restrictScalars k at h0
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at h0
      exact h0
    haveI : IsScalarTower K (algClosureInCompletion K) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom K (algClosureInCompletion K) Ω) Subtype.val_injective).mp hy
  obtain ⟨D', -, huniq⟩ := Algebra.derivationExtendsUniquelyAlgebraic k K (algClosureInCompletion K) (algClosureInCompletion K) (D₁.compAlgebraMap K)
  have e1 := huniq D₁ rfl
  have e2 := huniq D₂ (by
    ext a
    simp only [Derivation.compAlgebraMap_apply]
    have ha := h a a.2
    unfold derivationToFun at ha
    rw [dif_pos (hle a.2), dif_pos (hle a.2)] at ha
    exact ha.symm)
  rw [e1, e2]

end Foliation.Curves.LocalToGlobal
