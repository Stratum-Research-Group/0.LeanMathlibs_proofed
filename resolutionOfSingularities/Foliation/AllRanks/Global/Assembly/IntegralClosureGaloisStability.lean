import Foliation.AllRanks.Global.Assembly.ChartGlueStatements

open Foliation.Statement.CompleteModels Foliation.Statement.RationalCharts Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem kummerField_map_le_of_algEquiv {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E) {t : ℕ}
    (h : Fin t → K) (e : Fin t → ℕ) (σ : E ≃ₐ[K] E) :
    ∀ z ∈ IntermediateField.adjoin K {z : E | ∃ a, z ^ e a = ((h a : K) : E)},
      σ z ∈ IntermediateField.adjoin K {z : E | ∃ a, z ^ e a = ((h a : K) : E)} := by
  set S : Set E := {z : E | ∃ a, z ^ e a = ((h a : K) : E)}
  have hle : (IntermediateField.adjoin K S).map σ.toAlgHom ≤ IntermediateField.adjoin K S := by
    rw [IntermediateField.adjoin_map]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨z, ⟨a, hz⟩, rfl⟩
    refine IntermediateField.subset_adjoin K S ⟨a, ?_⟩
    show (σ z) ^ e a = ((h a : K) : E)
    rw [← map_pow, hz]
    exact σ.commutes (h a)
  intro z hz
  exact hle ⟨z, hz, rfl⟩

theorem integralClosureGaloisStable : IntegralClosureGaloisStable.{u} := by
  intro k E _ _ _ _ _ _ K _hK F sX s1 AX π A1 A f L hTC σ z hz
  obtain ⟨t, h, e, -, -, hL⟩ := hTC.2.2.2.2.2.2.1
  rw [integralClosureInField, Algebra.mem_inf] at hz ⊢
  obtain ⟨hzi, hzL⟩ := hz
  refine ⟨?_, ?_⟩
  · rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hzi ⊢
    let σ' : E →ₐ[Statement.mapToExtension K A] E :=
      { σ.toAlgHom.toRingHom with
        commutes' := fun a => by
          obtain ⟨y, -, hy⟩ := Subalgebra.mem_map.1 a.2
          show σ (a : E) = (a : E)
          rw [← hy]
          exact σ.commutes (y : K) }
    exact hzi.map σ'
  · subst hL
    exact kummerField_map_le_of_algEquiv K h e σ z hzL

end Foliation.AllRanks.Global.Assembly
