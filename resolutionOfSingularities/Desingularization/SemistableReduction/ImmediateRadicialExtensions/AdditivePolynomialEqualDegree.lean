import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DenseOrthonormalFamilies

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

theorem additivePolynomialDistReductionEqualDegree_of_orthonormal (p : ℕ) (hB : ExistsDenseOrthonormalFamilyOfSimpleRoot.{u}) (hC : AdditivePolynomialDistReductionOfOrthonormal.{u} p) : AdditivePolynomialDistReductionEqualDegree.{u} p := by
  intro M _ _ _ K' K1 hK hval j e u s θ g hu hG hus hg hgc hgθ hg' hK1 hmax
  have hs1 : ∀ i, ‖s i‖ ≤ 1 := by
    intro i
    rcases Nat.eq_zero_or_pos p with hp | hp
    · exfalso
      subst hp
      obtain ⟨a, ha⟩ := hus.1 1
      have : IsEmpty (Fin j ⊕ Fin e → Fin 0) := ⟨fun J => (J (Sum.inr i)).elim0⟩
      simp at ha
    · have := (hus.2 0 (fun _ => ⟨0, hp⟩)).2 (Sum.inr i)
      simpa using this
  have hsub : ((K' ⊔ Subfield.closure (insert θ (Set.range s)) : Subfield M) : Set M) ⊆ K1 := by
    rw [hK1]; exact subset_closure
  have hKK : K' ≤ K1 := fun x hx => hsub ((le_sup_left : K' ≤ K' ⊔ _) hx)
  have hsK : ∀ i, s i ∈ K1 := fun i =>
    hsub ((le_sup_right : _ ≤ K' ⊔ _) (Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  obtain ⟨r, β, hβ⟩ := hB M K' K1 e s θ g hG hs1 hg hgc hgθ hg' hK1
  exact hC M K' K1 hK (fun x hx => by obtain ⟨y, hy, h, -⟩ := hval x hx; exact ⟨y, hy, h⟩) hKK
    j e r u s β hu hG (fun i => ⟨hsK i, hs1 i⟩) hβ hmax
end Desingularization.SemistableReduction.AlgClosedValuedFields
