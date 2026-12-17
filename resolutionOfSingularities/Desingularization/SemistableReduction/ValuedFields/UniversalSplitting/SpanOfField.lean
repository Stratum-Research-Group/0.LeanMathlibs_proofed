import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.ResidueRing
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift

theorem span_eq_top_of_field {P : Type u} [Field P] (K' : Subfield P) (D : Set P) (hD1 : (1 : P) ∈ D)
    (hDmul : ∀ x ∈ D, ∀ y ∈ D, x * y ∈ D) (d : ℕ) (E : Fin d → P) (hE : ∀ i, E i ∈ D)
    (hspan : ∀ x ∈ D, ∃ c : Fin d → P, (∀ l, c l ∈ K') ∧ x = ∑ l, c l * E l) :
    ∀ x ∈ K' ⊔ Subfield.closure D, ∃ c : Fin d → P, (∀ l, c l ∈ K') ∧ x = ∑ l, c l * E l := by
  classical
  let V : Submodule K' P := Submodule.span K' (Set.range E)
  have memV : ∀ x : P, x ∈ V ↔ ∃ c : Fin d → P, (∀ l, c l ∈ K') ∧ x = ∑ l, c l * E l := by
    intro x
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨fun l => (c l : P), fun l => (c l).2, by rw [← hc]; rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨fun l => ⟨c l, hc l⟩, rfl⟩
  have hDV : ∀ x ∈ D, x ∈ V := fun x hx => (memV x).2 (hspan x hx)
  have hmul : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V := by
    have hle : V * V ≤ V := by
      change Submodule.span K' (Set.range E) * Submodule.span K' (Set.range E) ≤ V
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
      exact hDV _ (hDmul _ (hE i) _ (hE j))
    intro x hx y hy
    exact hle (Submodule.mul_mem_mul hx hy)
  have hone : (1 : P) ∈ V := hDV 1 hD1
  let A : Subalgebra K' P :=
    { carrier := V
      mul_mem' := fun hx hy => hmul _ hx _ hy
      one_mem' := hone
      add_mem' := fun hx hy => V.add_mem hx hy
      zero_mem' := V.zero_mem
      algebraMap_mem' := fun c => by
        have : c • (1 : P) ∈ V := V.smul_mem c hone
        simpa [Algebra.algebraMap_eq_smul_one] using this }
  have : Module.Finite K' V := by
    change Module.Finite K' (Submodule.span K' (Set.range E))
    exact Module.Finite.span_of_finite K' (Set.finite_range E)
  have : Module.Finite K' A := by
    let e : A ≃ₗ[K'] V :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Module.Finite.equiv e.symm
  let F : Subfield P :=
    { carrier := A
      mul_mem' := fun hx hy => A.mul_mem hx hy
      one_mem' := A.one_mem
      add_mem' := fun hx hy => A.add_mem hx hy
      zero_mem' := A.zero_mem
      neg_mem' := fun hx => A.neg_mem hx
      inv_mem' := fun x hx => by
        have hint : IsIntegral K' (⟨x, hx⟩ : A) := IsIntegral.of_finite K' _
        have halg : IsAlgebraic K' ((⟨x, hx⟩ : A) : P) :=
          (hint.map (IsScalarTower.toAlgHom K' A P)).isAlgebraic
        exact A.inv_mem_of_algebraic (x := ⟨x, hx⟩) halg }
  have hF : K' ⊔ Subfield.closure D ≤ F := by
    refine sup_le ?_ ?_
    · intro c hc
      exact A.algebraMap_mem (⟨c, hc⟩ : K')
    · rw [Subfield.closure_le]
      intro x hx
      exact hDV x hx
  intro x hx
  exact (memV x).1 (hF hx)

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift
