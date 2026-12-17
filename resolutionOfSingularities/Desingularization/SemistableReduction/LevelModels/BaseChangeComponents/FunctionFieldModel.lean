import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModel
import Mathlib
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.SemistableCharts.GenericPoint

theorem exists_functionFieldModel {k : Type u} [Field k] (G : Scheme.{u}) [IsIntegral G] (s : G ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G k K), M.s = s ∧
      ∃ t : Finset K, IntermediateField.adjoin k (t : Set K) = ⊤ := by
  classical
  let α : k →+* G.functionField := (G.presheaf.germ ⊤ (genericPoint G) trivial).hom.comp
    (s.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
  let _ : Algebra k G.functionField := α.toAlgebra
  refine ⟨G.functionField, inferInstance, α.toAlgebra,
    ⟨s, inferInstance, inferInstance, inferInstance, RingHom.id _, Function.bijective_id, fun c => rfl⟩, rfl, ?_⟩
  obtain ⟨U, hU, hgen, -⟩ := exists_isAffineOpen_mem_and_subset (x := genericPoint G) (U := ⊤) trivial
  have hne : Nonempty U := ⟨⟨_, hgen⟩⟩
  have hfr : IsFractionRing Γ(G, U) G.functionField := functionField_isFractionRing_of_isAffineOpen G U hU
  have e : U ≤ s ⁻¹ᵁ ⊤ := le_top
  have hft := s.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of k))) hU e
  let _ : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(G, U) := (s.appLE ⊤ U e).hom.toAlgebra
  obtain ⟨t, ht⟩ := (show Algebra.FiniteType Γ(Spec (CommRingCat.of k), ⊤) Γ(G, U) from hft).out
  refine ⟨t.image (G.germToFunctionField U).hom, ?_⟩
  have hγβ : ∀ r, (G.germToFunctionField U).hom ((s.appLE ⊤ U e).hom r) =
      α ((Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom r) := by
    intro r
    show _ = (G.presheaf.germ ⊤ (genericPoint G) trivial).hom (s.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom r)))
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom r) = r := by
      simp
    rw [h1, Scheme.Hom.appLE]
    exact G.presheaf.germ_res_apply (homOfLE e) (genericPoint G) hgen _
  have hA : ∀ a : Γ(G, U), (G.germToFunctionField U).hom a ∈
      IntermediateField.adjoin k ((t.image (G.germToFunctionField U).hom : Finset G.functionField) : Set G.functionField) := by
    intro a
    have ha : a ∈ Algebra.adjoin Γ(Spec (CommRingCat.of k), ⊤) (t : Set Γ(G, U)) := ht ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | algebraMap r =>
      show (G.germToFunctionField U).hom ((s.appLE ⊤ U e).hom r) ∈ _
      rw [hγβ]
      exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(G, U)) x
  exact div_mem (hA a) (hA b)

end Desingularization.SemistableReduction.SemistableCharts.GenericPoint
