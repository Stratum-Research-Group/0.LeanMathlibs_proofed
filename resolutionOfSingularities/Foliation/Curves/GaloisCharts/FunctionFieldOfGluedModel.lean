import Mathlib
import Foliation.Curves.GaloisCharts.GluedSchemeOfSeparatedModel
import Foliation.Curves.GaloisCharts.FunctionFieldOfSpecDomain

open AlgebraicGeometry CategoryTheory Limits Foliation.Statement.CompleteModels Foliation.Compat.FiniteGeneration

universe u

namespace Foliation.Curves.GaloisCharts.SeparatedModelData

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : ℕ} (D : SeparatedModelData k K s)

def chartAlgebraToField (j : Fin s) : D.chartAlgebra j →+* K := (D.chartAlgebra j).val.toRingHom

theorem chartAlgebraToField_injective (j : Fin s) : Function.Injective (D.chartAlgebraToField j) := Subtype.val_injective

theorem exists_functionField_hom_compatible_with_germs : ∃ φ : D.subringAtlas.glued.functionField →+* K, ∀ (j : Fin s) (U : D.subringAtlas.glued.Opens) [Nonempty U]
    [Nonempty (D.specToGlued j ⁻¹ᵁ U)] (t : Γ(D.subringAtlas.glued, U)),
    φ (D.subringAtlas.glued.germToFunctionField U t) = specFunctionFieldLift (D.chartAlgebraToField j) (D.chartAlgebraToField_injective j)
      ((Spec (.of (D.chartAlgebra j))).germToFunctionField (D.specToGlued j ⁻¹ᵁ U) ((D.specToGlued j).app U t)) := by
  classical

  have hne : ∀ {Y : Scheme.{u}} (f : Y ⟶ D.subringAtlas.glued) [IsOpenImmersion f] [Nonempty Y] (U : D.subringAtlas.glued.Opens) [Nonempty U],
      Nonempty (f ⁻¹ᵁ U) := by
    intro Y f _ hY U hU
    obtain ⟨y⟩ := hY
    obtain ⟨⟨x, hx⟩⟩ := hU
    obtain ⟨z, -, hzU, y', rfl⟩ := (PreirreducibleSpace.isPreirreducible_univ (X := D.subringAtlas.glued)) U
      (Set.range f) U.isOpen f.isOpenEmbedding.isOpen_range ⟨x, trivial, hx⟩ ⟨f y, trivial, y, rfl⟩
    exact ⟨⟨y', hzU⟩⟩

  have cmp : ∀ (j : Fin s) (S : NonemptyFinSubset s) (_ : j ∈ S.1) (U : D.subringAtlas.glued.Opens) [Nonempty U] [Nonempty (D.specToGlued j ⁻¹ᵁ U)]
      [Nonempty (colimit.ι D.subringAtlas.specDiagram S ⁻¹ᵁ U)] (t : Γ(D.subringAtlas.glued, U)),
      specFunctionFieldLift (D.chartAlgebraToField j) (D.chartAlgebraToField_injective j) ((Spec (.of (D.chartAlgebra j))).germToFunctionField (D.specToGlued j ⁻¹ᵁ U) ((D.specToGlued j).app U t)) =
      specFunctionFieldLift (D.subringAtlas.subring S).subtype Subtype.val_injective
        ((D.subringAtlas.specDiagram.obj S).germToFunctionField (colimit.ι D.subringAtlas.specDiagram S ⁻¹ᵁ U) ((colimit.ι D.subringAtlas.specDiagram S).app U t)) := by
    intro j S hj U _ _ hS t
    let inc : D.chartAlgebra j →+* D.subringAtlas.subring S :=
      { toFun := fun a => ⟨a.1, (Finset.le_sup (f := D.chartAlgebra) hj : D.chartAlgebra j ≤ subalgebraSupOver D.chartAlgebra S) a.2⟩, map_one' := rfl,
        map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hle : S ≤ singletonNonemptyFinSubset j := Finset.singleton_subset_iff.2 hj
    have hmid : Spec.map (CommRingCat.ofHom inc) ≫ D.specToSingletonChart j = D.subringAtlas.specDiagram.map (homOfLE hle) :=
      (Spec.map_comp (CommRingCat.ofHom (D.chartRingSingletonEquiv j).toRingHom) (CommRingCat.ofHom inc)).symm.trans rfl
    have hinc : (Spec.map (CommRingCat.ofHom inc) ≫ D.specToGlued j : Spec (.of (D.subringAtlas.subring S)) ⟶ D.subringAtlas.glued) =
        colimit.ι D.subringAtlas.specDiagram S :=
      (Category.assoc (Spec.map (CommRingCat.ofHom inc)) (D.specToSingletonChart j) (colimit.ι D.subringAtlas.specDiagram (singletonNonemptyFinSubset j))).symm.trans
        ((congrArg (fun f : Spec (.of (D.subringAtlas.subring S)) ⟶ D.subringAtlas.specDiagram.obj (singletonNonemptyFinSubset j) => f ≫ colimit.ι D.subringAtlas.specDiagram (singletonNonemptyFinSubset j)) hmid).trans
          (colimit.w D.subringAtlas.specDiagram (homOfLE hle)))
    have : Nonempty (Spec.map (CommRingCat.ofHom inc) ⁻¹ᵁ (D.specToGlued j ⁻¹ᵁ U)) := by
      obtain ⟨⟨y, hy⟩⟩ := hS
      refine ⟨⟨y, ?_⟩⟩
      have e : (Spec.map (CommRingCat.ofHom inc) ≫ D.specToGlued j : Spec (.of (D.subringAtlas.subring S)) ⟶ D.subringAtlas.glued) y =
          (colimit.ι D.subringAtlas.specDiagram S : Spec (.of (D.subringAtlas.subring S)) ⟶ D.subringAtlas.glued) y :=
        congrArg (fun f : Spec (.of (D.subringAtlas.subring S)) ⟶ D.subringAtlas.glued => f y) hinc
      change (Spec.map (CommRingCat.ofHom inc) ≫ D.specToGlued j : Spec (.of (D.subringAtlas.subring S)) ⟶ D.subringAtlas.glued) y ∈ U
      exact e ▸ hy
    have key := specFunctionFieldLift_germ_naturality (D.chartAlgebraToField j) (D.chartAlgebraToField_injective j) (D.subringAtlas.subring S).subtype Subtype.val_injective inc rfl
      (D.specToGlued j ⁻¹ᵁ U) ((D.specToGlued j).app U t)
    have gen : ∀ (f g : Spec (.of (D.subringAtlas.subring S)) ⟶ D.subringAtlas.glued) (_ : f = g) [Nonempty (f ⁻¹ᵁ U)] [Nonempty (g ⁻¹ᵁ U)],
        (Spec (.of (D.subringAtlas.subring S))).germToFunctionField (f ⁻¹ᵁ U) (f.app U t) =
          (Spec (.of (D.subringAtlas.subring S))).germToFunctionField (g ⁻¹ᵁ U) (g.app U t) := by
      intro f g hfg _ _
      subst hfg
      rfl
    refine key.symm.trans ?_
    exact congrArg (specFunctionFieldLift (D.subringAtlas.subring S).subtype Subtype.val_injective)
      (@gen (Spec.map (CommRingCat.ofHom inc) ≫ D.specToGlued j) (colimit.ι D.subringAtlas.specDiagram S) hinc this hS)

  let j0 : Fin s := ⟨0, D.isModelData.1⟩
  let η' := genericPoint (Spec (.of (D.chartAlgebra j0)))
  have hgen : D.specToGlued j0 η' = genericPoint D.subringAtlas.glued := genericPoint_eq_of_isOpenImmersion (D.specToGlued j0)
  let sp := D.subringAtlas.glued.presheaf.stalkSpecializes (Inseparable.of_eq hgen).specializes
  let φ := (specFunctionFieldLift (D.chartAlgebraToField j0) (D.chartAlgebraToField_injective j0)).comp (((D.specToGlued j0).stalkMap η').hom.comp sp.hom)
  have h0 : ∀ (U : D.subringAtlas.glued.Opens) [Nonempty U] [Nonempty (D.specToGlued j0 ⁻¹ᵁ U)] (t : Γ(D.subringAtlas.glued, U)),
      φ (D.subringAtlas.glued.germToFunctionField U t) = specFunctionFieldLift (D.chartAlgebraToField j0) (D.chartAlgebraToField_injective j0)
        ((Spec (.of (D.chartAlgebra j0))).germToFunctionField (D.specToGlued j0 ⁻¹ᵁ U) ((D.specToGlued j0).app U t)) := by
    intro U _ hU t
    have hη : η' ∈ D.specToGlued j0 ⁻¹ᵁ U :=
      ((genericPoint_spec (Spec (.of (D.chartAlgebra j0)))).mem_open_set_iff (D.specToGlued j0 ⁻¹ᵁ U).isOpen).mpr (by simpa using hU)
    simp only [φ, RingHom.comp_apply]
    congr 1
    have e1 : sp.hom (D.subringAtlas.glued.germToFunctionField U t) = D.subringAtlas.glued.presheaf.germ U (D.specToGlued j0 η') hη t :=
      TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
    rw [e1]
    exact Scheme.Hom.germ_stalkMap_apply (D.specToGlued j0) U η' hη t
  refine ⟨φ, fun j U _ _ t => ?_⟩
  have := hne (D.specToGlued j0) U
  let S : NonemptyFinSubset s := ⟨{j, j0}, Finset.insert_nonempty _ _⟩
  have := hne (colimit.ι D.subringAtlas.specDiagram S) U
  rw [h0, cmp j0 S (by simp [S]) U t, cmp j S (by simp [S]) U t]

end Foliation.Curves.GaloisCharts.SeparatedModelData
