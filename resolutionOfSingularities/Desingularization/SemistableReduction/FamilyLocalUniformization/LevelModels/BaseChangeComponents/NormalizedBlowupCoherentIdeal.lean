import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.RegularFunctionFieldModels
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.NormalizedBlowupOfCoherentIdeal
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem normalizedBlowupOfCoherentIdealIsVariety : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupOfCoherentIdealIsVariety.{u} := fun k _ _ _ _ _ _ _ hW hJ => ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hW hJ).1

theorem stalkToFunctionField_germ {S : Scheme.{u}} [IsIntegral S] (x : S) (U : S.Opens) (hx : x ∈ U) (a : Γ(S, U)) :
    (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom ((S.presheaf.germ U x hx).hom a) =
      (S.presheaf.germ U (genericPoint S)
        (((genericPoint_spec S).specializes (Set.mem_univ x)).mem_open U.isOpen hx)).hom a := by
  rw [← CommRingCat.comp_apply]
  simp only [Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField]
  rw [TopCat.Presheaf.germ_stalkSpecializes]

theorem baseFunctionCompatible : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BaseFunctionCompatible.{u} := by
  intro k _ O' _ S S' _ _ K _ _ M M' f ps hc y
  set t : Γ(S, ⊤) := ps.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom y) with ht
  have h := hc (genericPoint S') ((S.presheaf.germ ⊤ (f.base (genericPoint S')) trivial).hom t)
  have e1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stalkToFunctionField_germ (S := S) (f.base (genericPoint S')) ⊤ trivial t
  have e2 : (f.stalkMap (genericPoint S')).hom ((S.presheaf.germ ⊤ (f.base (genericPoint S')) trivial).hom t) =
      (S'.presheaf.germ (f ⁻¹ᵁ ⊤) (genericPoint S') trivial).hom ((f.app ⊤).hom t) := by
    exact Scheme.Hom.germ_stalkMap_apply f ⊤ (genericPoint S') trivial t
  have e3 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stalkToFunctionField_germ (S := S') (genericPoint S') (f ⁻¹ᵁ ⊤) trivial ((f.app ⊤).hom t)
  rw [e1, e2, e3] at h
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField.baseFunction]
  rw [← ht, ← h]
  congr 1

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
