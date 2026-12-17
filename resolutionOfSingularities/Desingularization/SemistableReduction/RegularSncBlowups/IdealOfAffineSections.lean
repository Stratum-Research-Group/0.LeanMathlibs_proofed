import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModel
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebra
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IdealSheafOfCoherentIdeal
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.RegularSncBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u

namespace AffineSections
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)

private theorem stalkToField_germ_eq_sectionsToField' (U : S.Opens) (hη : genericPoint S ∈ U) (x : S)
    (hx : x ∈ U) (b : Γ(S, U)) :
    SectionSubalgebras.stalkToField M x ((S.presheaf.germ U x hx).hom b) =
      SectionSubalgebras.sectionsToField M U hη b := by
  rw [SectionSubalgebras.stalkToField.eq_1, SectionSubalgebras.sectionsToField.eq_1, RingHom.comp_apply,
    RingHom.comp_apply]
  congr 1
  rw [stalkToFunctionField.eq_1, ← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]

private theorem stalkToField_mem_stalkSubalgebra' (x : S) (c : S.presheaf.stalk x) :
    SectionSubalgebras.stalkToField M x c ∈ M.stalkSubalgebra x := by
  rw [FunctionFieldModel.stalkSubalgebra.eq_1]
  exact Algebra.subset_adjoin ⟨c, rfl⟩

theorem stalkToField_germ_mem (I : S.IdealSheafData) (U : S.affineOpens) (hη : genericPoint S ∈ (U : S.Opens)) (x : S)
    (hx : x ∈ (U : S.Opens)) (V : S.affineOpens) (hxV : x ∈ (V : S.Opens)) (a : Γ(S, (V : S.Opens)))
    (ha : a ∈ I.ideal V) :
    Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M x ((S.presheaf.germ (V : S.Opens) x hxV).hom a) ∈
      Submodule.span (M.stalkSubalgebra x) (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M (U : S.Opens) hη '' (I.ideal U : Set Γ(S, (U : S.Opens)))) := by
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 V.2 x ⟨hx, hxV⟩
  have hWU : S.affineBasicOpen g ≤ U := by
    change S.basicOpen g ≤ (U : S.Opens)
    rw [← hfg]
    exact S.basicOpen_le f
  have hWV : S.affineBasicOpen g ≤ V := S.affineBasicOpen_le g
  have hxW : x ∈ ((S.affineBasicOpen g : S.affineOpens) : S.Opens) := by
    change x ∈ S.basicOpen g
    rw [← hfg]
    exact hxf
  
  let P : Ideal (S.presheaf.stalk x) :=
    { carrier := {c | SectionSubalgebras.stalkToField M x c ∈ Submodule.span (M.stalkSubalgebra x)
          (SectionSubalgebras.sectionsToField M (U : S.Opens) hη '' (I.ideal U : Set Γ(S, (U : S.Opens))))}
      add_mem' := fun {c d} hc hd => by
        simp only [Set.mem_ofPred_eq, map_add] at hc hd ⊢
        exact Submodule.add_mem _ hc hd
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
        exact Submodule.zero_mem _
      smul_mem' := fun r c hc => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hc ⊢
        exact Submodule.smul_mem _
          (⟨SectionSubalgebras.stalkToField M x r, stalkToField_mem_stalkSubalgebra' M x r⟩ :
            M.stalkSubalgebra x) hc }
  have hP : ∀ c, c ∈ P ↔ SectionSubalgebras.stalkToField M x c ∈ Submodule.span (M.stalkSubalgebra x)
      (SectionSubalgebras.sectionsToField M (U : S.Opens) hη '' (I.ideal U : Set Γ(S, (U : S.Opens)))) :=
    fun _ => Iff.rfl
  have hmapP : Ideal.map (S.presheaf.germ (U : S.Opens) x hx).hom (I.ideal U) ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, hP, stalkToField_germ_eq_sectionsToField' M (U : S.Opens) hη x hx b]
    exact Submodule.subset_span ⟨b, hb, rfl⟩
  have ha' := I.ideal_le_comap_ideal hWV ha
  rw [Ideal.mem_comap, ← I.map_ideal hWU] at ha'
  have hm := Ideal.mem_map_of_mem (S.presheaf.germ _ x hxW).hom ha'
  have hcU : S.presheaf.map (homOfLE hWU).op ≫ S.presheaf.germ _ x hxW =
      S.presheaf.germ (U : S.Opens) x hx := by
    exact TopCat.Presheaf.germ_res S.presheaf (homOfLE hWU) x hxW
  have hcV : S.presheaf.map (homOfLE hWV).op ≫ S.presheaf.germ _ x hxW =
      S.presheaf.germ (V : S.Opens) x hxV := by
    exact TopCat.Presheaf.germ_res S.presheaf (homOfLE hWV) x hxW
  rw [Ideal.map_map, ← CommRingCat.hom_comp, hcU, ← CommRingCat.comp_apply, hcV] at hm
  exact (hP _).1 (hmapP hm)

end AffineSections

theorem ideal_eq_span_affineSections (k : Type u) [Field k] : Desingularization.SemistableReduction.RegularSncBlowups.IdealOfIdealSheafEqSpanSections k := by
  intro K _ _ S _ M I U hη x hx
  have hinj := SchemeModels.StalkSubalgebras.stalkSubalgebra_injective k
    (SchemeModels.eq_of_dominated_by_valuationRing k) M
  ext f
  rw [FunctionFieldModel.idealOfIdealSheaf.eq_1]
  simp only [Set.mem_ofPred_eq, Desingularization.LogRegularModels.spanIn.eq_1, SetLike.mem_coe]
  constructor
  · rintro ⟨y, hy, hf⟩
    obtain rfl := hinj hy
    refine Submodule.span_le.mpr ?_ hf
    intro z hz
    simp only [Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨V, hyV, a, ha, rfl⟩ := hz
    exact AffineSections.stalkToField_germ_mem M I U hη y hx V hyV a ha
  · intro hf
    refine ⟨x, rfl, Submodule.span_mono ?_ hf⟩
    rintro _ ⟨b, hb, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_image]
    exact ⟨U, hx, b, hb, AffineSections.stalkToField_germ_eq_sectionsToField' M (U : S.Opens) hη x hx b⟩

end Desingularization.SemistableReduction.RegularSncBlowups
