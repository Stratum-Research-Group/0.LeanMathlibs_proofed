import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.NormalizedBlowupOfCoherentIdeal
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K)

theorem genericPoint_mem_of_mem {W : S.Opens} {x : S} (hx : x ∈ W) : genericPoint S ∈ W :=
  ((genericPoint_spec S).specializes (Set.mem_univ x)).mem_open W.2 hx

theorem stalkToFunctionField_germ {W : S.Opens} {x : S} (hx : x ∈ W) (b : Γ(S, W)) :
    (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom ((S.presheaf.germ W x hx).hom b) = (S.presheaf.germ W (genericPoint S) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_mem_of_mem hx)).hom b := by
  simp only [Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply S.presheaf hx _ b

theorem stalkToFunctionField_injective (x : S) : Function.Injective (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom := by
  intro a b hab
  obtain ⟨U, hU, a', rfl⟩ := TopCat.Presheaf.exists_germ_eq S.presheaf a
  obtain ⟨V, hV, b', rfl⟩ := TopCat.Presheaf.exists_germ_eq S.presheaf b
  have hUV : x ∈ U ⊓ V := ⟨hU, hV⟩
  have e1 := (S.presheaf.germ_res_apply (homOfLE (inf_le_left : U ⊓ V ≤ U)) x hUV a')
  have e2 := (S.presheaf.germ_res_apply (homOfLE (inf_le_right : U ⊓ V ≤ V)) x hUV b')
  rw [← e1, ← e2] at hab ⊢
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkToFunctionField_germ hUV, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkToFunctionField_germ hUV] at hab
  rw [germ_injective_of_isIntegral S _ _ hab]

noncomputable def stalkHom (x : S) : S.presheaf.stalk x →+* K := M.φ.comp (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom

theorem stalkHom_injective (x : S) : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom M x) :=
  M.bij.1.comp (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkToFunctionField_injective x)

theorem algebraMap_mem_range_stalkHom (x : S) (c : k) : algebraMap k K c ∈ Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom M x) := M.kin x c

theorem mem_stalkSubalgebra_iff {x : S} {y : K} : y ∈ M.stalkSubalgebra x ↔ ∃ a, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom M x a = y := by
  constructor
  · intro hy
    let T : Subalgebra k K :=
      { (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom M x).range with
        algebraMap_mem' := fun c => by
          obtain ⟨a, ha⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.algebraMap_mem_range_stalkHom M x c
          exact ⟨a, ha⟩ }
    have hle : M.stalkSubalgebra x ≤ T := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    obtain ⟨a, ha⟩ := hle hy
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact Algebra.subset_adjoin ⟨a, rfl⟩

theorem stalkHom_mem_stalkSubalgebra {x : S} (a : S.presheaf.stalk x) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom M x a ∈ M.stalkSubalgebra x := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.mem_stalkSubalgebra_iff M).2 ⟨a, rfl⟩

theorem isUnitIn_stalkHom_iff {x : S} (a : S.presheaf.stalk x) : Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom M x a) ↔ IsUnit a := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    obtain ⟨b, hb⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.mem_stalkSubalgebra_iff M).1 hinv
    refine isUnit_iff_exists_inv.mpr ⟨b, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom_injective M x ?_⟩
    rw [map_mul, hb, map_one, mul_inv_cancel₀ h0]
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have hab : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom M x a * Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom M x b = 1 := by rw [← map_mul, hb, map_one]
    refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom_mem_stalkSubalgebra M a, left_ne_zero_of_mul_eq_one hab, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hab]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom_mem_stalkSubalgebra M b

theorem isLocalSubalgebra_stalkSubalgebra (x : S) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (M.stalkSubalgebra x) := by
  intro y hy
  obtain ⟨a, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.mem_stalkSubalgebra_iff M).1 hy
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with h | h
  · exact Or.inl ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isUnitIn_stalkHom_iff M a).2 h)
  · refine Or.inr ?_
    have h2 := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isUnitIn_stalkHom_iff M (1 - a)).2 h
    rwa [map_sub, map_one] at h2

noncomputable def stalkEquivPt (x : S) : S.presheaf.stalk x ≃+* M.stalkSubalgebra x :=
  RingEquiv.ofBijective ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom M x).codRestrict (M.stalkSubalgebra x).toSubring fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom_mem_stalkSubalgebra M a)
    ⟨fun a b h => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom_injective M x (congrArg Subtype.val h),
     fun y => by
      obtain ⟨a, ha⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.mem_stalkSubalgebra_iff M).1 y.2
      exact ⟨a, Subtype.ext ha⟩⟩

theorem isIntegrallyClosed_stalk_iff_stalkSubalgebra (x : S) : IsIntegrallyClosed (S.presheaf.stalk x) ↔ IsIntegrallyClosed (M.stalkSubalgebra x) :=
  ⟨fun _ => IsIntegrallyClosed.of_equiv (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkEquivPt M x), fun _ => IsIntegrallyClosed.of_equiv (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkEquivPt M x).symm⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
