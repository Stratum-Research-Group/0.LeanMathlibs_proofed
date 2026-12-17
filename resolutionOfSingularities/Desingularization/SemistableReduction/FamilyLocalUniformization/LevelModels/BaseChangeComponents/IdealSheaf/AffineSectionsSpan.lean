import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.IdealSpanConditions
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart
open Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups Desingularization.SingleBlowup Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels Desingularization.RegularLocalRings
universe u

namespace AffineSectionsSpan
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)

theorem stalkToField_germ_mem_span_sectionsToField (I : S.IdealSheafData) (U : S.affineOpens) (hη : genericPoint S ∈ (U : S.Opens)) (x : S)
    (hx : x ∈ (U : S.Opens)) (V : S.affineOpens) (hxV : x ∈ (V : S.Opens)) (a : Γ(S, (V : S.Opens)))
    (ha : a ∈ I.ideal V) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M x ((S.presheaf.germ (V : S.Opens) x hxV).hom a) ∈
      Submodule.span (M.stalkSubalgebra x) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M (U : S.Opens) hη '' (I.ideal U : Set Γ(S, (U : S.Opens)))) := by
  obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hxW, hWle⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (((U : S.Opens) ⊓ (V : S.Opens) : S.Opens) : Set S) from ⟨hx, hxV⟩)
    ((U : S.Opens) ⊓ (V : S.Opens)).isOpen
  let W : S.affineOpens := ⟨W₀, hW₀⟩
  change x ∈ (W : S.Opens) at hxW
  have hWU : W ≤ U := fun z hz => (hWle hz).1
  have hWV : W ≤ V := fun z hz => (hWle hz).2
  have hb : (S.presheaf.map (homOfLE hWV).op).hom a ∈ I.ideal W := by
    rw [← I.map_ideal hWV]; exact Ideal.mem_map_of_mem _ ha
  rw [← I.map_ideal hWU] at hb
  have e : (S.presheaf.germ (V : S.Opens) x hxV).hom a =
      (S.presheaf.germ (W : S.Opens) x hxW).hom ((S.presheaf.map (homOfLE hWV).op).hom a) :=
    (TopCat.Presheaf.germ_res_apply S.presheaf (homOfLE hWV) x hxW a).symm
  rw [e]
  generalize (S.presheaf.map (homOfLE hWV).op).hom a = b at hb
  induction hb using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨c, hc, rfl⟩ := ht
    have e2 : (S.presheaf.germ (W : S.Opens) x hxW).hom ((S.presheaf.map (homOfLE hWU).op).hom c) =
        (S.presheaf.germ (U : S.Opens) x hx).hom c :=
      TopCat.Presheaf.germ_res_apply S.presheaf (homOfLE hWU) x hxW c
    rw [e2, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_germ]
    exact Submodule.subset_span ⟨c, hc, rfl⟩
  | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | smul c b _ hb =>
    rw [smul_eq_mul, map_mul, map_mul]
    have hc : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M x ((S.presheaf.germ (W : S.Opens) x hxW).hom c) ∈ M.stalkSubalgebra x :=
      (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_stalkSubalgebra_iff M).2 ⟨_, rfl⟩
    have := Submodule.smul_mem _ (⟨_, hc⟩ : M.stalkSubalgebra x) hb
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

end AffineSectionsSpan

theorem idealEqSpanAffineSections (k : Type u) [Field k] : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.IdealEqSpanAffineSections k := by
  intro K _ _ S _ M I U hη x hx
  ext f
  constructor
  · rintro ⟨y, hy, hf⟩
    obtain rfl := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.stalkSubalgebra_injective M hy
    have hsub : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.idealGenerators M I y ⊆ (Submodule.span (M.stalkSubalgebra y)
        (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M (U : S.Opens) hη '' (I.ideal U : Set Γ(S, (U : S.Opens)))) : Set K) := by
      intro g hg
      obtain ⟨V, hyV, a, ha, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_idealGenerators_iff M I y g).1 hg
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.AffineSectionsSpan.stalkToField_germ_mem_span_sectionsToField M I U hη y hx V hyV a ha
    exact (Submodule.span_le.2 hsub) hf
  · intro hf
    refine ⟨x, rfl, ?_⟩
    refine (Submodule.span_mono ?_) hf
    rintro g ⟨a, ha, rfl⟩
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_idealGenerators_iff M I x _).2 ⟨U, hx, a, ha, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_germ M x _ hx a⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart
