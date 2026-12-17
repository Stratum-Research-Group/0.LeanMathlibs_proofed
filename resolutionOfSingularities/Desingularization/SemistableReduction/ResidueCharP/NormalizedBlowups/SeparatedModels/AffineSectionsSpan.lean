import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.NormalizationIdealSpan
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModel
import Mathlib
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedVarietySpace
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatedness
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenter
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRing
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChart
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecialization
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphism
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModel
import Desingularization.SemistableReduction.FunctionFieldModels.IsoOfAffineOpens
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels.NormalizedBlowupChart
open Desingularization.SemistableReduction.RegularSncBlowups Desingularization.SingleBlowup Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.BlowupModels Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings
universe u

namespace AffineSectionsSpan
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

theorem stalkToField_germ_mem_span_sectionsToField (I : S.IdealSheafData) (U : S.affineOpens) (hη : genericPoint S ∈ (U : S.Opens)) (x : S)
    (hx : x ∈ (U : S.Opens)) (V : S.affineOpens) (hxV : x ∈ (V : S.Opens)) (a : Γ(S, (V : S.Opens)))
    (ha : a ∈ I.ideal V) :
    SectionsImage.stalkToField M x ((S.presheaf.germ (V : S.Opens) x hxV).hom a) ∈
      Submodule.span (M.stalkSubalgebra x) (SectionsImage.sectionsToField M (U : S.Opens) hη '' (I.ideal U : Set Γ(S, (U : S.Opens)))) := by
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
    rw [e2, SectionsImage.stalkToField_germ]
    exact Submodule.subset_span ⟨c, hc, rfl⟩
  | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | smul c b _ hb =>
    rw [smul_eq_mul, map_mul, map_mul]
    have hc : SectionsImage.stalkToField M x ((S.presheaf.germ (W : S.Opens) x hxW).hom c) ∈ M.stalkSubalgebra x :=
      (SectionsImage.mem_stalkSubalgebra_iff M).2 ⟨_, rfl⟩
    have := Submodule.smul_mem _ (⟨_, hc⟩ : M.stalkSubalgebra x) hb
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

end AffineSectionsSpan

theorem idealEqSpanAffineSections (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : IdealEqSpanAffineSections vk := by
  intro K _ _ S _ M I U hη x hx
  ext f
  constructor
  · rintro ⟨y, hy, hf⟩
    obtain rfl := stalkSubalgebra_injective M hy
    have hsub : SectionsImage.idealGenerators M I y ⊆ (Submodule.span (M.stalkSubalgebra y)
        (SectionsImage.sectionsToField M (U : S.Opens) hη '' (I.ideal U : Set Γ(S, (U : S.Opens)))) : Set K) := by
      intro g hg
      obtain ⟨V, hyV, a, ha, rfl⟩ := (SectionsImage.mem_idealGenerators_iff M I y g).1 hg
      exact AffineSectionsSpan.stalkToField_germ_mem_span_sectionsToField M I U hη y hx V hyV a ha
    exact (Submodule.span_le.2 hsub) hf
  · intro hf
    refine ⟨x, rfl, ?_⟩
    refine (Submodule.span_mono ?_) hf
    rintro g ⟨a, ha, rfl⟩
    exact (SectionsImage.mem_idealGenerators_iff M I x _).2 ⟨U, hx, a, ha, SectionsImage.stalkToField_germ M x _ hx a⟩

end Desingularization.SemistableReduction.BlowupModels.NormalizedBlowupChart
