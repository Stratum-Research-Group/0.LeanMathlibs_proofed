import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ComponentModelDefs
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.BaseChangeMap
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ComponentToBaseChange
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.BaseChangeFieldRange
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SupportClosedPoint
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.IntegrallyClosedStalkSubalgebra
open AlgebraicGeometry CategoryTheory Limits
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
open Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart Desingularization.SemistableReduction.SemistableCharts.ChartSections Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents
open Desingularization.SemistableReduction.LevelSubrings.NormalizedClosureChart (sectionToField)

theorem exists_finset_affineOpens_cover (X₀ : Scheme.{u}) [CompactSpace X₀] : ∃ t : Finset X₀.affineOpens, ∀ x : X₀, ∃ U ∈ t, x ∈ (U : X₀.Opens) := by
  have hcov : (Set.univ : Set X₀) ⊆ ⋃ U : X₀.affineOpens, ((U : X₀.Opens) : Set X₀) := by
    intro x _
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hx⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X₀.affineOpens => ((U : X₀.Opens) : Set X₀))
    (fun U => (U : X₀.Opens).isOpen) hcov
  refine ⟨t, fun x => ?_⟩
  obtain ⟨U, hU⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ x))
  obtain ⟨hUt, hx⟩ := Set.mem_iUnion.1 hU
  exact ⟨U, hUt, hx⟩

theorem eventually_sectionToField_mem_fieldRange_finset (hdir : FieldFormsDirectedOverSubfield.{u}) {k : Type u} [Field k] {O : Type u} [CommRing O] (g : RankOneBase k) (ρ : O →+* g.Eb) {K : Type u} [Field K] [Algebra g.Eb K]
    {G X₀ : Scheme.{u}} [IsIntegral G] (f : X₀ ⟶ Spec (CommRingCat.of O)) [LocallyOfFiniteType f] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G g.Eb K)
    (γ : G ⟶ pullback f (Spec.map (CommRingCat.ofHom ρ))) (hρ : ∀ c, ρ c ∈ g.F₀)
    (hs : M.s = γ ≫ pullback.snd f (Spec.map (CommRingCat.ofHom ρ))) (t : Finset X₀.affineOpens) (Lb : FunctionFieldFormOverFracField g K) :
    ∃ L₁ : FunctionFieldFormOverFracField g K, Lb ≤ L₁ ∧ ∀ L : FunctionFieldFormOverFracField g K, L₁ ≤ L → ∀ U ∈ t,
      ∀ (hU : (γ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) (genericPoint G) ∈ (U : X₀.Opens)) a,
        sectionToField (γ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) M.φ U hU a ∈ L.incl.fieldRange := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨Lb, le_rfl, fun L _ U hU => absurd hU (Finset.notMem_empty U)⟩
  | insert V t _ ih =>
    obtain ⟨L₁, h1, h2⟩ := ih
    by_cases hV : (γ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) (genericPoint G) ∈ (V : X₀.Opens)
    · obtain ⟨L₂, h3, h4⟩ := eventually_sectionToField_mem_fieldRange g ρ f M γ hdir hρ hs V.2 hV L₁
      refine ⟨L₂, le_trans h1 h3, fun L hL U hU hUU a => ?_⟩
      rcases Finset.mem_insert.1 hU with rfl | hU
      · exact h4 L hL a
      · exact h2 L (le_trans h3 hL) U hU hUU a
    · refine ⟨L₁, h1, fun L hL U hU hUU a => ?_⟩
      rcases Finset.mem_insert.1 hU with rfl | hU
      · exact absurd hUU hV
      · exact h2 L hL U hU hUU a

end Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
