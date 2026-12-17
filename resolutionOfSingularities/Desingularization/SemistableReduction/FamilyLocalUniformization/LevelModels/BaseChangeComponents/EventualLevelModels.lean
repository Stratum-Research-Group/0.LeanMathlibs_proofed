import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.ComponentToBaseChange
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.BaseChangeFieldRange
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.SupportOfKernels
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.BaseChangeComponentsNormal
open AlgebraicGeometry CategoryTheory Limits
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart

theorem exists_finset_affineOpens_cover (X₀ : Scheme.{u}) [CompactSpace X₀] : ∃ t : Finset X₀.affineOpens, ∀ x : X₀, ∃ U ∈ t, x ∈ (U : X₀.Opens) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : X₀.affineOpens => ((U : X₀.Opens) : Set X₀))
    (fun U => (U : X₀.Opens).isOpen) (fun x _ => by
      obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
      exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hx⟩)
  refine ⟨t, fun x => ?_⟩
  obtain ⟨U, hU⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ x))
  obtain ⟨hUt, hx⟩ := Set.mem_iUnion.1 hU
  exact ⟨U, hUt, hx⟩

theorem eventually_sectionToField_mem_fieldRange {k : Type u} [Field k] {O : Type u} [CommRing O] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ρ : O →+* g.Eb) {K : Type u} [Field K] [Algebra g.Eb K]
    {G X₀ : Scheme.{u}} [IsIntegral G] (f : X₀ ⟶ Spec (CommRingCat.of O)) [LocallyOfFiniteType f] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G g.Eb K)
    (γ : G ⟶ pullback f (Spec.map (CommRingCat.ofHom ρ))) (hρ : ∀ c, ρ c ∈ g.E₀)
    (hs : M.s = γ ≫ pullback.snd f (Spec.map (CommRingCat.ofHom ρ))) (t : Finset X₀.affineOpens) (Lb : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) :
    ∃ L₁ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, Lb ≤ L₁ ∧ ∀ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L₁ ≤ L → ∀ U ∈ t,
      ∀ (hU : (γ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) (genericPoint G) ∈ (U : X₀.Opens)) a,
        Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField (γ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) M.φ U hU a ∈ L.incl.fieldRange := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨Lb, le_rfl, fun L _ U hU => absurd hU (Finset.notMem_empty U)⟩
  | insert V t _ ih =>
    obtain ⟨L₁, h1, h2⟩ := ih
    by_cases hV : (γ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) (genericPoint G) ∈ (V : X₀.Opens)
    · obtain ⟨L₂, h3, h4⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.exists_forall_ge_sectionToField_mem_fieldRange g ρ f M γ hρ hs V.2 hV L₁
      refine ⟨L₂, le_trans h1 h3, fun L hL U hU hUU a => ?_⟩
      rcases Finset.mem_insert.1 hU with rfl | hU
      · exact h4 L hL a
      · exact h2 L (le_trans h3 hL) U hU hUU a
    · refine ⟨L₁, h1, fun L hL U hU hUU a => ?_⟩
      rcases Finset.mem_insert.1 hU with rfl | hU
      · exact absurd hUU hV
      · exact h2 L hL U hU hUU a

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart

theorem eventuallyBaseChangeComponentsAreLevelModels : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyBaseChangeComponentsAreLevelModels.{u} := by
  classical
  intro p _ k _ _ _ O _ _ _ _ g ι hft hg hR X₀ f _ _ _ _ h K _ _ G _ Mg γ hF hiso hs hn
  have hcs : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨t, hcov⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.exists_finset_affineOpens_cover X₀
  have hLb : ∀ i, Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) := fun i => by
    obtain ⟨s, hs'⟩ := hF i
    exact Desingularization.SemistableReduction.LevelSubrings.existsForm k g (K i) (IntermediateField.fg_top_iff.1 ⟨s, hs'⟩)
  choose L₁ _ hL₁ using fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.eventually_sectionToField_mem_fieldRange g (ι : O →+* g.Eb) f (Mg i) (γ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.apply_mem_functionField_of_isGroundOf hg) (hs i) t (hLb i).some
  refine ⟨fun i => {A | ∃ U ∈ (t : Set X₀.affineOpens), ∃ hU : (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (genericPoint (G i)) ∈ (U : X₀.Opens),
      A = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (Mg i).φ U hU}, L₁, fun i => ?_, ?_, ?_⟩
  · refine (t.finite_toSet.image fun U : X₀.affineOpens =>
      if hU : (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (genericPoint (G i)) ∈ (U : X₀.Opens) then
        Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (Mg i).φ U hU else ⊥).subset ?_
    rintro A ⟨U, hUt, hU, rfl⟩
    exact ⟨U, hUt, dif_pos hU⟩
  · rintro i A ⟨U, -, hU, rfl⟩
    exact ⟨U, hU, rfl⟩
  · intro L₀ L hle hlev O' _ _ _ _ j hj
    have hc := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.spec_map_comp_spec_map_algebraMap_eq hj
    have hq : ∀ i, QuasiCompact (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.quasiCompact_componentToBaseChange g ι f K G Mg γ hs O' j hc
    have hLU : ∀ i, ∀ U ∈ (t : Set X₀.affineOpens), ∀ (hU : (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (genericPoint (G i)) ∈ (U : X₀.Opens)) a,
        Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (Mg i).φ U hU a ∈ (L i).incl.fieldRange :=
      fun i U hU => hL₁ i (L i) (hle i) U hU
    have hfield : ∀ i, (∀ z, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField (Mg i) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) z ∈ (L i).incl.fieldRange) ∧
        ∀ y : (L i).formField, ∃ z, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField (Mg i) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) z = (L i).incl y := by
      intro i
      obtain ⟨U, hUt, hU⟩ := hcov ((γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (genericPoint (G i)))
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.comp_baseChangeMap_mem_fieldRange_and_exists_eq f (Mg i) (γ i) (hs i) j (L i) (by rw [hlev i]; exact hj) hc U.2 hU
        (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chartsFGWithFractionField p k O g ι hft hg hR X₀ f h K G Mg γ hF hiso hs hn i U hU).2 (hLU i U hUt hU)
    have hRg : ∀ i, Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField (Mg i) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i)) = Set.range (L i).incl := by
      intro i
      ext y
      constructor
      · rintro ⟨z, rfl⟩; exact RingHom.mem_fieldRange.1 ((hfield i).1 z)
      · rintro ⟨w, rfl⟩; exact (hfield i).2 w
    have hM : ∀ i l, i ≠ l → ∀ y, y ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).ker.support → y ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc l).ker.support →
        pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) y = IsLocalRing.closedPoint O' := fun i l hil y hi hl =>
      Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.eq_closedPoint_of_mem_support_ker_of_ne Mg γ (Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.baseChangeMap f _ _ _ hc) _ _ j (Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.isPullback_baseChangeMap f _ _ _ hc) hs hj.1 L
        (fun i x hx hx1 => (hj.2.2 x).2 ⟨by rw [← congrArg Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield.E (hlev i)]; exact hx, hx1⟩) hRg hil y hi hl
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.baseChangeComponentsAreLevelModels_of_isIntegrallyClosed g ι hft hg f K G Mg γ hiso hs (t : Set X₀.affineOpens) hcov L₀ L hlev O' j hj hc
      (fun i => (hfield i).1) (fun i => (hfield i).2) hLU
      (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.snd_eq_closedPoint_of_mem_support_comap_iInf_ker g ι f h K G Mg γ hs L₀ L hlev O' j hj hc hRg)
      (fun i M x hx => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.isIntegrallyClosed_stalkSubalgebra_image_of_ne_closedPoint j (Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.isPullback_baseChangeMap f _ _ _ hc) Mg γ hj.1 hn hM i M x hx)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
