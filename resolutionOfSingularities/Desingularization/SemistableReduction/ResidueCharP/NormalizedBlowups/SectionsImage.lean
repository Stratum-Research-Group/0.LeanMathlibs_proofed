import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ComponentModelDefs
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.BaseChangeMap
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ModelOnImage
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.UniformizerSections
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.StalkSubalgebraLocalization
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.ImageFunctionFieldGeneration
open AlgebraicGeometry CategoryTheory Limits
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
open Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart Desingularization.SemistableReduction.SemistableCharts.ChartSections Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.LevelSubrings.NormalizedClosureChart (sectionToField)

attribute [local instance] isIntegral_image

variable {k O O' : Type u} [Field k] [CommRing O] [CommRing O'] (g : RankOneBase k) {K : Type u} [Field K] [Algebra g.Eb K]
  {G X₀ X' : Scheme.{u}} [IsIntegral G] (Mg : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G g.Eb K) (f : X₀ ⟶ Spec (CommRingCat.of O)) [LocallyOfFiniteType f]
  (ζ : G ⟶ X') [QuasiCompact ζ] (p : X' ⟶ X₀) [IsAffineHom p] (p' : X' ⟶ Spec (CommRingCat.of O')) (j : O' →+* g.Eb)
  (L : FunctionFieldFormOverFracField g K) (MF : SeparatedModel ζ.image L.valuation L.FormField)

theorem sectionsImage_eq_restrictSubalgebra (h1B : AdjoinHasFormOverSubfield.{u}) (hjE : ∀ x : g.Eb, (∃ y, j y = x) ↔ (x ∈ L.E ∧ g.vE x ≤ 1))
    (hM : ∀ z, L.incl (MF.φ z) = imageFunctionFieldToField Mg ζ z)
    (hfn : ∀ y : O', imageFunctionFieldToField Mg ζ ((ζ.image.presheaf.germ ⊤ (genericPoint ζ.image) trivial).hom
      ((ζ.imageι ≫ p').appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom y))) = algebraMap g.Eb K (j y))
    {U : X₀.Opens} (hA : IsAffineOpen U) (hU : (ζ ≫ p) (genericPoint G) ∈ U)
    (hη : genericPoint ζ.image ∈ ζ.imageι ⁻¹ᵁ p ⁻¹ᵁ U)
    (hL : ∀ a, sectionToField (ζ ≫ p) Mg.φ U hU a ∈ L.incl.fieldRange)
    (hcomp : ∀ a, sectionToField (ζ ≫ p) Mg.φ U hU a =
      imageFunctionFieldToField Mg ζ ((ζ.image.presheaf.germ (ζ.imageι ⁻¹ᵁ p ⁻¹ᵁ U) (genericPoint ζ.image) hη).hom
        ((ζ.imageι.app (p ⁻¹ᵁ U)).hom ((p.app U).hom a))))
    (hsec : ∀ b : Γ(ζ.image, ζ.imageι ⁻¹ᵁ p ⁻¹ᵁ U),
      imageFunctionFieldToField Mg ζ ((ζ.image.presheaf.germ (ζ.imageι ⁻¹ᵁ p ⁻¹ᵁ U) (genericPoint ζ.image) hη).hom b) ∈
        Subring.closure (Set.range (sectionToField (ζ ≫ p) Mg.φ U hU) ∪ Set.range fun y : O' => algebraMap g.Eb K (j y)))
    (hconst : ∀ c : Γ(Spec (CommRingCat.of O), ⊤), ∃ e : g.Eb, g.vE e ≤ 1 ∧
      sectionToField (ζ ≫ p) Mg.φ U hU ((f.appLE ⊤ U le_top).hom c) = algebraMap g.Eb K e) :
    SectionsImage.sectionsImage MF (ζ.imageι ⁻¹ᵁ p ⁻¹ᵁ U) hη = L.restrictSubalgebra (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g (ζ ≫ p) Mg.φ U hU) := by
  classical
  apply le_antisymm
  · rintro _ ⟨b, rfl⟩
    show L.incl (MF.φ _) ∈ Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g (ζ ≫ p) Mg.φ U hU
    rw [hM]
    have hle : Subring.closure (Set.range (sectionToField (ζ ≫ p) Mg.φ U hU) ∪ Set.range fun y : O' => algebraMap g.Eb K (j y)) ≤
        (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g (ζ ≫ p) Mg.φ U hU).toSubring := by
      rw [Subring.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨y, rfl⟩)
      · exact Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.sectionToField_mem_chart g (ζ ≫ p) Mg.φ U hU a
      · exact Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.algebraMap_mem_of_valuation_le_one g _ ((hjE _).1 ⟨y, rfl⟩).2
    exact hle (hsec b)
  · have hft := f.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of O))) hA (show U ≤ f ⁻¹ᵁ ⊤ from le_top)
    letI : Algebra Γ(Spec (CommRingCat.of O), ⊤) Γ(X₀, U) := (f.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨t, ht⟩ := (show Algebra.FiniteType Γ(Spec (CommRingCat.of O), ⊤) Γ(X₀, U) from hft).out
    choose σ hσ using fun a => RingHom.mem_fieldRange.1 (hL a)
    have hchart : Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g (ζ ≫ p) Mg.φ U hU = Algebra.adjoin g.vE.integer (L.incl '' ((t.image σ : Finset L.FormField) : Set L.FormField)) := by
      apply le_antisymm
      · refine Algebra.adjoin_le ?_
        rintro _ ⟨a, rfl⟩
        have ha : a ∈ Algebra.adjoin Γ(Spec (CommRingCat.of O), ⊤) (t : Set Γ(X₀, U)) := ht ▸ Algebra.mem_top
        rw [← Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.sectionsRingHom_apply]
        induction ha using Algebra.adjoin_induction with
        | mem x hx =>
          rw [Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.sectionsRingHom_apply, ← hσ x]
          exact Algebra.subset_adjoin ⟨σ x, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx), rfl⟩
        | algebraMap c =>
          obtain ⟨e, he, hc⟩ := hconst c
          rw [Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.sectionsRingHom_apply]
          show sectionToField (ζ ≫ p) Mg.φ U hU ((f.appLE ⊤ U le_top).hom c) ∈ _
          rw [hc]
          exact Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.algebraMap_mem_of_valuation_le_one g _ he
        | add x y _ _ hx hy =>
          rw [map_add]
          exact add_mem hx hy
        | mul x y _ _ hx hy =>
          rw [map_mul]
          exact mul_mem hx hy
      · refine Algebra.adjoin_le ?_
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
        rw [hσ]
        exact Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.sectionToField_mem_chart g (ζ ≫ p) Mg.φ U hU a
    rw [hchart, (h1B k g g.F₀ K L (t.image σ)).2]
    refine Algebra.adjoin_le ?_
    rintro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    refine ⟨(ζ.imageι.app (p ⁻¹ᵁ U)).hom ((p.app U).hom a), L.incl.injective ?_⟩
    rw [hσ, hcomp a]
    exact hM _

end Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
