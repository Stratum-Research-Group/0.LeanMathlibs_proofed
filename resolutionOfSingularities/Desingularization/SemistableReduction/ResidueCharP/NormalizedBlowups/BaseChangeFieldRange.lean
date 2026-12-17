import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ComponentModelDefs
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.BaseChangeMap
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.ImageFunctionFieldGeneration
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SubfieldClosure
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ChartFiniteGeneration
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open AlgebraicGeometry CategoryTheory Limits
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
open Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart Desingularization.SemistableReduction.SemistableCharts.ChartSections Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents
open Desingularization.SemistableReduction.LevelSubrings.NormalizedClosureChart (sectionToField)

attribute [local instance] isIntegral_image

section
variable {Eb K : Type u} [Field Eb] [Field K] [Algebra Eb K] {G X₀ S S' : Scheme.{u}} [IsIntegral G] (Mg : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G Eb K)
  (f : X₀ ⟶ S) (c : Spec (CommRingCat.of Eb) ⟶ S) (c' : S' ⟶ S) (jj : Spec (CommRingCat.of Eb) ⟶ S') (hc : jj ≫ c' = c)
  (γ : G ⟶ pullback f c)

theorem comp_baseChangeMap_fst : (γ ≫ baseChangeMap f c c' jj hc) ≫ pullback.fst f c' = γ ≫ pullback.fst f c := by
  rw [Category.assoc, baseChangeMap_fst]

theorem comp_baseChangeMap_snd (hs : Mg.s = γ ≫ pullback.snd f c) : (γ ≫ baseChangeMap f c c' jj hc) ≫ pullback.snd f c' = Mg.s ≫ jj := by
  rw [Category.assoc, baseChangeMap_snd, ← Category.assoc, ← hs]

end

theorem spec_map_comp_eq_of_isValuationRingOfDiscreteSubfield {k : Type u} [Field k] {O : Type u} [CommRing O] {g : RankOneBase k} {ι : O →+* g.Eb} {L₀ : DiscreteSubfieldOverFracField g}
    {O' : Type u} [CommRing O'] [Algebra O O'] {j : O' →+* g.Eb} (hL : IsValuationRingOfDiscreteSubfield g ι L₀ O' j) :
    Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom (algebraMap O O')) = Spec.map (CommRingCat.ofHom ι) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  exact hL.2.1 a

section
variable {k : Type u} [Field k] {g : RankOneBase k} {K : Type u} [Field K] [Algebra g.Eb K] {O' : Type u} [CommRing O'] (j : O' →+* g.Eb)
  (L : FunctionFieldFormOverFracField g K) (hj : ∀ x : g.Eb, (∃ y : O', j y = x) ↔ (x ∈ L.E ∧ g.vE x ≤ 1))

include hj in
theorem subfield_closure_le_fieldRange {S : Set K} (hS : ∀ x ∈ S, x ∈ L.incl.fieldRange) :
    Subfield.closure (S ∪ Set.range fun y : O' => algebraMap g.Eb K (j y)) ≤ L.incl.fieldRange := by
  rw [Subfield.closure_le]
  rintro _ (hx | ⟨y, rfl⟩)
  · exact hS _ hx
  · obtain ⟨t, ht⟩ := L.exists_inclusion_eq_algebraMap_of_mem_subfield (j y) ((hj (j y)).1 ⟨y, rfl⟩).1
    exact ⟨t, ht⟩

variable {G X₀ : Scheme.{u}} [IsIntegral G] (Mg : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G g.Eb K) {O : Type u} [CommRing O]
  (f : X₀ ⟶ Spec (CommRingCat.of O)) (ρ : O →+* O')
  (ζ : G ⟶ pullback f (Spec.map (CommRingCat.ofHom ρ))) [QuasiCompact ζ]
  (hζ : ζ ≫ pullback.snd f (Spec.map (CommRingCat.ofHom ρ)) = Mg.s ≫ Spec.map (CommRingCat.ofHom j))
  (ψ : G ⟶ X₀) (hψ : ζ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) = ψ)

include hj hζ hψ in
theorem imageFunctionFieldToField_mem_fieldRange {U : X₀.Opens} (hA : IsAffineOpen U) (hU : ψ (genericPoint G) ∈ U)
    (h : ∀ a, sectionToField ψ Mg.φ U hU a ∈ L.incl.fieldRange) (z : ζ.image.functionField) : imageFunctionFieldToField Mg ζ z ∈ L.incl.fieldRange :=
  subfield_closure_le_fieldRange j L hj (by rintro _ ⟨a, rfl⟩; exact h a) (imageFunctionFieldToField_mem_closure Mg f ρ ζ j hζ ψ hψ hA hU z)

include hj hζ in
theorem algebraMap_mem_fieldRange_imageFunctionFieldToField {x : g.Eb} (hx : x ∈ L.E) : algebraMap g.Eb K x ∈ (imageFunctionFieldToField Mg ζ).fieldRange := by
  by_cases hv : g.vE x ≤ 1
  · obtain ⟨a, rfl⟩ := (hj x).2 ⟨hx, hv⟩
    exact ⟨_, imageFunctionFieldToField_germ_appTop Mg ζ _ j hζ a⟩
  · have hx0 : x ≠ 0 := fun h => hv (by rw [h, map_zero]; exact zero_le_one)
    obtain ⟨b, hb⟩ := (hj x⁻¹).2 ⟨L.E.inv_mem hx, by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_ge hv)⟩
    have : algebraMap g.Eb K x = (algebraMap g.Eb K (j b))⁻¹ := by rw [hb, map_inv₀, inv_inv]
    rw [this]
    exact Subfield.inv_mem _ ⟨_, imageFunctionFieldToField_germ_appTop Mg ζ _ j hζ b⟩

include hj hζ hψ in
theorem exists_imageFunctionFieldToField_eq_inclusion (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) (hfrac : HasFractionField (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ Mg.φ U hU))
    (h : ∀ a, sectionToField ψ Mg.φ U hU a ∈ L.incl.fieldRange) (y : L.FormField) : ∃ z, imageFunctionFieldToField Mg ζ z = L.incl y := by
  have hF : ((imageFunctionFieldToField Mg ζ).fieldRange.comap L.incl) = ⊤ := by
    refine subfield_eq_top_of_closure_eq_top L _ ?_ ?_
    · rintro y ⟨x, hx, hy⟩
      show L.incl y ∈ (imageFunctionFieldToField Mg ζ).fieldRange
      rw [hy]
      exact algebraMap_mem_fieldRange_imageFunctionFieldToField j L hj Mg f ρ ζ hζ hx
    · rw [eq_top_iff]
      intro x _
      have hch : ∀ a ∈ Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ Mg.φ U hU, a ∈ Subfield.closure
          ((((imageFunctionFieldToField Mg ζ).fieldRange.comap L.incl).map L.incl : Set K) ∪ Set.range (algebraMap g.Eb K)) := by
        intro a ha
        induction ha using Algebra.adjoin_induction with
        | mem x hx =>
          obtain ⟨a, rfl⟩ := hx
          obtain ⟨t, ht⟩ := h a
          refine Subfield.subset_closure (Or.inl ⟨t, ?_, ht⟩)
          show L.incl t ∈ (imageFunctionFieldToField Mg ζ).fieldRange
          rw [ht]
          exact sectionToField_mem_range_imageFunctionFieldToField Mg ζ _ ψ hψ U hU a
        | algebraMap c => exact Subfield.subset_closure (Or.inr ⟨c.1, rfl⟩)
        | add x y _ _ hx hy => exact add_mem hx hy
        | mul x y _ _ hx hy => exact mul_mem hx hy
      obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac x
      exact Subfield.div_mem _ (hch a ha) (hch b hb)
  have hy : y ∈ ((imageFunctionFieldToField Mg ζ).fieldRange.comap L.incl) := by rw [hF]; trivial
  exact hy

end

section
variable {k : Type u} [Field k] {O : Type u} [CommRing O] (g : RankOneBase k) (ρ : O →+* g.Eb) {K : Type u} [Field K] [Algebra g.Eb K]
  {G X₀ : Scheme.{u}} [IsIntegral G] (f : X₀ ⟶ Spec (CommRingCat.of O)) (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G g.Eb K)
  (γ : G ⟶ pullback f (Spec.map (CommRingCat.ofHom ρ)))

theorem eventually_sectionToField_mem_fieldRange (hdir : FieldFormsDirectedOverSubfield.{u}) [LocallyOfFiniteType f] (hρ : ∀ c, ρ c ∈ g.F₀) (hs : M.s = γ ≫ pullback.snd f (Spec.map (CommRingCat.ofHom ρ)))
    {U : X₀.Opens} (hA : IsAffineOpen U) (hU : (γ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) (genericPoint G) ∈ U) (L₀ : FunctionFieldFormOverFracField g K) :
    ∃ L₁ : FunctionFieldFormOverFracField g K, L₀ ≤ L₁ ∧ ∀ L : FunctionFieldFormOverFracField g K, L₁ ≤ L →
      ∀ a, sectionToField (γ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) M.φ U hU a ∈ L.incl.fieldRange := by
  classical
  set ψ := γ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) with hψ
  have e0 : U ≤ f ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hft : (f.appLE ⊤ U e0).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hA⟩ e0
  let ι₀ : O →+* Γ(X₀, U) := (f.appLE ⊤ U e0).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom
  have hsurj : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom := fun t =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom t, by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl⟩
  have hι : ι₀.FiniteType := hft.comp (RingHom.FiniteType.of_surjective _ hsurj)
  let _ : Algebra O Γ(X₀, U) := ι₀.toAlgebra
  have : Algebra.FiniteType O Γ(X₀, U) := hι
  obtain ⟨s, hs'⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra O Γ(X₀, U)).FG)
  have hd := (hdir k g g.F₀ K (isDiscreteAlgebraicBase_baseSubfield g)).1
  obtain ⟨L₂, hL₂⟩ := EventuallyLarge.forall_of_finite ⟨L₀⟩ hd s.finite_toSet (P := fun a L => sectionToField ψ M.φ U hU a ∈ L.incl.fieldRange) fun a _ => by
    obtain ⟨L', -, y, hy⟩ := (hdir k g g.F₀ K (isDiscreteAlgebraicBase_baseSubfield g)).2.1 L₀ (sectionToField ψ M.φ U hU a)
    exact ⟨L', fun L hL => hL.2 ⟨y, hy⟩⟩
  obtain ⟨L₁, h01, h21⟩ := hd L₀ L₂
  refine ⟨L₁, h01, fun L hL a => ?_⟩
  have ha : a ∈ Algebra.adjoin O (s : Set Γ(X₀, U)) := by rw [hs']; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hL₂ L (h21.trans hL) x hx
  | algebraMap c =>
    have : sectionToField ψ M.φ U hU (algebraMap O Γ(X₀, U) c) = algebraMap g.Eb K (ρ c) := Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.sectionToField_appLE_eq_algebraMap g ρ f M γ hs U hU e0 c
    rw [this]
    obtain ⟨t, ht⟩ := L.exists_inclusion_eq_algebraMap_of_mem_subfield (ρ c) (L.le (hρ c))
    exact ⟨t, ht⟩
  | add x y _ _ hx hy => rw [← Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.sectionsRingHom_apply, map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [← Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.sectionsRingHom_apply, map_mul]; exact mul_mem hx hy

end

section
variable {k : Type u} [Field k] {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {g : RankOneBase k} {ι : O →+* g.Eb}

theorem mem_baseSubfield_of_isRankOneBaseFor (hg : IsRankOneBaseFor O g ι) (c : O) : ι c ∈ g.F₀ :=
  (hg.2.1 _).2 ⟨c, 1, one_ne_zero, by rw [map_one, div_one]⟩

variable {K : Type u} [Field K] [Algebra g.Eb K] {G X₀ : Scheme.{u}} [IsIntegral G] (f : X₀ ⟶ Spec (CommRingCat.of O))
  (Mg : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G g.Eb K) (γ : G ⟶ pullback f (Spec.map (CommRingCat.ofHom ι)))
  (hs : Mg.s = γ ≫ pullback.snd f (Spec.map (CommRingCat.ofHom ι)))
  {O' : Type u} [CommRing O'] [Algebra O O'] (j : O' →+* g.Eb) (L : FunctionFieldFormOverFracField g K) (hL : IsValuationRingOfDiscreteSubfield g ι L.toDiscreteSubfieldOver O' j)
  (hc : Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom (algebraMap O O')) = Spec.map (CommRingCat.ofHom ι))

include hs hL in
theorem mem_fieldRange_and_surjective_baseChangeMap [QuasiCompact (γ ≫ baseChangeMap f _ (Spec.map (CommRingCat.ofHom (algebraMap O O'))) (Spec.map (CommRingCat.ofHom j)) hc)]
    {U : X₀.Opens} (hA : IsAffineOpen U)
    (hU : (γ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (genericPoint G) ∈ U)
    (hfrac : HasFractionField (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g (γ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) Mg.φ U hU))
    (h : ∀ a, sectionToField (γ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) Mg.φ U hU a ∈ L.incl.fieldRange) :
    (∀ z, imageFunctionFieldToField Mg (γ ≫ baseChangeMap f _ (Spec.map (CommRingCat.ofHom (algebraMap O O'))) (Spec.map (CommRingCat.ofHom j)) hc) z ∈ L.incl.fieldRange) ∧
      ∀ y : L.FormField, ∃ z, imageFunctionFieldToField Mg (γ ≫ baseChangeMap f _ (Spec.map (CommRingCat.ofHom (algebraMap O O'))) (Spec.map (CommRingCat.ofHom j)) hc) z = L.incl y :=
  ⟨imageFunctionFieldToField_mem_fieldRange j L hL.2.2 Mg f _ _ (comp_baseChangeMap_snd Mg f _ _ _ hc γ hs) _ (comp_baseChangeMap_fst f _ _ _ hc γ) hA hU h,
    exists_imageFunctionFieldToField_eq_inclusion j L hL.2.2 Mg f _ _ (comp_baseChangeMap_snd Mg f _ _ _ hc γ hs) _ (comp_baseChangeMap_fst f _ _ _ hc γ) U hU hfrac h⟩

end

end Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
