import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.NormalizedClosureSeparated
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChart
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections

theorem closure_range_union_range_eq_top_of_isPushout {A B C D : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D} {inr : C ⟶ D}
    (h : IsPushout f g inl inr) : Subring.closure (Set.range inl.hom ∪ Set.range inr.hom) = ⊤ := by
  set T := Subring.closure (Set.range inl.hom ∪ Set.range inr.hom) with hT
  let a : B ⟶ CommRingCat.of T := CommRingCat.ofHom (inl.hom.codRestrict T fun x => Subring.subset_closure (Or.inl ⟨x, rfl⟩))
  let b : C ⟶ CommRingCat.of T := CommRingCat.ofHom (inr.hom.codRestrict T fun x => Subring.subset_closure (Or.inr ⟨x, rfl⟩))
  let incl : CommRingCat.of T ⟶ D := CommRingCat.ofHom T.subtype
  have hab : f ≫ a = g ≫ b := by
    ext x
    exact congrArg (fun m : A ⟶ D => m.hom x) h.w
  have hid : h.desc a b hab ≫ incl = 𝟙 D := by
    apply h.hom_ext
    · rw [← Category.assoc, h.inl_desc, Category.comp_id]; rfl
    · rw [← Category.assoc, h.inr_desc, Category.comp_id]; rfl
  rw [eq_top_iff]
  intro y _
  have : incl.hom ((h.desc a b hab).hom y) = y := congrArg (fun m : D ⟶ D => m.hom y) hid
  rw [← this]
  exact ((h.desc a b hab).hom y).2

section
variable {h : ℕ} (G : Fin h → Scheme.{u}) {P : Scheme.{u}} (γ : ∀ i, G i ⟶ P)

theorem isOpenImmersion_of_isIso_sigmaDesc [IsIso (Limits.Sigma.desc γ)] (i : Fin h) : IsOpenImmersion (γ i) := by
  rw [← Limits.Sigma.ι_desc γ i]; infer_instance

theorem isClosed_range_of_isIso_sigmaDesc [IsIso (Limits.Sigma.desc γ)] (i : Fin h) : IsClosed (Set.range (γ i)) := by
  have hcov : ∀ z : P, ∃ j y, γ j y = z := fun z => by
    obtain ⟨j, y, hy⟩ : ∃ (j : Fin h) (y : G j), Limits.Sigma.ι G j y = inv (Limits.Sigma.desc γ) z :=
      (sigmaOpenCover G).exists_eq (inv (Limits.Sigma.desc γ) z)
    refine ⟨j, y, ?_⟩
    rw [← Limits.Sigma.ι_desc γ j, Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
  have hdis : ∀ j, j ≠ i → ∀ y x, γ j y ≠ γ i x := fun j hj y x he => by
    rw [← Limits.Sigma.ι_desc γ j, ← Limits.Sigma.ι_desc γ i, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at he
    have hinj : Function.Injective (Limits.Sigma.desc γ) := (Limits.Sigma.desc γ).isOpenEmbedding.injective
    have := (sigmaι_eq_iff G j i y x).1 (hinj he)
    exact hj (congrArg Sigma.fst this)
  have : (Set.range (γ i))ᶜ = ⋃ (j : Fin h) (_ : j ≠ i), Set.range (γ j) := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_range, exists_prop]
    constructor
    · intro hz
      obtain ⟨j, y, rfl⟩ := hcov z
      refine ⟨j, fun hji => hz ?_, y, rfl⟩
      subst hji; exact ⟨y, rfl⟩
    · rintro ⟨j, hj, y, rfl⟩ ⟨x, hx⟩
      exact hdis j hj y x hx.symm
  rw [← isOpen_compl_iff, this]
  exact isOpen_iUnion fun j => isOpen_iUnion fun _ => by
    haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.isOpenImmersion_of_isIso_sigmaDesc G γ j
    exact (γ j).isOpenEmbedding.isOpen_range

theorem isClosedImmersion_of_isIso_sigmaDesc [IsIso (Limits.Sigma.desc γ)] (i : Fin h) : IsClosedImmersion (γ i) := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.isOpenImmersion_of_isIso_sigmaDesc G γ i
  exact .of_isPreimmersion _ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.isClosed_range_of_isIso_sigmaDesc G γ i)

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections
