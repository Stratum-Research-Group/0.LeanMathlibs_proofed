import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.LocalizedAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.LocalizationAtPrimePoints
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.EtaleBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section
section

variable (p : ℕ) [Fact p.Prime] {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u})

set_option backward.isDefEq.respectTransparency.types false in
instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isPreimmersion_baseChange : IsPreimmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) :=
  MorphismProperty.pullback_fst (P := @IsPreimmersion) _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.LocalizationAtPrimePoint.instIsPreimmersionSpecMapToLocalizationAtPrime p)

set_option backward.isDefEq.respectTransparency.types false in
instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.flat_baseChange : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) :=
  MorphismProperty.pullback_fst (P := @Flat) _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.LocalizationAtPrimePoint.instFlatSpecMapToLocalizationAtPrime p)

set_option backward.isDefEq.respectTransparency.types false in
instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.quasiCompact_baseChange : QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) :=
  MorphismProperty.pullback_fst (P := @QuasiCompact) _ _ inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.baseChange_injective : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p).isEmbedding.injective

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.etale_pullback_projections {F₁ F₂ : Scheme.{u}} (a₁ : F₁ ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrime s p) (a₂ : F₂ ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrime s p) [Etale a₁] [Etale a₂] :
    Etale (pullback.fst (a₁ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) (a₂ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p)) ∧ Etale (pullback.snd (a₁ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) (a₂ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p)) := by
  have h1 : IsPullback (pullback.fst a₁ a₂) (pullback.snd a₁ a₂) (a₁ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) (a₂ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) :=
    IsPullback.of_isLimit (pullbackIsPullbackOfCompMono a₁ a₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p))
  constructor
  · rw [← h1.isoPullback_inv_fst]; infer_instance
  · rw [← h1.isoPullback_inv_snd]; infer_instance

section

variable {F₁ F₂ : Scheme.{u}} (a₁ : F₁ ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrime s p) (a₂ : F₂ ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrime s p) [Etale a₁] [Etale a₂]
  [QuasiCompact a₁] [QuasiCompact a₂] {F : Scheme.{u}} (A B : F ⟶ X) [Etale A] [Etale B]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.baseChangeLift : pullback A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrime s p :=
  pullback.lift (pullback.fst A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) ≫ B) (pullback.snd A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrimeToSpec s p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.hom_spec_int_ext _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isPullback_baseChangeLift : IsPullback (pullback.fst A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.baseChangeLift p s A B) B (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) := by
  have t : IsPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrimeToSpec s p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) (Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.intToLocalizationAtPrime.{u} p)) s := (IsPullback.of_hasPullback s _).flip
  have hA : IsPullback (pullback.snd A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p)) (pullback.fst A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) A :=
    (IsPullback.of_hasPullback A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p)).flip
  have big := hA.paste_horiz t
  have e1 : pullback.lift (pullback.fst A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) ≫ B) (pullback.snd A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrimeToSpec s p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.hom_spec_int_ext _ _) ≫
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrimeToSpec s p = pullback.snd A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrimeToSpec s p := pullback.lift_snd _ _ _
  have e2 : B ≫ s = A ≫ s := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.hom_spec_int_ext _ _
  refine (IsPullback.of_right (h₁₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrimeToSpec s p) (h₂₂ := s) (v₁₃ := Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.intToLocalizationAtPrime.{u} p)) ?_
    (pullback.lift_fst _ _ _) t).flip
  rw [e1, e2]; exact big

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.etale_baseChangeLift : Etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.baseChangeLift p s A B) :=
  MorphismProperty.of_isPullback (P := @Etale) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isPullback_baseChangeLift p s A B) inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_etale_pair_cover :
    ∃ (F0 : Scheme.{u}) (g : F0 ⟶ F) (a0 : F0 ⟶ F₁) (b0 : F0 ⟶ F₂),
      Flat g ∧ QuasiCompact g ∧ Etale a0 ∧ Etale b0 ∧ a0 ≫ (a₁ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) = g ≫ A ∧
      b0 ≫ (a₂ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) = g ≫ B ∧
      A ⁻¹' Set.range (a₁ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) ∩ B ⁻¹' Set.range (a₂ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) ⊆ Set.range g := by
  let A' := pullback.snd A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p)
  let B' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.baseChangeLift p s A B
  let g1 := pullback.fst A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p)
  let q1 := pullback.fst A' a₁
  let q2 := pullback.fst B' a₂
  refine ⟨pullback q1 q2, pullback.fst q1 q2 ≫ q1 ≫ g1, pullback.fst q1 q2 ≫ pullback.snd A' a₁,
    pullback.snd q1 q2 ≫ pullback.snd B' a₂, inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, ?_, ?_⟩
  · simp only [Category.assoc, q1, g1, A']
    rw [← pullback.condition_assoc, pullback.condition]
  · have hB : B' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p = g1 ≫ B := pullback.lift_fst _ _ _
    simp only [Category.assoc]
    rw [← pullback.condition_assoc (f := B'), hB, ← Category.assoc (pullback.snd q1 q2),
      ← pullback.condition]
    simp [q2, q1]
  · rintro f ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩
    rw [Scheme.Hom.comp_apply] at hx1 hx2
    obtain ⟨fp, hfp1, hfp2⟩ := Scheme.Pullback.exists_preimage_pullback (f := A) (g := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) f (a₁ x1) hx1.symm
    have hB : B' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p = g1 ≫ B := pullback.lift_fst _ _ _
    have hb : B' fp = a₂ x2 := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.baseChange_injective p s
      rw [← Scheme.Hom.comp_apply, hB, Scheme.Hom.comp_apply, hx2]
      exact congrArg B hfp1
    obtain ⟨z1, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := A') (g := a₁) fp x1 hfp2
    obtain ⟨z2, hz2, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := B') (g := a₂) fp x2 hb
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q1) (g := q2) z1 z2 (hz1.trans hz2.symm)
    refine ⟨z, ?_⟩
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz, hz1]
    exact hfp1

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.EtaleBaseChange
