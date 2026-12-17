import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.NormalizationSections
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective

theorem moduleFinite_normalization_sections (hIC : Desingularization.SemistableReduction.SemistableModelsOverDvr.FiniteIntegralClosure.{u}) (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k]
    [CharP k p] (S : Scheme.{u}) (σ : S ⟶ Spec (CommRingCat.of k)) [IsIntegral S] [LocallyOfFiniteType σ]
    (E' : Type u) [Field E'] [Algebra S.functionField E'] [FiniteDimensional S.functionField E']
    (U : S.Opens) (hU : IsAffineOpen U) :
    letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').app U).hom.toAlgebra
    Module.Finite Γ(S, U) (integralClosure Γ(S, U) Γ(Spec (CommRingCat.of E'), Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E' ⁻¹ᵁ U)) := by
  letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').app U).hom.toAlgebra
  by_cases hne : (U : Set S).Nonempty
  · haveI : Nonempty U := hne.to_subtype
    letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
    haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.moduleFinite_integralClosure hIC p k S σ E' U hU
    exact Module.Finite.equiv (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.specSectionsAlgEquiv S E' U).mapIntegralClosure.symm.toLinearEquiv
  · have hbot : U = ⊥ := by
      ext x; simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hne ⟨x, hx⟩
    subst hbot
    haveI : Subsingleton (integralClosure Γ(S, ⊥) Γ(Spec (CommRingCat.of E'), Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E' ⁻¹ᵁ ⊥)) :=
      Module.subsingleton Γ(S, ⊥) _
    exact Module.Finite.of_finite

theorem locallyOfFiniteType_fromNormalizationInField (hIC : Desingularization.SemistableReduction.SemistableModelsOverDvr.FiniteIntegralClosure.{u}) (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k]
    [CharP k p] (S : Scheme.{u}) (σ : S ⟶ Spec (CommRingCat.of k)) [IsIntegral S] [LocallyOfFiniteType σ]
    (E' : Type u) [Field E'] [Algebra S.functionField E'] [FiniteDimensional S.functionField E'] :
    LocallyOfFiniteType (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E') := by
  show LocallyOfFiniteType (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').fromNormalization
  haveI : IsZariskiLocalAtSource (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').normalizationOpenCover]
  intro U
  erw [Scheme.Hom.ι_fromNormalization (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E') U]
  have hf : ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').normalizationDiagramMap.app (Opposite.op U.1)).hom.FiniteType := by
    letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').app U.1).hom.toAlgebra
    haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.moduleFinite_normalization_sections hIC p k S σ E' U.1 U.2
    exact (RingHom.finite_algebraMap.mpr this).finiteType
  haveI : LocallyOfFiniteType (Spec.map ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').normalizationDiagramMap.app (Opposite.op U.1))) :=
    HasRingHomProperty.Spec_iff.mpr hf
  exact @locallyOfFiniteType_comp _ _ _ _ _ this (@locallyOfFiniteType_of_isOpenImmersion _ _ _ (IsAffineOpen.isOpenImmersion_fromSpec _))

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective

theorem normalizationIsFiniteSurjective : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.{u} := by
  intro hIC p _ k _ _ _ S σ _ _ _ _ E' _ _ _
  haveI hloft : LocallyOfFiniteType (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E') := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.locallyOfFiniteType_fromNormalizationInField hIC p k S σ E'
  haveI hfin : IsFinite (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E') :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
      ⟨inferInstanceAs (IsIntegralHom (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').fromNormalization), hloft⟩
  refine ⟨hfin, ?_, ?_, ?_⟩
  · constructor
    intro s
    have hcl : IsClosed (Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E')) := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E').isClosedMap.isClosed_range
    set x : Spec (CommRingCat.of E') := IsLocalRing.closedPoint E'
    have hmem : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E' x ∈ Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E') :=
      ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').toNormalization x, by
        have h := Scheme.Hom.comp_apply (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').toNormalization (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').fromNormalization x
        rw [Scheme.Hom.toNormalization_fromNormalization] at h
        exact h.symm⟩
    have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E' x ⤳ genericPoint S := by
      have hx : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E') x ∈ Set.range (S.fromSpecStalk (genericPoint S)) := by
        simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint, Scheme.Hom.comp_apply]; exact ⟨_, rfl⟩
      rw [Scheme.range_fromSpecStalk] at hx
      exact hx
    have h2 : genericPoint S ⤳ s := (genericPoint_spec S).specializes (Set.mem_univ s)
    exact (h1.trans h2).mem_closed hcl hmem
  · haveI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian σ
    haveI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace σ
    haveI : IsLocallyNoetherian (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') := LocallyOfFiniteType.isLocallyNoetherian (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E')
    haveI : CompactSpace (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') := QuasiCompact.compactSpace_of_compactSpace (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E')
    exact {}
  · haveI : S.IsSeparated := ⟨by rw [← Limits.terminal.comp_from σ]; infer_instance⟩
    exact ⟨by rw [← Limits.terminal.comp_from (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E')]; infer_instance⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
