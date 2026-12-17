import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.SemistableModelDefs
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective

section
variable (S : Scheme.{u}) [IsIntegral S] (E' : Type u) [Field E'] [Algebra S.functionField E']

theorem genericPoint_mem (U : S.Opens) (hU : (U : Set S).Nonempty) : genericPoint S ∈ U :=
  ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr (by simpa using hU)

theorem specExtensionToGenericPoint_preimage_eq_top (U : S.Opens) (hU : (U : Set S).Nonempty) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E' ⁻¹ᵁ U = ⊤ := by
  have hη := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.genericPoint_mem S U hU
  ext x
  simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
  show (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E') x ∈ U
  have hx : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E') x ∈ Set.range (S.fromSpecStalk (genericPoint S)) := by
    simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint, Scheme.Hom.comp_apply]; exact ⟨_, rfl⟩
  rw [Scheme.range_fromSpecStalk] at hx
  exact hx.mem_open U.isOpen hη

noncomputable def specSectionsIso (U : S.Opens) (hU : (U : Set S).Nonempty) :
    Γ(Spec (CommRingCat.of E'), Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E' ⁻¹ᵁ U) ≅ CommRingCat.of E' :=
  (Spec (CommRingCat.of E')).presheaf.mapIso (eqToIso (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.specExtensionToGenericPoint_preimage_eq_top S E' U hU).symm).op ≪≫
    Scheme.ΓSpecIso (CommRingCat.of E')

theorem specSectionsIso_app (U : S.Opens) (hU : (U : Set S).Nonempty) (a : Γ(S, U)) :
    haveI : Nonempty U := hU.to_subtype
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.specSectionsIso S E' U hU).hom ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').app U a) =
      algebraMap S.functionField E' (S.germToFunctionField U a) := by
  have : Nonempty U := hU.to_subtype
  have hc : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E' (IsLocalRing.closedPoint E') ∈ U := by
    show _ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E' ⁻¹ᵁ U
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.specExtensionToGenericPoint_preimage_eq_top S E' U hU]; trivial
  have h1 := Scheme.germ_stalkClosedPointTo (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E') U hc
  have h2 := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk
    (CommRingCat.ofHom (algebraMap S.functionField E')) U hc
  have : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').app U ≫ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.specSectionsIso S E' U hU).hom =
      S.germToFunctionField U ≫ CommRingCat.ofHom (algebraMap S.functionField E') := by
    rw [← h2]
    exact h1.symm
  rw [← CommRingCat.comp_apply, this]; rfl

noncomputable abbrev sectionsAlgebra (U : S.Opens) [Nonempty U] : Algebra Γ(S, U) E' :=
  ((algebraMap S.functionField E').comp (S.germToFunctionField U).hom).toAlgebra

theorem isScalarTower_sectionsAlgebra (U : S.Opens) [Nonempty U] :
    letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
    IsScalarTower Γ(S, U) S.functionField E' := by
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
  exact IsScalarTower.of_algebraMap_eq' rfl

theorem algebraMap_sectionsAlgebra (U : S.Opens) [Nonempty U] (a : Γ(S, U)) :
    letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
    algebraMap Γ(S, U) E' a = algebraMap S.functionField E' (S.germToFunctionField U a) := rfl

noncomputable def specSectionsAlgEquiv (U : S.Opens) [Nonempty U] :
    letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').app U).hom.toAlgebra
    letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
    Γ(Spec (CommRingCat.of E'), Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E' ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] E' :=
  letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').app U).hom.toAlgebra
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
  AlgEquiv.ofRingEquiv (f := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.specSectionsIso S E' U (Set.nonempty_coe_sort.mp ‹_›)).commRingCatIsoToRingEquiv)
    (fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.specSectionsIso_app S E' U (Set.nonempty_coe_sort.mp ‹_›) a)

theorem specSectionsAlgEquiv_apply (U : S.Opens) [Nonempty U] (x : Γ(Spec (CommRingCat.of E'), Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E' ⁻¹ᵁ U)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.specSectionsAlgEquiv S E' U x = (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.specSectionsIso S E' U (Set.nonempty_coe_sort.mp ‹_›)).hom x := rfl

noncomputable def normalizationSectionsEquivIntegralClosure (U : S.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
    Γ(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E', Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' ⁻¹ᵁ U) ≃+* integralClosure Γ(S, U) E' :=
  letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').app U).hom.toAlgebra
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
  ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').normalizationObjIso hU).commRingCatIsoToRingEquiv.trans
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.specSectionsAlgEquiv S E' U).mapIntegralClosure.toRingEquiv

theorem normalizationSectionsEquivIntegralClosure_apply (U : S.Opens) (hU : IsAffineOpen U) [Nonempty U] (a : Γ(S, U)) :
    letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.normalizationSectionsEquivIntegralClosure S E' U hU ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E').app U a) = algebraMap Γ(S, U) (integralClosure Γ(S, U) E') a := by
  letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').app U).hom.toAlgebra
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
  have h := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').fromNormalization_app hU
  have h1 : ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').normalizationObjIso hU).hom ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E').app U a) =
      algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(Spec (CommRingCat.of E'), Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E' ⁻¹ᵁ U)) a := by
    show ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').normalizationObjIso hU).hom (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').fromNormalization.app U) a) = _
    rw [h, CommRingCat.comp_apply, ← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl
  apply Subtype.ext
  show ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.specSectionsAlgEquiv S E' U).mapIntegralClosure (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').normalizationObjIso hU).hom ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E').app U a)) : E') = _
  rw [h1]
  exact (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.specSectionsAlgEquiv S E' U).commutes a

end

section
variable {k : Type u} [Field k] {S : Scheme.{u}} (σ : S ⟶ Spec (CommRingCat.of k))

noncomputable abbrev groundFieldAlgebra (U : S.Opens) : Algebra k Γ(S, U) :=
  ((σ.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra

theorem finiteType_groundFieldAlgebra [LocallyOfFiniteType σ] (U : S.Opens) (hU : IsAffineOpen U) :
    letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.groundFieldAlgebra σ U
    Algebra.FiniteType k Γ(S, U) := by
  have h1 : (σ.appLE ⊤ U (by simp)).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) σ ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ _
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective
  exact h1.comp h2

end

theorem moduleFinite_integralClosure (hIC : Desingularization.SemistableReduction.SemistableModelsOverDvr.FiniteIntegralClosure.{u}) (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k]
    [CharP k p] (S : Scheme.{u}) (σ : S ⟶ Spec (CommRingCat.of k)) [IsIntegral S] [LocallyOfFiniteType σ]
    (E' : Type u) [Field E'] [Algebra S.functionField E'] [FiniteDimensional S.functionField E']
    (U : S.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
    Module.Finite Γ(S, U) (integralClosure Γ(S, U) E') := by
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.groundFieldAlgebra σ U
  haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.finiteType_groundFieldAlgebra σ U hU
  haveI := functionField_isFractionRing_of_isAffineOpen S U hU
  haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.isScalarTower_sectionsAlgebra S E' U
  exact hIC p k Γ(S, U) S.functionField E'

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective
