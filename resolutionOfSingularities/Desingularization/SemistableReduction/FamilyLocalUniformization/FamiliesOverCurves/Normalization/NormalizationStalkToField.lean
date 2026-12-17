import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.NormalizationGenericPoint
import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.NormalizationSections
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem ringKrullDim_sections_le_one (S : Scheme.{u}) (hreg : ∀ s : S, ringKrullDim (S.presheaf.stalk s) ≤ 1) (U : S.Opens)
    (hU : IsAffineOpen U) : ringKrullDim Γ(S, U) ≤ 1 := by
  rw [ringKrullDim_le_iff_height_le]
  intro P hP
  have hmem : hU.fromSpec ⟨P, hP⟩ ∈ U := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact Set.mem_range_self _
  letI := TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨_, hmem⟩
  have := hU.isLocalization_stalk' ⟨P, hP⟩ hmem
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height P (S.presheaf.stalk (hU.fromSpec ⟨P, hP⟩))]
  exact hreg _

variable (S : Scheme.{u}) [IsIntegral S] (E' : Type u) [Field E'] [Algebra S.functionField E']

theorem stalkToField_germ_section (U : S.Opens) (hU : IsAffineOpen U) [Nonempty U] (t : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E')
    (ht : t ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' ⁻¹ᵁ U) (s : Γ(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E', Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' ⁻¹ᵁ U)) :
    letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField S E' t).hom ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.germ _ t ht s) = (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.normalizationSectionsEquivIntegralClosure S E' U hU s : E') := by
  have := congrArg (fun g => g.hom s) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.germ_comp_stalkToField_of_isAffineOpen S E' U hU t ht)
  exact this

theorem stalkToField_algebraMap (U : S.Opens) (hU : IsAffineOpen U) [Nonempty U] (t : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E')
    (ht : t ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' ⁻¹ᵁ U) (y : Γ(S, U)) :
    letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField S E' t).hom ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.germ _ t ht ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E').app U y)) = algebraMap Γ(S, U) E' y := by
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField_germ_section S E' U hU t ht, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.normalizationSectionsEquivIntegralClosure_apply]
  rfl

theorem stalkToField_injective (t : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField S E' t).hom := by
  have h : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField S E' t = (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalkSpecializes ((genericPoint_spec _).specializes (Set.mem_univ t)) ≫
      ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalkSpecializes ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.isGenericPoint_toNormalization_closedPoint S E').specializes (Set.mem_univ (genericPoint _))) ≫
        Scheme.stalkClosedPointTo _) := by
    rw [← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp]
    rfl
  rw [h, CommRingCat.hom_comp, RingHom.coe_comp]
  exact (RingHom.injective (R := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').functionField) (S := E') _).comp
    (IsFractionRing.injective ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalk t) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').functionField)

theorem isRegularLocalRing_stalk_and_krullDim_le_one (hIC : Desingularization.SemistableReduction.SemistableModelsOverDvr.FiniteIntegralClosure.{u}) (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (σ : S ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType σ] [FiniteDimensional S.functionField E']
    (hreg : ∀ s : S, IsRegularLocalRing (S.presheaf.stalk s) ∧ ringKrullDim (S.presheaf.stalk s) ≤ 1)
    (t : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') :
    IsRegularLocalRing ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalk t) ∧ ringKrullDim ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalk t) ≤ 1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' t)) isOpen_univ
  haveI : Nonempty U := ⟨⟨_, hxU⟩⟩
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
  haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.isScalarTower_sectionsAlgebra S E' U
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.groundFieldAlgebra σ U
  haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.finiteType_groundFieldAlgebra σ U hU
  haveI := functionField_isFractionRing_of_isAffineOpen S U hU
  haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.dimensionLEOne_of_ringKrullDim_le_one _ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.ringKrullDim_sections_le_one S (fun s => (hreg s).2) U hU)
  haveI : IsDedekindDomain (integralClosure Γ(S, U) E') := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.isDedekindDomain_integralClosure hIC p k Γ(S, U) S.functionField E'
  haveI : IsIntegralHom (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E') := inferInstanceAs (IsIntegralHom (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').fromNormalization)
  have hV : IsAffineOpen (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' ⁻¹ᵁ U) := hU.preimage _
  have ht : t ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' ⁻¹ᵁ U := hxU
  letI := TopCat.Presheaf.algebra_section_stalk (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf ⟨t, ht⟩
  haveI := hV.isLocalization_stalk ⟨t, ht⟩
  let h := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.normalizationSectionsEquivIntegralClosure S E' U hU
  let P := (hV.primeIdealOf ⟨t, ht⟩).asIdeal
  let eL := IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (P.comap h.symm))
    ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalk t) h.symm (h.symm.map_primeCompl_comap_eq P)
  haveI : IsDomain (Localization.AtPrime (P.comap h.symm)) := inferInstance
  obtain ⟨h1, h2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.isRegularLocalRing_localization_of_isDedekindDomain (integralClosure Γ(S, U) E') (Localization.AtPrime (P.comap h.symm)) (P.comap h.symm)
  exact ⟨IsRegularLocalRing.of_ringEquiv eL, (ringKrullDim_eq_of_ringEquiv eL) ▸ h2⟩

theorem exists_eq_stalkToField_div [FiniteDimensional S.functionField E'] (t : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') (x : E') :
    ∃ a b : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalk t, b ≠ 0 ∧ x = (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField S E' t).hom a / (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField S E' t).hom b := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' t)) isOpen_univ
  haveI : Nonempty U := ⟨⟨_, hxU⟩⟩
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.sectionsAlgebra S E' U
  haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.isScalarTower_sectionsAlgebra S E' U
  haveI := functionField_isFractionRing_of_isAffineOpen S U hU
  have hx : IsAlgebraic Γ(S, U) x :=
    (IsFractionRing.isAlgebraic_iff Γ(S, U) S.functionField E').mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨y, hy0, hyi⟩ := hx.exists_integral_multiple
  have ht : t ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' ⁻¹ᵁ U := hxU
  have hb := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField_algebraMap S E' U hU t ht y
  have hinj : algebraMap Γ(S, U) E' y ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply Γ(S, U) S.functionField E']
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hy0)
  refine ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.germ _ t ht ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.normalizationSectionsEquivIntegralClosure S E' U hU).symm ⟨y • x, hyi⟩),
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.germ _ t ht ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E').app U y), ?_, ?_⟩
  · intro h0; apply hinj; rw [← hb, h0, map_zero]
  · rw [hb, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField_germ_section S E' U hU t ht, RingEquiv.apply_symm_apply]
    change x = y • x / _
    rw [Algebra.smul_def, mul_div_cancel_left₀ _ hinj]

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne
