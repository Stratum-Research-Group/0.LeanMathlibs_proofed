import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.NormalizationMorphism
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.NormalizedBlowupBlowupModel
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

section
variable {U : S.Opens} (hne : genericPoint S ∈ U)

noncomputable def sectionsToField : Γ(S, U) →+* K := M.φ.comp (S.presheaf.germ U _ hne).hom

theorem sectionsToField_injective : Function.Injective (sectionsToField M hne) :=
  M.bij.1.comp (germ_injective_of_isIntegral S _ hne)

theorem exists_eq_div_sectionsToField (hU : IsAffineOpen U) (z : K) :
    ∃ a b : Γ(S, U), sectionsToField M hne b ≠ 0 ∧ z = sectionsToField M hne a / sectionsToField M hne b := by
  have : Nonempty U := ⟨⟨_, hne⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen S U hU
  obtain ⟨w, rfl⟩ := M.bij.2 z
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(S, U)) w
  refine ⟨a, b, ?_, ?_⟩
  · intro h
    apply nonZeroDivisors.ne_zero hb
    exact sectionsToField_injective M hne (by rw [h, map_zero])
  · rw [map_div₀]
    rfl

theorem isFractionRing_sectionsToField (hU : IsAffineOpen U) : letI := (sectionsToField M hne).toAlgebra; IsFractionRing Γ(S, U) K := by
  letI := (sectionsToField M hne).toAlgebra
  have : FaithfulSMul Γ(S, U) K := (faithfulSMul_iff_algebraMap_injective _ _).2 (sectionsToField_injective M hne)
  refine IsFractionRing.of_field Γ(S, U) K fun z => ?_
  obtain ⟨a, b, -, rfl⟩ := exists_eq_div_sectionsToField M hne hU z
  exact ⟨a, b, rfl⟩

theorem exists_fg_subalgebra_range_sectionsToField (hU : IsAffineOpen U) : ∃ A : Subalgebra k K, (∀ y, y ∈ A ↔ ∃ a, sectionsToField M hne a = y) ∧ A.FG := by
  have hft := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) M.s M.ft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩
    (by simp)
  set ψ : k →+* Γ(S, U) := (M.s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hψ : ψ.FiniteType := hft.comp (RingHom.FiniteType.of_surjective _ fun y =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom y, by simp⟩)
  letI := ψ.toAlgebra
  have hc : ∀ c, sectionsToField M hne (ψ c) = algebraMap k K c := by
    intro c
    rw [← M.kcomp c]
    simp only [sectionsToField, ψ, RingHom.comp_apply, Scheme.Hom.appLE]
    erw [TopCat.Presheaf.germ_res_apply]
    rfl
  let ρa : Γ(S, U) →ₐ[k] K := { sectionsToField M hne with commutes' := hc }
  refine ⟨ρa.range, fun y => AlgHom.mem_range ρa, ?_⟩
  have : Algebra.FiniteType k Γ(S, U) := hψ
  rw [← Algebra.map_top]
  exact Algebra.FiniteType.out.map ρa

theorem moduleFinite_sections (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart k) (hU : IsAffineOpen U) :
    letI := (sectionsToField M hne).toAlgebra; Module.Finite Γ(S, U) (integralClosure Γ(S, U) K) := by
  letI := (sectionsToField M hne).toAlgebra
  obtain ⟨A, hA, hfg⟩ := exists_fg_subalgebra_range_sectionsToField M hne hU
  have hfrac : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField A := fun z => by
    obtain ⟨a, b, hb, rfl⟩ := exists_eq_div_sectionsToField M hne hU z
    exact ⟨_, (hA _).2 ⟨a, rfl⟩, _, (hA _).2 ⟨b, rfl⟩, hb, rfl⟩
  obtain ⟨-, T, hT, hTeq⟩ := hNF hfg hfrac
  letI : Algebra Γ(S, U) A := ((sectionsToField M hne).codRestrict A.toSubring fun a => (hA _).2 ⟨a, rfl⟩).toAlgebra
  have : IsScalarTower Γ(S, U) A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hsurj : Function.Surjective (algebraMap Γ(S, U) A) := fun y => by
    obtain ⟨a, ha⟩ := (hA _).1 y.2
    exact ⟨a, Subtype.ext ha⟩
  have : Algebra.IsIntegral Γ(S, U) A := ⟨fun y => by
    obtain ⟨a, rfl⟩ := hsurj y
    exact isIntegral_algebraMap⟩
  have hint : ∀ z : K, IsIntegral Γ(S, U) z ↔ IsIntegral A z :=
    fun z => ⟨IsIntegral.tower_top, isIntegral_trans z⟩
  have hsub : Subalgebra.toSubmodule (integralClosure Γ(S, U) K) = Submodule.span Γ(S, U) T := by
    rw [← Submodule.restrictScalars_span Γ(S, U) A hsurj T]
    ext z
    rw [Subalgebra.mem_toSubmodule, mem_integralClosure_iff, hint, Submodule.restrictScalars_mem,
      ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_normalization, ← SetLike.mem_coe, hTeq]
    rfl
  have : Module.Finite Γ(S, U) (Subalgebra.toSubmodule (integralClosure Γ(S, U) K)) :=
    Module.Finite.iff_fg.mpr (hsub ▸ Submodule.fg_span hT)
  exact this

end

section
variable [QuasiSeparatedSpace S] {U : S.Opens} (hne : genericPoint S ∈ U)

theorem fromSpecFunctionField_closedPoint : fromSpecFunctionField S (IsLocalRing.closedPoint S.functionField) = genericPoint S :=
  Scheme.fromSpecStalk_closedPoint

theorem fromSpecFunctionField_closedPoint_mem (hne : genericPoint S ∈ U) : fromSpecFunctionField S (IsLocalRing.closedPoint S.functionField) ∈ U := by
  rw [fromSpecFunctionField_closedPoint]; exact hne

noncomputable def preimageSectionsIso : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≅ S.functionField :=
  (Spec S.functionField).presheaf.mapIso
    (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem (fromSpecFunctionField S) (fromSpecFunctionField_closedPoint_mem hne)).symm).op ≪≫ Scheme.ΓSpecIso _

theorem preimageSectionsIso_app_fromSpecFunctionField (a : Γ(S, U)) : (preimageSectionsIso hne).hom.hom (((fromSpecFunctionField S).app U).hom a) = (S.presheaf.germ U _ hne).hom a := by
  have h := Scheme.germ_stalkClosedPointTo (fromSpecFunctionField S) U (fromSpecFunctionField_closedPoint_mem hne)
  have h2 := congrArg (fun φ => φ.hom a) h
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  erw [← h2]
  unfold fromSpecFunctionField
  rw [Scheme.stalkClosedPointTo_fromSpecStalk]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  erw [TopCat.Presheaf.germ_stalkSpecializes_apply]

noncomputable def preimageSectionsEquivField : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃+* K :=
  (preimageSectionsIso hne).commRingCatIsoToRingEquiv.trans (RingEquiv.ofBijective M.φ M.bij)

theorem preimageSectionsEquivField_apply (w : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) : preimageSectionsEquivField M hne w = M.φ ((preimageSectionsIso hne).hom.hom w) := rfl

theorem preimageSectionsEquivField_app_eq_sectionsToField (a : Γ(S, U)) : preimageSectionsEquivField M hne (((fromSpecFunctionField S).app U).hom a) = sectionsToField M hne a := by
  rw [preimageSectionsEquivField_apply]
  exact congrArg M.φ (preimageSectionsIso_app_fromSpecFunctionField hne a)

theorem fromNormalization_app_finite (M : FunctionFieldModel S k K) (hne : genericPoint S ∈ U) (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart k) (hU : IsAffineOpen U) : ((fromNormalization S).app U).hom.Finite := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (sectionsToField M hne).toAlgebra
  let e : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := preimageSectionsEquivField M hne) (fun a => preimageSectionsEquivField_app_eq_sectionsToField M hne a)
  have := moduleFinite_sections M hne hNF hU
  have : Module.Finite Γ(S, U) (integralClosure Γ(S, U) Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) :=
    Module.Finite.equiv e.mapIntegralClosure.symm.toLinearEquiv
  rw [Scheme.Hom.fromNormalization_app (fromSpecFunctionField S) hU, CommRingCat.hom_comp]
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ fun y =>
    ⟨((fromSpecFunctionField S).normalizationObjIso hU).hom.hom y, by simp⟩) (RingHom.finite_algebraMap.mpr this)

end

theorem isFinite_fromNormalization [QuasiSeparatedSpace S] (M : FunctionFieldModel S k K) (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart k) : IsFinite (fromNormalization S) := by
  refine IsFinite.mk fun U hU => ?_
  by_cases hne : genericPoint S ∈ U
  · exact fromNormalization_app_finite M hne hNF hU
  · have hU0 : U = ⊥ := eq_bot_iff.2 fun x hx => (hne (genericPoint_mem_of_mem hx)).elim
    subst hU0
    have : Subsingleton Γ(normalization S, fromNormalization S ⁻¹ᵁ ⊥) := inferInstanceAs (Subsingleton Γ(normalization S, ⊥))
    letI := ((fromNormalization S).app ⊥).hom.toAlgebra
    exact ⟨⟨∅, by ext z; rw [Subsingleton.elim z 0]; exact ⟨fun _ => Submodule.mem_top, fun _ => Submodule.zero_mem _⟩⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel
