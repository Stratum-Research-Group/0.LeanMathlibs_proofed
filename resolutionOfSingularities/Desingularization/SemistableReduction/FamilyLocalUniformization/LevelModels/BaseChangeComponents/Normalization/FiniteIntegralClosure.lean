import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.Normalization.NormalizationMorphism
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K)

section
variable {U : S.Opens} (hne : genericPoint S ∈ U)

noncomputable def sectionsToField : Γ(S, U) →+* K := M.φ.comp (S.presheaf.germ U _ hne).hom

theorem sectionsToField_injective : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne) :=
  M.bij.1.comp (germ_injective_of_isIntegral S _ hne)

theorem exists_sectionsToField_div_eq (hU : IsAffineOpen U) (z : K) :
    ∃ a b : Γ(S, U), Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne b ≠ 0 ∧ z = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne a / Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne b := by
  have : Nonempty U := ⟨⟨_, hne⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen S U hU
  obtain ⟨w, rfl⟩ := M.bij.2 z
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(S, U)) w
  refine ⟨a, b, ?_, ?_⟩
  · intro h
    apply nonZeroDivisors.ne_zero hb
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField_injective M hne (by rw [h, map_zero])
  · rw [map_div₀]
    rfl

theorem isFractionRing_sectionsToField (hU : IsAffineOpen U) : letI := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne).toAlgebra; IsFractionRing Γ(S, U) K := by
  letI := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne).toAlgebra
  have : FaithfulSMul Γ(S, U) K := (faithfulSMul_iff_algebraMap_injective _ _).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField_injective M hne)
  refine IsFractionRing.of_field Γ(S, U) K fun z => ?_
  obtain ⟨a, b, -, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.exists_sectionsToField_div_eq M hne hU z
  exact ⟨a, b, rfl⟩

def IsFiniteIntegralClosure : Prop := ∀ (U : S.Opens) (hne : genericPoint S ∈ U), IsAffineOpen U →
  letI := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne).toAlgebra; Module.Finite Γ(S, U) (integralClosure Γ(S, U) K)

theorem moduleFinite_sectionsPreimage (hNF : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.IsFiniteIntegralClosure M) (hU : IsAffineOpen U) :
    letI := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne).toAlgebra; Module.Finite Γ(S, U) (integralClosure Γ(S, U) K) := hNF U hne hU

end

section
variable [QuasiSeparatedSpace S] {U : S.Opens} (hne : genericPoint S ∈ U)

theorem fromSpecFunctionField_closedPoint : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S (IsLocalRing.closedPoint S.functionField) = genericPoint S :=
  Scheme.fromSpecStalk_closedPoint

theorem fromSpecFunctionField_closedPoint_mem (hne : genericPoint S ∈ U) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S (IsLocalRing.closedPoint S.functionField) ∈ U := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField_closedPoint]; exact hne

noncomputable def sectionsPreimageIsoFunctionField : Γ(Spec S.functionField, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S ⁻¹ᵁ U) ≅ S.functionField :=
  (Spec S.functionField).presheaf.mapIso
    (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField_closedPoint_mem hne)).symm).op ≪≫ Scheme.ΓSpecIso _

theorem sectionsPreimageIsoFunctionField_fromSpecFunctionField_app (a : Γ(S, U)) : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageIsoFunctionField hne).hom.hom (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).app U).hom a) = (S.presheaf.germ U _ hne).hom a := by
  have h := Scheme.germ_stalkClosedPointTo (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S) U (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField_closedPoint_mem hne)
  have h2 := congrArg (fun φ => φ.hom a) h
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  erw [← h2]
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField
  rw [Scheme.stalkClosedPointTo_fromSpecStalk]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  erw [TopCat.Presheaf.germ_stalkSpecializes_apply]

noncomputable def sectionsPreimageRingEquiv : Γ(Spec S.functionField, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S ⁻¹ᵁ U) ≃+* K :=
  (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageIsoFunctionField hne).commRingCatIsoToRingEquiv.trans (RingEquiv.ofBijective M.φ M.bij)

theorem sectionsPreimageRingEquiv_apply (w : Γ(Spec S.functionField, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S ⁻¹ᵁ U)) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv M hne w = M.φ ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageIsoFunctionField hne).hom.hom w) := rfl

theorem sectionsPreimageRingEquiv_fromSpecFunctionField_app (a : Γ(S, U)) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv M hne (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).app U).hom a) = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne a := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv_apply]
  exact congrArg M.φ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageIsoFunctionField_fromSpecFunctionField_app hne a)

theorem fromNormalization_app_finite (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K) (hne : genericPoint S ∈ U) (hNF : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.IsFiniteIntegralClosure M) (hU : IsAffineOpen U) : ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S).app U).hom.Finite := by
  letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne).toAlgebra
  let e : Γ(Spec S.functionField, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv M hne) (fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsPreimageRingEquiv_fromSpecFunctionField_app M hne a)
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.moduleFinite_sectionsPreimage M hne hNF hU
  have : Module.Finite Γ(S, U) (integralClosure Γ(S, U) Γ(Spec S.functionField, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S ⁻¹ᵁ U)) :=
    Module.Finite.equiv e.mapIntegralClosure.symm.toLinearEquiv
  rw [Scheme.Hom.fromNormalization_app (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S) hU, CommRingCat.hom_comp]
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ fun y =>
    ⟨((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromSpecFunctionField S).normalizationObjIso hU).hom.hom y, by simp⟩) (RingHom.finite_algebraMap.mpr this)

end

theorem isFinite_fromNormalization [QuasiSeparatedSpace S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K) (hNF : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.IsFiniteIntegralClosure M) : IsFinite (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S) := by
  refine IsFinite.mk fun U hU => ?_
  by_cases hne : genericPoint S ∈ U
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization_app_finite M hne hNF hU
  · have hU0 : U = ⊥ := eq_bot_iff.2 fun x hx => (hne (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_mem_of_mem hx)).elim
    subst hU0
    have : Subsingleton Γ(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ ⊥) := inferInstanceAs (Subsingleton Γ(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S, ⊥))
    letI := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S).app ⊥).hom.toAlgebra
    exact ⟨⟨∅, by ext z; rw [Subsingleton.elim z 0]; exact ⟨fun _ => Submodule.mem_top, fun _ => Submodule.zero_mem _⟩⟩⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
