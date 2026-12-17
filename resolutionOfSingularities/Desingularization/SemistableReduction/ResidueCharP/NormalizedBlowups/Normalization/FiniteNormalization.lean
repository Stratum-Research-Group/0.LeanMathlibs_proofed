import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.Normalization.Normalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : ValuedFunctionFieldModel S vk K)

section
variable {U : S.Opens} (hne : genericPoint S ∈ U)

noncomputable def sectionsToField : Γ(S, U) →+* K := M.φ.comp (S.presheaf.germ U _ hne).hom

theorem sectionsToField_injective : Function.Injective (sectionsToField M hne) :=
  M.bij.1.comp (germ_injective_of_isIntegral S _ hne)

theorem exists_sectionsToField_div_eq (hU : IsAffineOpen U) (z : K) :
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
  obtain ⟨a, b, -, rfl⟩ := exists_sectionsToField_div_eq M hne hU z
  exact ⟨a, b, rfl⟩

def IntegralClosureFiniteOnAffine : Prop := ∀ (U : S.Opens) (hne : genericPoint S ∈ U), IsAffineOpen U →
  letI := (sectionsToField M hne).toAlgebra; Module.Finite Γ(S, U) (integralClosure Γ(S, U) K)

theorem moduleFinite_sections_preimage (hNF : IntegralClosureFiniteOnAffine M) (hU : IsAffineOpen U) :
    letI := (sectionsToField M hne).toAlgebra; Module.Finite Γ(S, U) (integralClosure Γ(S, U) K) := hNF U hne hU

end

section
variable [QuasiSeparatedSpace S] {U : S.Opens} (hne : genericPoint S ∈ U)

theorem fromSpecFunctionField_closedPoint : fromSpecFunctionField S (IsLocalRing.closedPoint S.functionField) = genericPoint S :=
  Scheme.fromSpecStalk_closedPoint

theorem fromSpecFunctionField_closedPoint_mem (hne : genericPoint S ∈ U) : fromSpecFunctionField S (IsLocalRing.closedPoint S.functionField) ∈ U := by
  rw [fromSpecFunctionField_closedPoint]; exact hne

noncomputable def sectionsPreimageIsoFunctionField : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≅ S.functionField :=
  (Spec S.functionField).presheaf.mapIso
    (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem (fromSpecFunctionField S) (fromSpecFunctionField_closedPoint_mem hne)).symm).op ≪≫ Scheme.ΓSpecIso _

theorem sectionsPreimageIsoFunctionField_fromSpecFunctionField_app (a : Γ(S, U)) : (sectionsPreimageIsoFunctionField hne).hom.hom (((fromSpecFunctionField S).app U).hom a) = (S.presheaf.germ U _ hne).hom a := by
  have h := Scheme.germ_stalkClosedPointTo (fromSpecFunctionField S) U (fromSpecFunctionField_closedPoint_mem hne)
  have h2 := congrArg (fun φ => φ.hom a) h
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  erw [← h2]
  unfold fromSpecFunctionField
  rw [Scheme.stalkClosedPointTo_fromSpecStalk]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  erw [TopCat.Presheaf.germ_stalkSpecializes_apply]

noncomputable def sectionsPreimageEquivField : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃+* K :=
  (sectionsPreimageIsoFunctionField hne).commRingCatIsoToRingEquiv.trans (RingEquiv.ofBijective M.φ M.bij)

theorem sectionsPreimageEquivField_apply (w : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) : sectionsPreimageEquivField M hne w = M.φ ((sectionsPreimageIsoFunctionField hne).hom.hom w) := rfl

theorem sectionsPreimageEquivField_fromSpecFunctionField_app (a : Γ(S, U)) : sectionsPreimageEquivField M hne (((fromSpecFunctionField S).app U).hom a) = sectionsToField M hne a := by
  rw [sectionsPreimageEquivField_apply]
  exact congrArg M.φ (sectionsPreimageIsoFunctionField_fromSpecFunctionField_app hne a)

theorem finite_fromNormalization_app (M : ValuedFunctionFieldModel S vk K) (hne : genericPoint S ∈ U) (hNF : IntegralClosureFiniteOnAffine M) (hU : IsAffineOpen U) : ((fromNormalization S).app U).hom.Finite := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (sectionsToField M hne).toAlgebra
  let e : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := sectionsPreimageEquivField M hne) (fun a => sectionsPreimageEquivField_fromSpecFunctionField_app M hne a)
  have := moduleFinite_sections_preimage M hne hNF hU
  have : Module.Finite Γ(S, U) (integralClosure Γ(S, U) Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) :=
    Module.Finite.equiv e.mapIntegralClosure.symm.toLinearEquiv
  rw [Scheme.Hom.fromNormalization_app (fromSpecFunctionField S) hU, CommRingCat.hom_comp]
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ fun y =>
    ⟨((fromSpecFunctionField S).normalizationObjIso hU).hom.hom y, by simp⟩) (RingHom.finite_algebraMap.mpr this)

end

theorem isFinite_fromNormalization [QuasiSeparatedSpace S] (M : ValuedFunctionFieldModel S vk K) (hNF : IntegralClosureFiniteOnAffine M) : IsFinite (fromNormalization S) := by
  refine IsFinite.mk fun U hU => ?_
  by_cases hne : genericPoint S ∈ U
  · exact finite_fromNormalization_app M hne hNF hU
  · have hU0 : U = ⊥ := eq_bot_iff.2 fun x hx => (hne (genericPoint_mem_of_mem hx)).elim
    subst hU0
    have : Subsingleton Γ(normalization S, fromNormalization S ⁻¹ᵁ ⊥) := inferInstanceAs (Subsingleton Γ(normalization S, ⊥))
    letI := ((fromNormalization S).app ⊥).hom.toAlgebra
    exact ⟨⟨∅, by ext z; rw [Subsingleton.elim z 0]; exact ⟨fun _ => Submodule.mem_top, fun _ => Submodule.zero_mem _⟩⟩⟩

end Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel
