import Desingularization.SemistableReduction.ImmediateRadicialExtensions.CompleteAmalgamation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

theorem exists_algClosed_extension_valuedField : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u} := Desingularization.NonarchimedeanAnalysis.Amalgamation.isAlgClosedClosure

theorem exists_ambient_algClosed_valuedField : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u} := Desingularization.NonarchimedeanAnalysis.Amalgamation.existsIsometricCompleteAlgClosed

theorem amalgamationProperty : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u} := by
  intro N N₁ N₂ _ _ _ _ _ g₁ g₂ hg
  obtain ⟨S₁, _, _, _, _, e₁, he₁⟩ := exists_ambient_algClosed_valuedField N₁
  obtain ⟨S₂, _, _, _, _, e₂, he₂⟩ := exists_ambient_algClosed_valuedField N₂
  set k₁ := e₁.comp g₁ with hk₁
  set k₂ := e₂.comp g₂ with hk₂
  have hk₁n : ∀ x, ‖k₁ x‖ = ‖x‖ := fun x => by rw [hk₁, RingHom.comp_apply, he₁, (hg x).1]
  have hk₂n : ∀ x, ‖k₂ x‖ = ‖x‖ := fun x => by rw [hk₂, RingHom.comp_apply, he₂, (hg x).2]
  have hk₁c : Continuous k₁ := (AddMonoidHomClass.isometry_of_norm k₁ hk₁n).continuous
  have hk₂c : Continuous k₂ := (AddMonoidHomClass.isometry_of_norm k₂ hk₂n).continuous
  set h₁ := UniformSpace.Completion.extensionHom k₁ hk₁c with hh₁
  set h₂ := UniformSpace.Completion.extensionHom k₂ hk₂c with hh₂
  have hiso : ∀ {S : Type u} [NormedField S] [CompleteSpace S] (k : N →+* S) (hk : ∀ x, ‖k x‖ = ‖x‖)
      (hc : Continuous k) (x : UniformSpace.Completion N),
      ‖UniformSpace.Completion.extensionHom k hc x‖ = ‖x‖ := by
    intro S _ _ k hk hc x
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_extension)
        continuous_norm) fun a => ?_
    rw [UniformSpace.Completion.extensionHom_coe, hk, UniformSpace.Completion.norm_coe]
  letI : Algebra (UniformSpace.Completion N) S₁ := h₁.toAlgebra
  letI : Algebra (UniformSpace.Completion N) S₂ := h₂.toAlgebra
  obtain ⟨K, _, _, fA, fB, hA, hB, hAB⟩ :=
    IsometricAmalgamation.exists_isometric_amalgamation_of_completeSpace (R := UniformSpace.Completion N) (A := S₁) (B := S₂)
      (fun c => hiso k₁ hk₁n hk₁c c) (fun c => hiso k₂ hk₂n hk₂c c)
  obtain ⟨S, _, _, _, _, eK, heK⟩ := exists_ambient_algClosed_valuedField K
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, (eK.comp fA).comp e₁,
    (eK.comp fB).comp e₂, fun x => by simp only [RingHom.comp_apply, heK, hA, he₁],
    fun x => by simp only [RingHom.comp_apply, heK, hB, he₂], ?_⟩
  refine RingHom.ext fun n => ?_
  have h1 : e₁ (g₁ n) = algebraMap (UniformSpace.Completion N) S₁ (n : UniformSpace.Completion N) :=
    (UniformSpace.Completion.extensionHom_coe k₁ hk₁c n).symm
  have h2 : e₂ (g₂ n) = algebraMap (UniformSpace.Completion N) S₂ (n : UniformSpace.Completion N) :=
    (UniformSpace.Completion.extensionHom_coe k₂ hk₂c n).symm
  have h3 := RingHom.congr_fun hAB (n : UniformSpace.Completion N)
  simp only [RingHom.comp_apply] at h3 ⊢
  rw [h1, h2, h3]

end Desingularization.SemistableReduction.AlgClosedValuedFields
