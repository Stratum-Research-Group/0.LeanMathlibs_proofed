import Desingularization.SemistableReduction.EquivariantFamilies.TranscendentalIsometricExtension
import Desingularization.CompleteValuedFields.IsometricAlgClosedExtension
import Desingularization.CompleteValuedFields.NormIntegralElements
import Desingularization.CompleteValuedFields.NormSpectralValue
open Polynomial
open scoped NNReal IntermediateField

namespace Desingularization.SemistableReduction.EquivariantActions.HahnSeriesEmbedding
universe u

section
variable {k S F : Type u} [Field k] [NormedField S] [IsUltrametricDist S] [CompleteSpace S]
  [Algebra k S] [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [Algebra k F]

theorem norm_completion_extensionHom {L : Type u} [NormedField L] {T : Type u} [NormedField T] [CompleteSpace T]
    (f : L →+* T) (hf : ∀ z, ‖f z‖ = ‖z‖) (hc : Continuous f) (c : UniformSpace.Completion L) :
    ‖UniformSpace.Completion.extensionHom f hc c‖ = ‖c‖ := by
  refine UniformSpace.Completion.induction_on c ?_ fun a => ?_
  · exact isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_extension)
      continuous_norm
  · rw [UniformSpace.Completion.extensionHom_coe, UniformSpace.Completion.norm_coe, hf]

theorem continuous_of_norm_map_eq {L T : Type*} [NormedField L] [NormedField T] (f : L →+* T)
    (hf : ∀ z, ‖f z‖ = ‖z‖) : Continuous f :=
  (AddMonoidHomClass.isometry_of_norm f hf).continuous

set_option synthInstance.maxHeartbeats 200000 in
theorem exists_isometric_extension_adjoin_of_isIntegral [IsAlgClosed F] (L : IntermediateField k S) (σ : L →ₐ[k] F)
    (hσ : ∀ z : L, ‖σ z‖ = ‖(z : S)‖) (s : S) (hs : IsIntegral L s) :
    ∃ τ : (IntermediateField.adjoin L {s}).restrictScalars k →ₐ[k] F,
      (∀ c : L, τ ⟨algebraMap L S c, IntermediateField.algebraMap_mem _ c⟩ = σ c) ∧
      ∀ z, ‖τ z‖ = ‖(z : S)‖ := by
  classical
  let C := UniformSpace.Completion L
  have : IsUltrametricDist C := Desingularization.NonarchimedeanAnalysis.Amalgamation.isUltrametricDist_completion L
  have hvalL : ∀ z : L, ‖(L.val : L →+* S) z‖ = ‖z‖ := fun z => rfl
  have hσL : ∀ z : L, ‖(σ : L →+* F) z‖ = ‖z‖ := fun z => hσ z
  let ιS : C →+* S := UniformSpace.Completion.extensionHom (L.val : L →+* S) (continuous_of_norm_map_eq _ hvalL)
  let ιF : C →+* F := UniformSpace.Completion.extensionHom (σ : L →+* F) (continuous_of_norm_map_eq _ hσL)
  have hιS : ∀ c, ‖ιS c‖ = ‖c‖ := norm_completion_extensionHom _ hvalL _
  have hιF : ∀ c, ‖ιF c‖ = ‖c‖ := norm_completion_extensionHom _ hσL _
  have hιS_coe : ∀ a : L, ιS a = (a : S) := fun a =>
    UniformSpace.Completion.extensionHom_coe _ _ a
  have hιF_coe : ∀ a : L, ιF a = σ a := fun a => UniformSpace.Completion.extensionHom_coe _ _ a
  letI : Algebra C S := ιS.toAlgebra
  letI : Algebra C F := ιF.toAlgebra
  have hsC : IsIntegral C s := by
    obtain ⟨p, pm, pe⟩ := hs
    refine ⟨p.map (UniformSpace.Completion.coeRingHom : L →+* C), pm.map _, ?_⟩
    rw [eval₂_map]
    have e : (algebraMap C S).comp (UniformSpace.Completion.coeRingHom : L →+* C) =
        algebraMap L S := RingHom.ext hιS_coe
    rw [e]; exact pe
  have : Algebra.IsAlgebraic C C⟮s⟯ := IntermediateField.isAlgebraic_adjoin_simple hsC
  let τ₁ : C⟮s⟯ →ₐ[C] F := IsAlgClosed.lift
  have hnorm : ∀ z : C⟮s⟯, ‖τ₁ z‖ = ‖(z : S)‖ := by
    intro z
    have hz0 : IsIntegral C z := Algebra.IsIntegral.isIntegral z
    have hz : IsIntegral C (z : S) := hz0.map (IntermediateField.val _)
    have hτz : IsIntegral C (τ₁ z) := hz0.map τ₁
    have hm : minpoly C (τ₁ z) = minpoly C (z : S) := by
      rw [minpoly.algHom_eq τ₁ τ₁.injective, ← minpoly.algebraMap_eq (algebraMap C⟮s⟯ S).injective]
      rfl
    by_cases htriv : ∀ c : C, c ≠ 0 → ‖c‖ = 1
    · letI : NormedAlgebra C S := { (inferInstance : Algebra C S) with
        norm_smul_le := fun c y => le_of_eq (by
          rw [Algebra.smul_def, norm_mul]; exact congrArg (· * ‖y‖) (hιS c)) }
      letI : NormedAlgebra C F := { (inferInstance : Algebra C F) with
        norm_smul_le := fun c y => le_of_eq (by
          rw [Algebra.smul_def, norm_mul]; exact congrArg (· * ‖y‖) (hιF c)) }
      by_cases hzz : z = 0
      · subst hzz; simp
      · have h1 : (z : S) ≠ 0 := fun h => hzz (Subtype.ext h)
        have h2 : τ₁ z ≠ 0 := (map_ne_zero τ₁).2 hzz
        rw [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.norm_eq_one_of_isIntegral_of_forall_norm_eq_one htriv hτz h2,
          Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.norm_eq_one_of_isIntegral_of_forall_norm_eq_one htriv hz h1]
    · push Not at htriv
      letI : NontriviallyNormedField C := NontriviallyNormedField.ofNormNeOne htriv
      exact Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.norm_eq_of_minpoly_eq (K := C) (fun c => hιS c) (fun c => hιF c)
        (z : S) (τ₁ z) hz hm
  have hsub : ∀ z ∈ IntermediateField.adjoin L {s}, z ∈ C⟮s⟯ := by
    intro z hz
    have : (IntermediateField.adjoin L {s}).toSubfield ≤ (C⟮s⟯).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro _ (⟨a, rfl⟩ | h)
      · change algebraMap L S a ∈ C⟮s⟯
        rw [show algebraMap L S a = algebraMap C S (a : C) from (hιS_coe a).symm]
        exact IntermediateField.algebraMap_mem _ _
      · rw [Set.mem_singleton_iff.1 h]; exact IntermediateField.mem_adjoin_simple_self C s
    exact this hz
  have hcomp : ∀ c : L,
      τ₁ ⟨algebraMap L S c, hsub _ (IntermediateField.algebraMap_mem _ c)⟩ = σ c := by
    intro c
    have e : (⟨algebraMap L S c, hsub _ (IntermediateField.algebraMap_mem _ c)⟩ : C⟮s⟯) =
        algebraMap C C⟮s⟯ (c : C) := Subtype.ext (hιS_coe c).symm
    rw [e, τ₁.commutes]; exact hιF_coe c
  let τ : (IntermediateField.adjoin L {s}).restrictScalars k →ₐ[k] F :=
    { toFun := fun z => τ₁ ⟨z, hsub _ z.2⟩
      map_one' := τ₁.map_one
      map_mul' := fun a b => by rw [← map_mul]; rfl
      map_zero' := τ₁.map_zero
      map_add' := fun a b => by rw [← map_add]; rfl
      commutes' := fun c => by
        have := hcomp (algebraMap k L c)
        rw [σ.commutes] at this
        exact this }
  exact ⟨τ, hcomp, fun z => hnorm _⟩

end
end Desingularization.SemistableReduction.EquivariantActions.HahnSeriesEmbedding
