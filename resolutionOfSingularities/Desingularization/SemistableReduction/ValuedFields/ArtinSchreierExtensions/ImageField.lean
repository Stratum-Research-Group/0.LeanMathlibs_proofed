import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ImageSubfield

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def IsSemistable (σ : Ω ≃+* Ω) (τ : k ≃+* k) : Prop := ∀ c : k, σ (algebraMap k Ω c) = algebraMap k Ω (τ c)

variable {σ : Ω ≃+* Ω} {τ : k ≃+* k}

def fieldImage (h : IsSemistable σ τ) (K : IntermediateField k Ω) : IntermediateField k Ω :=
  { K.toSubfield.map σ.toRingHom with
    algebraMap_mem' := fun c => by
      refine ⟨algebraMap k Ω (τ.symm c), K.algebraMap_mem _, ?_⟩
      change σ _ = _
      rw [h, RingEquiv.apply_symm_apply] }

theorem imageField_toSubfield (h : IsSemistable σ τ) (K : IntermediateField k Ω) :
    (fieldImage h K).toSubfield = K.toSubfield.map σ.toRingHom := rfl

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ImageSubfield
