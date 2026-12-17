import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.SemilinearTransport
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def IsSemilinear (σ : Ω ≃+* Ω) (τ : k ≃+* k) : Prop := ∀ c : k, σ (algebraMap k Ω c) = algebraMap k Ω (τ c)

variable {σ : Ω ≃+* Ω} {τ : k ≃+* k}

def mapIntermediateField (h : IsSemilinear σ τ) (K : IntermediateField k Ω) : IntermediateField k Ω :=
  { K.toSubfield.map σ.toRingHom with
    algebraMap_mem' := fun c => by
      refine ⟨algebraMap k Ω (τ.symm c), K.algebraMap_mem _, ?_⟩
      change σ _ = _
      rw [h, RingEquiv.apply_symm_apply] }

theorem mapIntermediateField_toSubfield (h : IsSemilinear σ τ) (K : IntermediateField k Ω) :
    (mapIntermediateField h K).toSubfield = K.toSubfield.map σ.toRingHom := rfl

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.SemilinearTransport
