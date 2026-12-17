import Desingularization.LogResolution.AbhyankarInequality.LocalMonomializationReductions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.NormalClosureOfConjugates

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem algebraMap_comp_inclusion {E F : IntermediateField k Ω} (h : E ≤ F) :
    (algebraMap F Ω).comp (inclusion h).toRingHom = algebraMap E Ω := rfl

noncomputable def algEquivRestrictScalars {H : IntermediateField k Ω} (L : IntermediateField H Ω) (M : IntermediateField k Ω)
    (hLM : ∀ x, x ∈ L ↔ x ∈ M) (τ : L ≃ₐ[H] L) : M ≃ₐ[k] M where
  toFun a := ⟨(τ ⟨a.1, (hLM _).2 a.2⟩ : Ω), (hLM _).1 (τ _).2⟩
  invFun a := ⟨(τ.symm ⟨a.1, (hLM _).2 a.2⟩ : Ω), (hLM _).1 (τ.symm _).2⟩
  left_inv a := by ext; simp
  right_inv a := by ext; simp
  map_mul' a b := by
    ext
    change ((τ (⟨a.1, (hLM _).2 a.2⟩ * ⟨b.1, (hLM _).2 b.2⟩) : L) : Ω) = _
    rw [map_mul]; rfl
  map_add' a b := by
    ext
    change ((τ (⟨a.1, (hLM _).2 a.2⟩ + ⟨b.1, (hLM _).2 b.2⟩) : L) : Ω) = _
    rw [map_add]; rfl
  commutes' c := by
    ext
    change ((τ (algebraMap H L (algebraMap k H c)) : L) : Ω) = _
    rw [τ.commutes]; rfl

theorem algEquivRestrictScalars_apply {H : IntermediateField k Ω} (L : IntermediateField H Ω) (M : IntermediateField k Ω)
    (hLM : ∀ x, x ∈ L ↔ x ∈ M) (τ : L ≃ₐ[H] L) (a : M) :
    ((algEquivRestrictScalars L M hLM τ a : M) : Ω) = (τ ⟨a.1, (hLM _).2 a.2⟩ : Ω) := rfl

end Desingularization.LogResolution.Henselization.NormalClosureOfConjugates
