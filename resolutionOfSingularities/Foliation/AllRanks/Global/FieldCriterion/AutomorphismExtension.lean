import Mathlib

noncomputable section

namespace Foliation.AllRanks.Global.FieldCriterion

def ViaEmbedding {K E : Type*} [Field K] [Field E] [Algebra K E] {L : IntermediateField K E} (_τ : L →ₐ[K] E) : Type _ := E

section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] {L : IntermediateField K E} (τ : L →ₐ[K] E)

instance instFieldViaEmbedding : Field (ViaEmbedding τ) := inferInstanceAs (Field E)
instance instAlgebraViaEmbedding : Algebra K (ViaEmbedding τ) := inferInstanceAs (Algebra K E)
instance instAlgebraIntermediateFieldViaEmbedding : Algebra L (ViaEmbedding τ) := τ.toRingHom.toAlgebra
instance instIsScalarTowerViaEmbedding : IsScalarTower K L (ViaEmbedding τ) := IsScalarTower.of_algebraMap_eq fun c => (τ.commutes c).symm
instance instIsAlgClosedViaEmbedding [IsAlgClosed E] : IsAlgClosed (ViaEmbedding τ) := inferInstanceAs (IsAlgClosed E)

end

theorem exists_algEquiv_extending {K E : Type*} [Field K] [Field E] [Algebra K E] [IsAlgClosed E] (L : IntermediateField K E)
    [Algebra.IsAlgebraic K L] (τ : L →ₐ[K] E) : ∃ σ : E ≃ₐ[K] E, ∀ x : L, σ x = τ x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K E
  have hsL : IsTranscendenceBasis L ((↑) : s → E) := (Algebra.IsAlgebraic.isTranscendenceBasis_iff K L).1 hs
  have hs' : IsTranscendenceBasis K (fun x : s => (show ViaEmbedding τ from x.1)) := hs
  have hsT : IsTranscendenceBasis L (fun x : s => (show ViaEmbedding τ from x.1)) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff K L).1 hs'
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hsL
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hsT
  let eA := hsL.1.aevalEquiv.symm.trans hsT.1.aevalEquiv
  let σ₀ : E ≃+* ViaEmbedding τ := IsAlgClosure.equivOfEquiv E (ViaEmbedding τ) eA.toRingEquiv
  have key : ∀ x : L, σ₀ (algebraMap L E x) = τ x := by
    intro x
    have h1 : algebraMap L E x = algebraMap (Algebra.adjoin L (Set.range ((↑) : s → E))) E
        (algebraMap L (Algebra.adjoin L (Set.range ((↑) : s → E))) x) := rfl
    rw [h1]
    simp only [σ₀, IsAlgClosure.equivOfEquiv_algebraMap, AlgEquiv.coe_ringEquiv,
      AlgEquiv.commutes]
    rfl
  let σ₁ : E ≃+* E := σ₀
  have key1 : ∀ x : L, σ₁ (algebraMap L E x) = τ x := key
  refine ⟨AlgEquiv.ofRingEquiv (f := σ₁) (fun c => ?_), fun x => key1 x⟩
  rw [IsScalarTower.algebraMap_apply K L E, key1]
  exact τ.commutes c

end Foliation.AllRanks.Global.FieldCriterion
