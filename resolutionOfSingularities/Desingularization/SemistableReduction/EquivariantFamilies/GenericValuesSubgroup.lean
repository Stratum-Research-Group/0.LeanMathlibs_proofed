import Desingularization.SemistableReduction.EquivariantFamilies.CharacterDegreeConjugation
open Set

namespace Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]

theorem isConnected_of_isConnected_over_intermediateField {L₀ : IntermediateField k κ} (fL₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L₀) {ι : Type*}
    {C : Subgroup (Multiplicative (ι → κ))}
    (hC : Desingularization.AbsorbingWords.IsConnected (κ ≃ₐ[L₀] κ) (AlgebraicIndependent.matroid L₀ κ) C) :
    Desingularization.AbsorbingWords.IsConnected (κ ≃ₐ[k] κ) (AlgebraicIndependent.matroid k κ) C := by
  obtain ⟨A, g, hA, rfl⟩ := hC
  have hL₀A : (L₀ : Set κ) ⊆ A := subset_of_isFlat hA.1
  have hAk : Desingularization.AbsorbingWords.IsFiniteRankFlat (AlgebraicIndependent.matroid k κ) A := by
    refine ⟨?_, (Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff fL₀).1 hA.2⟩
    rw [Matroid.isFlat_iff_closure_eq, ← closure_eq_of_subset L₀ hL₀A]
    exact hA.1.closure
  refine ⟨A, g, hAk, ?_⟩
  have horb : Desingularization.AbsorbingWords.fixingOrbit (κ ≃ₐ[L₀] κ) A g = Desingularization.AbsorbingWords.fixingOrbit (κ ≃ₐ[k] κ) A g := by
    ext x
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ.restrictScalars k, Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.2 fun a ha => Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.1 hσ a ha, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) fun x => Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.1 hτ x (hL₀A x.2),
        Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.2 fun a ha => Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.1 hτ a ha, rfl⟩
  simp only [Desingularization.AbsorbingWords.typeRatioSubgroup, horb]

end

section
universe u

theorem map_zero_eq_one_of_map_add {G : Type*} [Group G] {κ : Type*} [Field κ] {e : ℕ}
    {Θ : (Fin e → κ) → G} (h : ∀ s t, Θ (s + t) = Θ s * Θ t) : Θ 0 = 1 := by
  have h1 := h 0 0
  rw [add_zero] at h1
  exact mul_eq_left.1 h1.symm

def uncurryBlock {κ : Type*} {M N : ℕ} (α : Fin M → Fin N → κ) : Fin (M * N) → κ :=
  fun j => α (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

theorem curry_uncurryBlock {κ : Type*} {M N : ℕ} (α : Fin M → Fin N → κ) :
    (fun i j => uncurryBlock α (finProdFinEquiv (i, j))) = α := by
  funext i' j'; simp only [uncurryBlock, Equiv.symm_apply_apply]

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] {N : ℕ} {M : ℕ}

theorem genericValuesSubgroup_eq_genericWordSubgroup {L L₀ : IntermediateField k κ} (fL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L)
    (fL₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L₀) (hle : L ≤ L₀) {G : Type*} [Group G]
    (h' : (Fin (M * N) → κ) → κ → G) : Desingularization.AbsorbingWords.genericValuesSubgroup L₀ h' = genericWordSubgroup L (L₀ : Set κ) h' := by
  unfold Desingularization.AbsorbingWords.genericValuesSubgroup genericWordSubgroup
  congr 1
  ext g
  constructor
  · rintro ⟨α, s, hα, rfl⟩
    exact ⟨α, s, (isGenericTupleOver_intermediateField_iff fL fL₀ hle).2 ((isGenericTupleOver_empty_iff _).1 hα), rfl⟩
  · rintro ⟨α, s, hα, rfl⟩
    exact ⟨α, s, (isGenericTupleOver_empty_iff _).2 ((isGenericTupleOver_intermediateField_iff fL fL₀ hle).1 hα), rfl⟩

end

end Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation
