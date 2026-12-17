import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.DegreeEqualityConjugation
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

section
variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]

theorem isConnectedSubgroup_of_isConnectedSubgroup_over {L₀ : IntermediateField k κ} (fL₀ : (algebraicMatroid k κ).IsRkFinite L₀) {ι : Type*}
    {C : Subgroup (Multiplicative (ι → κ))}
    (hC : IsConnectedSubgroup (κ ≃ₐ[L₀] κ) (AlgebraicIndependent.matroid L₀ κ) C) :
    IsConnectedSubgroup (κ ≃ₐ[k] κ) (AlgebraicIndependent.matroid k κ) C := by
  obtain ⟨A, g, hA, rfl⟩ := hC
  have hL₀A : (L₀ : Set κ) ⊆ A := subset_of_isFlat hA.1
  have hAk : IsFiniteRankFlat (AlgebraicIndependent.matroid k κ) A := by
    refine ⟨?_, (isRkFinite_intermediateField_iff fL₀).1 hA.2⟩
    rw [Matroid.isFlat_iff_closure_eq, ← algebraicMatroid_closure_eq_of_subset L₀ hL₀A]
    exact hA.1.closure
  refine ⟨A, g, hAk, ?_⟩
  have horb : typeOrbit (κ ≃ₐ[L₀] κ) A g = typeOrbit (κ ≃ₐ[k] κ) A g := by
    ext x
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ.restrictScalars k, mem_fixingSubgroup_iff.2 fun a ha => mem_fixingSubgroup_iff.1 hσ a ha, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) fun x => mem_fixingSubgroup_iff.1 hτ x (hL₀A x.2),
        mem_fixingSubgroup_iff.2 fun a ha => mem_fixingSubgroup_iff.1 hτ a ha, rfl⟩
  simp only [connectedSubgroup, horb]

end

section
universe u w x

theorem map_zero_eq_one_of_map_add {G : Type*} [Group G] {κ : Type*} [Field κ] {e : ℕ}
    {Θ : (Fin e → κ) → G} (h : ∀ s t, Θ (s + t) = Θ s * Θ t) : Θ 0 = 1 := by
  have h1 := h 0 0
  rw [add_zero] at h1
  exact mul_eq_left.1 h1.symm

def uncurryBlocks {κ : Type*} {M N : ℕ} (α : Fin M → Fin N → κ) : Fin (M * N) → κ :=
  fun j => α (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

theorem curry_uncurryBlocks {κ : Type*} {M N : ℕ} (α : Fin M → Fin N → κ) :
    (fun i j => uncurryBlocks α (finProdFinEquiv (i, j))) = α := by
  funext i' j'
  simp only [uncurryBlocks, Equiv.symm_apply_apply]

variable {k κ : Type u} {𝒜 Y Ξ : Type w} {I : Type x} [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ]
  {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n}
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem genericWordSubgroup_eq_range_wordEval (hinf : ¬ (algebraicMatroid k κ).IsRkFinite univ) (E : IsEquivariantExtension S R sh u h) {e : ℕ}
    (αc : Fin e → Fin (M * N) → κ) (hc : ∀ j i (g : 𝒜), S.res g (αc j i) = αc j i)
    (hu : ∀ j w, MvPolynomial.aeval (αc j) (u w) ≠ 0)
    (hF : ∀ w, IsAdditiveCover p (S.L (S.xi w)) (h w) (fun s => wordEval (h w) (fun _ => 1) αc s))
    (w : Y) {B : Set κ} (fB : (algebraicMatroid k κ).IsRkFinite B) :
    (genericWordSubgroup (S.L (S.xi w)) B (h w) : Set (S.finiteRankSupportSubgroup w)) =
      range (fun s => wordEval (h w) (fun _ => 1) αc s) := by
  have hinfw : ¬ (algebraicMatroid (S.L (S.xi w)) κ).IsRkFinite univ :=
    fun hf => hinf ((isRkFinite_intermediateField_iff (S.L_fin _)).1 hf)
  exact genericWordSubgroup_eq_range_of_isAdditiveCover (G := FiberGroupWithGaloisAction S w (S.L (S.xi w)) le_rfl) p hinfw
    (h := fun α s => toFiberGroupWithGaloisAction le_rfl (h w α s))
    (Θ := fun s => toFiberGroupWithGaloisAction le_rfl (wordEval (h w) (fun _ => 1) αc s))
    (fun σ α s hα => smul_toFiberGroupWithGaloisAction E le_rfl σ α s
      (aeval_ne_zero_of_algebraicIndependent ((isAlgebraicallyGenericOver_empty_iff _).1 hα) (E.ne w)))
    (fun σ s => smul_toFiberGroupWithGaloisAction_wordEval E le_rfl σ αc hc hu s) (hF w) ((isRkFinite_intermediateField_iff (S.L_fin _)).2 fB)

theorem genericSubgroup_eq_genericWordSubgroup {L L₀ : IntermediateField k κ} (fL : (algebraicMatroid k κ).IsRkFinite L)
    (fL₀ : (algebraicMatroid k κ).IsRkFinite L₀) (hle : L ≤ L₀) {G : Type*} [Group G]
    (h' : (Fin (M * N) → κ) → κ → G) : genericSubgroup L₀ h' = genericWordSubgroup L (L₀ : Set κ) h' := by
  unfold genericSubgroup genericWordSubgroup
  congr 1
  ext g
  constructor
  · rintro ⟨α, s, hα, rfl⟩
    exact ⟨α, s, (isAlgebraicallyGenericOver_intermediateField_iff fL fL₀ hle).2 ((isAlgebraicallyGenericOver_empty_iff _).1 hα), rfl⟩
  · rintro ⟨α, s, hα, rfl⟩
    exact ⟨α, s, (isAlgebraicallyGenericOver_empty_iff _).2 ((isAlgebraicallyGenericOver_intermediateField_iff fL fL₀ hle).1 hα), rfl⟩

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
