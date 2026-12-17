import Desingularization.CommutativeAlgebra.StarSubdivisionDefs
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.StarShape
open Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u

def precompEquivAddHom {C D : Type*} (e : C ≃ D) : (D → ℤ) →+ (C → ℤ) where
  toFun l := l ∘ e
  map_zero' := rfl
  map_add' _ _ := rfl

theorem precompEquivAddHom_apply {C D : Type*} (e : C ≃ D) (l : D → ℤ) (x : C) : precompEquivAddHom e l x = l (e x) := rfl

theorem precompEquivAddHom_surjective {C D : Type*} (e : C ≃ D) : Function.Surjective (precompEquivAddHom e) :=
  fun l => ⟨l ∘ e.symm, by funext x; simp [precompEquivAddHom]⟩

theorem finiteIndex_comap_precompEquivAddHom_iff {C D : Type*} (e : C ≃ D) (Λ : AddSubgroup (C → ℤ)) :
    (Λ.comap (precompEquivAddHom e)).FiniteIndex ↔ Λ.FiniteIndex := by
  constructor <;> intro h <;> constructor
  · have := h.index_ne_zero
    rwa [AddSubgroup.index_comap_of_surjective _ (precompEquivAddHom_surjective e)] at this
  · rw [AddSubgroup.index_comap_of_surjective _ (precompEquivAddHom_surjective e)]; exact h.index_ne_zero

def IsImageLattice {C C' : Type*} [Fintype C] (Λ : AddSubgroup (C → ℤ)) (Φ : C' → C → ℚ) (Λ' : AddSubgroup (C' → ℤ)) :
    Prop :=
  ∀ μ : C' → ℤ, μ ∈ Λ' ↔ ∃ l ∈ Λ, ∀ ξ, (μ ξ : ℚ) = ∑ j, Φ ξ j * (l j : ℚ)

def IsStarShape {C C' : Type*} [DecidableEq C] (Φ : C' → C → ℚ) (o : C') (g : C' → C) (v : C → ℚ) : Prop :=
  Φ o = v ∧ (∀ ξ, ξ ≠ o → Φ ξ = Pi.single (g ξ) 1) ∧ (∀ ξ ξ', ξ ≠ o → ξ' ≠ o → g ξ = g ξ' → ξ = ξ') ∧
  (∀ j, 0 ≤ v j)

theorem isImageLattice_comap_precompEquivAddHom {C C' D D' : Type*} [Fintype C] [Fintype D] (σ : C ≃ D) (τ : C' ≃ D')
    {Λ : AddSubgroup (C → ℤ)} {Φ : C' → C → ℚ} {Λ' : AddSubgroup (C' → ℤ)} (h : IsImageLattice Λ Φ Λ') :
    IsImageLattice (Λ.comap (precompEquivAddHom σ)) (fun ξ j => Φ (τ.symm ξ) (σ.symm j)) (Λ'.comap (precompEquivAddHom τ)) := by
  intro μ
  rw [AddSubgroup.mem_comap, h]
  constructor
  · rintro ⟨l, hl, hμ⟩
    refine ⟨precompEquivAddHom σ.symm l, ?_, fun ξ => ?_⟩
    · rw [AddSubgroup.mem_comap]; convert hl; funext x; simp [precompEquivAddHom]
    · have := hμ (τ.symm ξ)
      rw [precompEquivAddHom_apply, Equiv.apply_symm_apply] at this
      rw [this]
      exact Fintype.sum_equiv σ _ _ (fun j => by simp [precompEquivAddHom])
  · rintro ⟨l, hl, hμ⟩
    refine ⟨precompEquivAddHom σ l, hl, fun ξ => ?_⟩
    have := hμ (τ ξ)
    rw [precompEquivAddHom_apply, this]
    simp only [Equiv.symm_apply_apply]
    exact (Fintype.sum_equiv σ _ _ (fun j => by simp [precompEquivAddHom])).symm

theorem finiteIndex_iff_of_isStarShape (h : Desingularization.CommutativeAlgebraAndCones.RationalCones.StarSubdivisionFiniteIndexIff) (C C' : Type u) [Fintype C] [DecidableEq C] [Fintype C']
    (Λ : AddSubgroup (C → ℤ)) (Λ' : AddSubgroup (C' → ℤ)) (Φ : C' → C → ℚ) (o : C')
    (Λ₀ : AddSubgroup ({ξ // ξ ≠ o} → ℤ)) (g : C' → C) (v : C → ℚ)
    (h1 : IsImageLattice Λ Φ Λ') (h2 : IsStarShape Φ o g v) (h3 : IsImageLattice Λ (fun ξ => Φ ξ.1) Λ₀)
    (h4 : ∃ l ∈ Λ, (∀ ξ, ξ ≠ o → l (g ξ) = 0) ∧ ∑ j, v j * (l j : ℚ) ≠ 0) :
    Λ'.FiniteIndex ↔ Λ₀.FiniteIndex := by
  classical
  let σ := Fintype.equivFin C
  let τ := Fintype.equivFin C'
  let τ0 : {ξ // ξ ≠ o} ≃ {ξ : Fin (Fintype.card C') // ξ ≠ τ o} :=
    τ.subtypeEquiv (fun ξ => by simp [τ.injective.ne_iff])
  have key := h (Fin (Fintype.card C)) (Fin (Fintype.card C')) (Λ.comap (precompEquivAddHom σ)) (Λ'.comap (precompEquivAddHom τ))
    (fun ξ j => Φ (τ.symm ξ) (σ.symm j)) (τ o) (Λ₀.comap (precompEquivAddHom τ0)) (fun ξ => σ (g (τ.symm ξ)))
    (fun j => v (σ.symm j)) (isImageLattice_comap_precompEquivAddHom σ τ h1) ?_ (isImageLattice_comap_precompEquivAddHom σ τ0 h3) ?_
  · rw [finiteIndex_comap_precompEquivAddHom_iff, finiteIndex_comap_precompEquivAddHom_iff] at key; exact key
  · obtain ⟨ho, hs, hinj, hv⟩ := h2
    refine ⟨?_, fun ξ hξ => ?_, fun ξ ξ' hξ hξ' he => ?_, fun j => hv _⟩
    · funext j; simp [ho]
    · have hne : τ.symm ξ ≠ o := by intro h'; apply hξ; rw [← h']; simp
      funext j
      show Φ (τ.symm ξ) (σ.symm j) = (Pi.single (σ (g (τ.symm ξ))) (1 : ℚ) : Fin (Fintype.card C) → ℚ) j
      rw [hs _ hne]
      simp only [Pi.single_apply, Equiv.symm_apply_eq]
    · have hne : τ.symm ξ ≠ o := by intro h'; apply hξ; rw [← h']; simp
      have hne' : τ.symm ξ' ≠ o := by intro h'; apply hξ'; rw [← h']; simp
      have := hinj _ _ hne hne' (σ.injective he)
      simpa using this
  · obtain ⟨l, hl, hz, hs⟩ := h4
    refine ⟨precompEquivAddHom σ.symm l, ?_, fun ξ hξ => ?_, ?_⟩
    · rw [AddSubgroup.mem_comap]; convert hl; funext x; simp [precompEquivAddHom]
    · have hne : τ.symm ξ ≠ o := by intro h'; apply hξ; rw [← h']; simp
      simp [precompEquivAddHom, hz _ hne]
    · convert hs using 1
      exact (Fintype.sum_equiv σ _ _ (fun j => by simp [precompEquivAddHom])).symm

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.StarShape
