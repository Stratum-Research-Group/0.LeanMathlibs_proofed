import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.InteriorShiftExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentToricFaceDuality
open scoped BigOperators TensorProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u

section

variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem unitMonomial_mem_adjoin_of_mem_closure {n : ℕ} (e₁ : Fin n → K'ˣ) (s : Set (Fin n → ℤ)) {q : Fin n → ℤ}
    (hq : q ∈ AddSubmonoid.closure s) :
    unitMonomial e₁ q ∈ Algebra.adjoin k ((fun a => unitMonomial e₁ a) '' s) := by
  induction hq using AddSubmonoid.closure_induction with
  | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  | zero =>
    rw [unitMonomial_zero]
    exact Subalgebra.one_mem _
  | add x y _ _ hx hy =>
    rw [unitMonomial_add]
    exact Subalgebra.mul_mem _ hx hy

theorem adjoinMonomials_fg (A : Subalgebra k K) (hA : A.FG) {n : ℕ} (Q' : AddSubmonoid (Fin n → ℤ)) (hQ' : Q'.FG)
    (e₁ : Fin n → K'ˣ) : (adjoinMonomials A Q' e₁).FG := by
  classical
  obtain ⟨s0, hs0⟩ := hA
  obtain ⟨g0, hg0, -⟩ := hQ'.exists_minimal_closure_eq
  refine ⟨s0.image (algebraMap K K') ∪ g0.image (fun a => unitMonomial e₁ a), ?_⟩
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe] at hx
    rcases hx with ⟨a, ha, rfl⟩ | ⟨q, hq, rfl⟩
    · have ha' : a ∈ A := by
        rw [← hs0]
        exact Algebra.subset_adjoin ha
      exact Algebra.subset_adjoin (Or.inl (algebraMap_mem_mapToExtensionField ha'))
    · have hq' : q ∈ Q' := by
        rw [← hg0]
        exact AddSubmonoid.subset_closure hq
      exact Algebra.subset_adjoin (Or.inr (show ∃ q' ∈ Q', unitMonomial e₁ q = unitMonomial e₁ q' from ⟨q, hq', rfl⟩))
  · apply Algebra.adjoin_le
    rintro _ (⟨a, ha, rfl⟩ | ⟨q, hq, rfl⟩)
    · have hmap : (mapToExtensionField (K' := K') A) = Algebra.adjoin k ((algebraMap K K') '' (s0 : Set K)) := by
        rw [mapToExtensionField, ← hs0, AlgHom.map_adjoin]
        rfl
      have : (IsScalarTower.toAlgHom k K K') a ∈ mapToExtensionField (K' := K') A := ⟨a, ha, rfl⟩
      rw [hmap] at this
      refine Algebra.adjoin_mono ?_ this
      intro x hx
      obtain ⟨b, hb, rfl⟩ := hx
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))
    · rw [← hg0] at hq
      refine Algebra.adjoin_mono ?_ (unitMonomial_mem_adjoin_of_mem_closure (k := k) e₁ _ hq)
      rintro _ ⟨b, hb, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))

theorem isIntegral_of_le {B C : Subalgebra k K'} (h : B ≤ C) {x : K'} (hx : IsIntegral B x) : IsIntegral C x := by
  obtain ⟨P, hP, hPx⟩ := hx
  refine ⟨P.map (Subalgebra.inclusion h).toRingHom, hP.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hPx

theorem adjoinMonomials_eq_normalization (A : Subalgebra k K) {n : ℕ} (Q' Q'' : AddSubmonoid (Fin n → ℤ)) (e₁ : Fin n → K'ˣ)
    (hN : ∀ x : K', IsIntegral (adjoinMonomials A Q' e₁) x → x ∈ adjoinMonomials A Q' e₁) (hle : Q'' ≤ Q')
    (hsat : ∀ q ∈ Q', ∃ m : ℕ, 0 < m ∧ m • q ∈ Q'') :
    adjoinMonomials A Q' e₁ = normalization (Algebra.adjoin k ((mapToExtensionField (K' := K') A : Set K') ∪ {f | ∃ q ∈ Q'', f = unitMonomial e₁ q})) := by
  set B := Algebra.adjoin k ((mapToExtensionField (K' := K') A : Set K') ∪ {f | ∃ q ∈ Q'', f = unitMonomial e₁ q}) with hB
  have hBA : B ≤ adjoinMonomials A Q' e₁ := by
    apply Algebra.adjoin_le
    rintro _ (ha | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ha)
    · exact Algebra.subset_adjoin (Or.inr ⟨q, hle hq, rfl⟩)
  have hint : ∀ x ∈ B, IsIntegral B x := fun x hx => by
    have : IsIntegral B (algebraMap B K' ⟨x, hx⟩) := isIntegral_algebraMap
    simpa using this
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (ha | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin (hint x (Algebra.subset_adjoin (Or.inl ha)))
    · obtain ⟨m, hm, hmq⟩ := hsat q hq
      apply Algebra.subset_adjoin
      show IsIntegral B (unitMonomial e₁ q)
      refine IsIntegral.of_pow hm ?_
      rw [← unitMonomial_nsmul]
      exact hint _ (Algebra.subset_adjoin (Or.inr ⟨_, hmq, rfl⟩))
  · apply Algebra.adjoin_le
    intro x hx
    exact hN x (isIntegral_of_le hBA hx)

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
