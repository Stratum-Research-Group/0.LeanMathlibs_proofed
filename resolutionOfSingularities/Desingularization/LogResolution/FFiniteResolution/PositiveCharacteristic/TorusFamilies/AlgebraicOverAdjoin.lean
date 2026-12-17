import Mathlib
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity

section
variable {κ L : Type*} [Field κ] [Field L] [Algebra κ L]

theorem le_of_algebraicIndependent_of_isAlgebraic_adjoin {ρ n : ℕ} (x : Fin ρ → L) (s : Fin n → L) (hx : AlgebraicIndependent κ x)
    (ha : ∀ i, IsAlgebraic (Algebra.adjoin κ (Set.range s)) (x i)) : ρ ≤ n := by
  classical
  let M := AlgebraicIndependent.matroid κ L
  have hI : M.Indep (Set.range x) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hx.to_subtype_range
  have hsub : Set.range x ⊆ M.closure (Set.range s) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact ha i
  have h1 := hI.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at h1
  have h2 := h1.trans (M.eRk_le_encard _)
  rw [← Set.image_univ, hx.injective.encard_image, Set.encard_univ] at h2
  have h3 : (Set.range s).encard ≤ n := by
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by simp)
  have h4 := h2.trans h3
  simpa using h4

variable {n : ℕ} (s : Fin n → L)

variable (κ) in
def IsAlgebraicOverAdjoin (y : L) : Prop := IsAlgebraic (Algebra.adjoin κ (Set.range s)) y

lemma isAlgebraicOverAdjoin_generator (j : Fin n) : IsAlgebraicOverAdjoin κ s (s j) :=
  isAlgebraic_algebraMap (⟨s j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin κ (Set.range s))

lemma isAlgebraicOverAdjoin_algebraMap (c : κ) : IsAlgebraicOverAdjoin κ s (algebraMap κ L c) :=
  isAlgebraic_algebraMap (algebraMap κ (Algebra.adjoin κ (Set.range s)) c)

variable {s}

lemma isAlgebraicOverAdjoin_mul {a b : L} (ha : IsAlgebraicOverAdjoin κ s a) (hb : IsAlgebraicOverAdjoin κ s b) : IsAlgebraicOverAdjoin κ s (a * b) := ha.mul hb

lemma isAlgebraicOverAdjoin_inv {a : L} (ha : IsAlgebraicOverAdjoin κ s a) : IsAlgebraicOverAdjoin κ s a⁻¹ := ha.inv

lemma isAlgebraicOverAdjoin_div {a b : L} (ha : IsAlgebraicOverAdjoin κ s a) (hb : IsAlgebraicOverAdjoin κ s b) : IsAlgebraicOverAdjoin κ s (a / b) := by
  rw [div_eq_mul_inv]
  exact isAlgebraicOverAdjoin_mul ha (isAlgebraicOverAdjoin_inv hb)

lemma isAlgebraicOverAdjoin_one : IsAlgebraicOverAdjoin κ s (1 : L) := by simpa using isAlgebraicOverAdjoin_algebraMap s (1 : κ)

end

lemma isAlgebraic_of_injective_of_algebraMap_comp {L A B : Type*} [Field L] [CommRing A] [CommRing B] [Algebra A L] [Algebra B L]
    (φ : A →+* B) (hφ : Function.Injective φ) (hc : ∀ a, algebraMap B L (φ a) = algebraMap A L a) {y : L}
    (h : IsAlgebraic A y) : IsAlgebraic B y := by
  obtain ⟨p, hp0, hp⟩ := h
  refine ⟨p.map φ, fun h0 => hp0 (Polynomial.map_injective φ hφ (by rw [h0, Polynomial.map_zero])), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap B L).comp φ = algebraMap A L := RingHom.ext hc
  rw [this, ← Polynomial.aeval_def, hp]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
