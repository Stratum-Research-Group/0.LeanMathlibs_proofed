import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.FrobeniusSeparable
open Set

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma not_algebraicIndependent_of_isAlgebraic {E : Type u} [Field E] (K' : Subfield E) {m : ℕ} (z : Fin m → E)
    (W : Option (Fin m) → E) (hW : ∀ i, IsAlgebraic (IntermediateField.adjoin K' (range z)) (W i)) :
    ¬ AlgebraicIndependent K' W := by
  intro hind
  have hcl : range W ⊆ (AlgebraicIndependent.matroid K' E).closure (range z) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact (IsFractionRing.isAlgebraic_iff (Algebra.adjoin K' (range z))
      (IntermediateField.adjoin K' (range z)) E).2 (hW i)
  have hI : (AlgebraicIndependent.matroid K' E).Indep (range W) := hind.to_subtype_range
  have h1 := hI.encard_le_eRk_of_subset hcl
  rw [Matroid.eRk_closure_eq] at h1
  have h2 := (AlgebraicIndependent.matroid K' E).eRk_le_encard (range z)
  have h3 : (m : ℕ∞) + 1 ≤ (range W).encard := by
    have := hind.injective.encard_range; simpa using this.ge
  have h4 : (range z).encard ≤ m := by
    have := Set.encard_image_le z (Set.univ : Set (Fin m))
    rw [Set.image_univ, Set.encard_univ] at this
    simpa using this
  have h5 := h3.trans (h1.trans (h2.trans h4))
  have h6 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast h5
  exact absurd (Nat.cast_le.1 h6) (by omega)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P]
  (η : K →ₐ[k] P) (B₀ : IntermediateField k K) (K' : Subfield P) {m : ℕ} (y : Fin m → K)

lemma generator_mem_adjoin (hB : ∀ h ∈ B₀, η h ∈ K') (c : K)
    (hc : c ∈ IntermediateField.adjoin B₀ (range y)) :
    η c ∈ IntermediateField.adjoin K' (range fun i => η (y i)) := by
  let F0 := IntermediateField.adjoin K' (range fun i => η (y i))
  let Sf : Subfield K := F0.toSubfield.comap η.toRingHom
  have hle : (IntermediateField.adjoin B₀ (range y)).toSubfield ≤ Sf := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨b, rfl⟩
      change η b.1 ∈ F0
      exact F0.algebraMap_mem ⟨η b.1, hB _ b.2⟩
    · rintro _ ⟨i, rfl⟩
      change η (y i) ∈ F0
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  exact hle hc

lemma isAlgebraic_generator (hB : ∀ h ∈ B₀, η h ∈ K')
    (hy : ∀ g : K, IsSeparable (IntermediateField.adjoin B₀ (range y)) g) (g : K) :
    IsAlgebraic (IntermediateField.adjoin K' (range fun i => η (y i))) (η g) := by
  set B' := IntermediateField.adjoin B₀ (range y)
  set F0 := IntermediateField.adjoin K' (range fun i => η (y i))
  let φ : B' →+* F0 := (η.toRingHom.comp (algebraMap B' K)).codRestrict F0
    (fun c => generator_mem_adjoin η B₀ K' y hB c.1 c.2)
  have hint := (hy g).isIntegral
  set f := minpoly B' g
  have hmon : (f.map φ).Monic := (minpoly.monic hint).map φ
  refine ⟨f.map φ, hmon.ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap F0 P).comp φ = η.toRingHom.comp (algebraMap B' K) := by
    ext c; rfl
  rw [hcomp, show η g = η.toRingHom g from rfl, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

lemma isAlgebraic_linearCombination (hB : ∀ h ∈ B₀, η h ∈ K')
    (hy : ∀ g : K, IsSeparable (IntermediateField.adjoin B₀ (range y)) g)
    {n : ℕ} (c : Fin n → K') (h : Fin n → K) :
    IsAlgebraic (IntermediateField.adjoin K' (range fun i => η (y i))) (∑ i, (c i : P) * η (h i)) := by
  set F0 := IntermediateField.adjoin K' (range fun i => η (y i))
  rw [isAlgebraic_iff_isIntegral]
  refine IsIntegral.sum _ fun i _ => IsIntegral.mul ?_ ?_
  · have : (c i : P) = algebraMap F0 P ⟨(c i : P), F0.algebraMap_mem (c i)⟩ := rfl
    rw [this]; exact isIntegral_algebraMap
  · exact (isAlgebraic_generator η B₀ K' y hB hy (h i)).isIntegral

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield
