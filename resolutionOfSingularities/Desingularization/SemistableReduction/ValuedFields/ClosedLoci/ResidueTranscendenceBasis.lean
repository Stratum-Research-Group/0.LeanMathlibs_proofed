import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.GeneratorSwap
open Cardinal

namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma card_residueField_le {K : Type u} [Field K] (φ : K →+* P) : #(coefficientField φ) ≤ #K := by
  have h : (coefficientField φ : Set (residue P)) ⊆ Set.range (fun c : K => residuePolynomial (φ c)) := by
    rintro _ ⟨c, _, rfl⟩
    exact ⟨c, rfl⟩
  exact (Cardinal.mk_le_mk_of_subset h).trans Cardinal.mk_range_le

lemma card_basis (F : Subfield (residue P)) (hF : #F < #(residue P)) (h0 : ℵ₀ < #(residue P))
    (T : Set (residue P)) (hT : IsTranscendenceBasis F (Subtype.val : T → residue P)) :
    #T = #(residue P) := by
  refine le_antisymm (Cardinal.mk_set_le T) (not_lt.1 fun h => ?_)
  haveI := hT.isAlgebraic
  have h1 := Algebra.IsAlgebraic.cardinalMk_le_max
    (Algebra.adjoin F (Set.range (Subtype.val : T → residue P))) (residue P)
  have h2 := Algebra.cardinalMk_adjoin_le (R := F) (Set.range (Subtype.val : T → residue P))
  have hT2 : #(Set.range (Subtype.val : T → residue P)) = #T := by rw [Subtype.range_coe]
  have h3 : #F ⊔ #(Set.range (Subtype.val : T → residue P)) ⊔ ℵ₀ < #(residue P) :=
    max_lt (max_lt hF (hT2 ▸ h)) h0
  exact lt_irrefl _ (h1.trans_lt (max_lt (h2.trans_lt h3) h0))

lemma transcendenceBasis_congr {L : Type*} [Field L] {F₁ F₂ : Subfield L} (h : F₁ = F₂) {T : Set L}
    (hT : IsTranscendenceBasis F₁ (Subtype.val : T → L)) :
    IsTranscendenceBasis F₂ (Subtype.val : T → L) := by
  subst h
  exact hT

lemma exists_basis (M : Subfield P) (σ : M →+* P)
    (hcase : (ℵ₀ < #(residue P) ∧ #M < #(residue P)) ∨ Set.range σ = (M : Set P)) :
    ∃ T T' : Set (residue P), IsTranscendenceBasis (coefficientField M.subtype) (Subtype.val : T → residue P) ∧
      IsTranscendenceBasis (coefficientField σ) (Subtype.val : T' → residue P) ∧ Nonempty (T ≃ T') := by
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis (coefficientField M.subtype) (residue P)
  rcases hcase with ⟨h0, hM⟩ | h
  · obtain ⟨T', hT'⟩ := exists_isTranscendenceBasis (coefficientField σ) (residue P)
    refine ⟨T, T', hT, hT', Cardinal.eq.1 ?_⟩
    rw [card_basis _ ((card_residueField_le _).trans_lt hM) h0 T hT,
      card_basis _ ((card_residueField_le _).trans_lt hM) h0 T' hT']
  · have hK : coefficientField M.subtype = coefficientField σ := by
      ext r
      constructor
      · rintro ⟨m, h1, h2⟩
        have : (m : P) ∈ Set.range σ := by rw [h]; exact m.2
        obtain ⟨c, hc⟩ := this
        exact ⟨c, by rw [hc]; exact h1, by rw [hc]; exact h2⟩
      · rintro ⟨c, h1, h2⟩
        have : σ c ∈ (M : Set P) := by rw [← h]; exact ⟨c, rfl⟩
        exact ⟨⟨σ c, this⟩, h1, h2⟩
    exact ⟨T, T, hT, transcendenceBasis_congr hK hT, ⟨Equiv.refl _⟩⟩

end Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension
