import Desingularization.SemistableReduction.TaylorPolydiscs.GraphSwap
open Cardinal

namespace Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma card_residueSubfield_le {K : Type u} [Field K] (φ : K →+* P) : #(residueSubfield φ) ≤ #K := by
  have h : (residueSubfield φ : Set (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ⊆ Set.range (fun c : K => residue (φ c)) := by
    rintro _ ⟨c, _, rfl⟩; exact ⟨c, rfl⟩
  exact (Cardinal.mk_le_mk_of_subset h).trans Cardinal.mk_range_le

lemma card_transcendenceBasis_eq_card_residueField (F : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hF : #F < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (h0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (T : Set (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hT : IsTranscendenceBasis F (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :
    #T = #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
  refine le_antisymm (Cardinal.mk_set_le T) (not_lt.1 fun h => ?_)
  haveI := hT.isAlgebraic
  have h1 := Algebra.IsAlgebraic.cardinalMk_le_max
    (Algebra.adjoin F (Set.range (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P))) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)
  have h2 := Algebra.cardinalMk_adjoin_le (R := F) (Set.range (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P))
  have hT2 : #(Set.range (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = #T := by rw [Subtype.range_coe]
  have h3 : #F ⊔ #(Set.range (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ⊔ ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    max_lt (max_lt hF (hT2 ▸ h)) h0
  exact lt_irrefl _ (h1.trans_lt (max_lt (h2.trans_lt h3) h0))

lemma isTranscendenceBasis_of_subfield_eq {L : Type*} [Field L] {F₁ F₂ : Subfield L} (h : F₁ = F₂) {T : Set L}
    (hT : IsTranscendenceBasis F₁ (Subtype.val : T → L)) :
    IsTranscendenceBasis F₂ (Subtype.val : T → L) := by
  subst h; exact hT

lemma exists_transcendenceBasis_equiv (M : Subfield P) (σ : M →+* P)
    (hcase : (ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ #M < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∨ Set.range σ = (M : Set P)) :
    ∃ T T' : Set (Desingularization.NonarchimedeanAnalysis.NormResidueField P), IsTranscendenceBasis (residueSubfield M.subtype) (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧
      IsTranscendenceBasis (residueSubfield σ) (Subtype.val : T' → Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Nonempty (T ≃ T') := by
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis (residueSubfield M.subtype) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)
  rcases hcase with ⟨h0, hM⟩ | h
  · obtain ⟨T', hT'⟩ := exists_isTranscendenceBasis (residueSubfield σ) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)
    refine ⟨T, T', hT, hT', Cardinal.eq.1 ?_⟩
    rw [card_transcendenceBasis_eq_card_residueField _ ((card_residueSubfield_le _).trans_lt hM) h0 T hT,
      card_transcendenceBasis_eq_card_residueField _ ((card_residueSubfield_le _).trans_lt hM) h0 T' hT']
  · have hK : residueSubfield M.subtype = residueSubfield σ := by
      ext r
      constructor
      · rintro ⟨m, h1, h2⟩
        have : (m : P) ∈ Set.range σ := by rw [h]; exact m.2
        obtain ⟨c, hc⟩ := this
        exact ⟨c, by rw [hc]; exact h1, by rw [hc]; exact h2⟩
      · rintro ⟨c, h1, h2⟩
        have : σ c ∈ (M : Set P) := by rw [← h]; exact ⟨c, rfl⟩
        exact ⟨⟨σ c, this⟩, h1, h2⟩
    exact ⟨T, T, hT, isTranscendenceBasis_of_subfield_eq hK hT, ⟨Equiv.refl _⟩⟩

end Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs
