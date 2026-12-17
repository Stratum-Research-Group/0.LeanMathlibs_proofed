import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation

theorem eq_of_hasTranscendenceBasisOfCard {C L : Type u} [Field C] [Field L] [Algebra C L] {m n : ℕ} (hm : Desingularization.SemistableReduction.PositiveCharUniformization.HasTranscendenceBasisOfCard C L m)
    (hn : Desingularization.SemistableReduction.PositiveCharUniformization.HasTranscendenceBasisOfCard C L n) : m = n := by
  obtain ⟨b, hb⟩ := hm
  obtain ⟨b', hb'⟩ := hn
  have := hb.lift_cardinalMk_eq hb'
  simpa using this

theorem isResidueAlgIndependent_comp_castLE {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) {m n : ℕ} (h : m ≤ n) (W : Fin n → L) (hW : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC v W) :
    Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC v (W ∘ Fin.castLE h) := by
  classical
  intro P hle h1
  have hinj : Function.Injective (Fin.castLE h) := Fin.castLE_injective h
  rw [← MvPolynomial.aeval_rename]
  apply hW
  · intro d
    by_cases hd : ∃ u, Finsupp.mapDomain (Fin.castLE h) u = d
    · obtain ⟨u, rfl⟩ := hd
      rw [MvPolynomial.coeff_rename_mapDomain _ hinj]
      exact hle u
    · push Not at hd
      rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (hd u))]
      simp
  · obtain ⟨d, hd⟩ := h1
    exact ⟨Finsupp.mapDomain (Fin.castLE h) d, by
      rw [MvPolynomial.coeff_rename_mapDomain _ hinj]
      exact hd⟩

theorem trdeg_summands_eq_zero_of_isResidueAlgIndependent {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) {n r s c : ℕ} (W : Fin n → L) (hn : Desingularization.SemistableReduction.PositiveCharUniformization.HasTranscendenceBasisOfCard C L n) (hW : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC v W)
    (hs : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueFieldTrdeg vC v s) (hrsc : Desingularization.SemistableReduction.PositiveCharUniformization.HasTranscendenceBasisOfCard C L (r + s + c)) : r = 0 ∧ c = 0 := by
  have hns : n ≤ s := by
    by_contra hlt
    push Not at hlt
    exact hs.2 ⟨W ∘ Fin.castLE hlt, isResidueAlgIndependent_comp_castLE vC v hlt W hW⟩
  have := eq_of_hasTranscendenceBasisOfCard hrsc hn
  omega

end Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation
