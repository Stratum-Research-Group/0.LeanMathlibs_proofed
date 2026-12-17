import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.StandardSemistableRings.GaussValuation
open scoped NNReal
open Cardinal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

theorem isResidueAlgIndependent_comp_of_injective {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K] {n m : ℕ}
    {w : Valuation K ℝ≥0} {t : Fin n → K} (hres : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC w t) (ι : Fin m → Fin n) (hι : Function.Injective ι) :
    Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC w (t ∘ ι) := by
  intro P h1 h2
  have := hres (MvPolynomial.rename ι P) (fun d => ?_) ?_
  · rwa [MvPolynomial.aeval_rename] at this
  · by_cases h : ∃ u, Finsupp.mapDomain ι u = d
    · obtain ⟨u, rfl⟩ := h
      rw [MvPolynomial.coeff_rename_mapDomain ι hι]
      exact h1 u
    · rw [MvPolynomial.coeff_rename_eq_zero ι P d (fun u hu => absurd ⟨u, hu⟩ h)]
      simp
  · obtain ⟨d, hd⟩ := h2
    exact ⟨Finsupp.mapDomain ι d, by rw [MvPolynomial.coeff_rename_mapDomain ι hι]; exact hd⟩

theorem trdeg_eq_residueFieldTrdeg_of_isResidueAlgIndependent {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K] {n r s c : ℕ}
    {w : Valuation K ℝ≥0} {t : Fin n → K} (ht : IsTranscendenceBasis C t) (hres : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC w t)
    (hs : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueFieldTrdeg vC w s) (htr : Desingularization.SemistableReduction.PositiveCharUniformization.HasTranscendenceBasisOfCard C K (r + s + c)) : r = 0 ∧ c = 0 ∧ s = n := by
  obtain ⟨b, hb⟩ := htr
  have h1 : r + s + c = n := by
    have := hb.lift_cardinalMk_eq ht
    have h' : ((r : Cardinal.{0}) + s + c) = n := by simpa using this
    exact_mod_cast h'
  have h2 : n ≤ s := by
    by_contra hlt
    exact hs.2 ⟨t ∘ Fin.castLE (by omega), isResidueAlgIndependent_comp_of_injective hres _ (Fin.castLE_injective _)⟩
  omega

theorem isTranscendenceBasis_of_isResidueAlgIndependent {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K] {n : ℕ}
    {w : Valuation K ℝ≥0} (hw : ∀ a : C, w (algebraMap C K a) = vC a) {t W : Fin n → K} (ht : IsTranscendenceBasis C t)
    (hres : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC w W) : IsTranscendenceBasis C W := by
  refine (algebraicIndependent_of_isResidueAlgIndependent hw hres).isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
  rw [← ht.lift_cardinalMk_eq_trdeg]

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
