import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SubstitutionCommutation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem substitutionCommutesProperties (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) (hK : CoeffPreservationProperties vk) (hCB : MoveCommutesWithBall vk) (hSep : LogCoordIsSeparatingTranscendenceBasis vk) (hTP : TaylorMapExistsUnique vk)
    (hML : TaylorStableIdealEqSpanTerms vk) (hTermMemMonomialsAndNonUnitIff : TermMemMonomialsAndNonUnitIff vk)
    (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) : LogSubmersiveTaylorSubstitution vk := by
  intro K _ _ π R c τ₀ hPt hπR hne hm₀ hT s τ hs hm hlev hk hπ
  have := s.fin
  have hlev₀ := mapsFieldOfDefinitionToPowerSeries_of_isLogTranslation hSep hTL hPt c τ₀ hm₀ hT
  refine ⟨⟨substitution c τ, hasCoeffsInWithoutConstant_substitution hA hK hTermMemMonomialsAndNonUnitIff c τ hPt hπR hne hm hlev hk hπ,
    eq_subst_substitution hA hB hK hTermMemMonomialsAndNonUnitIff hSep c τ₀ hm₀ hT τ hPt hπR hne hm hlev hk hπ⟩,
    commS_of_isLogTranslation hA hK hTermMemMonomialsAndNonUnitIff hSep hTP hCB c τ₀ hm₀ hT τ hPt hπR hne hm hlev hk hπ, ?_⟩
  rintro ⟨c', a, hdet⟩
  obtain ⟨τ₀', hm', hT', -⟩ := (hTP K π R hPt c').1 1
  have hk₀ := mapsCoeffsInto_of_isLogTranslation hTP hPt c τ₀ hm₀ hT
  have hπ₀ := hasCoeffsIn_radical_of_isLogTranslation hA hK hTermMemMonomialsAndNonUnitIff hTP hPt hπR c τ₀ hm₀ hT
  have h₁ := eq_subst_substitution hA hB hK hTermMemMonomialsAndNonUnitIff hSep c' τ₀' hm' hT' τ hPt hπR hne hm hlev hk hπ
  have h₂ := eq_subst_substitution hA hB hK hTermMemMonomialsAndNonUnitIff hSep c' τ₀' hm' hT' τ₀ hPt hπR hne hm₀ hlev₀ hk₀ hπ₀
  have hn₁ := hasCoeffsInWithoutConstant_substitution hA hK hTermMemMonomialsAndNonUnitIff c' τ hPt hπR hne hm hlev hk hπ
  have hn₂ := hasCoeffsInWithoutConstant_substitution hA hK hTermMemMonomialsAndNonUnitIff c' τ₀ hPt hπR hne hm₀ hlev₀ hk₀ hπ₀
  have hdet' : IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (substitution c' τ i))) := by
    have he : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (substitution c' τ i)) =
        Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (Sum.elim (fun i => C ((c'.e i : K)⁻¹) * s.τ (c'.e i))
          (Sum.elim (fun i => s.τ (c'.y i)) (fun i => s.τ (c'.W i))) i) := by
      ext i l
      simp only [Matrix.of_apply]
      rw [coeff_single_substitution c' s τ hs i (a l)]
    rw [he]; exact hdet
  obtain ⟨c'', hn'', hinv⟩ := hB.inv (R := R) (substitution c' τ) a hn₁ hdet'
  have h₃ : ∀ f, τ₀ f = subst (fun j => subst (substitution c' τ₀) (c'' j)) (τ f) := by
    intro f
    rw [← subst_comp_subst_apply (hasSubst_of_hasCoeffsInWithoutConstant hn'') (hasSubst_of_hasCoeffsInWithoutConstant hn₂), h₁ f, hinv, h₂ f]
  have hn₃ := hasCoeffsInWithoutConstant_subst hA hn'' hn₂
  refine ⟨⟨_, hn₃, h₃⟩, ?_⟩
  intro I hIdealSubset hspan hkI
  have hkI' : ∀ f ∈ I, HasCoeffsIn I (τ₀ f) := by
    intro f hf
    rw [h₃ f]
    have := hA.coefIn_subst (S := I) hn₃ (by rw [hspan]; exact hkI f hf)
    rwa [hspan] at this
  have hL := hML K π R hPt c τ₀ I hm₀ hT hIdealSubset hspan hkI'
  have hsub : I ∩ {m | ∃ q ∈ c.monoid, q.1 ≠ 0 ∧ m = monomialTerm c.e q} ⊆ I ∩ monomials π R := by
    rintro x ⟨hx, b, hb, hb0, rfl⟩
    exact ⟨hx, (hTermMemMonomialsAndNonUnitIff K π R hPt hπR c b hb hb0).1⟩
  apply Set.Subset.antisymm
  · intro x hx
    rw [hL] at hx
    exact Submodule.span_mono hsub hx
  · intro x hx
    have := Submodule.span_mono (R := R) (Set.inter_subset_left (s := I) (t := monomials π R)) hx
    rw [← hspan]
    exact this

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution
