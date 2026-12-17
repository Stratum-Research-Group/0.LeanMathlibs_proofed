import Desingularization.SemistableReduction.SeriesFamilies.SeriesSubstitution
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable (k : Type u) [Field k]

theorem logSubmersiveTaylorSubstitution_of_coeffSpanProperties (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k) (hCB : TranslationBallCommutes k) (hSep : LogCoordSeparatingTranscendenceBasis k) (hTP : ExistsUniqueTaylorMapAtPoint k)
    (hML : TaylorStableIdealMonomial k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) : LogSubmersiveTaylorSubstitution k := by
  intro K _ _ π R c τ₀ hPt hπR hne hm₀ hT s τ hs hm hk hπ
  have := s.fin
  refine ⟨⟨substitutionOfHom c τ, hasZeroConstantCoeffIn_substitutionOfHom hA hK hMonoidMonomialsAreMonomial c τ hPt hπR hne hm hk hπ,
    apply_eq_subst_substitutionOfHom hA hB hK hMonoidMonomialsAreMonomial hSep c τ₀ hm₀ hT τ hPt hπR hne hm hk hπ⟩,
    seriesCommute_of_isDeformation hA hK hMonoidMonomialsAreMonomial hSep hTP hCB c τ₀ hm₀ hT τ hPt hπR hne hm hk hπ, ?_⟩
  rintro ⟨c', a, hdet⟩
  obtain ⟨τ₀', hm', hT', -⟩ := (hTP K π R hPt c').1 1
  have hk₀ := preservesCoeffs_of_isLogTranslation hTP hPt c τ₀ hm₀ hT
  have hπ₀ := hasCoeffsIn_radical_of_isLogTranslation hA hK hMonoidMonomialsAreMonomial hTP hPt hπR c τ₀ hm₀ hT
  have h₁ := apply_eq_subst_substitutionOfHom hA hB hK hMonoidMonomialsAreMonomial hSep c' τ₀' hm' hT' τ hPt hπR hne hm hk hπ
  have h₂ := apply_eq_subst_substitutionOfHom hA hB hK hMonoidMonomialsAreMonomial hSep c' τ₀' hm' hT' τ₀ hPt hπR hne hm₀ hk₀ hπ₀
  have hn₁ := hasZeroConstantCoeffIn_substitutionOfHom hA hK hMonoidMonomialsAreMonomial c' τ hPt hπR hne hm hk hπ
  have hn₂ := hasZeroConstantCoeffIn_substitutionOfHom hA hK hMonoidMonomialsAreMonomial c' τ₀ hPt hπR hne hm₀ hk₀ hπ₀
  have hdet' : Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (substitutionOfHom c' τ i))) := by
    have he : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (substitutionOfHom c' τ i)) =
        Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (Sum.elim (fun i => C ((c'.e i : K)⁻¹) * s.τ (c'.e i))
          (Sum.elim (fun i => s.τ (c'.y i)) (fun i => s.τ (c'.W i))) i) := by
      ext i l
      simp only [Matrix.of_apply]
      rw [coeff_single_eq_coeff_substitutionOfHom c' s τ hs i (a l)]
    rw [he]
    exact hdet
  obtain ⟨c'', hn'', hinv⟩ := hB.inv (R := R) (substitutionOfHom c' τ) a hn₁ hdet'
  have h₃ : ∀ f, τ₀ f = subst (fun j => subst (substitutionOfHom c' τ₀) (c'' j)) (τ f) := by
    intro f
    rw [← subst_comp_subst_apply (hasSubst_of_hasZeroConstantCoeffIn hn'') (hasSubst_of_hasZeroConstantCoeffIn hn₂), h₁ f, hinv, h₂ f]
  have hn₃ := hasZeroConstantCoeffIn_subst hA hn'' hn₂
  refine ⟨⟨_, hn₃, h₃⟩, ?_⟩
  intro I hSubsetRing hspan hkI
  have hkI' : ∀ f ∈ I, HasCoeffsIn I (τ₀ f) := by
    intro f hf
    rw [h₃ f]
    have := hA.coefIn_subst (S := I) hn₃ (by rw [hspan]; exact hkI f hf)
    rwa [hspan] at this
  have hL := hML K π R hPt c τ₀ I hm₀ hT hSubsetRing hspan hkI'
  have hsub : I ∩ {m | ∃ a ∈ c.Q, m = laurentMonomial c.e a} ⊆ I ∩ Desingularization.LogRegularModels.monomials π R := by
    rintro x ⟨hx, b, hb, rfl⟩
    exact ⟨hx, (hMonoidMonomialsAreMonomial K π R hPt hπR c b hb).1⟩
  apply Set.Subset.antisymm
  · intro x hx
    rw [hL] at hx
    exact Submodule.span_mono hsub hx
  · intro x hx
    have := Submodule.span_mono (R := R) (Set.inter_subset_left (s := I) (t := Desingularization.LogRegularModels.monomials π R)) hx
    rw [← hspan]
    exact this

end Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution
