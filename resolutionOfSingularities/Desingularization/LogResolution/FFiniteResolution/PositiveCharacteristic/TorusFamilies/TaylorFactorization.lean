import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoordinateIncrementSubst
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable (k : Type u) [Field k]

theorem factorization_through_taylor (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) (hK : PreservationProperties k) (hCB : CommutesWithBall k) (hSep : LogCoordIsPBasis k) (hTP : TaylorMapExistsUniqueAtPoint k)
    (hML : TaylorStableIdealMonomial k) (hMonomialsMemMono : MonomialsMemMono k) : TaylorSubstitutionOfLogSubmersive k := by
  intro K _ _ π R c τ₀ hPt hπR hne hm₀ hT s τ hs hm hk hπ
  have := s.fin
  refine ⟨⟨substitution c τ, noConstantCoeff_coordinateIncrement hA hK hMonomialsMemMono c τ hPt hπR hne hm hk hπ,
    apply_eq_subst_coordinateIncrement hA hB hK hMonomialsMemMono hSep c τ₀ hm₀ hT τ hPt hπR hne hm hk hπ⟩,
    commute_of_isLogTaylorTranslation hA hK hMonomialsMemMono hSep hTP hCB c τ₀ hm₀ hT τ hPt hπR hne hm hk hπ, ?_⟩
  rintro ⟨c', a, hdet⟩
  obtain ⟨τ₀', hm', hT', -⟩ := (hTP K π R hPt c').1 1
  have hk₀ := preserves_of_isLogTaylorTranslation hTP hPt c τ₀ hm₀ hT
  have hπ₀ := hasCoeffsIn_radicalIn_of_isLogTaylorTranslation hA hK hMonomialsMemMono hTP hPt hπR c τ₀ hm₀ hT
  have h₁ := apply_eq_subst_coordinateIncrement hA hB hK hMonomialsMemMono hSep c' τ₀' hm' hT' τ hPt hπR hne hm hk hπ
  have h₂ := apply_eq_subst_coordinateIncrement hA hB hK hMonomialsMemMono hSep c' τ₀' hm' hT' τ₀ hPt hπR hne hm₀ hk₀ hπ₀
  have hn₁ := noConstantCoeff_coordinateIncrement hA hK hMonomialsMemMono c' τ hPt hπR hne hm hk hπ
  have hn₂ := noConstantCoeff_coordinateIncrement hA hK hMonomialsMemMono c' τ₀ hPt hπR hne hm₀ hk₀ hπ₀
  have hdet' : IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (substitution c' τ i))) := by
    have he : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (substitution c' τ i)) =
        Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (Sum.elim (fun i => C ((c'.e i : K)⁻¹) * s.τ (c'.e i))
          (Sum.elim (fun i => s.τ (c'.y i)) (fun i => s.τ (c'.W i))) i) := by
      ext i l
      simp only [Matrix.of_apply]
      rw [coeff_single_coordinateIncrement c' s τ hs i (a l)]
    rw [he]; exact hdet
  obtain ⟨c'', hn'', hinv⟩ := hB.inv (R := R) (substitution c' τ) a hn₁ hdet'
  have h₃ : ∀ f, τ₀ f = subst (fun j => subst (substitution c' τ₀) (c'' j)) (τ f) := by
    intro f
    rw [← subst_comp_subst_apply (hasSubst_of_noConstantCoeff hn'') (hasSubst_of_noConstantCoeff hn₂), h₁ f, hinv, h₂ f]
  have hn₃ := noConstantCoeff_subst hA hn'' hn₂
  refine ⟨⟨_, hn₃, h₃⟩, ?_⟩
  intro I hIdealSubsetRing hspan hkI
  have hkI' : ∀ f ∈ I, HasCoeffsIn I (τ₀ f) := by
    intro f hf
    rw [h₃ f]
    have := hA.coefIn_subst (S := I) hn₃ (by rw [hspan]; exact hkI f hf)
    rwa [hspan] at this
  have hL := hML K π R hPt c τ₀ I hm₀ hT hIdealSubsetRing hspan hkI'
  have hsub : I ∩ {m | ∃ a ∈ c.Q, m = laurentMonomial c.e a} ⊆ I ∩ monomials π R := by
    rintro x ⟨hx, b, hb, rfl⟩
    exact ⟨hx, (hMonomialsMemMono K π R hPt hπR c b hb).1⟩
  apply Set.Subset.antisymm
  · intro x hx
    rw [hL] at hx
    exact Submodule.span_mono hsub hx
  · intro x hx
    have := Submodule.span_mono (R := R) (Set.inter_subset_left (s := I) (t := monomials π R)) hx
    rw [← hspan]
    exact this

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive
