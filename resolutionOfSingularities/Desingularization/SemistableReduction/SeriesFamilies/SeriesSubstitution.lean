import Desingularization.SemistableReduction.SeriesFamilies.SubstitutionOfHom
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem seriesCommute_of_isDeformation (hA : CoeffSpanProperties k) (hK : CoeffPreservationProperties k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hSep : LogCoordSeparatingTranscendenceBasis k) (hTP : ExistsUniqueTaylorMapAtPoint k) (hCB : TranslationBallCommutes k)
    [Finite σ] {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ₀ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d))
    (hm₀ : IsDeformation τ₀) (hT : IsLogTranslation c 1 τ₀) (τ : SeriesAlgHom k K σ) (hPt : IsPoint R) (hπR : π R ⊆ R)
    (hne : ∃ f ∈ π R, f ≠ 0) (hm : IsDeformation τ) (hk : PreservesCoeffs τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) (τ f)) :
    SeriesCommute R τ τ₀ := by
  have hk₀ := preservesCoeffs_of_isLogTranslation hTP hPt c τ₀ hm₀ hT
  have hsc : ∀ i, if unitCoordIndicator c i then MapsToUnitMultiple R τ (logCoordFamily c i) else HasCoeffsIn R (τ (logCoordFamily c i)) := by
    rintro (i | i | i)
    · simp only [unitCoordIndicator, logCoordFamily, Sum.elim_inl, if_true]
      exact mapsToUnitMultiple_of_mem (unit_mem_unitsWithNormalizedImage_of_isDeformation hA hK hMonoidMonomialsAreMonomial c τ hPt hπR hne hm hk hπ i)
    · simp only [unitCoordIndicator, logCoordFamily, Sum.elim_inl, Sum.elim_inr]
      exact hk _ (regularCoords_mem c i)
    · simp only [unitCoordIndicator, logCoordFamily, Sum.elim_inr]
      exact hk _ (residueCoords_mem c i)
  have hs1 : MapsToUnitMultiple R τ 1 := ⟨1, hasCoeffsIn_one R, by simp, by simp⟩
  exact hCB R R τ τ₀ (logCoordFamily c) (unitCoordIndicator c) (fun e : Empty => e.elim) 1 hm hm₀ le_rfl (isSeparablyGenerated_logCoordFamily hSep hPt c)
    (translatesCoords_of_isLogTranslation c τ₀ hT) (fun b => b.elim) R.one_mem one_ne_zero
    (fun f hf d _ => ⟨coeff d (τ₀ f), hk₀ f hf d, (one_mul _).symm⟩) hsc (fun b => b.elim) hs1

theorem coeff_single_eq_coeff_substitutionOfHom {R : Subalgebra k K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR) (s : PowerSeriesMap K) (τ : SeriesAlgHom k K s.σ)
    (hs : ∀ f, τ f = s.τ f) (j : Fin c.r ⊕ Fin c.c ⊕ Fin c.d) (d : s.σ) :
    coeff (Finsupp.single d 1) (Sum.elim (fun i => C ((c.e i : K)⁻¹) * s.τ (c.e i))
      (Sum.elim (fun i => s.τ (c.y i)) (fun i => s.τ (c.W i))) j) = coeff (Finsupp.single d 1) (substitutionOfHom c τ j) := by
  classical
  rcases j with i | i | i
  · simp [substitutionOfHom, hs, coeff_one]
  · simp [substitutionOfHom, hs, coeff_C]
  · simp [substitutionOfHom, hs, coeff_C]

theorem hasSubst_of_hasZeroConstantCoeffIn {σ' : Type} [Finite σ] {S : Set K} {g : σ → MvPowerSeries σ' K} (h : HasZeroConstantCoeffIn S g) :
    HasSubst g :=
  ⟨fun i => by rw [(h i).2]; exact IsNilpotent.zero, fun _ => Set.toFinite _⟩

theorem hasZeroConstantCoeffIn_subst (hA : CoeffSpanProperties k) {σ' σ'' : Type} [Fintype σ'] {R : Subalgebra k K}
    {g : σ → MvPowerSeries σ' K} {h : σ' → MvPowerSeries σ'' K} (hg : HasZeroConstantCoeffIn R g) (hh : HasZeroConstantCoeffIn R h) :
    HasZeroConstantCoeffIn R (fun j => subst h (g j)) := by
  intro j
  refine ⟨?_, ?_⟩
  · have := hA.coefIn_subst (S := (R : Set K)) hh (by rw [spanIn_self]; exact (hg j).1)
    rwa [spanIn_self] at this
  · exact constantCoeff_subst_eq_zero (hasSubst_of_hasZeroConstantCoeffIn hh) (fun i => (hh i).2) (hg j).2

end Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution
