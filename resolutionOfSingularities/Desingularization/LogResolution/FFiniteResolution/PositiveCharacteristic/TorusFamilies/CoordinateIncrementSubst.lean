import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TaylorCoordinates
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem commute_of_isLogTaylorTranslation (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (hMonomialsMemMono : MonomialsMemMono k) (hSep : LogCoordIsPBasis k) (hTP : TaylorMapExistsUniqueAtPoint k) (hCB : CommutesWithBall k)
    [Finite σ] {π : IdealSheaf k K} {R : Subalgebra k K} (c : LogCoordinates R (π R)) (τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d))
    (hm₀ : IsConstantCoeffSection τ₀) (hT : IsLogTaylorTranslation c 1 τ₀) (τ : PowerSeriesHom k K σ) (hPt : IsPoint R) (hπR : π R ⊆ R)
    (hne : ∃ f ∈ π R, f ≠ 0) (hm : IsConstantCoeffSection τ) (hk : Preserves τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (radicalIn R (π R)) (τ f)) :
    SeriesCommute R τ τ₀ := by
  have hk₀ := preserves_of_isLogTaylorTranslation hTP hPt c τ₀ hm₀ hT
  have hsc : ∀ i, if isMonomialCoordinate c i then IsUnitMultiple R τ (coordinates c i) else HasCoeffsIn R (τ (coordinates c i)) := by
    rintro (i | i | i)
    · simp only [isMonomialCoordinate, coordinates, Sum.elim_inl, if_true]
      exact isUnitMultiple_of_mem_scaledUnitSubgroup (baseUnits_mem_scaledUnitSubgroup hA hK hMonomialsMemMono c τ hPt hπR hne hm hk hπ i)
    · simp only [isMonomialCoordinate, coordinates, Sum.elim_inl, Sum.elim_inr]
      exact hk _ (y_mem c i)
    · simp only [isMonomialCoordinate, coordinates, Sum.elim_inr]
      exact hk _ (residueBasisLift_mem c i)
  have hs1 : IsUnitMultiple R τ 1 := ⟨1, hasCoeffsIn_one R, by simp, by simp⟩
  exact hCB R R τ τ₀ (coordinates c) (isMonomialCoordinate c) (fun e : Empty => e.elim) 1 hm hm₀ le_rfl (coordinates_separablyGenerate hSep hPt c)
    (shiftsCoordinates_of_isLogTaylor c τ₀ hT) (fun b => b.elim) R.one_mem one_ne_zero
    (fun f hf d _ => ⟨coeff d (τ₀ f), hk₀ f hf d, (one_mul _).symm⟩) hsc (fun b => b.elim) hs1

theorem coeff_single_coordinateIncrement {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) (s : SeriesExpansion K) (τ : PowerSeriesHom k K s.σ)
    (hs : ∀ f, τ f = s.τ f) (j : Fin c.r ⊕ Fin c.c ⊕ Fin c.d) (d : s.σ) :
    coeff (Finsupp.single d 1) (Sum.elim (fun i => C ((c.e i : K)⁻¹) * s.τ (c.e i))
      (Sum.elim (fun i => s.τ (c.y i)) (fun i => s.τ (c.W i))) j) = coeff (Finsupp.single d 1) (substitution c τ j) := by
  classical
  rcases j with i | i | i
  · simp [substitution, hs, coeff_one]
  · simp [substitution, hs, coeff_C]
  · simp [substitution, hs, coeff_C]

theorem hasSubst_of_noConstantCoeff {σ' : Type} [Finite σ] {S : Set K} {g : σ → MvPowerSeries σ' K} (h : HasZeroConstantCoeffIn S g) :
    HasSubst g :=
  ⟨fun i => by rw [(h i).2]; exact IsNilpotent.zero, fun _ => Set.toFinite _⟩

theorem noConstantCoeff_subst (hA : PowerSeriesMapProperties k) {σ' σ'' : Type} [Fintype σ'] {R : Subalgebra k K}
    {g : σ → MvPowerSeries σ' K} {h : σ' → MvPowerSeries σ'' K} (hg : HasZeroConstantCoeffIn R g) (hh : HasZeroConstantCoeffIn R h) :
    HasZeroConstantCoeffIn R (fun j => subst h (g j)) := by
  intro j
  refine ⟨?_, ?_⟩
  · have := hA.coefIn_subst (S := (R : Set K)) hh (by rw [spanIn_self]; exact (hg j).1)
    rwa [spanIn_self] at this
  · exact constantCoeff_subst_eq_zero (hasSubst_of_noConstantCoeff hh) (fun i => (hh i).2) (hg j).2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive
