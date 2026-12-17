import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogTaylorTranslationUnits
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

noncomputable def coordinates {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) : Fin c.r ⊕ Fin c.c ⊕ Fin c.d → K :=
  Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)

def isMonomialCoordinate {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) : Fin c.r ⊕ Fin c.c ⊕ Fin c.d → Bool :=
  Sum.elim (fun _ => true) (fun _ => false)

noncomputable def substitution {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) (τ : PowerSeriesHom k K σ) :
    Fin c.r ⊕ Fin c.c ⊕ Fin c.d → MvPowerSeries σ K :=
  Sum.elim (fun i => C ((c.e i : K)⁻¹) * τ (c.e i) - 1)
    (Sum.elim (fun i => τ (c.y i) - C (c.y i)) (fun i => τ (c.W i) - C (c.W i)))

theorem y_mem {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) (i : Fin c.c) : c.y i ∈ R := by
  have h : c.y i ∈ nonUnitsIn R := by
    rw [c.maxl]
    exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  exact h.1

theorem residueBasisLift_mem {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) (i : Fin c.d) : c.W i ∈ R :=
  c.res.1 i

theorem coordinates_separablyGenerate (hSep : LogCoordIsPBasis k) {π : IdealSheaf k K} {R : Subalgebra k K} (hPt : IsPoint R) (c : LogCoordinates R (π R)) :
    GeneratesOverPthPowers k (Sum.elim (coordinates c) (fun e : Empty => e.elim)) := by
  have h := (hSep K π R hPt c).2
  have hr : Set.range (Sum.elim (coordinates c) (fun e : Empty => e.elim)) = Set.range (coordinates c) := by
    rw [Set.Sum.elim_range, Set.range_eq_empty (fun e : Empty => e.elim), Set.union_empty]
  refine ⟨c.dim.1, fun _ _ => Algebra.mem_top, fun f _ => ?_⟩
  rw [hr]
  obtain ⟨a, ha, -⟩ := h f
  rw [ha]
  refine sum_mem fun I _ => ?_
  refine mul_mem (prod_mem fun i _ => ?_) ?_
  · apply pow_mem
    apply Subring.subset_closure
    exact Or.inr ⟨i, rfl⟩
  · apply Subring.subset_closure
    exact Or.inl ⟨a I, Algebra.mem_top, rfl⟩

theorem shiftsCoordinates_of_isLogTaylor {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR)
    (τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hT : IsLogTaylorTranslation c 1 τ₀) : Translates τ₀ (coordinates c) (isMonomialCoordinate c) X 1 := by
  rintro (i | i | i)
  · simpa [coordinates, isMonomialCoordinate] using hT.1 i
  · simpa [coordinates, isMonomialCoordinate] using hT.2.1 i
  · simpa [coordinates, isMonomialCoordinate] using hT.2.2 i

theorem noConstantCoeff_coordinateIncrement (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (hMonomialsMemMono : MonomialsMemMono k) {π : IdealSheaf k K} {R : Subalgebra k K}
    (c : LogCoordinates R (π R)) (τ : PowerSeriesHom k K σ) (hPt : IsPoint R) (hπR : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0)
    (hm : IsConstantCoeffSection τ) (hk : Preserves τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (radicalIn R (π R)) (τ f)) : HasZeroConstantCoeffIn R (substitution c τ) := by
  rintro (i | i | i)
  · obtain ⟨U, ⟨hU1, -, hU3⟩, hU⟩ := baseUnits_mem_scaledUnitSubgroup hA hK hMonomialsMemMono c τ hPt hπR hne hm hk hπ i
    have he : C ((c.e i : K)⁻¹) * τ (c.e i) = (U : MvPowerSeries σ K) := by
      rw [hU, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Units.ne_zero _), map_one, one_mul]
    simp only [substitution, Sum.elim_inl]
    rw [he]
    exact ⟨hasCoeffsIn_sub R hU1 (hasCoeffsIn_one R), by simp [hU3]⟩
  · simp only [substitution, Sum.elim_inr, Sum.elim_inl]
    exact ⟨hasCoeffsIn_sub R (hk _ (y_mem c i)) (hasCoeffsIn_C R (y_mem c i)), by simp [hm (c.y i)]⟩
  · simp only [substitution, Sum.elim_inr]
    exact ⟨hasCoeffsIn_sub R (hk _ (residueBasisLift_mem c i)) (hasCoeffsIn_C R (residueBasisLift_mem c i)), by simp [hm (c.W i)]⟩

theorem apply_coordinates_eq {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) (τ : PowerSeriesHom k K σ) (i) :
    τ (coordinates c i) = if isMonomialCoordinate c i then C (coordinates c i) * (1 + C 1 * substitution c τ i) else C (coordinates c i) + C 1 * substitution c τ i := by
  rcases i with i | i | i
  · simp only [coordinates, isMonomialCoordinate, substitution, Sum.elim_inl, if_true, map_one, one_mul, add_sub_cancel]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (Units.ne_zero _), map_one, one_mul]
  · simp [coordinates, isMonomialCoordinate, substitution]
  · simp [coordinates, isMonomialCoordinate, substitution]

theorem apply_eq_subst_coordinateIncrement (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) (hK : PreservationProperties k) (hMonomialsMemMono : MonomialsMemMono k) (hSep : LogCoordIsPBasis k)
    {π : IdealSheaf k K} {R : Subalgebra k K} (c : LogCoordinates R (π R)) (τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d))
    (hm₀ : IsConstantCoeffSection τ₀) (hT : IsLogTaylorTranslation c 1 τ₀) (τ : PowerSeriesHom k K σ) (hPt : IsPoint R) (hπR : π R ⊆ R)
    (hne : ∃ f ∈ π R, f ≠ 0) (hm : IsConstantCoeffSection τ) (hk : Preserves τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (radicalIn R (π R)) (τ f)) :
    ∀ f, τ f = subst (substitution c τ) (τ₀ f) :=
  hB.fac τ₀ τ (coordinates c) (isMonomialCoordinate c) (fun e : Empty => e.elim) 1 (substitution c τ) hm₀ hm (coordinates_separablyGenerate hSep hPt c)
    (shiftsCoordinates_of_isLogTaylor c τ₀ hT) (fun b => b.elim) (fun i => (noConstantCoeff_coordinateIncrement hA hK hMonomialsMemMono c τ hPt hπR hne hm hk hπ i).2)
    (apply_coordinates_eq c τ)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive
