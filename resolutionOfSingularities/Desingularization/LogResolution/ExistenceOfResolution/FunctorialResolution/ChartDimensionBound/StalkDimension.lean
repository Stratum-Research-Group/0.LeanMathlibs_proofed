import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.JacobsonHeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.ColourSupports
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.StalkDimension
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.ringKrullDim_stalk_eq_height {R : Type u} [CommRing R] (x : PrimeSpectrum R) :
    ringKrullDim ((Spec.structureSheaf R).presheaf.stalk x) = (x.asIdeal.height : WithBot ℕ∞) :=
  IsLocalization.AtPrime.ringKrullDim_eq_height _ ((Spec.structureSheaf R).presheaf.stalk x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.chart_dimension_le_of_strict (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartDimensionBound.{u} p := by
  intro s X χ L γ hχ hoi ⟨x, hxZ, q, hq⟩
  subst hq
  have hqs : q ∈ (X.π.comap χ.c).support := by
    rw [Scheme.IdealSheafData.support_comap]; exact hxZ
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.mem_support_spec_iff, hχ.2.2.2.2.1] at hqs
  set mk := Ideal.Quotient.mk (Ideal.span {χ.C.equation p})
  let qq : PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p}) := q
  have hxa : mk (∏ i, χ.C.coord i ^ χ.C.α i) ∈ qq.asIdeal := hqs (Ideal.subset_span rfl)
  let Q : Ideal χ.S := qq.asIdeal.comap mk
  have hFQ : χ.C.equation p ∈ Q := by
    rw [Ideal.mem_comap]
    have : mk (χ.C.equation p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [this]; exact Ideal.zero_mem _
  have hpQ : ((p : ℕ) : χ.S) ∈ Q := by
    have e : ((p : ℕ) : χ.S) = χ.C.equation p + (∏ i, χ.C.coord i ^ χ.C.α i) * χ.C.g := by
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation]
    rw [Ideal.mem_comap, e, map_add, map_mul]
    exact Ideal.add_mem _ (Ideal.mem_comap.mp hFQ) (Ideal.mul_mem_right _ _ hxa)
  obtain ⟨m, hm, hQm, hmh⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.exists_maximal_le_height_map_quotient χ.C hχ.2.2.1 Q hpQ hFQ
  have hFm : Ideal.span {χ.C.equation p} ≤ m :=
    (Ideal.span_singleton_le_iff_mem _).2 (hQm hFQ)
  let q' : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) :=
    (⟨m.map mk, Ideal.isPrime_map_quotientMk_of_isPrime hFm⟩ : PrimeSpectrum _)
  have h1 := X.dim_le (χ.c.base q')
  have e := (asIso (χ.c.stalkMap q')).commRingCatIsoToRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv e] at h1
  have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.ringKrullDim_stalk_eq_height (show PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p}) from q')
  erw [h0] at h1
  have h2 : ((χ.n : ℕ∞) : WithBot ℕ∞) ≤ ((m.map mk).height : WithBot ℕ∞) := by exact_mod_cast hmh
  have h3 := h2.trans h1
  exact_mod_cast h3

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.StalkDimension
