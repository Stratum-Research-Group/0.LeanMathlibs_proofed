import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.BoundarySubsets
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.TiltPointCoordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_zeroLocus_spec_iff {R : Type u} [CommRing R] (a : R) (y : Spec (CommRingCat.of R)) :
    y ∈ (Spec (CommRingCat.of R)).zeroLocus (U := ⊤) {(Scheme.ΓSpecIso (CommRingCat.of R)).inv a} ↔
      a ∈ (show PrimeSpectrum R from y).asIdeal := by
  rw [← Set.image_singleton, Spec_zeroLocus_eq_zeroLocus]
  exact (PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_maximal_of_valuation_lt_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (M : Ideal O) (hM : M.IsMaximal) (a : O) (ha : Vp.v a < 1) : a ∈ M := by
  by_contra h
  obtain ⟨y, z, hz, hsum⟩ := hM.exists_inv h
  have hv1 : Vp.v (y * a) < 1 :=
    lt_of_le_of_lt (by rw [map_mul]; exact mul_le_of_le_one_left' (Vp.le_one y)) ha
  have hvz : 1 ≤ Vp.v z := by
    by_contra hz1
    push Not at hz1
    have h1 : Vp.v (y * a + z) ≤ max (Vp.v (y * a)) (Vp.v z) := Vp.v.map_add _ _
    rw [hsum, map_one] at h1
    exact absurd h1 (not_le.2 (max_lt hv1 hz1))
  have hdvd : z ∣ 1 := Vp.dvd_of_le 1 z (by rw [map_one]; exact hvz)
  exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ hz (isUnit_of_dvd_one hdvd))

variable {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.exists_coord_valuation_lt_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) (hτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C τ) :
    ∃ l ∈ C.xs, Vp.v (τ (C.coord l)) < 1 := by
  by_contra h
  push Not at h
  have hx : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) = 1 := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
    rw [map_prod]
    apply Finset.prod_eq_one
    intro i _
    rw [map_pow]
    by_cases hi : i ∈ C.xs
    · rw [le_antisymm (Vp.le_one _) (h i hi), one_pow]
    · rw [C.α_zero i hi, pow_zero]
  exact absurd hτ.2 (by rw [hx]; exact lt_irrefl 1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.tiltPoint_coord_ne_zero (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) (hτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C τ) {l : Fin n}
    (hl : l ∈ C.xs) : τ (C.coord l) ≠ 0 := by
  intro h0
  apply hτ.1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  exact Finset.prod_eq_zero (Finset.mem_univ l)
    (by rw [h0]; exact zero_pow (Nat.one_le_iff_ne_zero.1 (C.α_pos l hl)))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.TiltPointCoordinates
