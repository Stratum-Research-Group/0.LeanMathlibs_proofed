import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.TorusPointEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
open AddMonoidAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def maximalIdeal (V : PerfectCompleteValuation p O) : Ideal O where
  carrier := {x | V.v x < 1}
  add_mem' {x y} hx hy := lt_of_le_of_lt (V.v.map_add x y) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show V.v (c * x) < 1
    rw [V.v.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (V.le_one c)) hx

theorem isUnit_of_not_mem_maximalIdeal (V : PerfectCompleteValuation p O) {x : O} (hx : x ∉ maximalIdeal V) : IsUnit x := by
  have h1 : V.v x = 1 := le_antisymm (V.le_one x) (not_lt.mp hx)
  exact isUnit_of_dvd_one (V.dvd_of_le 1 x (by rw [h1, V.v.map_one]))

instance instIsMaximalMaximalIdeal (V : PerfectCompleteValuation p O) : (maximalIdeal V).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hle hx hxJ => ?_⟩
  · have : V.v 1 < 1 := h
    rw [V.v.map_one] at this
    exact lt_irrefl _ this
  · obtain ⟨u, rfl⟩ := isUnit_of_not_mem_maximalIdeal V hx
    have := J.mul_mem_left (↑u⁻¹ : O) hxJ
    rwa [Units.inv_mul] at this

abbrev residueField (V : PerfectCompleteValuation p O) := O ⧸ maximalIdeal V

noncomputable instance instFieldResidueField (V : PerfectCompleteValuation p O) : Field (residueField V) := Ideal.Quotient.field _

theorem mem_span_X_of_coeff_eq_zero {σ R : Type*} [CommRing R] [DecidableEq σ] (s : Finset σ) (φ : MvPowerSeries σ R)
    (h : ∀ m : σ →₀ ℕ, (∀ i ∈ s, m i = 0) → MvPowerSeries.coeff m φ = 0) :
    φ ∈ Ideal.span (MvPowerSeries.X '' (s : Set σ)) := by
  induction s using Finset.induction_on generalizing φ with
  | empty =>
    have : φ = 0 := by
      ext m
      simpa using h m (by simp)
    rw [this]
    exact Ideal.zero_mem _
  | insert a s ha ih =>
    classical
    let φ₂ : MvPowerSeries σ R := fun m => if m a = 0 then MvPowerSeries.coeff m φ else 0
    have h2 : φ₂ ∈ Ideal.span (MvPowerSeries.X '' (s : Set σ)) := by
      refine ih φ₂ fun m hm => ?_
      show (if m a = 0 then MvPowerSeries.coeff m φ else 0) = 0
      split_ifs with hma
      · refine h m fun i hi => ?_
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hma
        · exact hm i hi
      · rfl
    have h1 : MvPowerSeries.X a ∣ φ - φ₂ := by
      rw [MvPowerSeries.X_dvd_iff]
      intro m hm
      rw [map_sub]
      show MvPowerSeries.coeff m φ - (if m a = 0 then MvPowerSeries.coeff m φ else 0) = 0
      rw [if_pos hm, sub_self]
    obtain ⟨r, hr⟩ := h1
    have : φ = MvPowerSeries.X a * r + φ₂ := by rw [← hr]; ring
    rw [this]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, by simp, rfl⟩))
      (Ideal.span_mono (Set.image_mono (by simp)) h2)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin
