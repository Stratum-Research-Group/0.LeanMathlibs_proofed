import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.JacobianDetLowerBound
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization MvPowerSeries
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem hasSubst_of_constantCoeff_eq_zero {R : Type*} [CommRing R] {n n' : ℕ} (Θ : Fin n → MvPowerSeries (Fin n') R)
    (hΘ : ∀ k, constantCoeff (Θ k) = 0) : HasSubst Θ :=
  ⟨fun s => by rw [hΘ s]; exact IsNilpotent.zero, fun _ => Set.toFinite _⟩

theorem untiltNorm_eq_one_of_isUnit (V : PerfectCompleteValuation p O) {ξ x : WittVector p O} (hξ : IsDistinguished V ξ) (hx : IsUnit x) :
    untiltNorm V ξ x = 1 := by
  obtain ⟨N1, Nmul, -, Nle, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have hle : ∀ z : WittVector p O, untiltNorm V ξ z ≤ 1 := fun z => by
    have hz : z ∈ Ideal.span ({WittVector.teichmuller p 1, ξ} : Set (WittVector p O)) := by
      rw [map_one (WittVector.teichmuller p)]
      simpa using Ideal.mul_mem_left _ z
        (Ideal.subset_span (Set.mem_insert (1 : WittVector p O) {ξ}))
    have h := (Nle z 1).2 hz
    rwa [map_one] at h
  have h1 : untiltNorm V ξ x * untiltNorm V ξ y = 1 := by
    rw [← Nmul, hy, ← map_one (WittVector.teichmuller p), N1, map_one]
  have hx1 := hle x
  have hy1 := hle y
  by_contra hne
  have hlt : untiltNorm V ξ x < 1 := lt_of_le_of_ne hx1 hne
  have hprod : untiltNorm V ξ x * untiltNorm V ξ y < 1 := by
    calc untiltNorm V ξ x * untiltNorm V ξ y ≤ untiltNorm V ξ x * 1 := mul_le_mul_of_nonneg_left hy1 zero_le
      _ < 1 := by rw [mul_one]; exact hlt
  rw [h1] at hprod
  exact lt_irrefl _ hprod

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.JacobianDetLowerBound
