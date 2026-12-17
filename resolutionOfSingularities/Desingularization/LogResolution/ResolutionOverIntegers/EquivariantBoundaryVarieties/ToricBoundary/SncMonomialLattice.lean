import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DvrBoundaryComponent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncOfOrthantMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.PrincipalMaximalIdealStrata
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SubalgebraRestriction
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
namespace MonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

lemma exists_isUnitIn_div_monomial {π : IdealSheaf k K} {A' : Subalgebra k K} {r : ℕ}
    {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} (hL : IsToricChart π A' e Q) {ξ : Subalgebra k K} (hξA' : ξ ∈ spec A') {m : K}
    (hm : m ∈ boundaryMonoid π ξ) : ∃ a ∈ Q, IsUnitIn ξ (m / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a) := by
  obtain ⟨Cξ, φ, hCQ, hφU⟩ := (hL.2.2.2 ξ hξA')
  obtain ⟨b', hb', hmb⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.exists_isUnitIn_div_monomial Cξ hm
  rw [hCQ] at hb'
  obtain ⟨b, hb, rfl⟩ := AddSubmonoid.mem_map.mp hb'
  exact ⟨b, hb, isUnitIn_div_of_isUnitIn_div_common (monomial_ne_zero Cξ.e (φ b)) (monomial_ne_zero e b) hmb (hφU b)⟩

lemma addMonoidHom_apply_eq_sum_single {r : ℕ} {ι : Type*} (L : (Fin r → ℤ) →+ (ι → ℤ)) (b : Fin r → ℤ) (ξ : ι) :
    L b ξ = ∑ j, b j * L (Pi.single j 1) ξ := by
  have hb : b = ∑ j, b j • (Pi.single j (1 : ℤ) : Fin r → ℤ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hb]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, Pi.smul_apply, smul_eq_mul]
end

end MonomialCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
