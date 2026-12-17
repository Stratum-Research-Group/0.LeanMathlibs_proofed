import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SubstitutionCoeffs
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalizationCoeffs
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogChartCoordinates
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem forall_exists_isLogCoordinateSystem_and_isLogTaylorTranslation_iff (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hLogCoordIsPBasis : LogCharts.LogCoordIsPBasis k) (hMonomialDivisor : LogCharts.MonomialDivisorEqUnitMulMonomial k) :
    ∀ {K : Type u} [Field K] [Algebra k K] (π : IdealSheaf k K) (y : Subalgebra k K) (c : LogCoordinates y (π y)), IsPoint y → π y ⊆ y →
    (∃ f ∈ π y, f ≠ 0) → (∃ τ₀, IsLogCoordinateSystem π y (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) τ₀) ∧
    ∀ τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsConstantCoeffSection τ₀ → (IsLogTaylorTranslation c 1 τ₀ ↔ IsLogCoordinateSystem π y (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) τ₀) := by
  intro K _ _ π y c hy hπ _
  exact exists_isLogCoordinateSystem_and_isLogTaylorTranslation_iff hTP hLogCoordIsPBasis hMonomialDivisor π y c hy hπ

theorem exists_preserves_isLogCoordinateSystem_of_isLogChart (hLogChartTaylorMapExistsUnique : LogCharts.LogChartTaylorMapExistsUnique k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hMonomialDivisor : LogCharts.MonomialDivisorEqUnitMulMonomial k)
    (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] (π : IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ) Q
    (y : Fin c → K) (W : Fin d → K) a₀, LogCharts.IsLogChart π A e Q y W a₀ →
    ∃ τ₀ : PowerSeriesHom k K (Fin r ⊕ Fin c ⊕ Fin d), Preserves τ₀ A ∧ ∀ R ∈ spec A, π R ⊆ R → IsLogCoordinateSystem π R (logCoords e y W) (logCoordFlags r c d) τ₀ := by
  intro K _ _ π A r c d e Q y W a₀ hL
  exact exists_preserves_isLogCoordinateSystem_logCoords_of_isLogChart hLogChartTaylorMapExistsUnique hCG hTP hMonomialDivisor hB hK π A e Q y W a₀ hL

theorem forall_hasCoeffsIn_of_mem_spec_normalization (hK : PreservationProperties k) (hB : SubalgebraSpecProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) (A R z : Subalgebra k K), IsConstantCoeffSection τ →
    IsPoint z → IsFractionSubalgebra A → (∀ f ∈ A, HasCoeffsIn z (τ f)) → R ∈ spec (GlobalPresentations.normalization A) → R ≤ z →
    ∀ f ∈ R, HasCoeffsIn z (τ f) := by
  intro K _ _ σ _ τ A R z hτ hz hA hAz hR hRz
  exact hasCoeffsIn_of_mem_spec_normalization hK hB τ A R z hτ hz hA hAz hR hRz

theorem forall_coeff_subst_mem_spanIn_coeff_degree_le :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra k K} (c : σ → MvPowerSeries σ' K)
    (F : MvPowerSeries σ K), HasZeroConstantCoeffIn R c → ∀ d', coeff d' (subst c F) ∈
      spanIn R {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧ g = coeff d F} := by
  intro K _ _ σ σ' _ R c F hc d'
  exact coeff_subst_mem_spanIn_coeff_degree_le c F hc d'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
