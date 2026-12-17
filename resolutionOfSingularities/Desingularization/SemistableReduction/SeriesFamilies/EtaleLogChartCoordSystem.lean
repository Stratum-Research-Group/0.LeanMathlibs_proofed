import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.LowerDegreeSubst
import Desingularization.SemistableReduction.SeriesFamilies.NormalizationCoeffs
import Desingularization.SemistableReduction.SeriesFamilies.TaylorExpansionMonomialDivisor
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem forall_exists_isLogCoordSystem_and_iff_isLogTranslation (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hLogCoordSepTranscBasis : LogCharts.LogCoordSeparatingTranscendenceBasis k) (hMonDivisorUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) :
    ∀ {K : Type u} [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (y : Subalgebra k K) (c : Desingularization.LogRegularModels.LogCoordinates y (π y)), IsPoint y → π y ⊆ y →
    (∃ f ∈ π y, f ≠ 0) → (∃ τ₀, IsLogCoordSystem π y (logChartCoords c.e c.y c.W) (logChartFlags c.r c.c c.d) τ₀) ∧
    ∀ τ₀ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsDeformation τ₀ → (IsLogTranslation c 1 τ₀ ↔ IsLogCoordSystem π y (logChartCoords c.e c.y c.W) (logChartFlags c.r c.c c.d) τ₀) := by
  intro K _ _ π y c hy hπ _
  exact exists_isLogCoordSystem_and_iff_isLogTranslation hTP hLogCoordSepTranscBasis hMonDivisorUnitTimesMonomial π y c hy hπ

theorem exists_preservesCoeffs_isLogCoordSystem_of_isEtaleLogChart (hLogChartTaylorExistsUnique : LogCharts.LogChartTaylorExistsUnique k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hMonDivisorUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k)
    (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ) Q
    (y : Fin c → K) (W : Fin d → K) a₀, LogCharts.IsEtaleLogChart π A e Q y W a₀ →
    ∃ τ₀ : SeriesAlgHom k K (Fin r ⊕ Fin c ⊕ Fin d), PreservesCoeffs τ₀ A ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, π R ⊆ R → IsLogCoordSystem π R (logChartCoords e y W) (logChartFlags r c d) τ₀ := by
  intro K _ _ π A r c d e Q y W a₀ hL
  exact exists_preservesCoeffs_isLogCoordSystem_of_taylor_monomialDivisor hLogChartTaylorExistsUnique hCG hTP hMonDivisorUnitTimesMonomial hB hK π A e Q y W a₀ hL

theorem forall_hasCoeffsIn_of_mem_spec_normalize (hK : CoeffPreservationProperties k) (hB : SubalgebraSpectrumProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : SeriesAlgHom k K σ) (A R z : Subalgebra k K), IsDeformation τ →
    IsPoint z → SpansFractionField A → (∀ f ∈ A, HasCoeffsIn z (τ f)) → R ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization A) → R ≤ z →
    ∀ f ∈ R, HasCoeffsIn z (τ f) := by
  intro K _ _ σ _ τ A R z hτ hz hA hAz hR hRz
  exact hasCoeffsIn_of_mem_spec_normalize hK hB τ A R z hτ hz hA hAz hR hRz

theorem forall_coeff_subst_mem_spanIn_lowerDegree :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra k K} (c : σ → MvPowerSeries σ' K)
    (F : MvPowerSeries σ K), HasZeroConstantCoeffIn R c → ∀ d', coeff d' (subst c F) ∈
      Desingularization.LogRegularModels.spanIn R {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧ g = coeff d F} := by
  intro K _ _ σ σ' _ R c F hc d'
  exact coeff_subst_mem_spanIn_lowerDegree c F hc d'

end Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems
