import Desingularization.SemistableReduction.SeriesFamilies.LaurentMonomial
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem monomialSubalgebra_le_adjoin_logChartCoords {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    LogCharts.monomialSubalgebra (k := k) e Q y W ≤ (IntermediateField.adjoin k (Set.range (logChartCoords e y W))).toSubalgebra := by
  refine Algebra.adjoin_le ?_
  rintro f ((⟨a, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · rw [SetLike.mem_coe, IntermediateField.mem_toSubalgebra, laurentMonomial_eq_prod]
    exact prod_mem (fun i _ => zpow_mem (IntermediateField.subset_adjoin k (Set.range (logChartCoords e y W))
      (Set.mem_range_self (f := logChartCoords e y W) (Sum.inl i))) _)
  · exact IntermediateField.subset_adjoin k (Set.range (logChartCoords e y W))
      (Set.mem_range_self (f := logChartCoords e y W) (Sum.inr (Sum.inl i)))
  · exact IntermediateField.subset_adjoin k (Set.range (logChartCoords e y W))
      (Set.mem_range_self (f := logChartCoords e y W) (Sum.inr (Sum.inr i)))

theorem isSeparablyGenerated_logChartCoords_of_isEtaleInclusion (hB : SubalgebraSpectrumProperties k) {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
    (W : Fin d → K) (A : Subalgebra k K) (hA : Desingularization.LogRegularModels.IsAffineChart A) (h : LogCharts.monomialSubalgebra e Q y W ≤ A)
    (het : LogCharts.IsEtaleInclusion (LogCharts.monomialSubalgebra e Q y W) A h) : IsSeparablyGenerated k (logChartCoords e y W) := by
  set P := LogCharts.monomialSubalgebra (k := k) e Q y W
  set F := IntermediateField.adjoin k (Set.range (logChartCoords e y W))
  have hPF : P ≤ F.toSubalgebra := monomialSubalgebra_le_adjoin_logChartCoords e Q y W
  letI : Algebra P A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : Algebra.Etale P A := het
  obtain ⟨-, hIF, -, hFT⟩ := hB.chart hA
  haveI := hIF
  haveI := hFT
  haveI : Algebra.FormallyUnramified A K :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors A)
  haveI : IsScalarTower P A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyUnramified P K := Algebra.FormallyUnramified.comp P A K
  letI : Algebra P F := (Subalgebra.inclusion hPF).toRingHom.toAlgebra
  haveI : IsScalarTower P F K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyUnramified F K := Algebra.FormallyUnramified.of_restrictScalars P F K
  haveI : Algebra.EssFiniteType A K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  haveI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A K
  haveI : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp k F K
  have hs := Algebra.FormallyUnramified.isSeparable F K
  exact fun f => hs.isSeparable' f

end Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems
