import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentMonomialScaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogCoordinateSystems
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem monoidTermAlgebra_le_adjoin_logCoords {r c d : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) :
    LogCharts.monoidTermAlgebra (vk := vk) e Q y W ≤
      (IntermediateField.adjoin k (Set.range (logCoords e y W))).toSubalgebra.restrictScalars vk.integer := by
  refine Algebra.adjoin_le ?_
  rintro f ((⟨q, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · show algebraMap k K q.1 * LogCharts.laurentMonomial e q.2 ∈ IntermediateField.adjoin k (Set.range (logCoords e y W))
    rw [laurentMonomial_eq_prod]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (prod_mem (fun i _ => zpow_mem (IntermediateField.subset_adjoin k (Set.range (logCoords e y W))
        (Set.mem_range_self (f := logCoords e y W) (Sum.inl i))) _))
  · exact IntermediateField.subset_adjoin k (Set.range (logCoords e y W))
      (Set.mem_range_self (f := logCoords e y W) (Sum.inr (Sum.inl i)))
  · exact IntermediateField.subset_adjoin k (Set.range (logCoords e y W))
      (Set.mem_range_self (f := logCoords e y W) (Sum.inr (Sum.inr i)))

theorem isSeparablyGenerated_logCoords_of_isEtaleInclusion (hB : SpecLocalizationProperties vk) {r c d : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K)
    (W : Fin d → K) (A : Subalgebra vk.integer K) (hA : GlobalPrincipalization.IsAffineChart A) (h : LogCharts.monoidTermAlgebra (vk := vk) e Q y W ≤ A)
    (het : LogCharts.IsEtaleInclusion (LogCharts.monoidTermAlgebra e Q y W) A h) : IsSeparablyGenerated vk (logCoords e y W) := by
  set P := LogCharts.monoidTermAlgebra (vk := vk) e Q y W
  set F := IntermediateField.adjoin k (Set.range (logCoords e y W))
  have hPF : ∀ x : P, (x : K) ∈ F := fun x => monoidTermAlgebra_le_adjoin_logCoords e Q y W x.2
  letI : Algebra P A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : Algebra.Etale P A := het
  obtain ⟨-, hIF, -, hFT⟩ := hB.chart hA
  haveI := hIF
  haveI := hFT
  haveI : Algebra.FormallyUnramified A K :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors A)
  haveI : IsScalarTower P A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyUnramified P K := Algebra.FormallyUnramified.comp P A K
  letI : Algebra P F := (RingHom.codRestrict (P.val : P →+* K) F hPF).toAlgebra
  haveI : IsScalarTower P F K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyUnramified F K := Algebra.FormallyUnramified.of_restrictScalars P F K
  haveI : Algebra.EssFiniteType A K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  haveI : Algebra.EssFiniteType vk.integer K := Algebra.EssFiniteType.comp vk.integer A K
  haveI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.of_comp vk.integer k K
  haveI : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp k F K
  have hs := Algebra.FormallyUnramified.isSeparable F K
  exact fun f => hs.isSeparable' f

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogCoordinateSystems
