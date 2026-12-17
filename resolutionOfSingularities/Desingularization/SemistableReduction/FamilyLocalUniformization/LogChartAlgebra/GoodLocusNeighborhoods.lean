import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.SemistableReduction.LogChartAlgebra.UnitMonomialsAndSaturation
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.GoodLocus
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts
universe u

theorem exists_away_nbhd_subset_good {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hGC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k)
    (hCG : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartPointHasLogCoord k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {A R : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A)
    (hS : ∃ S : Set K, S.Finite ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn A π S) (hR : R ∈ Desingularization.LogRegularModels.spec A) (hg : Desingularization.LogRegularModels.IsLogRegular π R) :
    ∃ s ∈ A, Desingularization.LogRegularModels.IsUnitIn R s ∧ Desingularization.LogRegularModels.IsAffineChart (Desingularization.SemistableReduction.BirationalAlgebra.away A s) ∧ R ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A s) ∧
      ∀ R0 ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A s), R0 ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.IsLogRegular π R0 := by
  obtain ⟨C⟩ := hg
  obtain ⟨s, hs, hu, a₀, hL⟩ := hGC K π A R hA hR hS C
  have hs0 : s ≠ 0 := hu.2.1
  obtain ⟨hc, hsp⟩ := hB.away_chart hA hs hs0
  refine ⟨s, hs, hu, hc, ?_, fun R0 h0 => ⟨?_, ?_⟩⟩
  · rw [hsp]
    exact ⟨hR, hu⟩
  · rw [hsp] at h0
    exact h0.1
  · obtain ⟨C', -⟩ := hCG K π _ _ _ _ _ _ _ _ _ hL R0 h0
    exact ⟨C'⟩

theorem isOpenIn_good_locus {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hGC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k)
    (hCG : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartPointHasLogCoord k) (hMo : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W : Desingularization.LogRegularModels.Model k K} (hW : F.IsNormalizedBlowupModel W) :
    Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R} W := by
  obtain ⟨-, hInv, -, ⟨hI, -, -⟩, -⟩ := hMo.var hW
  refine ⟨fun R h => h.1, fun R hR => ?_⟩
  obtain ⟨A, hA, -, hRA, hAW⟩ := hInv R hR.1
  obtain ⟨S, hSf, hSA, -, hSp⟩ := hI A hA hAW
  obtain ⟨s, -, -, hc, hRs, hall⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.GoodLocus.exists_away_nbhd_subset_good hB hGC hCG hA ⟨S, hSf, hSA, hSp⟩ hRA hR.2
  exact ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A s, hc, hRs, fun R0 h0 => ⟨hAW (hall R0 h0).1, (hall R0 h0).2⟩⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.GoodLocus
