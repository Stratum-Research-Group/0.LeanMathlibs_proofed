import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.UnitPartLogTranslation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace UnitParts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hx

theorem le_localization (A : Subalgebra k K) (p : Ideal A) : A ≤ Desingularization.LogRegularModels.localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem pi_subset_of_mem {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {R : Subalgebra k K} (hR : R ∈ F.X) : F.π R ⊆ R := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hAX : Desingularization.LogRegularModels.spec A ⊆ F.X := by rw [hX]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogRegularModels.spec A) hA
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A (hs A hA) hAX
  rw [hS R hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  exact spanIn_subset fun x hx => le_localization A p (hSA hx)

theorem pull_pi_subset {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (R : Subalgebra k K) : Desingularization.LogRegularModels.pullback F.X F.π R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (pi_subset_of_mem F hR₀ hf)

end UnitParts

theorem valuationLeOfGaussNormTaylorCoeffLe (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hPt : Desingularization.SemistableReduction.BirationalAlgebra.SeminormPointProperties k)
    (hMod : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties k) (hTP : ExistsUniqueTaylorMapAtPoint k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hTaylorPreservesMonomialDivisor : TaylorPreservesMonomialDivisor k) (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k)
    (hDeformationExtension : Desingularization.SemistableReduction.BallFamilies.DeformationExtensionProperties k) (hGs : Desingularization.SemistableReduction.BallFamilies.GaussNormProperties k) : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.ValuationLeOfGaussNormTaylorCoeffLe k := by
  intro K _ _ j F W R A B hW hR hA hM w _ hwR t ht hS
  have hRpt : IsPoint R := by
    obtain ⟨s, -, -, hs, hWs⟩ := (hMod.var hW).1.1
    rw [hWs] at hR
    simp only [Set.mem_iUnion] at hR
    obtain ⟨A', hA', hRA⟩ := hR
    exact ⟨A', hs A' hA', hRA⟩
  exact UnitParts.v_le_of_gaussNormTaylorCoeffLe hTP hMonoidMonomialsAreMonomial hTaylorPreservesMonomialDivisor hSA hGs _ R hRpt (UnitParts.pull_pi_subset F R) A B hA hM w hwR t ht hS

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
