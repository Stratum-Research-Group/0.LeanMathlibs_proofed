import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorGaussNorm
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace UnitParts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hx

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem boundaryIdeal_subset {j : ℕ} (F : TorusVarietyWithBoundary k K j) {R : Subalgebra k K} (hR : R ∈ F.X) : F.π R ⊆ R := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hAX : spec A ⊆ F.X := by
    rw [hX]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A (hs A hA) hAX
  rw [hS R hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  exact spanIn_subset fun x hx => le_localizationAt A p (hSA hx)

theorem pullback_boundaryIdeal_subset {j : ℕ} (F : TorusVarietyWithBoundary k K j) (R : Subalgebra k K) : pullback F.X F.π R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (boundaryIdeal_subset F hR₀ hf)

end UnitParts

theorem taylorCoeffValueLe_of_taylorMapExistsUniqueAtPoint (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hPt : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties k)
    (hMod : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties k) (hTP : TaylorMapExistsUniqueAtPoint k) (hMonomialsMemMono : MonomialsMemMono k) (hTaylorMapPreservesMonomialDivisors : TaylorMapPreservesMonomialDivisors k) (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k)
    (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) (hGs : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNormProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.TaylorCoeffValueLe k := by
  intro K _ _ j F W R A B hW hR hA hM w _ hwR t ht hS
  have hRpt : IsPoint R := by
    obtain ⟨s, -, -, hs, hWs⟩ := (hMod.var hW).1.1
    rw [hWs] at hR
    simp only [Set.mem_iUnion] at hR
    obtain ⟨A', hA', hRA⟩ := hR
    exact ⟨A', hs A' hA', hRA⟩
  exact UnitParts.toFun_le_of_taylorGaussNormLe hTP hMonomialsMemMono hTaylorMapPreservesMonomialDivisors hSA hGs _ R hRpt (UnitParts.pullback_boundaryIdeal_subset F R) A B hA hM w hwR t ht hS

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
