import Desingularization.LogResolution.FunctionFieldModels.IsoOnDenseModels
import Desingularization.LogResolution.LogChartAlgebra.LocalSubrings
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SchemeModels
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
namespace BlowupModel

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.LogResolution.SchemeModels.FunctionFieldModel S k K)

theorem mem_stalkImage_iff {x : S} {z : K} : z ∈ M.stalkImage x ↔ ∃ a, Desingularization.LogResolution.SchemeModels.VarietyCharts.stalkToField M x a = z := by
  rw [Desingularization.LogResolution.SchemeModels.VarietyCharts.stalkImage_eq_stalkRange]; exact RingHom.mem_range

theorem stalkToField_mem_stalkImage (x : S) (a : S.presheaf.stalk x) : Desingularization.LogResolution.SchemeModels.VarietyCharts.stalkToField M x a ∈ M.stalkImage x :=
  (Desingularization.LogResolution.SchemeModels.BlowupModel.mem_stalkImage_iff M).mpr ⟨a, rfl⟩

noncomputable def stalkToSubalgebra (x : S) (L : Subalgebra k K) (h : M.stalkImage x ≤ L) : S.presheaf.stalk x →+* L :=
  (Desingularization.LogResolution.SchemeModels.VarietyCharts.stalkToField M x).codRestrict L (fun a => h (Desingularization.LogResolution.SchemeModels.BlowupModel.stalkToField_mem_stalkImage M x a))

theorem coe_stalkToSubalgebra_apply (x : S) (L : Subalgebra k K) (h : M.stalkImage x ≤ L) (a : S.presheaf.stalk x) :
    (Desingularization.LogResolution.SchemeModels.BlowupModel.stalkToSubalgebra M x L h a : K) = Desingularization.LogResolution.SchemeModels.VarietyCharts.stalkToField M x a := rfl

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (L : Subalgebra k K) [IsLocalRing L]

instance instIsLocalRingCommRingCatOf : IsLocalRing (CommRingCat.of L) := inferInstanceAs (IsLocalRing L)

end
end BlowupModel
end Desingularization.LogResolution.SchemeModels
