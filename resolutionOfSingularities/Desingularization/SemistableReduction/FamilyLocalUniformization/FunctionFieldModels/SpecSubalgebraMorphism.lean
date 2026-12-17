import Desingularization.SemistableReduction.FamilyLocalUniformization.FunctionFieldModels.BirationalModel
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
namespace ModelsOfBirational

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)

theorem mem_stalkSubalgebra_iff {x : S} {z : K} : z ∈ M.stalkSubalgebra x ↔ ∃ a, Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField M x a = z := by
  rw [Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkSubalgebra_eq_stalkImage]; exact RingHom.mem_range

theorem stalkToField_mem_stalkSubalgebra (x : S) (a : S.presheaf.stalk x) : Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField M x a ∈ M.stalkSubalgebra x :=
  (Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.mem_stalkSubalgebra_iff M).mpr ⟨a, rfl⟩

noncomputable def stalkToSubalgebra (x : S) (L : Subalgebra k K) (h : M.stalkSubalgebra x ≤ L) : S.presheaf.stalk x →+* L :=
  (Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField M x).codRestrict L (fun a => h (Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.stalkToField_mem_stalkSubalgebra M x a))

theorem stalkToSubalgebra_apply_coe (x : S) (L : Subalgebra k K) (h : M.stalkSubalgebra x ≤ L) (a : S.presheaf.stalk x) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.stalkToSubalgebra M x L h a : K) = Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField M x a := rfl

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (L : Subalgebra k K) [IsLocalRing L]

instance instIsLocalRingCommRingCatOf : IsLocalRing (CommRingCat.of L) := inferInstanceAs (IsLocalRing L)

end
end ModelsOfBirational
end Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels
