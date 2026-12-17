import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NoetherianCenters
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.ZeroLocusComposition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.mem_zeroLocus_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (T : Γ(Z, ⊤)) (x : X)
    (hx : x ∈ X.zeroLocus (U := ⊤) {(f ≫ g).appTop T}) : g (f x) ∈ Z.zeroLocus (U := ⊤) {T} := by
  have h := Scheme.preimage_zeroLocus (f ≫ g) (U := ⊤) {T}
  have h2 : x ∈ (f ≫ g) ⁻¹' Z.zeroLocus (U := ⊤) {T} := by
    rw [h, Set.image_singleton]
    exact hx
  simpa [Scheme.Hom.comp_apply] using h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.ZeroLocusComposition
