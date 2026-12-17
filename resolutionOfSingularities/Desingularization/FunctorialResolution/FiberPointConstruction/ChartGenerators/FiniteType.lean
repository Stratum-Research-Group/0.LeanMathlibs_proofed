import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.WeightedCentres
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.FiniteType
universe u

section

open AlgebraicGeometry
open scoped Pointwise

noncomputable section

attribute [local instance] _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra

section

variable {k : Type u} [Field k] {s : ℕ}

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.finiteType_sections (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] : Algebra.FiniteType k Γ(W.variety.X, ⊤) := by
  have h : (W.variety.s.appTop.hom).FiniteType := HasRingHomProperty.appTop @LocallyOfFiniteType W.variety.s W.variety.lft
  have h2 : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).FiniteType :=
    RingHom.FiniteType.of_surjective _ (fun x => ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom x, by simp⟩)
  exact RingHom.finiteType_algebraMap.mp (h.comp h2)

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.FiniteType
