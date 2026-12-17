import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.JetBasisChangeIdeal
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.KaehlerRank.JetWeights
import Desingularization.FunctorialResolution.KaehlerRank.PolynomialWeightSplitting
import Desingularization.FunctorialResolution.KaehlerRank.TorusFromJetWeights
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.SncCharts.TorusPoints
namespace Desingularization.FunctorialResolution.LaurentCharts.TorusActionOfWeights
universe u

section

open AlgebraicGeometry

def _root_.Desingularization.FunctorialResolution.LaurentCharts.HasTorusActionOfWeights : Prop :=
  ∀ (k : Type u) [Field k] (B : Type u) [CommRing B] [Algebra k B] (r : ℕ) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)) (q m : ℕ)
    [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) Q q m) (wt : Fin S.jetData.rank → Fin r →₀ ℕ),
    _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong Q (_root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule B r) → (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule B r 0 →
    (∀ a b x y, x ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule B r a → y ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule B r b → x * y ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule B r (a + b)) →
    S.groupoidIdeal = S.jetData.basisChangeIdeal k → (∀ i, S.jetElements i ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule B r (wt i)) →
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.ContainsDiagonalTorus k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) S.jetData.rank r (fun i D => (wt i D : ℤ)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.separablePart k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.groupoidIdeal)

section

private theorem torusAction_of_weightedSplitting : _root_.Desingularization.FunctorialResolution.LaurentCharts.HasTorusActionOfWeights.{u} := by
  intro k _ B _ _ r Q q m _ S wt hS h1 hmul hI hw
  have hJ := _root_.Desingularization.FunctorialResolution.GoodSetups.jetWeights_of_splits k B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) Q (_root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule B r) hS h1 hmul q m S.truncatedJetMap S.jetData S.jetElements wt S.isJetOf hw
  have hT := _root_.Desingularization.FunctorialResolution.GoodSetups.has_torus_of_jet_weights k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) S.jetData r wt hJ
  rw [hI]
  exact _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.torusPoints_lie_on_invariantHull k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) S.jetData.rank r _ _ hT

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.hasTorusAction_of_weights : _root_.Desingularization.FunctorialResolution.LaurentCharts.HasTorusActionOfWeights.{u} := torusAction_of_weightedSplitting

end

end Desingularization.FunctorialResolution.LaurentCharts.TorusActionOfWeights
