import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentClasses
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.FromEquationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.PurityAndTransverseElements
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.TransverseGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FromPureGeneration
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.hasTransverseGenerators_of_hasTransverseElements (hEnd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IndependentElementsGenerateLocally.{u}) {V : Scheme.{u}} [IsLocallyNoetherian V] {ι : Type} {B : ι → Set V}
    {π I : V.IdealSheafData} {c : ℕ} {x : V} (hxI : x ∈ (I.support : Set V)) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt V B π x) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.HasTransverseElements V B I c x)
    (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IsPureOfHeight V I c) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.HasTransverseGenerators V B I x := by
  obtain ⟨hreg, m, z, hz, hdim, ⟨σ, hσ, hcol⟩, -, -⟩ := hG
  obtain ⟨W, hx, e, hmem, hli⟩ := hD
  have hli0 := hli m z σ ⟨hz, hdim, hσ, hcol⟩
  have hlie : LinearIndependent (ResidueField (V.presheaf.stalk x))
      (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (V.presheaf.germ W.1 x hx (e i))) := hli0.comp Sum.inr Sum.inr_injective
  obtain ⟨W', hx', e', hI', hg'⟩ := hEnd V I c x W hx e hxI (hP W) hreg hmem hlie
  have hfun : (fun i => V.presheaf.germ W'.1 x hx' (e' i)) = fun i => V.presheaf.germ W.1 x hx (e i) :=
    funext hg'
  refine ⟨c, W', e', hx', hI', fun m z σ hc => ?_⟩
  rw [hfun]
  exact hli m z σ hc

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.equation_data_of_independent_pure_generation (p : ℕ) [Fact p.Prime] (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.HasTransverseElementsAlongCenters.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IsPureAlongCenters.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IndependentElementsGenerateLocally.{u}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.HasTransverseGeneratorsAlongCenters.{u} p := fun Tr κ Er U hH x hI hπ =>
  have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.windowData_noetherian (U.T2.level κ.L').2).1
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.hasTransverseGenerators_of_hasTransverseElements hE hI (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.isGoodAt_of_mem_support _ x hπ) (hD Tr κ Er U hH x hI hπ) (hP Tr κ Er U hH)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.local_standard_form_of_independent_pure_generation (p : ℕ) [Fact p.Prime] (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.HasTransverseElementsAlongCenters.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IsPureAlongCenters.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IndependentElementsGenerateLocally.{u}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.AdaptedRegularParametersAtBoundary.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.local_standard_form_of_equation_data p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.equation_data_of_independent_pure_generation p hD hP hE)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FromPureGeneration
