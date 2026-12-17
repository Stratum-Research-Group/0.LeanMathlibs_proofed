import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.NodeRingHeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.StalkDimensions
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.algebraicFieldStep_residueField_spec (R : CommRingCat.{u}) (y : Spec R) [y.asIdeal.IsPrime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep y.asIdeal.ResidueField ((Spec R).residueField y) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep.of_surjective ((Scheme.Spec.residueFieldIso R y).inv.hom : y.asIdeal.ResidueField →+* _)
    (ConcreteCategory.bijective_of_isIso (Scheme.Spec.residueFieldIso R y).inv).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.krullDim_stalk_spec_eq_height (R : CommRingCat.{u}) (y : Spec R) [y.asIdeal.IsPrime] :
    ringKrullDim ((Spec R).presheaf.stalk y) = y.asIdeal.height := by
  let k : Algebra ↑R ↑((Spec R).presheaf.stalk y) := StructureSheaf.stalkAlgebra (↑R) y
  have : IsLocalization.AtPrime (↑((Spec R).presheaf.stalk y)) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R y
  exact IsLocalization.AtPrime.ringKrullDim_eq_height y.asIdeal ((Spec R).presheaf.stalk y)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.krullDim_stalk_eq_of_openImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) :=
  (ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep.trdeg_zmod_eq_of_any {L L' : Type u} [Field L] [Field L'] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep L L') (i : Algebra (ZMod p) L)
    (j : Algebra (ZMod p) L') : @Algebra.trdeg (ZMod p) L _ _ i = @Algebra.trdeg (ZMod p) L' _ _ j :=
  @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep.trdeg_zmod_eq L L' _ _ p _ i j h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.StalkDimensions
