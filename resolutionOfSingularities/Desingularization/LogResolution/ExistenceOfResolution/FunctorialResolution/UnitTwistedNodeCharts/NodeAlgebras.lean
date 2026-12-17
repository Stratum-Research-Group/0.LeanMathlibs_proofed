import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.GlobalSections
import Mathlib.RingTheory.Smooth.StandardSmooth
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebras
open CategoryTheory

universe u

section

variable (p : ℕ) [Fact p.Prime] (R : ℕ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra : Type u := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.instCommRingNodeAlgebra : CommRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) :=
  inferInstanceAs (CommRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R))

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra : Type u := Localization.Away (Polynomial.X : Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isStandardSmoothOfRelativeDimension_one_polynomial (A : Type u) [CommRing A] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 A (Polynomial A) := by
  let v : PEmpty.{1} → MvPolynomial Unit A := PEmpty.elim
  let P0 : Algebra.PreSubmersivePresentation A
      (MvPolynomial Unit A ⧸ Ideal.span (Set.range v)) Unit PEmpty.{1} :=
    Algebra.PreSubmersivePresentation.naive (v := v) PEmpty.elim (fun a => a.elim)
  let P : Algebra.SubmersivePresentation A
      (MvPolynomial Unit A ⧸ Ideal.span (Set.range v)) Unit PEmpty.{1} :=
    { toPreSubmersivePresentation := P0
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
          map_one]
        exact isUnit_one }
  have h1 : Algebra.IsStandardSmoothOfRelativeDimension 1 A
      (MvPolynomial Unit A ⧸ Ideal.span (Set.range v)) :=
    P.isStandardSmoothOfRelativeDimension (by
      simp [Algebra.Presentation.dimension])
  have hv : Ideal.span (Set.range v) = ⊥ := by
    rw [Set.range_eq_empty, Ideal.span_empty]
  let e : (MvPolynomial Unit A ⧸ Ideal.span (Set.range v)) ≃ₐ[A] Polynomial A :=
    (Ideal.quotientEquivAlgOfEq A hv).trans ((AlgEquiv.quotientBot A (MvPolynomial Unit A)).trans
      (MvPolynomial.uniqueAlgEquiv A Unit))
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) e

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.instIsStandardSmoothOfRelativeDimensionOne : Algebra.IsStandardSmoothOfRelativeDimension 1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isStandardSmoothOfRelativeDimension_one_polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R)
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away
      (Polynomial.X : Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R))
  have h := Algebra.IsStandardSmoothOfRelativeDimension.trans (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R)
    (S := Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R)) (T := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R) (n := 1) (m := 0)
  simpa using h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusSection : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R :=
  IsLocalization.Away.lift (Polynomial.X : Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R))
    (g := Polynomial.eval₂RingHom (RingHom.id _) 1) (by simp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusSection_comp_algebraMap : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusSection p R).comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R)) = RingHom.id _ := by
  refine RingHom.ext fun a => ?_
  rw [RingHom.comp_apply,
    IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R)]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusSection]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebras
