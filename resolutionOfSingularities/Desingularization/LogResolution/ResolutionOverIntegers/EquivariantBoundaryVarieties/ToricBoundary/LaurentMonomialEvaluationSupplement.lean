import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialEvaluationSupplement
open scoped BigOperators TensorProduct
section
universe u

section
variable {K : Type u} [Field K]

end

section
variable {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin (r + l) → ℤ)}

end

section
variable (k : Type u) [CommRing k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  (Q : AddSubmonoid (Fin n → ℤ)) {c : ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials (e : Fin n → Kˣ) (y : Fin c → K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c →+* K :=
  MvPolynomial.eval₂Hom
    (AddMonoidAlgebra.lift k K Q ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.laurentMonomialHom e).comp (AddMonoidHom.toMultiplicative Q.subtype))).toRingHom y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials_toricMonomial (e : Fin n → Kˣ) (y : Fin c → K) (q : Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials k Q e y (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q c q) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial, AddMonoidAlgebra.lift_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.laurentMonomialHom]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials_toricConst (e : Fin n → Kˣ) (y : Fin c → K) (a : k) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials k Q e y (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst k Q c a) = algebraMap k K a := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst, AddMonoidAlgebra.lift_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.laurentMonomialHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_zero, Algebra.smul_def]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials_X (e : Fin n → Kˣ) (y : Fin c → K) (i : Fin c) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials k Q e y (MvPolynomial.X i) = y i := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.ringHom_ext {T : Type u} [CommRing T] {f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c →+* T}
    (hc : ∀ a, f (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst k Q c a) = g (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst k Q c a)) (hm : ∀ q, f (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q c q) = g (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q c q))
    (hX : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have : f.comp MvPolynomial.C = g.comp MvPolynomial.C := by
      apply AddMonoidAlgebra.ringHom_ext
      · intro b; exact hc b
      · intro q; exact hm q
    exact congrArg (fun h : AddMonoidAlgebra k Q →+* T => h a) this
  · exact hX

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialEvaluationSupplement
