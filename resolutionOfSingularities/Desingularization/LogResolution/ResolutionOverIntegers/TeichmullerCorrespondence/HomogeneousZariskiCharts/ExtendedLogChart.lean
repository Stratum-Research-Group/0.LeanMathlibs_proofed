import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinedLocalizationCoaction
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Localization.Away.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
open MvPolynomial

noncomputable def finAddPolynomialEquiv (n m : ℕ) : MvPolynomial (Fin (n + m)) ℤ ≃+* MvPolynomial (Fin m) (MvPolynomial (Fin n) ℤ) :=
  ((MvPolynomial.renameEquiv ℤ (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin n) (Fin m)))).trans
    (MvPolynomial.sumAlgEquiv ℤ (Fin m) (Fin n))).toRingEquiv

theorem finAddPolynomialEquiv_apply {n m : ℕ} (x : MvPolynomial (Fin (n + m)) ℤ) :
    finAddPolynomialEquiv n m x = sumAlgEquiv ℤ (Fin m) (Fin n) (rename (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin n) (Fin m))) x) :=
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
