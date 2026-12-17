import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def cotangentClass (V : PerfectCompleteValuation p O) {n : ℕ} (Φ g : MvPowerSeries (Fin n) (WittVector p O)) (q' : WittVector p O) :
    Fin n → UntiltRing V (MvPowerSeries.constantCoeff Φ) :=
  fun k => Ideal.Quotient.mk _ (MvPowerSeries.coeff (Finsupp.single k 1)
    (g - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) q' * Φ))

noncomputable def cotangentMatrix (V : PerfectCompleteValuation p O) {n N m : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O))
    (E : Fin N → MvPowerSeries (Fin n) (WittVector p O)) (qE : Fin N → WittVector p O)
    (Tt : Fin m → MvPowerSeries (Fin n) (WittVector p O)) (qT : Fin m → WittVector p O) :
    Matrix (Fin n) (Fin (N + 1 + m)) (UntiltRing V (MvPowerSeries.constantCoeff Φ)) :=
  Matrix.of fun k a => (Fin.append
    (Fin.cons (α := fun _ => Fin n → UntiltRing V (MvPowerSeries.constantCoeff Φ))
      (fun k => Ideal.Quotient.mk _ (-(MvPowerSeries.coeff (Finsupp.single k 1) Φ))) (fun i => cotangentClass V Φ (E i) (qE i)))
    (fun l => cotangentClass V Φ (Tt l) (qT l))) a k

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
