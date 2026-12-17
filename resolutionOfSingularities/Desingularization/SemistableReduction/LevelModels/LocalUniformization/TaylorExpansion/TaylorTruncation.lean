import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.TaylorExpansion.TaylorCoordinateCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
open Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.ChartDescent
namespace TruncatedEvaluation

section
variable {k : Type*} [CommRing k] {σ : Type*} {T : Type*} [CommRing T] [Algebra k T]

noncomputable def evalAtPoint (a : σ → T) (x : T) : (MvPolynomial σ k)[X] →+* T :=
  Polynomial.eval₂RingHom (MvPolynomial.aeval a).toRingHom x

theorem evalAtPoint_eq_eval₂ (a : σ → T) (x : T) (H : (MvPolynomial σ k)[X]) :
    evalAtPoint a x H = H.eval₂ (MvPolynomial.aeval a).toRingHom x := rfl

@[simp] theorem evalAtPoint_C (a : σ → T) (x : T) (c : MvPolynomial σ k) :
    evalAtPoint a x (Polynomial.C c) = MvPolynomial.aeval a c := by
  simp [evalAtPoint_eq_eval₂]

@[simp] theorem evalAtPoint_X (a : σ → T) (x : T) : evalAtPoint (k := k) a x Polynomial.X = x := by
  simp [evalAtPoint_eq_eval₂]

end

end TruncatedEvaluation
end Desingularization.SemistableReduction.TerminalPresentations.ChartDescent
