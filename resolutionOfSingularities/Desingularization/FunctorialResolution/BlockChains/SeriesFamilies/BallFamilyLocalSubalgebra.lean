import Desingularization.SemistableReduction.SeriesFamilies.BallFamilyLocalSubalgebra
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ExistsBallFamily
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.isPureTranscendentalBasis_of_isOneVariableCube [Desingularization.PerfectBaseField k] {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}
    (h : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) : IsPureTranscendentalBasis i ![T] := by
  refine ⟨?_, ?_⟩
  · have := h.indep.comp (fun _ : Fin 1 => ()) (fun a b _ => Subsingleton.elim a b)
    convert this using 1
    funext a; fin_cases a; rfl
  · rw [← h.gen]; congr 2; ext x; simp

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

end
end Desingularization.SemistableReduction.BallFamilies.ExistsBallFamily
