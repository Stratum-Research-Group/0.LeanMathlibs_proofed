import Desingularization.SemistableReduction.SeriesFamilies.LowerDegreeCoeffSpan
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LowerDegreeSpans
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

end

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.LowerDegreeSpans.isPureTranscendentalBasis_of_isOneVariableCube {k : Type u} [Field k] {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}
    (h : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) : IsPureTranscendentalBasis i ![T] := by
  have e : (![T] : Fin 1 → B.K) = (fun _ : Unit => T) ∘ (fun _ : Fin 1 => ()) := by
    funext a; fin_cases a; rfl
  have hs : Function.Surjective (fun _ : Fin 1 => ()) := fun _ => ⟨0, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [e]; exact h.indep.comp _ (fun a b _ => Subsingleton.elim a b)
  · rw [e, hs.range_comp]; exact h.gen

end Desingularization.SemistableReduction.BallFamilies.LowerDegreeSpans
