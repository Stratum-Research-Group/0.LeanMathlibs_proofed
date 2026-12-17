import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualConditions
import Desingularization.WeakFactorization.MonomialTowers.MonomialDecompositions
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem residualSpansGloballyMonomial_of_local (hG : LocalMonomialGeneratorsDecomposition k) (hL : ResidualSpansLocallyFinite k) (hNI : ResidualExponentsIntrinsic k) : ResidualSpansGloballyMonomial k := by
  intro K _ _ X π II ρ₀ hR
  classical
  let Z : Set (Subalgebra k K) :=
    {R | R ∈ X ∧ InNonMonomialLocus π II ρ₀ R ∧ Nonempty (LogMonomialPresentation π II R)}
  let F : _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun R =>
    if h : Nonempty (LogMonomialPresentation π II R) then
      _root_.Desingularization.LogRegularModels.spanIn R
        (monomial h.some.coordinates '' residualExponents h.some)
    else ∅
  by_cases hZ : ∃ R, R ∈ Z
  · obtain ⟨N, m, J, hJ, hcov⟩ := hG K X π F Z hR.1 (fun R hRZ => hRZ.1) (by
      intro R hRZ
      obtain ⟨A, S, hA, hAX, hRA, hS, hloc⟩ := hL K X π II ρ₀ hR R hRZ.1 hRZ.2.1
      refine ⟨A, S, hA, hAX, hRA, hS, fun R' hR'A hR'Z => ⟨(hloc R' hR'A hR'Z.2.1).1, ?_⟩⟩
      dsimp only [F]
      rw [dif_pos hR'Z.2.2]
      exact (hloc R' hR'A hR'Z.2.1).2 _)
    obtain ⟨R₀, hR₀⟩ := hZ
    obtain ⟨α₀, -⟩ := hcov R₀ hR₀
    refine ⟨N, m, J, fun α => hJ α, fun R hRX hRl => ?_⟩
    by_cases hP : Nonempty (LogMonomialPresentation π II R)
    · obtain ⟨α, hα⟩ := hcov R ⟨hRX, hRl, hP⟩
      refine ⟨α, fun P => ?_⟩
      obtain ⟨A, S, -, -, hRA, -, hloc⟩ := hL K X π II ρ₀ hR R hRX hRl
      rw [← hα]
      dsimp only [F]
      rw [dif_pos hP, (hloc R hRA hRl).2 P, (hloc R hRA hRl).2 hP.some]
    · exact ⟨α₀, fun P => (hP ⟨P⟩).elim⟩
  · refine ⟨1, fun _ => 0, fun _ t => t.elim0, fun _ t => t.elim0, fun R hRX hRl => ?_⟩
    exact ⟨0, fun P => (hZ ⟨R, hRX, hRl, ⟨P⟩⟩).elim⟩

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound
