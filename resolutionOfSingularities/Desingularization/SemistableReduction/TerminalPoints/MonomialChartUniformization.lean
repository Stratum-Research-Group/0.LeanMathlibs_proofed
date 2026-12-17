import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationInduction
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianValuationTheorems
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseCharts
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPoints

def ForallAlgClosedValuedExtension (k : Type u) [Field k]
    (S : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω], Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
    (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) → S Ω w

def TerminalPointsExistForTrdegLE (k : Type u) [Field k] (n : ℕ) : Prop := ForallAlgClosedValuedExtension k fun Ω _ _ w => LocalMonomialization.TerminalPointsExist k Ω w n

def MonomialChartUniformizationOfTerminalPoints : Prop := ForallFieldOfPrimeChar.{u} fun k _ _ n => TerminalPointsExistForTrdegLE k n → HasMonomialChartUniformizationOfTrdegLE k n

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem hasMonomialChartUniformizationOfTrdegLE_of_terminalPointsExist (hMS : ForallAlgClosedValuedExtension k fun Ω _ _ w => LocalMonomialization.MonomializationOfTerminal k Ω w) (hA : ForallAlgClosedValuedExtension k fun Ω _ _ w => LocalMonomialization.AbhyankarLocalMonomialization k Ω w)
    (n : ℕ) (h : TerminalPointsExistForTrdegLE k n) : HasMonomialChartUniformizationOfTrdegLE k n := by
  intro K _ _ v hv hn
  obtain ⟨Ω, _, _, _, w, F, hF, ht, hback⟩ := ImmediateExtensions.algClosedEmbeddingTransfer K v hv
  have hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1 := hF.2.1
  exact hback ((Charts.TrivialOnBase.localMonomializationIffAmbient_of_isTrivialOnBase hw F hF).2
    (LocalMonomialization.localMonomializationOfTerminalPoints_of_abhyankar (hMS Ω w hw) (hA Ω w hw) n (h Ω w hw) F hF (ht.trans_le hn)))

end Desingularization.SemistableReduction.TerminalPoints
