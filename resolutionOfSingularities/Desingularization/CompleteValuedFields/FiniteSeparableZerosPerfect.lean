import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.CompleteValuedFields.OrthoPBasisSeparableAdjoin
import Desingularization.CompleteValuedFields.FiniteSeparableCommonZeros
universe u
namespace Desingularization.NonarchimedeanAnalysis

theorem finiteSeparableCommonZeros_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    FiniteSeparableCommonZeros.{u} :=
  SmoothCommonZeros.finiteSeparableCommonZeros

theorem orthoPBasisPreservedBySeparableAdjoin_of_prime {p : ℕ} [Fact p.Prime] : OrthoPBasisPreservedBySeparableAdjoin.{u} p :=
  SmoothCommonZeros.orthoPBasisPreservedBySeparableAdjoin p

end Desingularization.NonarchimedeanAnalysis
