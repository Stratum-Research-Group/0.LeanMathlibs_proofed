import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorificGoodChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
def LogCoordinatesWithResidueBasis : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')
    (R₀ : Subalgebra vk.integer K) (S : Subalgebra vk.integer K') (ν : K') {d : ℕ} (W : Fin d → K), CommutativeAlgebra.IsLocalSubalgebra R₀ → CommutativeAlgebra.IsLocalSubalgebra S → R₀.map (i.restrictScalars vk.integer) ≤ S →
  IsUnitIn S ν → (∀ (s : Finset ℕ) (a : ℕ → K), (∀ n, a n ∈ R₀) →
    (IsUnitIn S (∑ n ∈ s, i (a n) * ν ^ n) ↔ ∃ n ∈ s, IsUnitIn R₀ (a n))) →
  (∀ f ∈ S, ∃ n ∈ Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ {ν}), ∃ e ∈ Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ {ν}),
    IsUnitIn S e ∧ f * e - n ∈ nonunitsIn S) →
  IsResidueTranscendenceBasis R₀ W → (∀ f ∈ R₀, ∃ q : MvPolynomial (Option (Fin d)) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
    MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ nonunitsIn R₀ ∧
    IsUnitIn R₀ (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q))) →
  ∀ (πS : Set K') (c : LogCoordinates S πS), c.d = d + 1 ∧ ∃ c' : LogCoordinates S πS, ∃ (hr : c'.r = c.r) (hc : c'.c = c.c)
    (hd : c'.d = d + 1), (∀ a, c'.e a = c.e (Fin.cast hr a)) ∧ (∀ a, c'.y a = c.y (Fin.cast hc a)) ∧
    ∀ a, c'.W a = (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') (Fin.cast hd a)
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
