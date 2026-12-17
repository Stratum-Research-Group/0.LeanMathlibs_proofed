import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
def ExistsLogCoordinatesWithResidueParameter : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')
    (R₀ : Subalgebra k K) (S : Subalgebra k K') (ν : K') {d : ℕ} (W : Fin d → K), BirationalAlgebra.IsLocalSubalgebra R₀ → BirationalAlgebra.IsLocalSubalgebra S → R₀.map i ≤ S →
  Desingularization.LogRegularModels.IsUnitIn S ν → (∀ (s : Finset ℕ) (a : ℕ → K), (∀ n, a n ∈ R₀) →
    (Desingularization.LogRegularModels.IsUnitIn S (∑ n ∈ s, i (a n) * ν ^ n) ↔ ∃ n ∈ s, Desingularization.LogRegularModels.IsUnitIn R₀ (a n))) →
  (∀ f ∈ S, ∃ n ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}), ∃ e ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}),
    Desingularization.LogRegularModels.IsUnitIn S e ∧ f * e - n ∈ Desingularization.LogRegularModels.nonUnits S) →
  Desingularization.LogRegularModels.IsResidueTranscendenceBasis R₀ W → (∀ f ∈ R₀, ∃ q : MvPolynomial (Option (Fin d)) k,
    MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ Desingularization.LogRegularModels.nonUnits R₀ ∧
    Desingularization.LogRegularModels.IsUnitIn R₀ (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q))) →
  ∀ (πS : Set K') (c : Desingularization.LogRegularModels.LogCoordinates S πS), c.d = d + 1 ∧ ∃ c' : Desingularization.LogRegularModels.LogCoordinates S πS, ∃ (hr : c'.r = c.r) (hc : c'.c = c.c)
    (hd : c'.d = d + 1), (∀ a, c'.e a = c.e (Fin.cast hr a)) ∧ (∀ a, c'.y a = c.y (Fin.cast hc a)) ∧
    ∀ a, c'.W a = (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') (Fin.cast hd a)
end Desingularization.SemistableReduction.BallFamilies
