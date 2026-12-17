import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.DominatesStability
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.StrictStability
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem isStrictlyStable_iff (hT : HasTorusPresentations k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) {W J}, Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W →
    (IsStrictlyStable c W J ↔ IsStable c W J ∧ ∀ m ∈ c.M, m.IsStrictlyStable W J) :=
  isStrictlyStable_iff_isStable_and_forall_families hT hI

theorem isStrictlyStable_integralClosure_radical_of_isStable (hT : HasTorusPresentations k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hId : CoherentIdealProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) {W J}, Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W → IsEquivariant c W → IsStable c W J →
    IsStrictlyStable c W (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) ∧ IsStrictlyStable c W (radicalIdeal J) :=
  integralClosureIdeal_radicalIdeal_isStrictlyStable hT hB hV hK hId hI

theorem isStable_and_isStrictlyStable_add_mul_pow (hK : CoeffPreservationProperties k) (hId : CoherentIdealProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) {W I J}, Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W → IsEquivariant c W →
    (IsStable c W I → IsStable c W J → IsStable c W (addIdeal I J) ∧ IsStable c W (mulIdeal I J) ∧ ∀ n, IsStable c W (powIdeal I n)) ∧
    (IsStrictlyStable c W I → IsStrictlyStable c W J → IsStrictlyStable c W (addIdeal I J) ∧ IsStrictlyStable c W (mulIdeal I J) ∧ ∀ n, IsStrictlyStable c W (powIdeal I n)) :=
  add_mul_pow_preserve_stability hK hId hI

theorem isStable_pull_of_liesOver (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hId : CoherentIdealProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) {W J}, Desingularization.LogRegularModels.IsNormalVariety V → F.G.IsCoveredByInvariantCharts V → Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W → LiesOver W V →
    IsEquivariant c W → (IsStable c V J → IsStable c W (Desingularization.LogRegularModels.pullback V J)) ∧ (IsStrictlyStable c V J → IsStrictlyStable c W (Desingularization.LogRegularModels.pullback V J)) :=
  pull_preserves_stability_of_liesOver hB hV hK hId hI

theorem isStrictlyStable_closeUp (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hCh : PresentationChainWordProperties k) (hCG : ClosureExtensionProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) {V' J}, Desingularization.LogRegularModels.IsNormalVariety V → F.G.IsCoveredByInvariantCharts V → Desingularization.LogRegularModels.IsNormalVariety V' → IsStrictlyStable c V' J → IsStrictlyStable c V (Desingularization.LogRegularModels.extendByClosure V' J) :=
  isStrictlyStable_closeUp_of_isStrictlyStable hB hV hCh hCG

theorem isMember_of_le (hB : SubalgebraSpectrumProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) {R R' p}, Desingularization.LogRegularModels.IsNormalVariety V → R ∈ V → IsLocalSubalgebra R' → R ≤ R' →
    IsMember c R p → IsMember c R' p :=
  isMember_mono_of_isLocalSubalgebra hB

theorem isStrictlyStable_of_isMonomial_pullback (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hM : NormalizedBlowupModelProperties k) (hCh : PresentationChainWordProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} {W : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ V₁ J, Desingularization.LogRegularModels.IsOpenSubspace V₁ V → Desingularization.LogRegularModels.IsCoherentIdeal V₁ J → (∀ R ∈ V₁, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) J R) → IsStrictlyStable c V₁ J :=
  isStrictlyStable_of_monomial_on_model hV hK hM hCh

end Desingularization.SemistableReduction.BallFamilies.StrictStability
