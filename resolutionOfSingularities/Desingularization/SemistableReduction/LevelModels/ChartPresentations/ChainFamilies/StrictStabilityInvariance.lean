import Desingularization.SemistableReduction.SeriesFamilies.StrictStability
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableIdealMembership
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.IntegralClosureStability
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.MonomialIdealStability
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.StrictStability
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.StrictStability
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.BallFamilies hiding PresentationChainWordProperties ChainLiftsToBlowupOpen IsEquivariant GaussPointGenerizationProperties IsStable IsInvariantPoint ChainLiftsToEquivariant IsMember IsStrictlyStable SamePresentations StrictStability.mem_presentationsAt_of_dominates StrictStability.isStrictlyStable_closeUp StrictStability.isStrictlyStable_closeUp_of_isStrictlyStable StrictStability.isStrictlyStable_integralClosure_radical_of_isStable StrictStability.integralClosureIdeal_radicalIdeal_isStrictlyStable StrictStability.isLocalSubalgebra_of_mem_variety StrictStability.isPoint_of_mem_variety StrictStability.le_of_mem_spec StrictStability.isMember_of_dominates StrictStability.isMember_of_le StrictStability.isMember_mono_of_isLocalSubalgebra StrictStability.isStrictlyStable_of_isMonomial_pullback StrictStability.isStrictlyStable_of_monomial_on_model StrictStability.isOpenIn_self StrictStability.isStable_and_isStrictlyStable_add_mul_pow StrictStability.add_mul_pow_preserve_stability StrictStability.isStable_pull_of_liesOver StrictStability.pull_preserves_stability_of_liesOver StrictStability.isStrictlyStable_iff StrictStability.isStrictlyStable_iff_isStable_and_forall_families StrictStability.subset_integralClosure StrictStability.subset_spanIn StableIdealSheafProperties
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem isStrictlyStable_iff_isStable_and_forall_isStrictlyStable (hT : HasTorusPresentations k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {W J}, Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W →
    (IsStrictlyStable c W J ↔ IsStable c W J ∧ ∀ m ∈ c.M, m.IsStrictlyStable W J) :=
  sInv_iff hT hI

theorem isStrictlyStable_integralClosureIdeal_and_radicalIdeal (hT : HasTorusPresentations k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hId : CoherentIdealProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {W J}, Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W → IsEquivariant c W → IsStable c W J →
    IsStrictlyStable c W (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) ∧ IsStrictlyStable c W (radicalIdeal J) :=
  isStrictlyStable_integralClosureIdeal_and_radicalIdeal_of_isStable hT hB hV hK hId hI

theorem inv_sInv_addI_mulI_powI (hK : CoeffPreservationProperties k) (hId : CoherentIdealProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {W I J}, Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W → IsEquivariant c W →
    (IsStable c W I → IsStable c W J → IsStable c W (addIdeal I J) ∧ IsStable c W (mulIdeal I J) ∧ ∀ n, IsStable c W (powIdeal I n)) ∧
    (IsStrictlyStable c W I → IsStrictlyStable c W J → IsStrictlyStable c W (addIdeal I J) ∧ IsStrictlyStable c W (mulIdeal I J) ∧ ∀ n, IsStrictlyStable c W (powIdeal I n)) :=
  addI_mulI_powI_preserve_inv hK hId hI

theorem inv_pullback_of_over (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hId : CoherentIdealProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {W J}, Desingularization.LogRegularModels.IsNormalVariety V → F.G.IsCoveredByInvariantCharts V → Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W → LiesOver W V →
    IsEquivariant c W → (IsStable c V J → IsStable c W (Desingularization.LogRegularModels.pullback V J)) ∧ (IsStrictlyStable c V J → IsStrictlyStable c W (Desingularization.LogRegularModels.pullback V J)) :=
  isStable_pullback_and_isStrictlyStable_pullback hB hV hK hId hI

theorem sInv_closeUp (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hCh : ChainFamilyProperties k) (hCG : ClosureExtensionProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {V' J}, Desingularization.LogRegularModels.IsNormalVariety V → F.G.IsCoveredByInvariantCharts V → Desingularization.LogRegularModels.IsNormalVariety V' → IsStrictlyStable c V' J → IsStrictlyStable c V (Desingularization.LogRegularModels.extendByClosure V' J) :=
  isStrictlyStable_extendByClosure hB hV hCh hCG

theorem mem_of_le (hB : SubalgebraSpectrumProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {R R' p}, Desingularization.LogRegularModels.IsNormalVariety V → R ∈ V → IsLocalSubalgebra R' → R ≤ R' →
    IsChainPresentation c R p → IsChainPresentation c R' p :=
  mem_mono hB

theorem isStrictlyStable_of_forall_isMonomialIdeal_pullback_boundary (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hM : NormalizedBlowupModelProperties k) (hCh : ChainFamilyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} {W : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ V₁ J, Desingularization.LogRegularModels.IsOpenSubspace V₁ V → Desingularization.LogRegularModels.IsCoherentIdeal V₁ J → (∀ R ∈ V₁, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) J R) → IsStrictlyStable c V₁ J :=
  isStrictlyStable_of_isMonomialIdeal hV hK hM hCh

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.StrictStability
