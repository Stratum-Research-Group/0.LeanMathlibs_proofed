import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointAlgEquiv
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u

namespace Desingularization.LogResolution.DeckTransformations

theorem taylorFactorsThroughSubst_of_existsUniqueTaylorMap {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) : TaylorFactorsThroughSubst k p := by
  intro K P _ _ _ _ _ η n n' j T _
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  exact RestrictTaylor.exists_ringHom_taylor_eq_subst_baseSeries hExistsUniqueTaylorMap T

theorem taylorPointsDetermined_of_ringHomUniqueAndDisplaced {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) : TaylorPointsDetermined k p := by
  intro K P _ _ _ _ _ η n n' j T _ E
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  exact RestrictTaylor.exists_algEquiv_and_eq_evalTsum_taylor hUU T E

theorem restrictionIsometricRingHom_of_existsUniqueTaylorMap {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) : RestrictionIsometricRingHom k p := by
  intro K P _ _ _ _ _ η n n' j m T
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  exact RestrictTaylor.restrictTaylor_spec hExistsUniqueTaylorMap T

end Desingularization.LogResolution.DeckTransformations
