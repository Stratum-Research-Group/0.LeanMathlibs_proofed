import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.OrthonormalFrames.TaylorPointAlgEquiv
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames

theorem taylorFactors_of_existsUniqueTaylorMap {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsUniqueTaylorMap : UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) : TaylorFactors k p := by
  intro K P _ _ _ _ _ η n n' j T _
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  exact RestrictedSeries.exists_ringHom_coeffField_taylor_eq_subst hExistsUniqueTaylorMap T

theorem taylorPoints_of_taylorMapUniquenessDisplacement {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hUU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) : TaylorPoints k p := by
  intro K P _ _ _ _ _ η n n' j T _ E
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  exact RestrictedSeries.exists_algEquiv_eq_evalAt_taylor_and_eq_of_near hUU T E

theorem restrictionIsometric_of_existsUniqueTaylorMap {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsUniqueTaylorMap : UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) : RestrictionIsometric k p := by
  intro K P _ _ _ _ _ η n n' j m T _
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  exact RestrictedSeries.restriction_ringHom_isometric_isRestr hExistsUniqueTaylorMap T

end Desingularization.SemistableReduction.AffinoidFrames
