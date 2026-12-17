import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.QuotientIdealGenerators
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem principalIdeal_pow {K : Type u} [Field K] [Algebra k K] (T : K) (M : ℕ) :
    (principalIdeal (T ^ M) : Desingularization.LogRegularModels.IdealSheaf k K) = powIdeal (principalIdeal T) M := by
  funext R
  unfold principalIdeal powIdeal Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem isPrincipalAt_pullback_pullAlong_mulIdeal_iff (L : LocalAlgebraInputs k) (C : NormCalculus k) {B B' : LocalizedFrame k} {i' : B.K →ₐ[k] B'.K}
    (hXd : ∀ R' ∈ B'.space, ∃ R ∈ B.space, Desingularization.LogRegularModels.Dominates R' (R.map i')) {s : Desingularization.LogRegularModels.IdealSheaf k B'.K} (hs : B'.F.IsAdmissibleIdeal B'.space s)
    {S : Subalgebra k B'.K} (hS : S ∈ Desingularization.LogRegularModels.normalizedBlowup B'.space s) (hloc : BirationalAlgebra.IsLocalSubalgebra S) {I J : Desingularization.LogRegularModels.IdealSheaf k B.K}
    (hI : B'.F.IsAdmissibleIdeal B'.space (pullAlong i' B.space I)) (hJ : B'.F.IsAdmissibleIdeal B'.space (pullAlong i' B.space J)) :
    IsPrincipalAt (Desingularization.LogRegularModels.pullback B'.space (pullAlong i' B.space (mulIdeal I J))) S ↔
      IsPrincipalAt (Desingularization.LogRegularModels.pullback B'.space (pullAlong i' B.space I)) S ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback B'.space (pullAlong i' B.space J)) S := by
  obtain ⟨R', hR', hSR'⟩ := exists_dominates_of_mem_normalizedBlowup hS
  obtain ⟨R, hR, hd⟩ := hXd R' hR'
  have e := (pullback_pullAlong_mulIdeal L i' B.F.var B'.F.var hR hR' hd hloc hSR' I J).trans
    ((L.idls.pull_ops B'.F.var hloc ⟨R', hR', hSR'⟩ (I := pullAlong i' B.space I) (J := pullAlong i' B.space J)).1).symm
  have key : IsPrincipalAt (Desingularization.LogRegularModels.pullback B'.space (pullAlong i' B.space (mulIdeal I J))) S ↔
      IsPrincipalAt (Desingularization.LogRegularModels.pullback B'.space (mulIdeal (pullAlong i' B.space I) (pullAlong i' B.space J))) S := by
    unfold IsPrincipalAt
    rw [e]
  exact key.trans (C.cn.pr_mul hs hI hJ hS)

namespace InductionData
variable {A : LocalizedFrame k} {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (D : InductionData A t W)

theorem isStable_pullAlong (Fm : CubeTorusBallProperties k) {J : Desingularization.LogRegularModels.IdealSheaf k D.B.K} (h : D.B.IsStable J) : D.B'.IsStable (pullAlong D.i' D.B.space J) :=
  (Fm.cubeProperties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube').2.2.2.1 J h

theorem isStable_roundIdeal (Fm : CubeTorusBallProperties k) (C : NormCalculus k) : D.B'.IsStable D.roundIdeal := by
  have hT : D.B'.IsStable (principalIdeal (D.T ^ D.M)) := by
    rw [principalIdeal_pow]
    exact isStable_powIdeal C _ ((Fm.cubeProperties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N')
      D.cube').2.2.2.2.2.1 ()).1 _
  show D.B'.IsStable (mulIdeal (pullAlong D.i' D.B.space D.s') (mulIdeal (pullAlong D.i' D.B.space (mulIdeal D.a (mulIdeal D.b D.c)))
    (addIdeal (mulIdeal (principalIdeal (D.T ^ D.M)) (pullAlong D.i' D.B.space D.b)) (pullAlong D.i' D.B.space D.a))))
  exact isStable_mulIdeal C _ (D.isStable_pullAlong Fm D.st_s')
    (isStable_mulIdeal C _ (D.isStable_pullAlong Fm (isStable_mulIdeal C _ D.st_a (isStable_mulIdeal C _ D.st_b D.st_c)))
      (isStable_addIdeal C _ (isStable_mulIdeal C _ hT (D.isStable_pullAlong Fm D.st_b)) (D.isStable_pullAlong Fm D.st_a)))
end InductionData

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
