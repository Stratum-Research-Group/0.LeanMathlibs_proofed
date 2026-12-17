import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.MonomialDenominatorIdeal
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem principalIdeal_pow {K : Type u} [Field K] [Algebra k K] (T : K) (M : ℕ) : (principalIdeal (T ^ M) : IdealSheaf k K) = powIdeal (principalIdeal T) M := by
  funext R
  unfold principalIdeal powIdeal spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem isPrincipalAt_pullbackIdeal_mulIdeal_iff (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) {B B' : LocalizedFrame k} {i' : B.K →ₐ[k] B'.K}
    (hXd : ∀ R' ∈ B'.space, ∃ R ∈ B.space, Dominates R' (R.map i')) {s : IdealSheaf k B'.K} (hs : B'.F.IsAdmissibleIdeal B'.space s)
    {S : Subalgebra k B'.K} (hS : S ∈ normalizedBlowup B'.space s) (hloc : BirationalSubalgebras.IsLocalSubalgebra S) {I J : IdealSheaf k B.K}
    (hI : B'.F.IsAdmissibleIdeal B'.space (pullbackIdeal i' B.space I)) (hJ : B'.F.IsAdmissibleIdeal B'.space (pullbackIdeal i' B.space J)) :
    IsPrincipalAt (pullback B'.space (pullbackIdeal i' B.space (mulIdeal I J))) S ↔
      IsPrincipalAt (pullback B'.space (pullbackIdeal i' B.space I)) S ∧ IsPrincipalAt (pullback B'.space (pullbackIdeal i' B.space J)) S := by
  obtain ⟨R', hR', hSR'⟩ := exists_dominates_of_mem_normalizedBlowup hS
  obtain ⟨R, hR, hd⟩ := hXd R' hR'
  have e := (pullback_pullbackIdeal_mulIdeal L i' B.F.var B'.F.var hR hR' hd hloc hSR' I J).trans
    ((L.idls.pull_ops B'.F.var hloc ⟨R', hR', hSR'⟩ (I := pullbackIdeal i' B.space I) (J := pullbackIdeal i' B.space J)).1).symm
  have key : IsPrincipalAt (pullback B'.space (pullbackIdeal i' B.space (mulIdeal I J))) S ↔
      IsPrincipalAt (pullback B'.space (mulIdeal (pullbackIdeal i' B.space I) (pullbackIdeal i' B.space J))) S := by
    unfold IsPrincipalAt; rw [e]
  exact key.trans (C.cn.pr_mul hs hI hJ hS)

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

theorem isStable_pullbackIdeal (Fm : FamilyProperties k) {J : IdealSheaf k D.B.K} (h : D.B.IsStable J) : D.B'.IsStable (pullbackIdeal D.i' D.B.space J) :=
  (Fm.cubeProperties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube').2.2.2.1 J h

theorem isStable_roundedIdeal (Fm : FamilyProperties k) (C : OrderCalculus k) : D.B'.IsStable D.roundedIdeal := by
  have hT : D.B'.IsStable (principalIdeal (D.T ^ D.M)) := by
    rw [principalIdeal_pow]
    exact isStable_powIdeal C _ ((Fm.cubeProperties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube').2.2.2.2.2.1 ()).1 _
  show D.B'.IsStable (mulIdeal (pullbackIdeal D.i' D.B.space D.s') (mulIdeal (pullbackIdeal D.i' D.B.space (mulIdeal D.a (mulIdeal D.b D.c)))
    (addIdeal (mulIdeal (principalIdeal (D.T ^ D.M)) (pullbackIdeal D.i' D.B.space D.b)) (pullbackIdeal D.i' D.B.space D.a))))
  exact isStable_mulIdeal C _ (D.isStable_pullbackIdeal Fm D.st_s') (isStable_mulIdeal C _ (D.isStable_pullbackIdeal Fm (isStable_mulIdeal C _ D.st_a (isStable_mulIdeal C _ D.st_b D.st_c)))
    (isStable_addIdeal C _ (isStable_mulIdeal C _ hT (D.isStable_pullbackIdeal Fm D.st_b)) (D.isStable_pullbackIdeal Fm D.st_a)))
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
