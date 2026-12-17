import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.RadicandMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem principalIdeal_pow {K : Type u} [Field K] [Algebra k K] (T : K) (M : ℕ) : (principalIdeal (T ^ M) : IdealSheaf vk K) = idealPow (principalIdeal T) M := by
  funext R
  unfold principalIdeal idealPow span
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem isPrincipalAt_pullbackIdeal_idealMul_iff (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) {B B' : LocalizedFrame vk} {i' : B.K →ₐ[k] B'.K}
    (hXd : ∀ R' ∈ B'.variety, ∃ R ∈ B.variety, Dominates R' (R.map i')) {s : IdealSheaf vk B'.K} (hs : B'.F.IsAdmissibleIdeal B'.variety s)
    {S : Subalgebra vk.integer B'.K} (hS : S ∈ normalizedBlowup B'.variety s) (hloc : CommutativeAlgebra.IsLocalSubalgebra S) {I J : IdealSheaf vk B.K}
    (hI : B'.F.IsAdmissibleIdeal B'.variety (pullbackIdeal i' B.variety I)) (hJ : B'.F.IsAdmissibleIdeal B'.variety (pullbackIdeal i' B.variety J)) :
    IsPrincipalAt (pullback B'.variety (pullbackIdeal i' B.variety (idealMul I J))) S ↔
      IsPrincipalAt (pullback B'.variety (pullbackIdeal i' B.variety I)) S ∧ IsPrincipalAt (pullback B'.variety (pullbackIdeal i' B.variety J)) S := by
  obtain ⟨R', hR', hSR'⟩ := exists_dominates_of_mem_normalizedBlowup hS
  obtain ⟨R, hR, hd⟩ := hXd R' hR'
  have e := (pullback_pullbackIdeal_idealMul L i' B.F.var B'.F.var hR hR' hd hloc hSR' I J).trans
    ((L.idls.pull_ops B'.F.var hloc ⟨R', hR', hSR'⟩ (I := pullbackIdeal i' B.variety I) (J := pullbackIdeal i' B.variety J)).1).symm
  have key : IsPrincipalAt (pullback B'.variety (pullbackIdeal i' B.variety (idealMul I J))) S ↔
      IsPrincipalAt (pullback B'.variety (idealMul (pullbackIdeal i' B.variety I) (pullbackIdeal i' B.variety J))) S := by
    unfold IsPrincipalAt
    rw [e]
  exact key.trans (C.cn.pr_mul hs hI hJ hS)

namespace InductionLevelData
variable {A : LocalizedFrame vk} {t W : IdealSheaf vk A.K} (D : InductionLevelData A t W)

theorem isStableIdeal_pullbackIdeal (Fm : CubeFamilyProperties vk) {J : IdealSheaf vk D.B.K} (h : D.B.IsStableIdeal J) : D.B'.IsStableIdeal (pullbackIdeal D.i' D.B.variety J) :=
  (Fm.cube_properties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube').2.2.2.1 J h

theorem isStableIdeal_definingIdeal (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) : D.B'.IsStableIdeal D.roundingIdeal := by
  have hT : D.B'.IsStableIdeal (principalIdeal (D.T ^ D.M)) := by
    rw [principalIdeal_pow]
    exact isStableIdeal_idealPow C _ ((Fm.cube_properties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube').2.2.2.2.2.1 ()).1 _
  show D.B'.IsStableIdeal (idealMul (pullbackIdeal D.i' D.B.variety D.s') (idealMul (pullbackIdeal D.i' D.B.variety (idealMul D.a (idealMul D.b D.c)))
    (idealAdd (idealMul (principalIdeal (D.T ^ D.M)) (pullbackIdeal D.i' D.B.variety D.b)) (pullbackIdeal D.i' D.B.variety D.a))))
  exact isStableIdeal_idealMul C _ (D.isStableIdeal_pullbackIdeal Fm D.st_s') (isStableIdeal_idealMul C _ (D.isStableIdeal_pullbackIdeal Fm (isStableIdeal_idealMul C _ D.st_a (isStableIdeal_idealMul C _ D.st_b D.st_c)))
    (isStableIdeal_idealAdd C _ (isStableIdeal_idealMul C _ hT (D.isStableIdeal_pullbackIdeal Fm D.st_b)) (D.isStableIdeal_pullbackIdeal Fm D.st_a)))
end InductionLevelData

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
