import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.GaussNormExpansionBound
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LogRegularOfUnit
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.BallPresentationCoeff
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsRoundCodimDrop (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (FC : FamilyHypotheses k) : ExistsRoundCodimDrop k := by
  intro A B i T N s V H a b c M e m hcube hrad hcod
  obtain ⟨hs, hH, ha, hb, hc⟩ := hrad.st
  have hopen := roundSpace_isOpenIn_and_isCoveredByGradedCharts L Fm C hcube hrad
  have hSt := isStable_roundIdeal Fm C hcube hs ha hb hc M
  obtain ⟨F', c', hX, hloc, hpp⟩ := Fm.locEx B _ _ hSt hopen.1 ⟨⊤, hopen.2.2⟩ hopen.2.1
  have hset : IsBallLocalization A B i T N s V F' c' (roundIdeal A B i T s a b c M) :=
    ⟨hcube, hs, hrad.op, hrad.inv, hrad.good, hloc, fun z hz => by rw [hX] at hz; exact hz.2.1⟩
  obtain ⟨c₁, happ⟩ := Fm.ballEx A B i T N s V F' c' _ hset
    (fun z hz => gaussNorm_expansion_le_idealNorm_roundIdeal L Fm C FC hcube hrad z (by rw [hX] at hz; exact hz))
    (fun z hz => isLogRegular_of_isUnitIn L Fm C FC hcube hrad z (by rw [hX] at hz; exact hz))
  refine ⟨F', c', c₁, ⟨hrad, hX, hpp, hset, happ⟩, ?_⟩
  have hESt : B.IsStable (mulIdeal (principalIdeal (T ^ e)) (pullbackIdeal i A.space c)) :=
    ((C.see.st B).2.2 _ _ (isStable_principalIdeal_pow Fm C hcube e) (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hc)).1
  have hEpr : ∀ z ∈ F'.X, IsPrincipalAt (pullback B.space (mulIdeal (principalIdeal (T ^ e)) (pullbackIdeal i A.space c))) z := by
    intro z hz
    rw [hX] at hz
    have hz1 := hz.1
    obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz1
    have hzl : BirationalSubalgebras.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz.1
    rw [IsPrincipalAt, pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (isDeterminedNear_mulIdeal (isDeterminedNear_principalIdeal _ _ _) (isDeterminedNear_pullbackIdeal_of_isCubeOneVariable L hcube hzl _))]
    obtain ⟨g, hg⟩ := (isPrincipalAt_of_mem_normalizedBlowup_roundIdeal L Fm C hcube hs ha hb hc M hz.1).2.2.2.1
    exact ⟨_, mulIdeal_principalIdeal_pow_pullbackIdeal_eq e hg⟩
  exact Fm.ballCod A B i T N s V F' c' _ c₁ _ m hset happ hcod hESt.1 hEpr
    (by rw [hX]; exact ExistsRoundCodimDrop.exists_isBallPresentation_coeff_eq_idealNorm L Fm C FC hcube hrad)
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
