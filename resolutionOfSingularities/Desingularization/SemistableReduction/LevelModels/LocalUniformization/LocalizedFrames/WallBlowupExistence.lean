import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.WallBlowupGaussNormBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogCoordinatesOfUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallPresentationCoefficient
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsWallBlowupCodimLE (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (FC : FamilyLemmas vk) : ExistsWallBlowupCodimLE vk := by
  intro A B i T N s V H a b c M e m hcube hrad hcod
  obtain ⟨hs, hH, ha, hb, hc⟩ := hrad.st
  have hopen := wallBlowup_isOpenSubspace_and_top_mem L Fm C hcube hrad
  have hSt := isStableIdeal_wallBlowupIdeal Fm C hcube hs ha hb hc M
  obtain ⟨F', c', hX, hloc, hpp⟩ := Fm.locEx B _ _ hSt hopen.1 ⟨⊤, hopen.2.2⟩ hopen.2.1
  have hset : IsBallLocalization A B i T N s V F' c' (wallBlowupIdeal A B i T s a b c M) :=
    ⟨hcube, hs, hrad.op, hrad.inv, hrad.good, hloc, fun z hz => by rw [hX] at hz; exact hz.2.1⟩
  obtain ⟨c₁, happ⟩ := Fm.ballEx A B i T N s V F' c' _ hset
    (fun z hz => gaussNorm_expansion_le_idealNorm_wallBlowupIdeal L Fm C FC hcube hrad z (by rw [hX] at hz; exact hz))
    (fun z hz => hasLogCoordinates_of_isUnitIn L Fm C FC hcube hrad z (by rw [hX] at hz; exact hz))
  refine ⟨F', c', c₁, ⟨hrad, hX, hpp, hset, happ⟩, ?_⟩
  have hESt : B.IsStableIdeal (idealMul (principalIdeal (T ^ e)) (pullbackIdeal i A.variety c)) :=
    ((C.see.st B).2.2 _ _ (isStableIdeal_principalIdeal_pow Fm C hcube e) (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube hc)).1
  have hEpr : ∀ z ∈ F'.X, IsPrincipalAt (pullback B.variety (idealMul (principalIdeal (T ^ e)) (pullbackIdeal i A.variety c))) z := by
    intro z hz
    rw [hX] at hz
    have hz1 := hz.1
    obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz1
    have hzl : CommutativeAlgebra.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz.1
    rw [IsPrincipalAt, pullback_eq_of_isDeterminedByDominated L.idls B.F.var hR' hzl hd (isDeterminedByDominated_idealMul (isDeterminedByDominated_principalIdeal _ _ _) (isDeterminedByDominated_pullbackIdeal_of_cube L hcube hzl _))]
    obtain ⟨g, hg⟩ := (isPrincipalAt_of_mem_normalizedBlowup L Fm C hcube hs ha hb hc M hz.1).2.2.2.1
    exact ⟨_, idealMul_principalIdeal_pow_eq_span_singleton e hg⟩
  exact Fm.ballCod A B i T N s V F' c' _ c₁ _ m hset happ hcod hESt.1 hEpr
    (by rw [hX]; exact ExistsWallBlowupCodimLE.exists_isBallPresentation_coeff_eq_idealNorm L Fm C FC hcube hrad)
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
