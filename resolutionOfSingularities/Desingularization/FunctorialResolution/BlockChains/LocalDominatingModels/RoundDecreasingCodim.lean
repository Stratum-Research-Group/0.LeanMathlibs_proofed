import Desingularization.SemistableReduction.LocalDominatingModels.RoundDecreasingCodim
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.BallPresentationCoeffs
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.GaussNormRoundIdeal
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LogRegularUnits
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.existsRoundDecreasingCodim (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim k := by
  intro A B i T N s V H a b c M e m hcube hrad hcod
  obtain ⟨hs, hH, ha, hb, hc⟩ := hrad.st
  have hopen := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isOpenSubspace_roundSpace L Fm C hcube hrad
  have hSt := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_roundIdeal Fm C hcube hs ha hb hc M
  obtain ⟨F', c', hX, hloc, hpp⟩ := Fm.locEx B _ _ hSt hopen.1 ⟨⊤, hopen.2.2⟩ hopen.2.1
  have hset : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V F' c' (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) :=
    ⟨hcube, hs, hrad.op, hrad.inv, hrad.good, hloc, fun z hz => by rw [hX] at hz; exact hz.2.1⟩
  obtain ⟨c₁, happ⟩ := Fm.ballEx A B i T N s V F' c' _ hset
    (fun z hz => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.gaussNorm_expand_le_idealNorm_roundIdeal L Fm C FC hcube hrad z (by rw [hX] at hz; exact hz))
    (fun z hz => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isLogRegular_of_isUnitIn L Fm C FC hcube hrad z (by rw [hX] at hz; exact hz))
  refine ⟨F', c', c₁, ⟨hrad, hX, hpp, hset, happ⟩, ?_⟩
  have hESt : B.IsStable (mulIdeal (principalIdeal (T ^ e)) (pullAlong i A.space c)) :=
    ((C.see.st B).2.2 _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_principalIdeal_pow Fm C hcube e) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube hc)).1
  have hEpr : ∀ z ∈ F'.X, IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (mulIdeal (principalIdeal (T ^ e)) (pullAlong i A.space c))) z := by
    intro z hz
    rw [hX] at hz
    have hz1 := hz.1
    obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz1
    have hzl : BirationalAlgebra.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz.1
    rw [IsPrincipalAt, pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd
      (isDeterminedBelow_mulIdeal (isDeterminedBelow_principalIdeal _ _ _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isDeterminedBelow_pullAlong_of_isOneVariableCube L hcube hzl _))]
    obtain ⟨g, hg⟩ := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isPrincipalAt_of_mem_normalizedBlowup_roundIdeal L Fm C hcube hs ha hb hc M hz.1).2.2.2.1
    exact ⟨_, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mulIdeal_principalIdeal_pow_pullAlong_eq e hg⟩
  exact Fm.ballCod A B i T N s V F' c' _ c₁ _ m hset happ hcod hESt.1 hEpr
    (by rw [hX]; exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_ballPresentation_coeff_eq_idealNorm L Fm C FC hcube hrad)
end Desingularization.SemistableReduction.Cubes
