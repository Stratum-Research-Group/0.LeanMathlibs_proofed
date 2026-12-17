import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.SemistableReduction.GlobalPresentations.Torification
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.SeriesFamilies.BallAndTorusVariables
import Desingularization.SemistableReduction.SeriesFamilies.BallFamilyExtension
import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.SemistableReduction.SeriesFamilies.InducedPresentationCoeffs
import Desingularization.SemistableReduction.SeriesFamilies.LogSubmersive
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
import Desingularization.SemistableReduction.SeriesFamilies.ScalingMoveCommutes
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.LogSubmersive
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.FunctorialResolution.BlockChains
universe u
variable (k : Type u) [Field k] [_root_.Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsBallFamilyExtension (hB : _root_.Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hI : _root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hN : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k) (hIc : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k) (hK : _root_.Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k)
    (hA : _root_.Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hT : _root_.Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hCB : _root_.Desingularization.SemistableReduction.BallFamilies.TranslationBallCommutes k) (hSm : _root_.Desingularization.SemistableReduction.BallFamilies.LogSubmersiveOfIsUnitLogJacobian k) (hBF : _root_.Desingularization.SemistableReduction.BallFamilies.LogChartBallPresentationProperties k)
    (hTC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible k) (hBK : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallsPreservePoints k) (hBFam : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily k) (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsBallFamilyExtension k := by
  intro A B i T N s V C c J' hS hcond hgood
  have hkeepAll := hBK A B i T N s V C c J' hS hcond
  obtain ⟨m, hmT, hm⟩ := hBFam A B i T N s V C c J' hS hkeepAll
  have hvars : _root_.Desingularization.SemistableReduction.BallPresentations.IsPureTranscendentalBasis i ![T] := _root_.Desingularization.SemistableReduction.BallFamilies.ScalingMoves.isPureTranscendentalBasis_of_adjoin_eq_top i T hS.cube.indep hS.cube.gen
  have hkq : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, _root_.Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs q.τ z := fun z hz q hq =>
    _root_.Desingularization.SemistableReduction.BallFamilies.ScalingMoves.preservesCoeffs_of_isBallPresentationAt hA (hm z hz q hq).1 (fun y hy hd p hp => hkeepAll z hz y hy hd p hp)
  have hπst : m.IsStable C.X (_root_.Desingularization.LogRegularModels.pullback C.X C.π) := by
    intro z hz p hp f hf
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz p hp).2 y hy hzy
    obtain ⟨g0, hg0M, -, hC, hTz, -, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.exists_principal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    obtain ⟨u, hu, -, hpu⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.ScalingMoves.mapsToUnitMultiple_ball hBF i A.uniformizerIdeal T y z hzy.1 hTz hL p e hball (hL.scales g0 hg0M)
    rw [hC] at hf ⊢
    have := hK.kspan p.τ (hkq z hz p hp) (S := {i g0}) (T := {i g0})
      (by rintro f rfl; intro d; rw [hpu, coeff_C_mul]; exact _root_.Desingularization.SemistableReduction.BallFamilies.ScalingMoves.mem_spanIn_singleton_iff.2 ⟨_, hu d, mul_comm _ _⟩) f hf
    have h := hIc.span (R := z) (I := {i g0})
    refine _root_.Desingularization.SemistableReduction.BallFamilies.ScalingMoves.hasCoeffsIn_mono ?_ this
    rw [h.2.1]; exact h.2.2.1
  have hrad : ∀ l, (m.p l).T = 0 ∨ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec (m.A l), (m.p l).T ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback C.X C.π) R := by
    intro l
    refine Or.inr fun z hzA => ?_
    have hz : z ∈ C.X := (m.chart l).2.1 hzA
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨g0, hg0M, -, hC, hTz, hT0, ⟨n, hn⟩, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.exists_principal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    rw [hmT l]
    exact _root_.Desingularization.SemistableReduction.BallFamilies.ScalingMoves.mem_monomials_of_pow_mem_spanIn hC (hzy.1 (Subalgebra.mem_map.2 ⟨g0, hg0M.1, rfl⟩)) hTz hT0 n hn
  have hcommT : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes z c.tor q := by
    intro z hz q hq
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    obtain ⟨g0, -, -, -, hTz, hT0, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.exists_principal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    exact _root_.Desingularization.SemistableReduction.BallFamilies.ScalingMoves.seriesCommute_ball_of_isScalingMove hA hCB hBF i A.uniformizerIdeal T y z hzy.1 hTz hT0 hvars hL q e hball c.tor.τ c.tor.id0
      (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.isScalingMove_torus hB hV hI hN hCF hK hT hCh hTC hS hz hy hzy)
  have hcomm : ∀ m' ∈ c.M, ∀ z ∈ C.X, ∀ p ∈ m'.presentationsAt z, ∀ q ∈ m.presentationsAt z, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes z p q := by
    intro m' hm' z hz p hp q hq
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    obtain ⟨g0, -, -, -, hTz, hT0, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.exists_principal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    exact _root_.Desingularization.SemistableReduction.BallFamilies.ScalingMoves.seriesCommute_ball_of_isScalingMove hA hCB hBF i A.uniformizerIdeal T y z hzy.1 hTz hT0 hvars hL q e hball p.τ p.id0
      (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.isScalingMove_of_mem_family hB hV hI hN hCF hK hIc hCh hS hz hy hzy hm' hp)
  have hunit : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, _root_.Desingularization.LogRegularModels.IsUnitIn z q.T → _root_.Desingularization.SemistableReduction.BallPresentations.IsLogSubmersive (_root_.Desingularization.LogRegularModels.pullback C.X C.π) z (_root_.Desingularization.SemistableReduction.BallPresentations.composeList [c.tor, q]) := by
    intro z hz q hq hu
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.isLogSubmersive_composeList_torus_of_isBallTranslation hB hV hI hN hCF hK hA hT hCh hTC hBF hSm hS hgood hz hy hzy hL q e hball (hkq z hz q hq) hu
  have hle : c.blk ≤ (c.M ++ [m]).length := by have := c.blk_le; simp; omega
  refine ⟨{ tor := c.tor
            isTor := c.isTor
            M := c.M ++ [m]
            πst := ?_
            rad := ?_
            commT := ?_
            blk := c.blk
            blk_le := hle
            comm := ?_
            commB := ?_
            abs := ?_
            unit := ?_ },
    m, rfl, fun z hz p hp => (hm z hz p hp).1⟩
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.πst m' h
    · rw [List.mem_singleton] at h; subst h; exact hπst
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.rad m' h
    · rw [List.mem_singleton] at h; subst h; exact hrad
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.commT m' h
    · rw [List.mem_singleton] at h; subst h; exact hcommT
  · rw [List.drop_append_of_le_length c.blk_le, List.pairwise_append]
    refine ⟨c.comm, List.pairwise_singleton _ _, ?_⟩
    intro m' hm' m'' hm''
    rw [List.mem_singleton] at hm''
    subst hm''
    exact hcomm m' (List.mem_of_mem_drop hm')
  · intro m1 hm1 m2 hm2
    rw [List.take_append_of_le_length c.blk_le] at hm1
    rw [List.drop_append_of_le_length c.blk_le] at hm2
    rcases List.mem_append.1 hm2 with h | h
    · exact c.commB m1 hm1 m2 h
    · rw [List.mem_singleton] at h
      subst h
      exact hcomm m1 (List.mem_of_mem_take hm1)
  · intro hb R hR l' hl'
    rw [List.take_append_of_le_length c.blk_le] at hl'
    exact c.abs hb R hR l' hl'
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.unit m' h
    · rw [List.mem_singleton] at h; subst h; exact hunit

end Desingularization.FunctorialResolution.BlockChains
