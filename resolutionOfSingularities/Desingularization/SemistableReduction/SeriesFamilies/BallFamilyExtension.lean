import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.LogSubmersive
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.ScalingMoves
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem existsBallFamilyExtension (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hIc : IntegralClosureProperties k) (hK : CoeffPreservationProperties k)
    (hA : CoeffSpanProperties k) (hT : HasTorusPresentations k) (hCh : PresentationChainWordProperties k) (hCB : TranslationBallCommutes k) (hSm : LogSubmersiveOfIsUnitLogJacobian k) (hLogChartBallPresProps : LogChartBallPresentationProperties k)
    (hTC : CubeTorusCompatible k) (hBK : BallsPreservePoints k) (hBFam : ExistsBallFamily k) (hCF : Cubes.CubeProperties k) : Cubes.ExistsBallFamilyExtension k := by
  intro A B i T N s V C c J' hS hcond hgood
  have hkeepAll := hBK A B i T N s V C c J' hS hcond
  obtain ⟨m, hmT, hm⟩ := hBFam A B i T N s V C c J' hS hkeepAll
  have hvars : IsPureTranscendentalBasis i ![T] := isPureTranscendentalBasis_of_adjoin_eq_top i T hS.cube.indep hS.cube.gen
  have hkq : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, PreservesCoeffs q.τ z := fun z hz q hq =>
    preservesCoeffs_of_isBallPresentationAt hA (hm z hz q hq).1 (fun y hy hd p hp => hkeepAll z hz y hy hd p hp)
  have hπst : m.IsStable C.X (Desingularization.LogRegularModels.pullback C.X C.π) := by
    intro z hz p hp f hf
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz p hp).2 y hy hzy
    obtain ⟨g0, hg0M, -, hC, hTz, -, -, -⟩ := exists_principal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    obtain ⟨u, hu, -, hpu⟩ := mapsToUnitMultiple_ball hLogChartBallPresProps i A.uniformizerIdeal T y z hzy.1 hTz hL p e hball (hL.scales g0 hg0M)
    rw [hC] at hf ⊢
    have := hK.kspan p.τ (hkq z hz p hp) (S := {i g0}) (T := {i g0})
      (by rintro f rfl; intro d; rw [hpu, coeff_C_mul]; exact mem_spanIn_singleton_iff.2 ⟨_, hu d, mul_comm _ _⟩) f hf
    have h := hIc.span (R := z) (I := {i g0})
    refine hasCoeffsIn_mono ?_ this
    rw [h.2.1]; exact h.2.2.1
  have hrad : ∀ l, (m.p l).T = 0 ∨ ∀ R ∈ Desingularization.LogRegularModels.spec (m.A l), (m.p l).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) R := by
    intro l
    refine Or.inr fun z hzA => ?_
    have hz : z ∈ C.X := (m.chart l).2.1 hzA
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨g0, hg0M, -, hC, hTz, hT0, ⟨n, hn⟩, -⟩ := exists_principal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    rw [hmT l]
    exact mem_monomials_of_pow_mem_spanIn hC (hzy.1 (Subalgebra.mem_map.2 ⟨g0, hg0M.1, rfl⟩)) hTz hT0 n hn
  have hcommT : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, Commutes z c.tor q := by
    intro z hz q hq
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    obtain ⟨g0, -, -, -, hTz, hT0, -, -⟩ := exists_principal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    exact seriesCommute_ball_of_isScalingMove hA hCB hLogChartBallPresProps i A.uniformizerIdeal T y z hzy.1 hTz hT0 hvars hL q e hball c.tor.τ c.tor.id0
      (isScalingMove_torus hB hV hI hN hCF hK hT hCh hTC hS hz hy hzy)
  have hcomm : ∀ m' ∈ c.M, ∀ z ∈ C.X, ∀ p ∈ m'.presentationsAt z, ∀ q ∈ m.presentationsAt z, Commutes z p q := by
    intro m' hm' z hz p hp q hq
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    obtain ⟨g0, -, -, -, hTz, hT0, -, -⟩ := exists_principal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    exact seriesCommute_ball_of_isScalingMove hA hCB hLogChartBallPresProps i A.uniformizerIdeal T y z hzy.1 hTz hT0 hvars hL q e hball p.τ p.id0
      (isScalingMove_of_mem_family hB hV hI hN hCF hK hIc hCh hS hz hy hzy hm' hp)
  have hunit : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, Desingularization.LogRegularModels.IsUnitIn z q.T → IsLogSubmersive (Desingularization.LogRegularModels.pullback C.X C.π) z (composeList [c.tor, q]) := by
    intro z hz q hq hu
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    exact isLogSubmersive_composeList_torus_of_isBallTranslation hB hV hI hN hCF hK hA hT hCh hTC hLogChartBallPresProps hSm hS hgood hz hy hzy hL q e hball (hkq z hz q hq) hu
  refine ⟨⟨c.tor, c.isTor, c.M ++ [m], ?_, ?_, ?_, ?_, ?_⟩, m, rfl, fun z hz p hp => (hm z hz p hp).1⟩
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
  · rw [List.pairwise_append]
    refine ⟨c.comm, List.pairwise_singleton _ _, ?_⟩
    intro m' hm' m'' hm''
    rw [List.mem_singleton] at hm''
    subst hm''
    exact hcomm m' hm'
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.unit m' h
    · rw [List.mem_singleton] at h; subst h; exact hunit
end Desingularization.SemistableReduction.BallFamilies
