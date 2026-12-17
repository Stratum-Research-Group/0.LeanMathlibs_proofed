import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslationRationality
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogSmoothWordExpansion
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_ball (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hIc : IntegralClosureProperties k) (hK : PreservationProperties k)
    (hA : PowerSeriesMapProperties k) (hT : TorusPresentationProperties k) (hCh : ChainProperties k) (hCB : CommutesWithBall k) (hSm : LogSubmersiveOfLogJacobianUnit k) (hBallTranslationProperties : BallTranslationProperties k)
    (hTC : TorusActsOnCube k) (hBK : BallsPreservePoints k) (hBFam : ExistsBallFamily k) (hCF : BallAppending.CubeProperties k)
    (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hCubePointGoodOfGood : CubePointGoodOfGood k) (hQM : MonomialOverCubePoints k) (hML : MonomialOverNormalizedChart k) : BallAppending.ExistsBallAppend k := by
  intro A B i T N s V C c J' hS hcond hgood'
  have hgood : ∀ z ∈ C.X, IsUnitIn z T → IsLogRegular B.boundaryIdeal z := fun z hz hu => (hgood' z hz hu).1
  have hkeepAll := hBK A B i T N s V C c J' hS hcond
  obtain ⟨m, hmT, hm⟩ := hBFam A B i T N s V C c J' hS hkeepAll
  have hvars : IsAlgIndepGenerators i ![T] := isAlgIndepGenerators_of_adjoin_eq_top i T hS.cube.indep hS.cube.gen
  have hkq : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, Preserves q.τ z := fun z hz q hq =>
    preserves_of_isBallPresentationAt hA (hm z hz q hq).1 (fun y hy hd p hp => hkeepAll z hz y hy hd p hp)
  have hπst : m.StabilizesIdeal C.X (pullback C.X C.π) := by
    intro z hz p hp f hf
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz p hp).2 y hy hzy
    obtain ⟨g0, hg0M, -, hC, hTz, -, -, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    obtain ⟨u, hu, -, hpu⟩ := isUnitMultiple_map_of_isBallTranslation hBallTranslationProperties i A.boundaryIdeal T y z hzy.1 hTz hL p e hball (hL.scales g0 hg0M)
    rw [hC] at hf ⊢
    have := hK.kspan p.τ (hkq z hz p hp) (S := {i g0}) (T := {i g0})
      (by rintro f rfl; intro d; rw [hpu, coeff_C_mul]; exact mem_spanIn_singleton_iff.2 ⟨_, hu d, mul_comm _ _⟩) f hf
    have h := hIc.span (R := z) (I := {i g0})
    refine hasCoeffsIn_mono ?_ this
    rw [h.2.1]; exact h.2.2.1
  have hrad : ∀ l, (m.p l).T = 0 ∨ ∀ R ∈ spec (m.A l), (m.p l).T ∈ monomials (pullback C.X C.π) R := by
    intro l
    refine Or.inr fun z hzA => ?_
    have hz : z ∈ C.X := (m.chart l).2.1 hzA
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨g0, hg0M, -, hC, hTz, hT0, ⟨n, hn⟩, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    rw [hmT l]
    exact mem_monomials_of_pow_mem_spanIn hC (hzy.1 (Subalgebra.mem_map.2 ⟨g0, hg0M.1, rfl⟩)) hTz hT0 n hn
  have hcommT : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, PresentationsCommute z c.tor q := by
    intro z hz q hq
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    obtain ⟨g0, -, -, -, hTz, hT0, -, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    exact seriesCommute_of_isBallTranslation hA hCB hBallTranslationProperties i A.boundaryIdeal T y z hzy.1 hTz hT0 hvars hL q e hball c.tor.τ c.tor.id0
      (keepsAndScalesMonomials_torus hB hV hI hN hCF hK hT hCh hTC hS hz hy hzy)
  have hcomm : ∀ m' ∈ c.M, ∀ z ∈ C.X, ∀ p ∈ m'.presentationsAt z, ∀ q ∈ m.presentationsAt z, PresentationsCommute z p q := by
    intro m' hm' z hz p hp q hq
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    obtain ⟨g0, -, -, -, hTz, hT0, -, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    exact seriesCommute_of_isBallTranslation hA hCB hBallTranslationProperties i A.boundaryIdeal T y z hzy.1 hTz hT0 hvars hL q e hball p.τ p.id0
      (keepsAndScalesMonomials_of_mem_presentationsAt hB hV hI hN hCF hK hIc hCh hS hz hy hzy hm' hp)
  have hunit : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, IsUnitIn z q.T → IsLogSubmersive (pullback C.X C.π) z (wordExpansion [c.tor, q]) := by
    intro z hz q hq hu
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    exact isLogSmooth_wordExpansion_torus_ball hB hV hI hN hCF hK hA hT hCh hTC hBallTranslationProperties hSm hS hgood hz hy hzy hL q e hball (hkq z hz q hq) hu
  have hrat : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, IsUnitIn z q.T → IsRationalAt (pullback C.X C.π) z q.τ := by
    intro z hz q hq hu
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    obtain ⟨-, u, -, y', -, hy', hlb⟩ := hgood' z hz (hball.1 ▸ hu)
    exact isRationalAt_of_isBallTranslation hB hV hI hN hCF hBallTranslationProperties hCubeBlowupLiesOver hCubePointGoodOfGood hQM hML hS hz hy hzy hL q e hball hy'.1 hlb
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
            unit := ?_
            rat := ?_ },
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
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.rat m' h
    · rw [List.mem_singleton] at h; subst h; exact hrat
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
