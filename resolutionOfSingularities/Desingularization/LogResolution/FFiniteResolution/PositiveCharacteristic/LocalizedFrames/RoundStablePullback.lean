import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundMemberPrincipal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace PointwiseLogOrderReductionSucc
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStableIdeal_pullback_of_isRound (Fm : FamilyProperties k) (Cc : OrderCalculus k) (h4 : RoundTubeProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}
    {s V H aG bG cG M e C c₀ c₁} (hcube : IsCubeOneVariable A B i T N)
    (round : IsBallRound A B i T N s V H aG bG cG M e C c₀ c₁) (hs : A.IsStable s) {a b : IdealSheaf k A.K} (ha : A.IsStable a)
    (hb : A.IsStable b) (prV : ∀ y ∈ V, IsPrincipalAt (pullback A.space (mulIdeal a b)) y) :
    c₁.IsStableIdeal C.X (pullback B.space (pullbackIdeal i A.space a)) ∧ c₁.IsStableIdeal C.X (pullback B.space (pullbackIdeal i A.space b)) := by
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  have RT := h4 A B i T N s V H aG bG cG M e C c₀ c₁ round
  have hPa : ∀ z ∈ C.X, IsPrincipalAt (pullback B.space (pullbackIdeal i A.space a)) z :=
    RT.2.2.2.2.2.1 a ha.1 (fun y hy => ((Cc.cn.pr_mul hs.1 ha.1 hb.1 (round.rad.op.1 hy)).1 (prV y hy)).1)
  have hPb : ∀ z ∈ C.X, IsPrincipalAt (pullback B.space (pullbackIdeal i A.space b)) z :=
    RT.2.2.2.2.2.1 b hb.1 (fun y hy => ((Cc.cn.pr_mul hs.1 ha.1 hb.1 (round.rad.op.1 hy)).1 (prV y hy)).2)
  exact ⟨RT.2.2.2.1 _ (CF.2.2.2.1 a ha) hPa, RT.2.2.2.1 _ (CF.2.2.2.1 b hb) hPb⟩

theorem exp_neg_one_pow_le_of_isRadiusFunction (L : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} {V : BirationalSpace k A.K} {H aG bG cG : IdealSheaf k A.K} {M e : ℕ}
    (hbG : A.IsStable bG) (rad : IsRadiusFunction A s V H aG bG cG M e) (G : A.Point → ℝ)
    (hg : ∀ w ∈ A.F.tube V, 0 < G w ∧ G w ^ M * A.idealNorm bG w = A.idealNorm aG w) {M₀ : ℕ}
    (hM₀ : ∀ w ∈ A.F.normalizedTube, Real.exp (-1) ^ M₀ ≤ A.idealNorm aG w) {N : ℕ} (hN : M₀ ≤ N) :
    ∀ w ∈ A.F.normalizedTube, w ∈ A.F.tube V → Real.exp (-1) ^ N ≤ G w := by
  intro w hw hV
  obtain ⟨g0, geq⟩ := hg w hV
  have g1 := (rad.num w hV _ g0.le geq).1
  have hX : w ∈ A.F.tube A.space := hw.1
  have h := le_of_pow_mul_eq_of_le rad.pos g0.le g1 (idealNorm_nonneg L A hbG hX) (idealNorm_le_one L A hbG hX) geq (hM₀ w hw)
  have e1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  exact (pow_le_pow_of_le_one (Real.exp_pos _).le e1 hN).trans h
end PointwiseLogOrderReductionSucc
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
