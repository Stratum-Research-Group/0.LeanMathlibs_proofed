import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.MaximalValuedField
import Desingularization.SemistableReduction.InitialFrames.IsometricTaylorExtension
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames.TaylorEvaluationFrames

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames

theorem finiteZeroPairsOfWound_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hRel : ExistsSeparableRelationGenerators k p) (hLevelTaylorMapProperties : LevelTaylorMapProperties k p .inv) (hLevelHomogeneousPolydisc : LevelIsHomogeneousPolydisc k p .inv) (hSK : TaylorPointEqOrigin k p)
    (hGaussFieldExists : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) (hLR : Desingularization.NonarchimedeanAnalysis.Polydisc.SeparationExtendsBeyondOne k p) (hFH : Desingularization.NonarchimedeanAnalysis.Polydisc.FiberFiniteOfSeparated k p) (hW : UnipotentFrames.DistanceBoundOfWound.{u} p)
    (hT : UniversalPolydiscs.TowerProperties.{u} p) (hUE : UniversalPolydiscs.IsometryExtends.{u}) (hBE : UniversalPolydiscs.ExistsBigExtension.{u} k) : FiniteZeroPairsOfWound k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hFr hsj Y _hD F Δ hΔ
  obtain ⟨-, -, -, h4, h5, h6⟩ := hLevelTaylorMapProperties K P v η n t s j hj hv hFr hsj Y
  obtain ⟨G⟩ := hGaussFieldExists j P Y.T.big
  obtain ⟨β, hβ, hHomogeneousPolydisc⟩ := hLevelHomogeneousPolydisc K P v η n t s j hj hv hFr hsj Y G
  obtain ⟨r, b₃, hB3⟩ := hRel K P η n 0 j (n - j) Y.T hFr.vff.1
  have hsep := hSK K P v η n t s j hj hv hFr hsj Y F r b₃ hB3
  have hFr' := isSeparableTriangularFrame_frameMatrixImage_appendImages Y G h4 h6 β hβ F Δ.b b₃ Δ.b_sep hB3.sep
  have hWin := frameMatrixImage_isWound_of_isWound Y G hW h4 h6 β hβ F Δ hΔ b₃
  have hS1 := isSeparatedAtOne_frameMatrixImage Y G hBE hUE h4 h5 h6 β hβ F Δ b₃ hsep
  obtain ⟨c, hc, hSc⟩ := hLR j P G β hHomogeneousPolydisc F.M (Δ.r + r) (frameMatrixImage Y G F) (appendImages Y G Δ.b b₃) hFr' hWin hS1
  have hFib := hFH j P G β hHomogeneousPolydisc F.M (Δ.r + r) (frameMatrixImage Y G F) (appendImages Y G Δ.b b₃) c hFr' hWin hc hSc
  have hβ' : (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Y.β' := funext hβ
  rw [hβ'] at hFib
  exact setOf_sameBaseValue_finite hT Y.T.big Y.S hj Y.st hFib

end Desingularization.SemistableReduction.AffinoidFrames
