import Desingularization.SemistableReduction.LevelModels.StableIdeals.SeparatingBlowup
import Desingularization.SemistableReduction.SncBlowups.ClosureIdealProducts
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.InvariantOpenLevelFrame
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.FrameTransport
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.Strata.StratumClosureCutOverAlgClosed
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings
universe u

theorem closureIdealProd_eq_listProdClosureIdeal {kk K : Type u} [Field kk] [Field K] [Algebra kk K] (l : List (Subalgebra kk K)) :
    Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l = Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal a) (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l) = Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal a) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l)
    rw [ih]

theorem exists_sameUniformizerFrame_normalizedBlowup (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p]
    (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K)
    (hG : Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting B φ E) (hI : B.IsStableIdeal I) (hIso : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I) :
    ∃ (F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X) (pp : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F') (hπ : F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ) (fx : Desingularization.SemistableReduction.LevelSubrings.FixesUniformizer c' B.ϖ)
      (uv : Desingularization.SemistableReduction.LevelSubrings.RelativeLogSubmersiveAtVertical c' B.ϖ), F'.X = Desingularization.LogRegularModels.normalizedBlowup B.space I ∧ Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' I ∧
      Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F' c' pp hπ fx uv) (Desingularization.LogRegularModels.pullback B.space φ) (fun l => Desingularization.LogRegularModels.pullback B.space (E l)) ∧
      (∀ ξ r, Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F' c' pp hπ fx uv) (Desingularization.LogRegularModels.pullback B.space φ) ξ r ↔ ξ ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r) ∧
      ∀ J, B.IsStableIdeal J → (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F' c' pp hπ fx uv).IsStableIdeal (Desingularization.LogRegularModels.pullback B.space J) := by
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hNv := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var B.F.var hI.1.1
  have hW : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I) := hNv.1
  have hWinv : B.F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup B.space I) := hNv.2.2.2 B.F.G B.F.inv hI.1.2.1
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.invariantOpenIsLevelFrame p kk B φ N E I (Desingularization.LogRegularModels.normalizedBlowup B.space I) hG hI hIso (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hV hW) hWinv ⟨⊤, hV.top hW⟩

theorem isStableIdeal_closureIdeal_of_isStratumGenericPoint (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p]
    (B₁ : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ₁ : Desingularization.LogRegularModels.IdealSheaf kk B₁.K) {N : ℕ} (E₁ : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B₁.K) (hG : Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting B₁ φ₁ E₁)
    (ξ' : Subalgebra kk B₁.K) (r' : ℕ) (hs : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B₁ φ₁ ξ' r') (hr : 0 < r') :
    B₁.IsStableIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ') ∧ ∀ R ∈ B₁.space, Desingularization.LogRegularModels.IsRegularWithNormalCrossings B₁.F.π R → Desingularization.LogRegularModels.IsMonomialIdeal B₁.F.π (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ') R :=
  have h := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumClosureCut_of_isAlgClosed p kk B₁ φ₁ N E₁ ξ' r' hG hs hr
  ⟨h.2.2.1, h.2.2.2.1⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
