import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.LevelSeriesRoot
import Desingularization.SemistableReduction.InitialFrames.LevelTaylorMap
import Desingularization.SemistableReduction.InitialFrames.FiberNormAtOrigin
import Desingularization.SemistableReduction.OrthonormalFrames.TaylorPoints
import Desingularization.SemistableReduction.TaylorPolydiscs.UniqueTaylorMap
import Desingularization.SemistableReduction.TaylorPolydiscs.TowerProperties
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem isometryActsAsTaylorPoint {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : DiscQuotientKind) : IsometryActsAsTaylorPoint k p κ := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hs Y E σ hσ
  have hLevelTaylorMap := levelTaylorMapProperties (k := k) (p := p) κ K P v η n t s j hj hv hF hs Y
  exact BasisSpanApproximation.exists_root_levelSeries_and_algEquiv_eq_on_levelField UniversalPolydiscs.towerProperties UniversalPolydiscs.taylorMapUniquenessDisplacement (taylorPoints_of_taylorMapUniquenessDisplacement UniversalPolydiscs.taylorMapUniquenessDisplacement)
    (fun h => (hLevelTaylorMap.2.1 h).1) E σ hσ

theorem fiberNormInvariantUnderCoeffFieldIsometry {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBC : FiberCombinationSupNormEqAtConjugatePoint k p) : FiberCombinationSupNormInvariantUnderCoeffIsometry k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hs Y E S' hBCs σ hσ r c h'
  have := BasisSpanApproximation.completeSpace_of_sphericallyComplete E.big.sph
  have hLevelTaylorMap := levelTaylorMapProperties (k := k) (p := p) .inv K P v η n t s j hj hv hF hs Y
  obtain ⟨a, g, ha, hgG, hw, htay, hKj⟩ :=
    isometryActsAsTaylorPoint (k := k) (p := p) .inv K P v η n t s j hj hv hF hs Y E σ hσ
  have hgiso : ∀ x, ‖g x‖ = ‖x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact BasisSpanApproximation.norm_eq_of_norm_sub_lt (by rw [norm_sub_rev]; exact hgG x hx)
  have hΦ : ∀ h : S'.M, g ((E.i.comp η) h) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero n a) (S'.Φ h) := by
    intro h
    have hm : (h : K) ∈ Y.S.M := hBCs.1 ▸ h.2
    obtain ⟨hx, htj⟩ := hLevelTaylorMap.2.1 ⟨h, hm⟩
    rw [hBCs.2 ⟨h, hm⟩ h rfl, ← htj]
    exact htay ⟨_, hx⟩
  have hext : (fun m => extendByZero n a (Fin.castLE hj m)) = a :=
    funext (BasisSpanApproximation.extendByZero_castLE E a)
  have hsame : HasSameFiberSupNorms S' hj a 0 := by
    have h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → E.Q) := fun m => by simp
    refine (Y.st.sepE E S' hBCs a 0 ha h0).1 fun m => ?_
    rw [hw m, BasisSpanApproximation.evalAt_zero, constantCoeff_map, (Y.st.quot.1 m).2, map_zero]
  have hgN : ∀ c' : Fin r → E.Q,
      fiberCombinationSupNorm S' hj 0 (fun s => g (c' s)) h' = fiberCombinationSupNorm S' hj 0 c' h' := by
    intro c'
    have h1 := hBC K E.Q v (E.i.comp η) hF.vff hF.thick
      (fun x => by rw [AlgHom.comp_apply, E.iso]; exact hv x) n t j hj S' E.big hF.sep
      (extendByZero n a) g (BasisSpanApproximation.norm_extendByZero_lt_one E ha) hgiso hΦ r c' h'
    rw [hext] at h1
    rw [← h1, hsame.2]
  let γ : E.Q ≃ₐ[k] E.Q := σ.trans g.symm
  have hγ : IsIsometryFixing (E.i '' Y.Kj) γ := by
    refine ⟨fun x => ?_, ?_⟩
    · show ‖g.symm (σ x)‖ = ‖x‖
      rw [← hgiso (g.symm (σ x)), AlgEquiv.apply_symm_apply, hσ.1]
    · rintro _ ⟨y, hy, rfl⟩
      show g.symm (σ (E.i y)) = E.i y
      rw [← hKj y hy, AlgEquiv.symm_apply_apply]
  have hK := (fiberNormAtOriginEqLevelNorm_of_levelTaylorMapProperties (k := k) (p := p) .inv (levelTaylorMapProperties .inv) K P v η n t s j hj hv hF hs
    Y E S' hBCs).2.2 γ hγ r c h'
  have e : (fun s => σ (c s)) = fun s => g (γ (c s)) := by
    funext s
    show σ (c s) = g (g.symm (σ (c s)))
    rw [AlgEquiv.apply_symm_apply]
  rw [e, hgN, hK]

end Desingularization.SemistableReduction.AffinoidFrames
