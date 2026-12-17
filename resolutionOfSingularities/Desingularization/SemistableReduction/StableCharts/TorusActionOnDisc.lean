import Desingularization.SemistableReduction.StableCharts.TorusWithMultipliers
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismPoints
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem torusAction_actParameter (Z : LaterGaussExtension Y) (w : Fin (Z.m + 1) → productChartRing X.C₁ a) (hw : ∀ i, (w i : Ω) ∈ localizationAtCenterAdjoinRange k a) (b : Bool)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (Q : TowerExtensions.Point Z) (hQ : Q.1 ∈ X.Lev 1) :
    torusAction Z w (TowerExtensions.actParameter Z b s Q) = TowerExtensions.actParameter Z b s (torusAction Z w Q) := by
  have key : ∀ i, X.mΘ b s Q.1 (w i) = Q.1 (w i) := fun i =>
    eq_on_centerAdjoinRange_of_eq_on_tuple a (centerAdjoinRange_le_productChartRing a X.C₁) (centerAdjoinRange_le_productChartRing a X.C₁) _ _
      (fun l f₁ f₂ e1 e2 => by
        have : f₁ = f₂ := Subtype.ext (e1.trans e2.symm)
        rw [this]; exact (X.moves_apply_coordinate_eq Q.1 hQ l f₂ e2).1 b s hs) _ _ rfl (hw i)
  simp only [torusAction, TowerExtensions.actParameter, key]

theorem torusAction_mem_disc (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω) (Z : LaterGaussExtension Y)
    (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω))
    (hL : D.Lev = TowerExtensions.levelSet Z) (hT : D.Θ = TowerExtensions.actParameter Z true) (hTi : D.Θi = TowerExtensions.actParameter Z false) (hE : D.E1 = TowerExtensions.IsConjugateOfLaterIdentity Z)
    (hb : D.b1 = TowerExtensions.SameUnitBall Z) (w : Fin (Z.m + 1) → productChartRing X.C₁ a) (g₁ : Ω ≃ₐ[k] Ω) (hg : IsTorusWithMultipliers Z w g₁)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (P₀ P : TowerExtensions.Point Z) (hP₀ : P₀.1 ∈ X.Lev 1)
    (hE1 : TowerExtensions.IsConjugateOfLaterIdentity Z (TowerExtensions.actParameter Z true s P₀)) (hP : P ∈ D.disc P₀ s) : torusAction Z w P ∈ D.disc (torusAction Z w P₀) s := by
  simp only [Desingularization.HenselianFunctions.TranslationDynamics.disc, hT, hTi, hb, Set.mem_image, Set.mem_setOf_eq] at hP ⊢
  obtain ⟨Q, hQ, rfl⟩ := hP
  have hQ6 : Q ∈ D.Lev 6 := D.b1_lev _ Q (hE ▸ hE1) (hb ▸ hQ)
  rw [hL] at hQ6
  have hQ1 : Q.1 ∈ X.Lev 1 := pointLevel_subset_of_le X (by norm_num) hQ6.1
  refine ⟨torusAction Z w Q, ?_, (torusAction_actParameter Z w hg.wT false s hs Q hQ1).symm⟩
  rw [← torusAction_actParameter Z w hg.wT true s hs P₀ hP₀]
  exact sameUnitBall_torusAction hP1 hLF hPointsExtend Z w g₁ hg _ _ hQ

end
end AutomorphismPoints
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
