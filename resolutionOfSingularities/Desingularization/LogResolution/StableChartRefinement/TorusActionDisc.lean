import Desingularization.LogResolution.StableChartRefinement.TorusAction
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismAction
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem torusAct_thetaMap (Z : GaussExtension Y) (w : Fin (Z.m + 1) → centerSubalgebraSupAdjoin X.C₁ a) (hw : ∀ i, (w i : Ω) ∈ centerSubalgebraAdjoin k a) (b : Bool)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (Q : ChartDynamics.Point Z) (hQ : Q.1 ∈ X.Lev 1) :
    torusAct Z w (ChartDynamics.thetaMap Z b s Q) = ChartDynamics.thetaMap Z b s (torusAct Z w Q) := by
  have key : ∀ i, X.mΘ b s Q.1 (w i) = Q.1 (w i) := fun i =>
    apply_eq_of_mem_centerOfAdjoin a (centerOfAdjoin_le_centerSubalgebraAdjoin a X.C₁) (centerOfAdjoin_le_centerSubalgebraAdjoin a X.C₁) _ _
      (fun l f₁ f₂ e1 e2 => by
        have h12 : f₁ = f₂ := Subtype.ext (e1.trans e2.symm)
        rw [h12]
        exact (X.moves_apply_eq_of_mem_pointLevel_one Q.1 hQ l f₂ e2).1 b s hs) _ _ rfl (hw i)
  simp only [torusAct, ChartDynamics.thetaMap, key]

theorem torusAct_mem_disc (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω) (Z : GaussExtension Y)
    (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω))
    (hL : D.Lev = ChartDynamics.levelSet Z) (hT : D.Θ = ChartDynamics.thetaMap Z true) (hTi : D.Θi = ChartDynamics.thetaMap Z false) (hE : D.E1 = ChartDynamics.IsConjugateOverChartPoint Z)
    (hb : D.b1 = ChartDynamics.SameChartBall Z) (w : Fin (Z.m + 1) → centerSubalgebraSupAdjoin X.C₁ a) (g₁ : Ω ≃ₐ[k] Ω) (hg : IsTorusAction Z w g₁)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (P₀ P : ChartDynamics.Point Z) (hP₀ : P₀.1 ∈ X.Lev 1)
    (hE1 : ChartDynamics.IsConjugateOverChartPoint Z (ChartDynamics.thetaMap Z true s P₀)) (hP : P ∈ D.disc P₀ s) : torusAct Z w P ∈ D.disc (torusAct Z w P₀) s := by
  simp only [Desingularization.HenselianFunctions.TranslationDynamics.disc, hT, hTi, hb, Set.mem_image, Set.mem_setOf_eq] at hP ⊢
  obtain ⟨Q, hQ, rfl⟩ := hP
  have hQ6 : Q ∈ D.Lev 6 := D.b1_lev _ Q (hE ▸ hE1) (hb ▸ hQ)
  rw [hL] at hQ6
  have hQ1 : Q.1 ∈ X.Lev 1 := pointLevel_subset_pointLevel_of_le X (by norm_num) hQ6.1
  refine ⟨torusAct Z w Q, ?_, (torusAct_thetaMap Z w hg.wT false s hs Q hQ1).symm⟩
  rw [← torusAct_thetaMap Z w hg.wT true s hs P₀ hP₀]
  exact sameChartBall_torusAct hP1 hLF hPointsExtend Z w g₁ hg _ _ hQ

end
end AutomorphismAction
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
