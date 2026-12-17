import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TorusElement
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace PointsUnderAutomorphisms
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem torusAction_theta (Z : LaterGaussExtension Y) (w : Fin (Z.m + 1) → productChartRing X.C₁ a) (hw : ∀ i, (w i : Ω) ∈ localizedAdjoinRange k a) (b : Bool)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (Q : BallDynamics.ChartPoint Z) (hQ : Q.1 ∈ X.Lev 1) :
    torusAction Z w (BallDynamics.theta Z b s Q) = BallDynamics.theta Z b s (torusAction Z w Q) := by
  have key : ∀ i, X.mΘ b s Q.1 (w i) = Q.1 (w i) := fun i =>
    algHom_eq_of_mem_localizedAdjoinRange a (localizedAdjoinRange_le_productChartRing a X.C₁) (localizedAdjoinRange_le_productChartRing a X.C₁) _ _
      (fun l f₁ f₂ e1 e2 => by
        have h12 : f₁ = f₂ := Subtype.ext (e1.trans e2.symm)
        rw [h12]
        exact (X.map_apply_eq_of_eq_param Q.1 hQ l f₂ e2).1 b s hs) _ _ rfl (hw i)
  simp only [torusAction, BallDynamics.theta, key]

theorem torusAction_mem_domain (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hPointsExtend : ChartPointsExtendToHenselization k Ω) (Z : LaterGaussExtension Y)
    (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω))
    (hL : D.Lev = BallDynamics.level Z) (hT : D.Θ = BallDynamics.theta Z true) (hTi : D.Θi = BallDynamics.theta Z false) (hE : D.E1 = BallDynamics.IsConjugateOverGenericPoint Z)
    (hb : D.b1 = BallDynamics.SameUnitBall Z) (w : Fin (Z.m + 1) → productChartRing X.C₁ a) (g₁ : Ω ≃ₐ[k] Ω) (hg : IsTorusElement Z w g₁)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (P₀ P : BallDynamics.ChartPoint Z) (hP₀ : P₀.1 ∈ X.Lev 1)
    (hE1 : BallDynamics.IsConjugateOverGenericPoint Z (BallDynamics.theta Z true s P₀)) (hP : P ∈ D.domain P₀ s) : torusAction Z w P ∈ D.domain (torusAction Z w P₀) s := by
  simp only [ThetaDynamics.domain, hT, hTi, hb, Set.mem_image, Set.mem_setOf_eq] at hP ⊢
  obtain ⟨Q, hQ, rfl⟩ := hP
  have hQ6 : Q ∈ D.Lev 6 := D.b1_lev _ Q (hE ▸ hE1) (hb ▸ hQ)
  rw [hL] at hQ6
  have hQ1 : Q.1 ∈ X.Lev 1 := level_subset_of_le X (by norm_num) hQ6.1
  refine ⟨torusAction Z w Q, ?_, (torusAction_theta Z w hg.wT false s hs Q hQ1).symm⟩
  rw [← torusAction_theta Z w hg.wT true s hs P₀ hP₀]
  exact sameUnitBall_torusAction hP1 hLF hPointsExtend Z w g₁ hg _ _ hQ

end
end PointsUnderAutomorphisms
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
