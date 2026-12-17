import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.OneUnit
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedValuationInduction
namespace ToricBallMoves
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def SatisfiesToricHypotheses {L : IntermediateField k Ω} (D : ValuationChart (normValuation Ω) L) {m : ℕ} (Ax : Fin m → FormalFlow L) (z : Fin m → Ω) (Z : Set Ω)
    (β : Fin m → Prop) : Prop :=
  (∀ i, ((Ax i).Sg : Set Ω) ⊆ D.R) ∧ (∀ i, z i ∈ D.R ∧ z i ≠ 0 ∧ ‖z i‖ < 1 ∧ D.IsMonomial (z i) ∧ D.IsGroundMaximalIdealMultiple (z i)) ∧
  (∀ i, ∃ A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, IsAffineModel (normValuation Ω) L A₀ ∧ (A₀ : Set Ω) ⊆ (Ax i).Sg ∧ D.HasMonomialDenominatorsOver A₀) ∧
  (∀ i, ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ (Ax i).τ f = PowerSeries.C f ∧ y ∈ D.R) ∧
  (∀ i, BallMoveExists D (Ax i) (z i) Z) ∧ (∀ i, β i → BallMoveObstructed D (Ax i) (z i) Z)

theorem satisfiesToricHypotheses_of_isToricRefinement (hPt : PointsExtendToToricRefinement k Ω) {L : IntermediateField k Ω} {D D' : ValuationChart (normValuation Ω) L} (hT : IsToricRefinement D D')
    {m : ℕ} {Ax : Fin m → FormalFlow L} {z : Fin m → Ω} {Z : Set Ω} {β : Fin m → Prop} (h : SatisfiesToricHypotheses D Ax z Z β) :
    SatisfiesToricHypotheses D' Ax z Z β := by
  have hLE : D.IsRefinedBy D' := hT.1
  obtain ⟨hSg, hz, hden, hZ, hA, hB⟩ := h
  have hZR : ∀ i, Z ⊆ D.R := fun i y hy => by
    obtain ⟨_, _, _, hy⟩ := hZ i y hy; exact hy
  refine ⟨fun i _ hx => hLE.ring_le (hSg i hx), fun i => ⟨hLE.ring_le (hz i).1, (hz i).2.1, (hz i).2.2.1, hLE.isMonomial (hz i).2.2.2.1,
      let ⟨ϖ, hϖ, g, hg, e⟩ := (hz i).2.2.2.2; ⟨ϖ, hϖ, g, hLE.ring_le hg, e⟩⟩,
    fun i => ?_, fun i y hy => ?_, fun i => ballMoveExists_of_isToricRefinement hPt hT (Ax i) (z i) Z (hSg i) (hz i).1 (hZR i) (hA i),
    fun i hi => ballMoveObstructed_of_isRefinedBy hLE (Ax i) (z i) Z (hSg i) (hz i).1 (hB i hi)⟩
  · obtain ⟨A₀, hA₀, hsub, hD⟩ := hden i
    exact ⟨A₀, hA₀, hsub, hD.trans_isRefinedBy hLE⟩
  · obtain ⟨f, hf, hτ, hyR⟩ := hZ i y hy
    exact ⟨f, hf, hτ, hLE.ring_le hyR⟩

end ToricBallMoves

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.ToricBallMoves

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsToricRefinementRingAlphaBeta_of_flowRingFormIffBallForm (hRB : FlowRingFormIffBallForm k Ω) (hRingFormsToric : FlowRingFormsOfToricRefinement k Ω) (hPt : PointsExtendToToricRefinement k Ω) : ExistsToricRefinementRingAlphaBeta k Ω := by
  intro _ _ _ hBig L C m Ax z Z β hSg hz hden hZ hA hB
  have hG : SatisfiesToricHypotheses C Ax z Z β := ⟨hSg, hz, hden, hZ, fun i => hA i, fun i hi => hB i hi⟩
  have key : ∀ n, n ≤ m → ∃ D : ValuationChart (normValuation Ω) L, Relation.ReflTransGen IsToricRefinement C D ∧ SatisfiesToricHypotheses D Ax z Z β ∧
      ∀ i : Fin m, i.val < n → FlowCoeffsIntegral (Ax i) D (z i) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨C, .refl, hG, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨D, hCD, hGD, hαD⟩ := ih (Nat.le_of_succ_le hn)
      let i₀ : Fin m := ⟨n, hn⟩
      obtain ⟨hzR, hz0, hz1, hzM, hzF⟩ := hGD.2.1 i₀
      have hrb := hRB hBig L (Ax i₀) D ⟨z i₀, hzR⟩ Z (hGD.1 i₀) hz0 hz1 hzF hzM (hGD.2.2.1 i₀) (hGD.2.2.2.1 i₀)
      obtain ⟨D', hT, hα'⟩ := hrb.2.1 (hGD.2.2.2.2.1 i₀ ⟨z i₀, hzR⟩ rfl)
      refine ⟨D', hCD.tail hT, satisfiesToricHypotheses_of_isToricRefinement hPt hT hGD, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · obtain ⟨hzRi, -, hz1i, -⟩ := hGD.2.1 i
        exact (hRingFormsToric hBig.ground L (Ax i) D D' (z i) hT hzRi hz1i (hαD i h)).1
      · have : i = i₀ := Fin.ext h
        subst this; exact hα'
  obtain ⟨D, hCD, hGD, hα⟩ := key m le_rfl
  refine ⟨D, hCD, fun i => ⟨hα i i.2, fun hβ => ?_⟩⟩
  obtain ⟨hzR, hz0, hz1, hzM, hzF⟩ := hGD.2.1 i
  have hrb := hRB hBig L (Ax i) D ⟨z i, hzR⟩ Z (hGD.1 i) hz0 hz1 hzF hzM (hGD.2.2.1 i) (hGD.2.2.2.1 i)
  obtain ⟨S, hS, hSb⟩ := hGD.2.2.2.2.2 i hβ
  exact (hrb.2.2 (hα i i.2)).2 ⟨S, hS, hSb ⟨z i, hzR⟩ rfl⟩

end PushedValuationInduction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
