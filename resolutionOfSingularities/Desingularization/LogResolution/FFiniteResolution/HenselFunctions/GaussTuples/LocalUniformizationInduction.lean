import Desingularization.LogResolution.StableTranslationCharts.StableChartDescentAllGrounds
import Desingularization.HahnEmbedding.HahnSeriesAutomorphismConditions
import Desingularization.LogResolution.StableChartRefinement.FormalFlow
import Desingularization.LogResolution.StableChartRefinement.StabilizingChartTheorem
import Desingularization.LogResolution.StableChartRefinement.FlowExtension
import Desingularization.LogResolution.StableChartRefinement.ToricRefinementTower
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
import Desingularization.LogResolution.StableChartRefinement.StabilizingChartCorankInduction
import Desingularization.LogResolution.StableChartRefinement.PushedToricRefinement
import Desingularization.LogResolution.StableChartRefinement.GaussExtension
import Desingularization.LogResolution.AdjoinedVariables.LetterPairsAndTowers
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.PushedRefinement Desingularization.LogResolution.PushedBall.StabilizingChartTheoremCorankSucc Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords

def OutputOfInvariantPointOfCorankSucc : Prop := ∀ {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)),
  ExistsLettersChartAndPushedTower k κ → ExistsLevelAtPushedValuation k (Desingularization.AbsorbingWords.RealHahnSeries κ) → ExistsRefinementDataAfterPush k (Desingularization.AbsorbingWords.RealHahnSeries κ) → ChartConditionsFromPushedChart k (Desingularization.AbsorbingWords.RealHahnSeries κ) → RingConditionsOfTightTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  BallConditionsOfLooseTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ) → ExistsToricRefinementRingConditions k (Desingularization.AbsorbingWords.RealHahnSeries κ) → ToricRefinementPreservesChart k (Desingularization.AbsorbingWords.RealHahnSeries κ) → LiftsCloseMovesOfFull.{u} → HasChartDescent.{u} →
  FlowExtendsToGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) → FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) → TorusInvariantIsGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  Cardinal.aleph0 < Cardinal.mk κ → ∀ {c : ℕ},
  (∀ c' ≤ c, StabilizingChartTheoremAtCorank k (Desingularization.AbsorbingWords.RealHahnSeries κ) c') →
  ∀ (p : ℕ) [Fact p.Prime] [CharP k p] [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)], IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  ∀ {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {n : ℕ}
    (St : FlowConfiguration κg K₀ j T N a n) (t₀ : Fin n) (j₀ : Fin N), AdditiveWords.EntireAdditiveFamilyData (St.family t₀) j₀ →
  ∀ (ω : adjoinTuple K₀ T), (∀ g : Polynomial k, g ≠ 0 → ‖((Polynomial.aeval ω g : adjoinTuple K₀ T) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1) →
    (∀ t, (St.family t).IsSemiInvariant ω) → (St.family t₀).g ω = ω →
  StabilizingChartTheoremCorankSucc.IsInductionLevel κg K₀ T a → corank κg (adjoinTuple K₀ T) = c + 1 →
  ∀ {M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {g : ℝ≥0} {A : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ψ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)},
  StabilizingChartTheoremCorankSucc.IsInductionInput κg K₀ T a M g A Ψ → ExistsStabilizingChart k (Desingularization.AbsorbingWords.RealHahnSeries κ) K₀ j T N a n St M g A Ψ

def ExistsInvariantPointOfCorankPos : Prop := ∀ {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
  {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}, ExistsGaussStartVariable.{u} → FamiliesExtend k (Desingularization.AbsorbingWords.RealHahnSeries κ) → FlowExtendsToGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) → FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  TorusInvariantIsGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) → TorusStability k (Desingularization.AbsorbingWords.RealHahnSeries κ) → Cardinal.aleph0 < Cardinal.mk κ →
  ∀ (p : ℕ) [Fact p.Prime] [CharP k p] [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)], IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  ∀ {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {n : ℕ}
    (St : FlowConfiguration κg K₀ j T N a n), IsInductionLevel κg K₀ T a → 0 < corank κg (adjoinTuple K₀ T) →
  ∀ {M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {g : ℝ≥0} {A : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ψ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)},
    IsInductionInput κg K₀ T a M g A Ψ →
    ∃ (j' : ℕ) (T' : Fin j' → Desingularization.AbsorbingWords.RealHahnSeries κ) (n' : ℕ) (St' : FlowConfiguration κg K₀ j' T' N a n') (t₀ : Fin n') (j₀ : Fin N),
      Nonempty (AdditiveWords.EntireAdditiveFamilyData (St'.family t₀) j₀) ∧
      (∃ ω : adjoinTuple K₀ T', (∀ P : Polynomial k, P ≠ 0 → ‖((Polynomial.aeval ω P : adjoinTuple K₀ T') : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1) ∧
        (∀ t, (St'.family t).IsSemiInvariant ω) ∧ (St'.family t₀).g ω = ω) ∧
      IsInductionLevel κg K₀ T' a ∧ corank κg (adjoinTuple K₀ T') = corank κg (adjoinTuple K₀ T) ∧
      ∃ (M' : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (A' : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Ψ' : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)),
        IsInductionInput κg K₀ T' a M' g A' Ψ' ∧
        (ExistsStabilizingChart k (Desingularization.AbsorbingWords.RealHahnSeries κ) K₀ j' T' N a n' St' M' g A' Ψ' → ExistsStabilizingChart k (Desingularization.AbsorbingWords.RealHahnSeries κ) K₀ j T N a n St M g A Ψ)

def PushedPropertyOfUncountable : Prop := ∀ {k κ : Type u} [Field k] [Field κ] [Algebra k κ], Cardinal.aleph0 < Cardinal.mk κ →
  ExistsTowerWithRadiusBound.{u} → ExistsPushedValuationWithFamilies.{u} → FlowFamilyIsEntireLetter k (Desingularization.AbsorbingWords.RealHahnSeries κ) → FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) → TorusInvariantIsGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  ExistsLettersChartAndPushedTower k κ

section
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ]

theorem localUniformizationInduction_of_uncountable (hUp : ExistsInvariantPointOfCorankPos.{u}) (hStartM : ExistsGaussStartVariable.{u}) (hOutputInvariantPointCorankSucc : OutputOfInvariantPointOfCorankSucc.{u})
    (hTP : ExistsLettersChartAndPushedTower k κ) (hExistsLevelAtPushedValuation : ExistsLevelAtPushedValuation k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hLM : ExistsRefinementDataAfterPush k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hOB : ChartConditionsFromPushedChart k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hTA : RingConditionsOfTightTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hBA : BallConditionsOfLooseTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hTo : ExistsToricRefinementRingConditions k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hCK : ToricRefinementPreservesChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hBS : LiftsCloseMovesOfFull.{u}) (hBack : HasChartDescent.{u})
    (hFamExt : FamiliesExtend k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hAxisFacts : FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hAxisExt : FlowExtendsToGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hTorStab : TorusStability k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hTorELU : TorusInvariantIsGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hrk : Cardinal.aleph0 < Cardinal.mk κ) : StabilizingChartTheoremCorankSucc k (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  intro c hrec κg p _ _ _ _ _ hB K₀ j T hE hAI hHasLocalMonomialization hV hF hcor N a hN ha n St M hM htr g hg A hA Ψ hΨ
  have hS : IsInductionLevel κg K₀ T a := ⟨hE, hAI, hHasLocalMonomialization, hV, hF, hN, ha⟩
  have hC : IsInductionInput κg K₀ T a M g A Ψ := ⟨hM, htr, hg, hA, hΨ⟩
  obtain ⟨j', T', n', St', t₀, j₀, ⟨sd⟩, ⟨ω, hω, hωs, hωf⟩, hS', hcor', M', A', Ψ', hC', hback⟩ :=
    hUp hStartM hFamExt hAxisExt hAxisFacts hTorELU hTorStab hrk p hB St hS (by omega) hC
  exact hback (hOutputInvariantPointCorankSucc κg hTP hExistsLevelAtPushedValuation hLM hOB hTA hBA hTo hCK hBS hBack hAxisExt hAxisFacts hTorELU hrk hrec p hB
    St' t₀ j₀ sd ω hω hωs hωf hS' (hcor'.trans hcor) hC')

end

theorem localUniformizationInduction_of_standingHypotheses (hUp : ExistsInvariantPointOfCorankPos.{u}) (hStartM : ExistsGaussStartVariable.{u}) (hOutputInvariantPointCorankSucc : OutputOfInvariantPointOfCorankSucc.{u})
    (hTPof : PushedPropertyOfUncountable.{u}) (hTow : ExistsTowerWithRadiusBound.{u}) (hPE : ExistsPushedValuationWithFamilies.{u}) (hBS : LiftsCloseMovesOfFull.{u}) (hBack : HasChartDescent.{u})
    (hAL : StandingHypotheses.{u} fun k κ _ _ _ _ => FlowFamilyIsEntireLetter k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hExistsLevelAtPushedValuation : StandingHypotheses.{u} fun k κ _ _ _ _ => ExistsLevelAtPushedValuation k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hLM : StandingHypotheses.{u} fun k κ _ _ _ _ => ExistsRefinementDataAfterPush k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hOB : StandingHypotheses.{u} fun k κ _ _ _ _ => ChartConditionsFromPushedChart k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hTA : StandingHypotheses.{u} fun k κ _ _ _ _ => RingConditionsOfTightTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hBA : StandingHypotheses.{u} fun k κ _ _ _ _ => BallConditionsOfLooseTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hTo : StandingHypotheses.{u} fun k κ _ _ _ _ => ExistsToricRefinementRingConditions k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hCK : StandingHypotheses.{u} fun k κ _ _ _ _ => ToricRefinementPreservesChart k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hFE : StandingHypotheses.{u} fun k κ _ _ _ _ => FamiliesExtend k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hAF : StandingHypotheses.{u} fun k κ _ _ _ _ => FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hFlowExtendsToGaussExtension : StandingHypotheses.{u} fun k κ _ _ _ _ => FlowExtendsToGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hTS : StandingHypotheses.{u} fun k κ _ _ _ _ => TorusStability k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hTorusInvariantIsGaussExtension : StandingHypotheses.{u} fun k κ _ _ _ _ => TorusInvariantIsGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : StabilizingChartTheoremCorankSuccHahn.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk
  exact localUniformizationInduction_of_uncountable hUp hStartM hOutputInvariantPointCorankSucc
    (hTPof hrk hTow hPE (hAL k κ p hrk) (hAF k κ p hrk) (hTorusInvariantIsGaussExtension k κ p hrk))
    (hExistsLevelAtPushedValuation k κ p hrk) (hLM k κ p hrk) (hOB k κ p hrk) (hTA k κ p hrk) (hBA k κ p hrk) (hTo k κ p hrk)
    (hCK k κ p hrk) hBS hBack (hFE k κ p hrk) (hAF k κ p hrk) (hFlowExtendsToGaussExtension k κ p hrk) (hTS k κ p hrk) (hTorusInvariantIsGaussExtension k κ p hrk) hrk

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
