import Desingularization.LogResolution.FFiniteResolution.GroundChange.PolydiscHull
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroundTies
import Desingularization.LogResolution.OrthonormalFrames.AnchorData
import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
open scoped NNReal
open MvPowerSeries
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization

section
variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ExistsAlgEquivEvalSeriesMapOfCardLt : Prop :=
  CharP k p → ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : Ground p K v) (ι : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (_hj : j ≤ n)
    (S : TangentModelData p ι t j), (∀ g, ‖ι g‖ = v g) → Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ι) → GroundFrame p G t s e' → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
    ∀ a : Fin n → P, (∀ m, ‖a m‖ < 1) → ∃ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ ∀ h : S.M, g (ι h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)

def BlockNormConjInvariantOfCardLt : Prop :=
  CharP k p → ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : Ground p K v) (ι : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (hj : j ≤ n)
    (S : TangentModelData p ι t j), (∀ g, ‖ι g‖ = v g) → Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ι) → GroundFrame p G t s e' → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
    ∀ (a : Fin n → P) (g : P ≃ₐ[k] P), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → (∀ x, ‖g x‖ = ‖x‖) → (∀ h : S.M, g (ι h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) →
    ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
      blockNorm S hj (fun m => a (Fin.castLE hj m)) (fun s => g (c s)) h = blockNorm S hj 0 c h

def ExistsApproxSubgroundHomOfCardLt : Prop :=
  ∀ (K P₀ : Type u) [Field K] [Algebra k K] [NormedField P₀] [IsUltrametricDist P₀] [Algebra k P₀]
    (v : Valuation K ℝ≥0) (G : Ground p K v) (ι₀ : K →ₐ[k] P₀) (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (hj : j ≤ n)
    (S₀ : TangentModelData p ι₀ t j) (κ : QuotientKind) (w₀ β₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀),
    (∀ g, ‖ι₀ g‖ = v g) → Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ι₀) → GroundFrame p G t s e' → s ≤ j → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P₀ → S₀.HasNormDetectingFibers → FiberSeriesNearConstant S₀ s e' → IsQuotientCoordinates S₀ hj κ w₀ β₀ →
    ∃ (a' : ℕ) (kst : Subfield K) (hle : ∀ c ∈ kst, c ∈ S₀.M) (e0 e'' : ℕ) (s0 : Fin e0 → kst)
      (ss : Fin e'' → kst) (sg0 : Fin e'' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀) (al0 : kst →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀) (ρ : ℝ),
      ρ < 1 ∧
      kst = Subfield.closure ((Set.range fun c : G.kap => (c : K) ^ p ^ a') ∪ Set.range fun i => (s0 i : K)) ∧
      (∀ i, ∃ (i' : Fin G.e) (m : Fin n), (m : ℕ) < j ∧ (s0 i : K) = G.s i' ∧ t m = G.s i') ∧
      e'' = s + e' - max j s ∧
      (∀ b : Fin e'', ∃ m : Fin n, (m : ℕ) = max j s + b ∧ (ss b : K) = t m ^ p ^ a') ∧
      Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss) ∧ (∃ S : Finset K, Subfield.closure ((kst : Set K) ∪ (S : Set K)) = ⊤) ∧
      (∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sg0 b) ∧ CoeffNormLeOne (sg0 b)) ∧ (∀ c, CoeffNormLeOne (al0 c)) ∧ (∀ b, al0 (ss b) = sg0 b) ∧
      (∀ c : kst, Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ ⟨(c : K), hle _ c.2⟩ - baseToAll hj (subst w₀ (al0 c))) ≤ ρ) ∧
      (∀ i, S₀.Φ ⟨(s0 i : K), hle _ (s0 i).2⟩ = baseToAll hj (subst w₀ (al0 (s0 i)))) ∧
      ∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ ⟨(ss b : K), hle _ (ss b).2⟩ - baseToAll hj (subst w₀ (sg0 b))) ≤ ρ

end
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
open Desingularization.LogResolution.ThickLocalUniformization

theorem existsAnchor_of_existsApproxSubgroundHomOfCardLt (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] (hA : AnchorMovingBasis.ExistsApproxSubgroundHomOfCardLt k p) :
    Desingularization.LogResolution.DeckTransformations.AnchorData.ExistsAnchor k p := by
  intro K P₀ _ _ _ _ _ v G ι₀ n t s e' j hj S₀ κ w₀ β₀ hι hsm hFr hsj hB hJ hH hS
  exact hA K P₀ v (groundFieldToGroundData G) ι₀ n t s e' j hj S₀ κ w₀ β₀ hι hsm (isFrame_groundFieldToGroundData hFr) hsj hB hJ hH hS

theorem isSepBasis_of_isPBasis {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p]
    {n : ℕ} {t : Fin n → K} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) : Desingularization.LogResolution.AlgClosedValuedFields.IsSeparatingBasis k t := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  unfold Desingularization.LogResolution.AlgClosedValuedFields.IsSeparatingBasis Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis
  rw [ringExpChar.eq K p]
  exact h

theorem existsAlgEquivEvalSeriesMapOfCardLt_of_isometriesTransitive (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] (hB : Desingularization.LogResolution.AnalyticFrames.IsometriesTransitiveOnBlocksOfSeparatingBasis k p) :
    AnchorMovingBasis.ExistsAlgEquivEvalSeriesMapOfCardLt k p := by
  intro hch K P _ _ _ _ _ v G ι n t s e' j hj S hι hsm hF hBig a ha
  exact (hB K P v (groundDataToGroundField G) ι hF.vff hF.thick hι hsm n t j hj S hBig (isSepBasis_of_isPBasis hF.pb)).2.2.2 a ha

theorem blockNormConjInvariantOfCardLt_of_blockNormTranslationInvariant (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] (hB : Desingularization.LogResolution.DeckTransformations.BlockNormTranslationInvariant k p) :
    AnchorMovingBasis.BlockNormConjInvariantOfCardLt k p := by
  intro hch K P _ _ _ _ _ v G ι n t s e' j hj S hι hsm hF hBig
  exact hB K P v (groundDataToGroundField G) ι hF.vff hF.thick hι hsm n t j hj S hBig (isSepBasis_of_isPBasis hF.pb)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
