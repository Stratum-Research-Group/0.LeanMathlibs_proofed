import Desingularization.LogResolution.OrthonormalFrames.BallResidueEvaluation
open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.LogResolution.DeckTransformations.BallResidues
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n n' j : ℕ} {η : K →ₐ[k] P}

noncomputable def frameResidues {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T) : Fin F.M → IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) :=
  fun a => ballResidue (⟨F.x a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (F.x_le a)⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)

lemma ballResidue_coeff_mul_mem_adjoin (T : UltrametricSetting p η n n' j) (F : OrthonormalFlagFrame T) (a : K) (e : P) (he : e ∈ T.K')
    (h1 : ‖e * η a‖ ≤ 1) :
    ballResidue (⟨e * η a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h1⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) ∈ IntermediateField.adjoin (residueSubfield T.K') (range (frameResidues F)) := by
  have hR : e * η a ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η) :=
    Subring.mul_mem _ (Subring.subset_closure (Or.inl he))
      (Subring.subset_closure (Or.inr ⟨a, rfl⟩))
  have hAA : e * η a ∈ T.adjoinRangeClosure := subset_closure hR
  obtain ⟨c, hcR, hcK, hev⟩ := F.aff _ hAA
  exact ballResidue_evalTsum_mem_adjoin T.K' F.x F.x_le ⟨e * η a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h1⟩ c hcR
    (fun I => ⟨(hcK I).1, (hcK I).2.trans h1⟩) hev

end Desingularization.LogResolution.DeckTransformations.BallResidues
