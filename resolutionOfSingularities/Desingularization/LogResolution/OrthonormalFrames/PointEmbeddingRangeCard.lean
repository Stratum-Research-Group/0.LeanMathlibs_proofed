import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
universe u
namespace Desingularization.LogResolution.FrameConstructions.ResidueFieldCardPointEmbedding
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem cardLtResidueField_range_pointEmbedding (Y : TaylorData L) : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range L.η) := by
  have hsub : Set.range L.η ⊆ (L.KK : Set E.Q) := by
    rintro _ ⟨h, rfl⟩
    exact Y.L_le h
  exact ⟨(Cardinal.mk_le_mk_of_subset hsub).trans_lt L.small.1, L.small.2⟩

end Desingularization.LogResolution.FrameConstructions.ResidueFieldCardPointEmbedding
