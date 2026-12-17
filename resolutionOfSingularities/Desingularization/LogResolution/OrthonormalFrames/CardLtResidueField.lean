import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
universe u
namespace Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

theorem cardLtResidueField_mono {P : Type u} [NormedField P] [IsUltrametricDist P] {S T : Set P} (h : S ⊆ T)
    (hT : Desingularization.LogResolution.DeckTransformations.CardLtResidueField T) : Desingularization.LogResolution.DeckTransformations.CardLtResidueField S :=
  ⟨(Cardinal.mk_le_mk_of_subset h).trans_lt hT.1, hT.2⟩

theorem cardLtResidueField_range_comp {k K' K P : Type u} [Field k] [Field K'] [Field K] [Algebra k K'] [Algebra k K]
    [NormedField P] [IsUltrametricDist P] [Algebra k P] (η : K →ₐ[k] P) (f : K' →ₐ[k] K)
    (h : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (η.comp f)) := by
  apply cardLtResidueField_mono _ h
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, rfl⟩

theorem cardLtResidueField_range_pointEmbedding {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
    {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} (L : FieldTower S₀ hj w₀ E) : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range L.η) := by
  refine cardLtResidueField_mono ?_ L.small
  rintro _ ⟨h, rfl⟩
  show L.η h ∈ L.KK
  rw [L.KK_eq]
  exact (le_sup_right : L.η.fieldRange.toSubfield ≤ _) ⟨h, rfl⟩

end Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp
