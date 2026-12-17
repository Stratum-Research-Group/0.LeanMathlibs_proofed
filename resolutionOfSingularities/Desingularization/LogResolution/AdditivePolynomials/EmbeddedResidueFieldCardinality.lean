import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
universe u
namespace Desingularization.LogResolution.AnalyticFrames.EmbeddedRangeCardinal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem cardLtResidueField_range_comp_embedding (E : Desingularization.LogResolution.DeckTransformations.BigIsometricExtension k P) {η : K →ₐ[k] P} (h : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) :
    Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (E.i.comp η)) := by
  have hR : Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) :=
    Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.mk_normResidueField_le_of_norm_map_eq (E.i : P →+* E.Q) E.iso
  have e1 : Cardinal.mk (Set.range (E.i.comp η)) = Cardinal.mk (Set.range η) := by
    rw [Cardinal.mk_range_eq ((E.i.comp η : K →ₐ[k] E.Q) : K → E.Q) (E.i.comp η).toRingHom.injective,
      Cardinal.mk_range_eq (η : K → P) η.toRingHom.injective]
  obtain ⟨h1, h2⟩ := h
  exact ⟨e1 ▸ lt_of_lt_of_le h1 hR, lt_of_lt_of_le h2 hR⟩

end Desingularization.LogResolution.AnalyticFrames.EmbeddedRangeCardinal
