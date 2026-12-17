import Desingularization.LogResolution.PurelyInseparableApproximation.GroundFieldApproximation
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ResidueFieldCardBound

theorem cardLtResidueField_range {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} (T : Desingularization.LogResolution.DeckTransformations.UltrametricSetting p η n n' j) :
    Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) := by
  refine ⟨lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) T.small.1, T.small.2⟩
  rintro _ ⟨h, rfl⟩
  exact T.L_le h

end Desingularization.LogResolution.ArtinSchreierFlows.ResidueFieldCardBound
