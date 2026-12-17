import Desingularization.LogResolution.IsometricExtensions.FiberSystem
universe u
namespace Desingularization.LogResolution.FiberSystems.ResidueFieldCardAlgEquiv

theorem cardLtResidueField_range_comp_algEquiv {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] (η : L →ₐ[k] P) (g : P ≃ₐ[k] P)
    (h : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ((g : P →ₐ[k] P).comp η)) := by
  refine ⟨?_, h.2⟩
  have hr : Set.range ((g : P →ₐ[k] P).comp η) = g '' Set.range η := by
    rw [← Set.range_comp]; rfl
  rw [hr, Cardinal.mk_image_eq g.injective]
  exact h.1

theorem cardLtResidueField_mono {P : Type u} [NormedField P] [IsUltrametricDist P] {S T : Set P} (hST : S ⊆ T)
    (h : Desingularization.LogResolution.DeckTransformations.CardLtResidueField T) : Desingularization.LogResolution.DeckTransformations.CardLtResidueField S :=
  ⟨(Cardinal.mk_le_mk_of_subset hST).trans_lt h.1, h.2⟩

end Desingularization.LogResolution.FiberSystems.ResidueFieldCardAlgEquiv
