import Desingularization.FunctorialResolution.GoodSetups.BaseChangeOfCharts
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.JetBasisBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.JetsUnderEtaleNeighborhoods
namespace Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasics
universe u

section

open TensorProduct

section

private theorem isBaseChangeData_comp {A K B KB C KC : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB]
    [Algebra B KB] [Algebra A B] [CommRing C] [CommRing KC] [Algebra C KC] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] (φ : K →+* KB) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (ψ : KB →+* KC) (QC : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData C KC)
    (h : _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q QB) (h' : _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData ψ QB QC) : _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData (ψ.comp φ) Q QC := by
  have hφ := h.1
  have hψ := h'.1
  refine ⟨?_, ?_, ?_⟩
  · rw [RingHom.comp_assoc, hφ, ← RingHom.comp_assoc, hψ, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  · rw [h'.2.1, h.2.1, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  · refine h.2.2.elim fun Φ hΦ => ?_
    refine h'.2.2.elim fun Ψ hΨ => ?_
    have hM : ∀ ν x, x ∈ Q.piece ν → φ x ∈ QB.piece ν := fun ν x hx => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.map_mem_gradedPiece_baseChange hΦ hx
    let E : C ⊗[A] Q.bigradedAlgebra ≃ₐ[C] QC.bigradedAlgebra :=
      ((Algebra.TensorProduct.cancelBaseChange A B C C Q.bigradedAlgebra).symm.trans
        (Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[C] C) Φ)).trans Ψ
    refine ⟨E, fun ν x hx c => ?_⟩
    have e1 : Φ ((1 : B) ⊗ₜ Q.generator hx) = QB.generator (hM ν x hx) := by
      apply Subtype.ext
      rw [hΦ, map_one, one_mul]
      rfl
    have e2 : E (c ⊗ₜ Q.generator hx) = Ψ (c ⊗ₜ Φ ((1 : B) ⊗ₜ Q.generator hx)) := by
      show Ψ (Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[C] C) Φ
        ((Algebra.TensorProduct.cancelBaseChange A B C C Q.bigradedAlgebra).symm (c ⊗ₜ Q.generator hx))) = _
      rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul]
      rfl
    rw [e2, e1, hΨ, RingHom.comp_apply]

end

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.isBaseChange_properties : _root_.Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasicProperties.{u} := by
  intro A K B KB _ _ _ _ _ _ _ φ Q QB h
  have hα : ∀ a, φ (algebraMap A K a) = algebraMap B KB (algebraMap A B a) := fun a => RingHom.congr_fun h.1 a
  refine h.2.2.elim fun Φ hΦ => ?_
  have hM : ∀ ν x, x ∈ Q.piece ν → φ x ∈ QB.piece ν := fun ν x hx => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.map_mem_gradedPiece_baseChange hΦ hx
  refine ⟨hM, fun ν => ?_, fun hFG => ?_, fun n₁ hP => ?_, ?_⟩
  · refine le_antisymm (fun z hz => _root_.Desingularization.FunctorialResolution.GoodSetups.mem_span_image_of_isBaseChangeData φ hα QB hM Φ hΦ hz) ?_
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hM ν x hx
  · have : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).mp hFG
    exact (Subalgebra.fg_iff_finiteType _).mpr
      (Algebra.FiniteType.equiv (inferInstance : Algebra.FiniteType B (TensorProduct A B Q.bigradedAlgebra)) Φ)
  · exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.presented_of_map φ Q QB Φ hΦ h.1 hM n₁ hP
  · intro C KC _ _ _ _ _ _ ψ QC h'
    exact isBaseChangeData_comp φ Q QB ψ QC h h'

end

end Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasics
