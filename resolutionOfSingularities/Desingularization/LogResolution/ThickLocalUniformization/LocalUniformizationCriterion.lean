import Desingularization.LogResolution.ThickLocalUniformization.ChartScalarExtension
import Desingularization.LogResolution.ValuationCharts.PositiveLatticeBasis
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ChartProperties
open Desingularization.LogResolution.ValuationCenters Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.ThickLocalUniformization.ChartProperties.CenterSubalgebra

theorem hasPDegree_of_ringEquiv {p : ℕ} {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) {n : ℕ} (h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p R n) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p S n := by
  obtain ⟨t, ht⟩ := h
  have key : ∀ a : (Fin n → Fin p) → R,
      e (∑ I, pMonomial p t I * a I ^ p) = ∑ I, pMonomial p (e ∘ t) I * e (a I) ^ p := by
    intro a
    simp [pMonomial]
  refine ⟨e ∘ t, fun f => ?_⟩
  obtain ⟨a, ha, hu⟩ := ht (e.symm f)
  refine ⟨fun I => e (a I), by show f = _; rw [← key, ← ha, e.apply_symm_apply], fun b hb => ?_⟩
  have := hu (fun I => e.symm (b I)) (e.injective (by rw [key]; simpa using hb))
  funext I
  rw [← this]
  simp

end Desingularization.LogResolution.ThickLocalUniformization.ChartProperties
