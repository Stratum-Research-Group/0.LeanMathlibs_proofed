import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TranscendentalExtensionOfPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ProductAffineLine
open Polynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

theorem spanIn_subset {k L : Type u} [CommRing k] [Field L] [Algebra k L] (R : Subalgebra k L) (S : Set L)
    (hS : S ⊆ (R : Set L)) : spanIn R S ⊆ (R : Set L) := by
  intro f hf
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => exact R.mul_mem a.2 hx

theorem subset_of_isCoherentIdeal {k L : Type u} [CommRing k] [Field L] [Algebra k L] {W : PointSpace k L} {J : IdealSheaf k L}
    (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J) : ∀ R ∈ W, J R ⊆ (R : Set L) := by
  intro R hR
  obtain ⟨⟨s, -, -, hch, hWe⟩, -⟩ := hW
  rw [hWe] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A (hch A hA) (hWe ▸ Set.subset_biUnion_of_mem hA)
  rw [hJS R hRA]
  obtain ⟨q, -, rfl⟩ := hRA
  exact spanIn_subset _ S (fun x hx => Algebra.subset_adjoin (Or.inl (hSA hx)))

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
