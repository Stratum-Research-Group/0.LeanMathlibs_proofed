import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DivisibleLocusBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizationAtCenters
universe u

namespace IdealPower
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem idealPow_mono {I I' : IdealSheaf k K} {R : Subalgebra k K} (h : I R ⊆ I' R) (n : ℕ) : idealPow I n R ⊆ idealPow I' n R := by
  intro x hx
  have hle : Submodule.span R (I R) ≤ Submodule.span R (I' R) := Submodule.span_mono h
  exact (pow_le_pow_left' hle n) hx

theorem idealPow_congr {I I' : IdealSheaf k K} {R : Subalgebra k K} (h : I R = I' R) (n : ℕ) : idealPow I n R = idealPow I' n R := by
  show ((Submodule.span R (I R) ^ n : Submodule R K) : Set K) = ((Submodule.span R (I' R) ^ n : Submodule R K) : Set K)
  rw [h]

theorem pullback_mono {W : PointSpace k K} {I I' : IdealSheaf k K} (h : ∀ R ∈ W, I R ⊆ I' R) (S : Subalgebra k K) :
    pullback W I S ⊆ pullback W I' S := by
  apply Submodule.span_mono
  rintro f ⟨R, hR, hd, hf⟩
  exact ⟨R, hR, hd, h R hR hf⟩

theorem idealPow_mul (I : IdealSheaf k K) (R : Subalgebra k K) (m n : ℕ) : idealPow I (m * n) R = idealPow (idealPow I m) n R := by
  show ((Submodule.span R (I R) ^ (m * n) : Submodule R K) : Set K) =
    ((Submodule.span R (((Submodule.span R (I R)) ^ m : Submodule R K) : Set K)) ^ n : Submodule R K)
  rw [Submodule.span_eq, pow_mul]
end IdealPower

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
