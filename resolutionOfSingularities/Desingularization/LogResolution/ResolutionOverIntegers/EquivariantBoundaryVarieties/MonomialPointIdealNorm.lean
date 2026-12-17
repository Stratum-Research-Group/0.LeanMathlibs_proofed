import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.StratumLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem idealNorm_eq_sSup {V : PointSpace k K} {J : IdealSheaf k K} {w : LocalSeminorm k K} {R : Subalgebra k K}
    (huniq : ∀ R₀ ∈ V, w.IsCentredAt R₀ → R₀ = R) (hR : R ∈ V) (hc : w.IsCentredAt R) :
    idealNorm V J w = sSup (w.v '' J R) := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R₀, hR₀, hc₀, f, hf, rfl⟩
    rw [huniq R₀ hR₀ hc₀] at hf
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, hc, f, hf, rfl⟩

theorem one_mem_idealSheaf_top {X : PointSpace k K} {π : IdealSheaf k K} (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π) (htop : ⊤ ∈ X) :
    (1 : K) ∈ π ⊤ := by
  obtain ⟨A, hA, hTA, hAX⟩ := exists_isNormalAffineChart_of_mem hX htop
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := hπ A hA hAX
  rw [hS ⊤ hTA]
  have h := mul_mem_spanIn (Algebra.mem_top : f⁻¹ ∈ (⊤ : Subalgebra k K)) (subset_spanIn ⊤ S hfS)
  rwa [inv_mul_cancel₀ hf0] at h

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.StratumLocalization
