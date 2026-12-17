import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.ExtensionFieldTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
universe u

namespace NormSphereCongruence
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem idealNorm_congr (W : PointSpace k K) {J₁ J₂ : IdealSheaf k K} (h : ∀ R ∈ W, J₁ R = J₂ R) (w : LocalSeminorm k K) :
    idealNorm W J₁ w = idealNorm W J₂ w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rwa [← h R hR], rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rwa [h R hR], rfl⟩

theorem normSphere_congr {j j' : ℕ} (F₁ : EquivariantBoundaryVariety k K j) (F₂ : EquivariantBoundaryVariety k K j') (hX : F₁.X = F₂.X)
    (hπ : ∀ R ∈ F₁.X, F₁.π R = F₂.π R) : F₁.normSphere = F₂.normSphere := by
  ext w
  unfold EquivariantBoundaryVariety.normSphere EquivariantBoundaryVariety.tube
  simp only [Set.mem_ofPred_eq]
  rw [idealNorm_congr F₁.X hπ w, hX]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨⟨h1, ?_, h3⟩, h4⟩
    rw [← hπ _ (hX ▸ h1)]
    exact h2
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨⟨h1, ?_, h3⟩, h4⟩
    rw [hπ _ (hX ▸ h1)]
    exact h2

theorem spanIn_one (R : Subalgebra k K) : spanIn R {(1 : K)} = (R : Set K) := by
  ext x
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    change (a : K) * 1 ∈ R
    rw [mul_one]
    exact a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by change x * 1 = x; rw [mul_one]⟩

end NormSphereCongruence
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase
