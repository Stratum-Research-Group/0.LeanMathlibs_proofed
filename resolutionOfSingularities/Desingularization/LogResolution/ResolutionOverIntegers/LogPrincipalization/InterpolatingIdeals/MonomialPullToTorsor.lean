import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.TrivialGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OrderFunction
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]

theorem mem_comapBase {R : Subalgebra Λ K₂} {y : K} : y ∈ comapBase (K := K) R ↔ algebraMap K K₂ y ∈ R := Iff.rfl

theorem isUnitIn_comapBase_of_isUnitIn_algebraMap {R : Subalgebra Λ K₂} {x : K} (h : IsUnitIn R (algebraMap K K₂ x)) : IsUnitIn (comapBase (K := K) R) x :=
  ⟨mem_comapBase.2 h.1, fun hx => h.2.1 (by rw [hx, map_zero]), mem_comapBase.2 (by rw [map_inv₀]; exact h.2.2)⟩

theorem isUnitIn_algebraMap_of_isUnitIn_comapBase {R : Subalgebra Λ K₂} {x : K} (h : IsUnitIn (comapBase (K := K) R) x) : IsUnitIn R (algebraMap K K₂ x) :=
  ⟨mem_comapBase.1 h.1, (map_ne_zero _).2 h.2.1, by rw [← map_inv₀]; exact mem_comapBase.1 h.2.2⟩

theorem dominates_comapBase {R' R₂ : Subalgebra Λ K₂} (h : Dominates R' R₂) :
    Dominates (comapBase (K := K) R') (comapBase (K := K) R₂) := by
  refine ⟨fun x hx => mem_comapBase.2 (h.1 (mem_comapBase.1 hx)), fun x hx => ?_⟩
  have h' : algebraMap K K₂ x ∈ nonUnitsIn R' := h.2 ⟨mem_comapBase.1 hx.1, fun hu => hx.2 (isUnitIn_comapBase_of_isUnitIn_algebraMap hu)⟩
  exact ⟨mem_comapBase.2 h'.1, fun hu => h'.2 (isUnitIn_algebraMap_of_isUnitIn_comapBase hu)⟩

theorem algebraMap_mem_spanIn_singleton {R : Subalgebra Λ K₂} {m x : K} (h : x ∈ spanIn (comapBase (K := K) R) {m}) :
    algebraMap K K₂ x ∈ spanIn R {algebraMap K K₂ m} := by
  unfold spanIn at h ⊢
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at h ⊢
  obtain ⟨a, rfl⟩ := h
  refine ⟨⟨algebraMap K K₂ a, mem_comapBase.1 a.2⟩, ?_⟩
  rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem spanIn_mono {R R' : Subalgebra Λ K} (h : R ≤ R') {S : Set K} : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  rw [← ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le h S]
  exact Submodule.subset_span hx

theorem pullback_subset_of_dominates {X : PointSpace Λ K} {J : IdealSheaf Λ K} {R R₀ : Subalgebra Λ K} (h : Dominates R₀ R) :
    pullback X J R ⊆ pullback X J R₀ := by
  intro x hx
  have hx' := spanIn_mono h.1 hx
  have hS : ({f | ∃ R₁ ∈ X, Dominates R R₁ ∧ f ∈ J R₁} : Set K) ⊆
      {f | ∃ R₁ ∈ X, Dominates R₀ R₁ ∧ f ∈ J R₁} := by
    rintro f ⟨R₁, hR₁, hd, hf⟩
    exact ⟨R₁, hR₁, RadiusTorsor.dominates_trans h hd, hf⟩
  exact Submodule.span_mono hS hx'

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading
