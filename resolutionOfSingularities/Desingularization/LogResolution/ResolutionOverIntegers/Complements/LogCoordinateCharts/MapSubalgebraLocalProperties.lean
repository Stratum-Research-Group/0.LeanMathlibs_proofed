import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] (φ : K ≃ₐ[k] K')

def mapSubalgebra (R : Subalgebra k K) : Subalgebra k K' := R.map φ.toAlgHom

theorem mem_mapSubalgebra_iff {R : Subalgebra k K} {x : K'} : x ∈ mapSubalgebra φ R ↔ φ.symm x ∈ R := by
  unfold mapSubalgebra; rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨_, h, by simp⟩

theorem apply_mem_mapSubalgebra_iff {R : Subalgebra k K} {x : K} : φ x ∈ mapSubalgebra φ R ↔ x ∈ R := by
  rw [mem_mapSubalgebra_iff]; simp

theorem mapSubalgebra_symm_mapSubalgebra (R : Subalgebra k K) : mapSubalgebra φ.symm (mapSubalgebra φ R) = R := by
  ext x; rw [mem_mapSubalgebra_iff, mem_mapSubalgebra_iff]; simp

theorem mapSubalgebra_mapSubalgebra_symm (R : Subalgebra k K') : mapSubalgebra φ (mapSubalgebra φ.symm R) = R := by
  ext x; rw [mem_mapSubalgebra_iff, mem_mapSubalgebra_iff]; simp

theorem comap_mapSubalgebra (R : Subalgebra k K) : (mapSubalgebra φ R).comap φ.toAlgHom = R := by
  ext x; rw [Subalgebra.mem_comap]; exact apply_mem_mapSubalgebra_iff φ

theorem mapSubalgebra_le_mapSubalgebra_iff {R R' : Subalgebra k K} : mapSubalgebra φ R ≤ mapSubalgebra φ R' ↔ R ≤ R' := by
  constructor
  · intro h x hx; exact (apply_mem_mapSubalgebra_iff φ).1 (h ((apply_mem_mapSubalgebra_iff φ).2 hx))
  · intro h x hx; exact (mem_mapSubalgebra_iff φ).2 (h ((mem_mapSubalgebra_iff φ).1 hx))

theorem mem_image_iff_symm_mem {S : Set K} {x : K'} : x ∈ (φ : K → K') '' S ↔ φ.symm x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨_, h, by simp⟩

theorem image_symm_image (S : Set K) : (φ.symm : K' → K) '' ((φ : K → K') '' S) = S := by
  ext x; rw [mem_image_iff_symm_mem, mem_image_iff_symm_mem]; simp

theorem isUnitIn_mapSubalgebra_apply_iff {R : Subalgebra k K} {x : K} : IsUnitIn (mapSubalgebra φ R) (φ x) ↔ IsUnitIn R x := by
  unfold IsUnitIn; rw [apply_mem_mapSubalgebra_iff, ← map_inv₀, apply_mem_mapSubalgebra_iff]; simp

theorem nonUnitsIn_mapSubalgebra (R : Subalgebra k K) : nonUnitsIn (mapSubalgebra φ R) = (φ : K → K') '' nonUnitsIn R := by
  ext x; rw [mem_image_iff_symm_mem]; unfold nonUnitsIn
  simp only [Set.mem_ofPred_eq]
  rw [mem_mapSubalgebra_iff, ← isUnitIn_mapSubalgebra_apply_iff φ (R := R), AlgEquiv.apply_symm_apply]

theorem image_spanIn_subset (R : Subalgebra k K) (S : Set K) :
    (φ : K → K') '' spanIn R S ⊆ spanIn (mapSubalgebra φ R) ((φ : K → K') '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span ⟨x, h, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have hr : φ (r : K) ∈ mapSubalgebra φ R := (apply_mem_mapSubalgebra_iff φ).2 r.2
    have e : φ (r • x) = (⟨φ r, hr⟩ : mapSubalgebra φ R) • φ x := by
      show φ ((r : K) * x) = φ r * φ x
      rw [map_mul]
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem spanIn_mapSubalgebra_image (R : Subalgebra k K) (S : Set K) :
    spanIn (mapSubalgebra φ R) ((φ : K → K') '' S) = (φ : K → K') '' spanIn R S := by
  apply le_antisymm _ (image_spanIn_subset φ R S)
  intro x hx
  have := image_spanIn_subset φ.symm (mapSubalgebra φ R) ((φ : K → K') '' S) ⟨x, hx, rfl⟩
  rw [mapSubalgebra_symm_mapSubalgebra, image_symm_image] at this
  exact (mem_image_iff_symm_mem φ).2 this

theorem radicalIn_mapSubalgebra_image (R : Subalgebra k K) (S : Set K) :
    radicalIn (mapSubalgebra φ R) ((φ : K → K') '' S) = (φ : K → K') '' radicalIn R S := by
  ext x; rw [mem_image_iff_symm_mem]; unfold radicalIn
  simp only [Set.mem_ofPred_eq]
  rw [spanIn_mapSubalgebra_image, mem_mapSubalgebra_iff]
  refine and_congr Iff.rfl (exists_congr fun n => ?_)
  rw [mem_image_iff_symm_mem, map_pow]

theorem isLocalSubalgebra_mapSubalgebra_iff {R : Subalgebra k K} : IsLocalSubalgebra (mapSubalgebra φ R) ↔ IsLocalSubalgebra R := by
  unfold IsLocalSubalgebra
  constructor
  · intro h x hx
    have := h (φ x) ((apply_mem_mapSubalgebra_iff φ).2 hx)
    rwa [isUnitIn_mapSubalgebra_apply_iff, ← map_one φ, ← map_sub, isUnitIn_mapSubalgebra_apply_iff] at this
  · intro h x hx
    have := h (φ.symm x) ((mem_mapSubalgebra_iff φ).1 hx)
    rw [← isUnitIn_mapSubalgebra_apply_iff φ, ← isUnitIn_mapSubalgebra_apply_iff φ, map_sub, map_one] at this
    simpa using this

theorem isLocalizationOf_mapSubalgebra_iff {A R : Subalgebra k K} : IsLocalizationOf (mapSubalgebra φ A) (mapSubalgebra φ R) ↔ IsLocalizationOf A R := by
  unfold IsLocalizationOf
  rw [mapSubalgebra_le_mapSubalgebra_iff]
  refine and_congr Iff.rfl ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · obtain ⟨a, ha, b, hb, hu, he⟩ := h (φ x) ((apply_mem_mapSubalgebra_iff φ).2 hx)
    refine ⟨φ.symm a, (mem_mapSubalgebra_iff φ).1 ha, φ.symm b, (mem_mapSubalgebra_iff φ).1 hb, ?_, ?_⟩
    · rw [← isUnitIn_mapSubalgebra_apply_iff φ]; simpa using hu
    · apply φ.injective; rw [he, map_div₀]; simp
  · obtain ⟨a, ha, b, hb, hu, he⟩ := h (φ.symm x) ((mem_mapSubalgebra_iff φ).1 hx)
    refine ⟨φ a, (apply_mem_mapSubalgebra_iff φ).2 ha, φ b, (apply_mem_mapSubalgebra_iff φ).2 hb, (isUnitIn_mapSubalgebra_apply_iff φ).2 hu, ?_⟩
    rw [← map_div₀, ← he]; simp

theorem dominates_mapSubalgebra_iff {R R' : Subalgebra k K} : Dominates (mapSubalgebra φ R) (mapSubalgebra φ R') ↔ Dominates R R' := by
  unfold Dominates
  rw [mapSubalgebra_le_mapSubalgebra_iff, nonUnitsIn_mapSubalgebra, nonUnitsIn_mapSubalgebra]
  exact and_congr Iff.rfl (Set.image_subset_image_iff φ.injective)

theorem isValuationSubalgebra_mapSubalgebra_iff {O : Subalgebra k K} : IsValuationSubalgebra (mapSubalgebra φ O) ↔ IsValuationSubalgebra O := by
  unfold IsValuationSubalgebra
  constructor
  · intro h x; have := h (φ x); rwa [← map_inv₀, apply_mem_mapSubalgebra_iff, apply_mem_mapSubalgebra_iff] at this
  · intro h x
    have := h (φ.symm x)
    rw [← apply_mem_mapSubalgebra_iff φ, ← apply_mem_mapSubalgebra_iff φ (x := (φ.symm x)⁻¹), map_inv₀] at this
    simpa using this

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport
