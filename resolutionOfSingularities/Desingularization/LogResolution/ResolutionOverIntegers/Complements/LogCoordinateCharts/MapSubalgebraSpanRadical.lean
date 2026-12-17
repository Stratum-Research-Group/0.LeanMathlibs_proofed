import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorUnit
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']

abbrev mapSubalgebra (e : L ≃ₐ[Λ] L') (R : Subalgebra Λ L) : Subalgebra Λ L' := R.map (e : L →ₐ[Λ] L')

theorem apply_mem_mapSubalgebra_iff (e : L ≃ₐ[Λ] L') {R : Subalgebra Λ L} {x : L} : e x ∈ mapSubalgebra e R ↔ x ∈ R := by
  constructor
  · rintro ⟨y, hy, h⟩
    have hyx : y = x := e.injective h
    exact hyx ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem mem_mapSubalgebra_iff (e : L ≃ₐ[Λ] L') {R : Subalgebra Λ L} {x : L'} : x ∈ mapSubalgebra e R ↔ e.symm x ∈ R := by
  rw [← apply_mem_mapSubalgebra_iff e, e.apply_symm_apply]

theorem mapSubalgebra_symm_mapSubalgebra (e : L ≃ₐ[Λ] L') (R : Subalgebra Λ L) : mapSubalgebra e.symm (mapSubalgebra e R) = R := by
  ext x
  rw [mem_mapSubalgebra_iff, AlgEquiv.symm_symm, apply_mem_mapSubalgebra_iff]

theorem mapSubalgebra_mono (e : L ≃ₐ[Λ] L') {R R' : Subalgebra Λ L} (h : R ≤ R') : mapSubalgebra e R ≤ mapSubalgebra e R' :=
  Subalgebra.map_mono h

theorem isUnitIn_mapSubalgebra_apply_iff (e : L ≃ₐ[Λ] L') {R : Subalgebra Λ L} {x : L} : IsUnitIn (mapSubalgebra e R) (e x) ↔ IsUnitIn R x := by
  unfold IsUnitIn
  rw [apply_mem_mapSubalgebra_iff, ← map_inv₀, apply_mem_mapSubalgebra_iff]
  simp

theorem isUnitIn_mapSubalgebra_iff (e : L ≃ₐ[Λ] L') {R : Subalgebra Λ L} {x : L'} :
    IsUnitIn (mapSubalgebra e R) x ↔ IsUnitIn R (e.symm x) := by
  rw [← isUnitIn_mapSubalgebra_apply_iff e, e.apply_symm_apply]

theorem symm_image_image (e : L ≃ₐ[Λ] L') (s : Set L) : (e.symm : L' → L) '' ((e : L → L') '' s) = s := by
  ext x
  simp

theorem nonUnitsIn_mapSubalgebra (e : L ≃ₐ[Λ] L') (R : Subalgebra Λ L) : nonUnitsIn (mapSubalgebra e R) = (e : L → L') '' nonUnitsIn R := by
  ext x
  constructor
  · rintro ⟨hx, hu⟩
    refine ⟨e.symm x, ⟨(mem_mapSubalgebra_iff e).1 hx, fun h => hu ((isUnitIn_mapSubalgebra_iff e).2 h)⟩, by simp⟩
  · rintro ⟨y, ⟨hy, hu⟩, rfl⟩
    exact ⟨(apply_mem_mapSubalgebra_iff e).2 hy, fun h => hu ((isUnitIn_mapSubalgebra_apply_iff e).1 h)⟩

theorem image_spanIn_subset_spanIn_mapSubalgebra (e : L ≃ₐ[Λ] L') (R : Subalgebra Λ L) (s : Set L) :
    (e : L → L') '' spanIn R s ⊆ spanIn (mapSubalgebra e R) ((e : L → L') '' s) := by
  rintro _ ⟨x, hx, rfl⟩
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have h1 : e (r • a) = (⟨e (r : L), (apply_mem_mapSubalgebra_iff e).2 r.2⟩ : mapSubalgebra e R) • e a := by
      show e ((r : L) * a) = e (r : L) * e a
      rw [map_mul]
    rw [SetLike.mem_coe, h1]
    exact Submodule.smul_mem _ _ ha

theorem spanIn_mapSubalgebra_image (e : L ≃ₐ[Λ] L') (R : Subalgebra Λ L) (s : Set L) :
    spanIn (mapSubalgebra e R) ((e : L → L') '' s) = (e : L → L') '' spanIn R s := by
  apply Set.Subset.antisymm _ (image_spanIn_subset_spanIn_mapSubalgebra e R s)
  intro x hx
  have h := image_spanIn_subset_spanIn_mapSubalgebra e.symm (mapSubalgebra e R) ((e : L → L') '' s) ⟨x, hx, rfl⟩
  rw [mapSubalgebra_symm_mapSubalgebra, symm_image_image] at h
  exact ⟨e.symm x, h, by simp⟩

theorem radicalIn_mapSubalgebra_image (e : L ≃ₐ[Λ] L') (R : Subalgebra Λ L) (s : Set L) :
    radicalIn (mapSubalgebra e R) ((e : L → L') '' s) = (e : L → L') '' radicalIn R s := by
  ext x
  constructor
  · rintro ⟨hx, n, hn⟩
    refine ⟨e.symm x, ⟨(mem_mapSubalgebra_iff e).1 hx, n, ?_⟩, by simp⟩
    rw [spanIn_mapSubalgebra_image] at hn
    obtain ⟨y, hy, hxy⟩ := hn
    rw [← map_pow, ← hxy]
    simpa using hy
  · rintro ⟨y, ⟨hy, n, hn⟩, rfl⟩
    refine ⟨(apply_mem_mapSubalgebra_iff e).2 hy, n, ?_⟩
    rw [spanIn_mapSubalgebra_image, ← map_pow]
    exact ⟨_, hn, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
