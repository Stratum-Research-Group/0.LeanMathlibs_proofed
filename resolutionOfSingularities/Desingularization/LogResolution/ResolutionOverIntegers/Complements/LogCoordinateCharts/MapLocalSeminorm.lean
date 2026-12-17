import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapPointSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] (φ : K ≃ₐ[k] K')

def mapLocalSeminorm (w : LocalSeminorm k K) : LocalSeminorm k K' where
  R := mapSubalgebra φ w.R
  v := fun x => w.v (φ.symm x)
  junk := fun x hx => w.junk _ (fun h => hx ((mem_mapSubalgebra_iff φ).2 h))
  nonneg := fun x => w.nonneg _
  one := by simp [w.one]
  mul := fun x hx y hy => by simp only [map_mul]; exact w.mul _ ((mem_mapSubalgebra_iff φ).1 hx) _ ((mem_mapSubalgebra_iff φ).1 hy)
  add := fun x hx y hy => by simp only [map_add]; exact w.add _ ((mem_mapSubalgebra_iff φ).1 hx) _ ((mem_mapSubalgebra_iff φ).1 hy)
  triv := fun c => by simp only [AlgEquiv.commutes]; exact w.triv c
  supp := fun x hx => by rw [w.supp _ ((mem_mapSubalgebra_iff φ).1 hx), ← isUnitIn_mapSubalgebra_apply_iff φ]; simp

theorem mapLocalSeminorm_point (w : LocalSeminorm k K) : (mapLocalSeminorm φ w).R = mapSubalgebra φ w.R := rfl

theorem mapLocalSeminorm_apply (w : LocalSeminorm k K) (x : K) : (mapLocalSeminorm φ w).v (φ x) = w.v x := by
  show w.v (φ.symm (φ x)) = w.v x
  simp

theorem mapLocalSeminorm_isCentredAt_iff {w : LocalSeminorm k K} {R : Subalgebra k K} : (mapLocalSeminorm φ w).IsCentredAt (mapSubalgebra φ R) ↔ w.IsCentredAt R := by
  unfold LocalSeminorm.IsCentredAt
  rw [mapLocalSeminorm_point, mapSubalgebra_le_mapSubalgebra_iff]
  refine and_congr Iff.rfl ⟨fun h f hf => ?_, fun h f hf => ?_⟩
  · have := h (φ f) ((apply_mem_mapSubalgebra_iff φ).2 hf)
    rwa [mapLocalSeminorm_apply, isUnitIn_mapSubalgebra_apply_iff] at this
  · have := h (φ.symm f) ((mem_mapSubalgebra_iff φ).1 hf)
    rw [← isUnitIn_mapSubalgebra_apply_iff φ, AlgEquiv.apply_symm_apply] at this
    exact this

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_zero_of_grading_zero (G : TorusGrading k K 0) (x : K) : x ∈ G.pc 0 := by
  have h0 : ∀ l : Fin 0 → ℤ, l = 0 := fun l => Subsingleton.elim _ _
  have hs : (⨆ l, G.pc l) = G.pc 0 :=
    le_antisymm (iSup_le fun l => by rw [h0 l]) (le_iSup (fun l => G.pc l) 0)
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  rw [hs] at ha hb
  have := G.mul 0 (-0) a b⁻¹ ha (G.inv 0 b hb)
  rw [h0 (0 + -0)] at this
  rwa [div_eq_mul_inv]

theorem inv_of_grading_zero (G : TorusGrading k K 0) (A : Subalgebra k K) : G.IsHomogeneous A := by
  intro x hx
  exact Submodule.mem_iSup_of_mem 0 ⟨mem_zero_of_grading_zero G x, hx⟩

theorem idealSheaf_inv_of_grading_zero (G : TorusGrading k K 0) {V : PointSpace k K} {J : IdealSheaf k K} (h : IsCoherentIdeal V J) : G.IsHomogeneousIdeal V J := by
  intro A hA _ hAV
  obtain ⟨S, -, hSA, -, hS⟩ := h A hA hAV
  exact ⟨S, hSA, fun f _ => ⟨0, mem_zero_of_grading_zero G f⟩, hS⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport
