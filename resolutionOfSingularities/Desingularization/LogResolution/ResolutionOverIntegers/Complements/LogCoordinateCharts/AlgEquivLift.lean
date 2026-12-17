import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DehomogenizedJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorusQuotientDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace ChartAlgEquiv
variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']

theorem mem_map_algEquiv_iff (e : L ≃ₐ[Λ] L') {R : Subalgebra Λ L} {x : L'} : x ∈ R.map e.toAlgHom ↔ e.symm x ∈ R := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨e.symm x, h, by simp⟩

theorem isUnitIn_map_algEquiv_iff (e : L ≃ₐ[Λ] L') {R : Subalgebra Λ L} {x : L'} : IsUnitIn (R.map e.toAlgHom) x ↔ IsUnitIn R (e.symm x) := by
  unfold IsUnitIn
  rw [mem_map_algEquiv_iff, mem_map_algEquiv_iff, map_inv₀]
  simp

noncomputable def mapOfAlgEquiv (e : L ≃ₐ[Λ] L') (w : LocalSeminorm Λ L) : LocalSeminorm Λ L' where
  R := w.R.map e.toAlgHom
  v := fun x => w.v (e.symm x)
  junk := fun x hx => w.junk _ (fun h => hx ((mem_map_algEquiv_iff e).2 h))
  nonneg := fun x => w.nonneg _
  one := by simp [w.one]
  mul := fun x hx y hy => by
    simp only [map_mul]; exact w.mul _ ((mem_map_algEquiv_iff e).1 hx) _ ((mem_map_algEquiv_iff e).1 hy)
  add := fun x hx y hy => by
    simp only [map_add]; exact w.add _ ((mem_map_algEquiv_iff e).1 hx) _ ((mem_map_algEquiv_iff e).1 hy)
  triv := fun c => by simp only [AlgEquiv.commutes]; exact w.triv c
  supp := fun x hx => by rw [isUnitIn_map_algEquiv_iff]; exact w.supp _ ((mem_map_algEquiv_iff e).1 hx)

theorem comap_map_algEquiv (e : L ≃ₐ[Λ] L') (R : Subalgebra Λ L) : (R.map e.toAlgHom).comap e.toAlgHom = R := by
  ext x
  rw [Subalgebra.mem_comap, mem_map_algEquiv_iff]
  simp

theorem isPrincipalAt_boundaryIdeal_of_one_mem {j : ℕ} {K : Type u} [Field K] [Algebra Λ K] (F : EquivariantBoundaryVariety Λ K j) {R : Subalgebra Λ K}
    (hR : R ∈ F.X) (h1 : (1 : K) ∈ F.π R) : IsPrincipalAt F.π R := by
  obtain ⟨⟨s, -, -, hch, hXeq⟩, -⟩ := F.var
  have hR' : R ∈ ⋃ A ∈ s, spec A := hXeq ▸ hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  have hsub : spec A ⊆ F.X := by
    rw [hXeq]
    exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨T, -, hTA, -, hgen⟩ := F.idl A (hch A hA) hsub
  have hπ := hgen R hRA
  have hAR : A ≤ R := by
    obtain ⟨q, -, hq⟩ := hRA
    rw [hq]
    exact fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  refine ⟨1, ?_⟩
  rw [hπ]
  rw [hπ] at h1
  show (Submodule.span R T : Set K) = Submodule.span R ({1} : Set K)
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 fun t ht => ?_
    refine Submodule.mem_span_singleton.2 ⟨⟨t, hAR (hTA ht)⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 h1)

end ChartAlgEquiv

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
