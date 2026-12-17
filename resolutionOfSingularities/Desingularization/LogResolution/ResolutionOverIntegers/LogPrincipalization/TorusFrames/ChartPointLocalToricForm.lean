import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ToroidalChartLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadiusTorsorChartCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalToricFormCriteria
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_laurentMonomials_of_forall_mem {G G' : Set K} (h : ∀ g ∈ G, g ∈ laurentMonomials G') {x : K} (hx : x ∈ laurentMonomials G) : x ∈ laurentMonomials G' := by
  let S : Submonoid K := { carrier := laurentMonomials G', one_mem' := one_mem_laurentMonomials G', mul_mem' := fun ha hb => mul_mem_laurentMonomials ha hb }
  have hcl : Submonoid.closure G ≤ S := Submonoid.closure_le.2 (fun g hg => h g hg)
  obtain ⟨n, hn, d, hd, hd0, rfl⟩ := hx
  exact div_mem_laurentMonomials (hcl hn) (hcl hd) hd0

theorem adjoinLaurentMonomials_mono {B₀ R' : Subalgebra k K} {G G' : Set K} (h : ∀ g ∈ G, g ∈ laurentMonomials G') : adjoinLaurentMonomials B₀ G R' ≤ adjoinLaurentMonomials B₀ G' R' := by
  unfold adjoinLaurentMonomials
  refine Algebra.adjoin_mono (Set.union_subset_union_right _ ?_)
  rintro x ⟨hx, hxR⟩
  exact ⟨mem_laurentMonomials_of_forall_mem h hx, hxR⟩

theorem isLocalToricForm_mono {B₀ R' : Subalgebra k K} {G G' : Set K} {π : IdealSheaf k K} (h : ∀ g ∈ G, g ∈ laurentMonomials G')
    (hM : IsLocalToricForm B₀ G π R') : IsLocalToricForm B₀ G' π R' := by
  refine ⟨fun f hf => ?_, fun m hm => ?_⟩
  · obtain ⟨s, hs, t, ht, htu, rfl⟩ := hM.1 f hf
    exact ⟨s, adjoinLaurentMonomials_mono h hs, t, adjoinLaurentMonomials_mono h ht, htu, rfl⟩
  · obtain ⟨u, χ, hu, hχ, rfl⟩ := hM.2 m hm
    exact ⟨u, χ, hu, mem_laurentMonomials_of_forall_mem h hχ, rfl⟩

theorem isLocalToricForm_congr {B₀ R' : Subalgebra k K} {G : Set K} {π π' : IdealSheaf k K} (h : π R' = π' R')
    (hM : IsLocalToricForm B₀ G π R') : IsLocalToricForm B₀ G π' R' := by
  refine ⟨hM.1, fun m hm => hM.2 m ?_⟩
  obtain ⟨h1, h2, h3⟩ := hm
  exact ⟨h1, h2, by rw [h]; exact h3⟩

theorem boundaryMonoid_congr {R : Subalgebra k K} {π π' : IdealSheaf k K} (h : π R = π' R) : boundaryMonoid π R = boundaryMonoid π' R := by
  ext m; unfold boundaryMonoid; rw [h]

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalToricFormCriteria
