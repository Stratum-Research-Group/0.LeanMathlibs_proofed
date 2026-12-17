import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.WeightIdealMonomialGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryComponentValuation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryMonoid
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mem_comapBase {R : Subalgebra k K'} {x : K} : x ∈ comapBase (K := K) R ↔ algebraMap K K' x ∈ R := Iff.rfl

theorem isUnitIn_algebraMap_iff {R : Subalgebra k K'} {x : K} : IsUnitIn R (algebraMap K K' x) ↔ IsUnitIn (comapBase (K := K) R) x := by
  unfold IsUnitIn
  rw [mem_comapBase, mem_comapBase, map_inv₀, map_ne_zero]

theorem isLocalSubalgebra_comapBase {S : Subalgebra k K'} (h : IsLocalSubalgebra S) : IsLocalSubalgebra (comapBase (K := K) S) := by
  intro x hx
  rcases h (algebraMap K K' x) hx with h1 | h1
  · exact Or.inl (isUnitIn_algebraMap_iff.1 h1)
  · right
    rw [← isUnitIn_algebraMap_iff, map_sub, map_one]
    exact h1

theorem dominates_comapBase {S S' : Subalgebra k K'} (h : Dominates S' S) : Dominates (comapBase (K := K) S') (comapBase (K := K) S) := by
  refine ⟨fun x hx => h.1 hx, fun x hx => ⟨h.1 hx.1, fun hU => ?_⟩⟩
  have h2 : algebraMap K K' x ∈ nonUnitsIn S' := h.2 ⟨hx.1, fun hU' => hx.2 (isUnitIn_algebraMap_iff.1 hU')⟩
  exact h2.2 (isUnitIn_algebraMap_iff.2 hU)

theorem le_comapBase_of_mapToExtensionField_le {A : Subalgebra k K} {R : Subalgebra k K'} (h : mapToExtensionField (K' := K') A ≤ R) : A ≤ comapBase (K := K) R :=
  fun a ha => h (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)

theorem spanIn_subset_spanIn_of_le {L : Type u} [Field L] [Algebra k L] {R R' : Subalgebra k L} (h : R ≤ R') {S : Set L} :
    spanIn R S ⊆ spanIn R' S := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span R' S
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact Submodule.smul_mem _ (⟨(c : L), h c.2⟩ : R') ha

theorem spanIn_spanIn_subset_of_le {L : Type u} [Field L] [Algebra k L] {R R' : Subalgebra k L} (h : R ≤ R') {S : Set L} :
    spanIn R' (spanIn R S) ⊆ spanIn R' S := by
  intro x hx
  exact (Submodule.span_le (p := Submodule.span R' S)).2 (spanIn_subset_spanIn_of_le h) hx

theorem algebraMap_mem_radicalIn_of_mem {R₂ : Subalgebra k K} {R' : Subalgebra k K'} (hR : R₂ ≤ comapBase (K := K) R') {x m : K}
    (hx : x ∈ radicalIn R₂ {m}) : algebraMap K K' x ∈ radicalIn R' {algebraMap K K' m} := by
  obtain ⟨hxR, n, hn⟩ := hx
  obtain ⟨c, hc, hce⟩ := mem_spanIn_singleton.1 hn
  refine ⟨hR hxR, n, mem_spanIn_singleton.2 ⟨algebraMap K K' c, hR hc, ?_⟩⟩
  rw [← map_pow, hce, map_mul]

theorem mapToExtensionField_le_radiusTorsorChart (A : Subalgebra k K) (m₁ m₂ : K) (r : ℕ) (T : K') :
    mapToExtensionField (K' := K') A ≤ radiusTorsorChart A m₁ m₂ r T := by
  intro x hx
  have hB : x ∈ Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪
      {algebraMap K K' (m₂ / m₁) * T ^ r, (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹}) :=
    Algebra.subset_adjoin (Or.inl hx)
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := Algebra.adjoin k _) (A := K') (x := ⟨x, hB⟩))
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
