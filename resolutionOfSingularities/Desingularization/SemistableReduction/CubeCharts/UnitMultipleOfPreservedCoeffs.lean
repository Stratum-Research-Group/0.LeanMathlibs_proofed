import Desingularization.SemistableReduction.CubeCharts.UnitMultiplesOfNormalization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.LogBlowupOfCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k]

theorem closure_eq_top_of_adjoin_range_eq_top {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}
    (i : K →ₐ[k] K') (v : ι → K') (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    {C0 : Subalgebra k K} (hC0 : SpansFractionField C0) {A : Subalgebra k K'} (hiA : ∀ c ∈ C0, i c ∈ A)
    (hvA : ∀ b, v b ∈ A) : Subfield.closure (A : Set K') = ⊤ := by
  let E : IntermediateField k K' := (Subfield.closure (A : Set K')).toIntermediateField
    (fun r => Subfield.subset_closure (A.algebraMap_mem r))
  have hsub : Set.range i ∪ Set.range v ⊆ (Subfield.closure (A : Set K') : Set K') := by
    rintro _ (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, b, hb, _, rfl⟩ := hC0 f
      rw [map_div₀]
      exact div_mem (Subfield.subset_closure (hiA a ha)) (Subfield.subset_closure (hiA b hb))
    · exact Subfield.subset_closure (hvA b)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ E :=
    IntermediateField.adjoin_le_iff.2 hsub
  rw [hgen] at hle
  rw [eq_top_iff]
  intro x _
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField k K'))

theorem isLocalizationOf_map {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')
    {C y : Subalgebra k K} (h : IsLocalizationOf C y) : IsLocalizationOf (C.map i) (y.map i) := by
  refine ⟨Subalgebra.map_mono h.1, fun x' hx' => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hx'
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := h.2 x hx
  refine ⟨i a, Subalgebra.mem_map.2 ⟨a, ha, rfl⟩, i b, Subalgebra.mem_map.2 ⟨b, hb, rfl⟩,
    ⟨Subalgebra.mem_map.2 ⟨b, hu.1, rfl⟩, (map_ne_zero i).2 hu.2.1, ?_⟩, map_div₀ i a b⟩
  rw [← map_inv₀]
  exact Subalgebra.mem_map.2 ⟨b⁻¹, hu.2.2, rfl⟩

variable {K : Type u} [Field K] [Algebra k K]

theorem mapsToUnitMultiple_of_preservesCoeffs_of_spanIn_singleton (hK : CoeffPreservationProperties k) {σ : Type} (τ : SeriesAlgHom k K σ) {R R' : Subalgebra k K} {πR : Set K} {g m : K}
    (hτ : IsDeformation τ) (hR : IsPoint R) (hkeep : PreservesCoeffs τ (R : Set K)) (hπ : πR = Desingularization.LogRegularModels.spanIn R {g}) (hg : g ∈ R)
    (hg0 : g ≠ 0) (hsc : MapsToUnitMultiple (R' : Set K) τ g) (hR'R : R' ≤ R) (hmR : m ∈ R) (hm0 : m ≠ 0)
    (hmπ : πR ⊆ Desingularization.LogRegularModels.radical R {m}) : MapsToUnitMultiple (R : Set K) τ m := by
  have hgs : {g} ⊆ (R : Set K) := Set.singleton_subset_iff.2 hg
  refine hK.kmono τ hτ hR hkeep (by rw [hπ]; exact spanIn_subset_of_subset hgs) ⟨g, by rw [hπ]; exact subset_spanIn _ _ rfl, hg0⟩
    ?_ hmR hm0 hmπ
  intro f hf
  rw [hπ] at hf ⊢
  have h1 : ∀ f ∈ ({g} : Set K), HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {g}) (τ f) := by
    rintro f rfl
    obtain ⟨u, hu, _, hτu⟩ := hsc
    rw [hτu]
    exact hasCoeffsIn_spanIn_C_mul (hasCoeffsIn_mono (fun x hx => hR'R hx) hu)
  refine hasCoeffsIn_mono (S := Desingularization.LogRegularModels.spanIn R {g}) (T := Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R {g})) (fun x hx => ⟨spanIn_subset_of_subset hgs hx, 1, ?_⟩)
    (hK.kspan τ hkeep h1 f hf)
  rw [pow_one]
  exact subset_spanIn _ _ hx

end
end Desingularization.SemistableReduction.CubeTranslations.LogBlowupOfCube
