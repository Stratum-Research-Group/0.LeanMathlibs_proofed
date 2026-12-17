import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.HomogeneousComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.WeightedIdeals
open DirectSum

universe u

section

section
variable {k A K' K'' : Type u} [CommRing k] [CommRing A] [IsDomain A] [Algebra k A] (𝒜 : ℤ → AddSubgroup A)
  [GradedRing 𝒜] [Field K'] [Field K''] [Algebra K' K''] [Algebra k K''] [FaithfulSMul k K'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.mem_of_degree_eq' {i j : ℤ} {a : A} (h : a ∈ 𝒜 i) (e : i = j) : a ∈ 𝒜 j := e ▸ h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.weighted_mem_span (ι : A →ₐ[k] K'') {T' w : A} {r0 : ℕ} (hr0 : 1 ≤ r0) (hw : IsUnit w)
    (hwd : w ∈ 𝒜 (-(r0 : ℤ))) (hT : Transcendental K' (ι T'))
    (hD : ∀ (l : ℤ), ∀ g ∈ 𝒜 l, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') (ι T') l (ι g)) {P' : Ideal ι.range} (hP' : P'.IsPrime)
    {l : ℤ} {g : K''} (hgR : g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') (ι T') l g) :
    g ∈ Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') (ι '' (𝒜 l : Set A)) := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, r0 = r + 1 := ⟨r0 - 1, by omega⟩
  obtain ⟨a, b, hb, hgab⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hP').1 hgR
  obtain ⟨a0, ha0⟩ := a.2
  obtain ⟨b0, hb0⟩ := b.2
  have ha0' : ι a0 = a := ha0
  have hb0' : ι b0 = b := hb0
  let PA : Ideal A := P'.comap ι.rangeRestrict.toRingHom
  have hPA : PA.IsPrime := Ideal.comap_isPrime _ _
  have hb0P : b0 ∉ PA := fun h => hb (by
    have e : ι.rangeRestrict b0 = b := Subtype.ext hb0
    rw [← e]; exact h)
  obtain ⟨j, hj⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.exists_decompose_not_mem_of_not_mem 𝒜 PA hb0P
  have hbne : (b : K'') ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.coe_ne_zero_of_not_mem hb
  have hgb : ι.toRingHom a0 = g * ι.toRingHom b0 := by
    show ι a0 = g * ι b0
    rw [ha0', hb0', hgab, div_mul_cancel₀ _ hbne]
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.homogeneous_components_match 𝒜 ι.toRingHom hT hD hg hgb j
  obtain ⟨W, hWu, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.exists_unit_of_weight_multiple 𝒜 hw hwd (-j)
  let n : A := (decompose 𝒜 a0 (l + j) : A) * (decompose 𝒜 b0 j : A) ^ r * W
  let D : A := (decompose 𝒜 b0 j : A) ^ (r + 1) * W
  have hn : n ∈ 𝒜 l := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.mem_of_degree_eq' 𝒜 (SetLike.mul_mem_graded (SetLike.mul_mem_graded (decompose 𝒜 a0 (l + j)).2
    (SetLike.pow_mem_graded r (decompose 𝒜 b0 j).2)) hW) (by rw [nsmul_eq_mul]; push_cast; ring)
  have hD' : D ∉ PA := fun h => (hPA.mem_or_mem h).elim (fun h1 => hj (hPA.mem_of_pow_mem _ h1))
    (fun h2 => hPA.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 hWu))
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt (A := ι.range) (p := P') (b := ι.rangeRestrict D) hD'
  have hDne : ι D ≠ 0 := hu.2.1
  have hgn : g = (ι D)⁻¹ * ι n := by
    rw [eq_inv_mul_iff_mul_eq₀ hDne]
    have hm' : ι (decompose 𝒜 a0 (l + j) : A) = g * ι (decompose 𝒜 b0 j : A) := hm
    simp only [D, n, map_mul, map_pow, hm']
    ring
  rw [hgn]
  have h := Submodule.smul_mem (Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') (ι '' (𝒜 l : Set A)))
    (⟨(ι D)⁻¹, hu.2.2⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') (Submodule.subset_span (Set.mem_image_of_mem ι (show n ∈ (𝒜 l : Set A) from hn)))
  rwa [Subalgebra.smul_def] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.weighted_ideal_eq (ι : A →ₐ[k] K'') {T' w : A} {r0 : ℕ} (hr0 : 1 ≤ r0) (hw : IsUnit w)
    (hwd : w ∈ 𝒜 (-(r0 : ℤ))) (hT : Transcendental K' (ι T'))
    (hD : ∀ (l : ℤ), ∀ g ∈ 𝒜 l, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') (ι T') l (ι g)) {P' : Ideal ι.range} (hP' : P'.IsPrime) (l : ℤ) :
    Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') {f | f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') (ι T') l f} =
      Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') (ι '' (𝒜 l : Set A)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro f ⟨hfR, hfw⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.weighted_mem_span 𝒜 ι hr0 hw hwd hT hD hP' hfR hfw
  · rintro _ ⟨g, hg, rfl⟩
    exact Submodule.subset_span ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ ⟨g, rfl⟩, hD l g hg⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.WeightedIdeals
