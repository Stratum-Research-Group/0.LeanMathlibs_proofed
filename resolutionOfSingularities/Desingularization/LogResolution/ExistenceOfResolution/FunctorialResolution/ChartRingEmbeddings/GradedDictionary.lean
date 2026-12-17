import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.DegreeOneAdjoin
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.DegreeZeroSubfield
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.TranscendentalDegreeOne
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.GradedDictionary
open DirectSum

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.exists_graded_dictionary (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.ExistsGradedDictionary.{u} p := by
  intro A _ _ 𝒜 r0 T' w hA
  obtain ⟨hdom, hinj0, hft, hic, hI, hM, _, hT1, hT0, hw, hwd, _, _⟩ := hA
  let φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜 :=
    (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (FractionRing A)).codRestrict (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.localization_map_mem_subfield (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) _)
  let i2 : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) := φ.toAlgebra
  have i6 : IsScalarTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hZinj : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (FractionRing A)) := by
    rw [IsScalarTower.algebraMap_eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A (FractionRing A)]
    exact (IsFractionRing.injective A _).comp hinj0
  have i5 : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (FractionRing A) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hZinj
  have i3 : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (fun x y h => hZinj (congrArg Subtype.val h))
  let ι := IsScalarTower.toAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A (FractionRing A)
  have h0 : T' ^ r0 * w ∈ 𝒜 0 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.mem_of_degree_eq 𝒜 (SetLike.mul_mem_graded (SetLike.pow_mem_graded r0 hT1) hwd) (by simp)
  have hfm : algebraMap A (FractionRing A) (T' ^ r0 * w) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜 := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.div_mem_degreeZeroSubfield 𝒜 h0 (SetLike.GradedOne.one_mem (A := 𝒜))
    rwa [map_one, div_one] at this
  let f : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜 := ⟨_, hfm⟩
  have hw0 : w ≠ 0 := hw.ne_zero
  have hf0 : f ≠ 0 := fun h => by
    have h1 : algebraMap A (FractionRing A) (T' ^ r0 * w) = 0 := congrArg Subtype.val h
    exact mul_ne_zero (pow_ne_zero _ hT0) hw0
      ((map_eq_zero_iff _ (IsFractionRing.injective A _)).1 h1)
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜, FractionRing A, inferInstance, i2, i3, inferInstance, inferInstance, i5,
    inferInstance, i6, ι, f⁻¹, f, ?_⟩
  refine ⟨IsFractionRing.injective A _, rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.transcendental_degree_one 𝒜 hI hT1 hT0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.adjoin_degree_one_eq_top 𝒜 hI hT1 hT0,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.range_isChart_of_finiteType_of_integrallyClosed hft hic, ?_, ?_, hf0, fun l g hg => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.has_weight_of_homogeneous 𝒜 hT1 hT0 hg⟩
  · intro g hg
    obtain ⟨a, rfl⟩ := hg
    classical
    let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal 𝒜 hI hM
    have ha : ι a = ∑ i ∈ (decompose 𝒜 a).support, ι (decompose 𝒜 a i : A) := by
      rw [← map_sum, sum_support_decompose]
    show ι a ∈ Submodule.span _ _
    rw [ha]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.subset_span ⟨⟨_, rfl⟩, i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.has_weight_of_homogeneous 𝒜 hT1 hT0 (decompose 𝒜 a i).2⟩)
  · have hw'0 : algebraMap A (FractionRing A) w ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.algebraMap_fractionRing_ne_zero hw0
    have hu : algebraMap A (FractionRing A) (↑(hw.unit⁻¹) : A) *
        algebraMap A (FractionRing A) w = 1 := by
      rw [← map_mul, IsUnit.val_inv_mul, map_one]
    have hui := eq_inv_of_mul_eq_one_left hu
    have hval : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) (FractionRing A) f⁻¹ * ι T' ^ r0 =
        algebraMap A (FractionRing A) (↑(hw.unit⁻¹) : A) := by
      rw [map_inv₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.algebraMap_degreeZeroSubfield_apply]
      show (algebraMap A (FractionRing A) (T' ^ r0 * w))⁻¹ *
        algebraMap A (FractionRing A) T' ^ r0 = _
      rw [map_mul, map_pow, hui]
      field_simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.algebraMap_fractionRing_ne_zero hT0]
    rw [hval]
    refine ⟨⟨_, rfl⟩, ?_, ?_⟩
    · rw [hui]; exact inv_ne_zero hw'0
    · rw [hui, inv_inv]; exact ⟨w, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.GradedDictionary
