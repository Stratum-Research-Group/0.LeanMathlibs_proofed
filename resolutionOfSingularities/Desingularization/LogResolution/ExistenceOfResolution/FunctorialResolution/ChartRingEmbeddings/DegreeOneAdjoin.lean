import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.DegreeZeroSubfield
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.TranscendentalDegreeOne
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.DegreeOneAdjoin
open DirectSum

universe u

section

section
variable {A : Type u} [CommRing A] [IsDomain A] (𝒜 : ℤ → AddSubgroup A) [SetLike.GradedMonoid 𝒜]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.algebraMap_degreeZeroSubfield_apply (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) (FractionRing A) x = (x : FractionRing A) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.has_weight_of_homogeneous {T' : A} (hT : T' ∈ 𝒜 1) (hT0 : T' ≠ 0) {l : ℤ} {g : A} (hg : g ∈ 𝒜 l) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) (algebraMap A (FractionRing A) T') l (algebraMap A (FractionRing A) g) := by
  refine ⟨⟨algebraMap A (FractionRing A) g / algebraMap A (FractionRing A) T' ^ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.div_pow_mem_degreeZeroSubfield 𝒜 hT hg⟩, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.algebraMap_degreeZeroSubfield_apply]
  show _ = (algebraMap A (FractionRing A) g / algebraMap A (FractionRing A) T' ^ l) * algebraMap A (FractionRing A) T' ^ l
  exact (div_mul_cancel₀ _ (zpow_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.algebraMap_fractionRing_ne_zero hT0))).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.zpow_mem_intermediateField {K L : Type*} [Field K] [Field L] [Algebra K L] (S : IntermediateField K L) {x : L}
    (hx : x ∈ S) (n : ℤ) : x ^ n ∈ S := S.pow_mem hx n

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.adjoin_degree_one_eq_top (hI : DirectSum.IsInternal 𝒜) {T' : A} (hT : T' ∈ 𝒜 1) (hT0 : T' ≠ 0) :
    IntermediateField.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) {algebraMap A (FractionRing A) T'} = ⊤ := by
  classical
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal 𝒜 hI inferInstance
  have hA : ∀ a : A, algebraMap A (FractionRing A) a ∈
      IntermediateField.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) {algebraMap A (FractionRing A) T'} := by
    intro a
    have ha : algebraMap A (FractionRing A) a =
        ∑ i ∈ (decompose 𝒜 a).support, algebraMap A (FractionRing A) (decompose 𝒜 a i : A) := by
      rw [← map_sum, sum_support_decompose]
    rw [ha]
    refine sum_mem (fun i _ => ?_)
    obtain ⟨h, hh⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.has_weight_of_homogeneous 𝒜 hT hT0 (decompose 𝒜 a i).2
    rw [hh]
    exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ h)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.zpow_mem_intermediateField _ (IntermediateField.mem_adjoin_simple_self _ _) i)
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A x
  exact IntermediateField.div_mem _ (hA a) (hA b)

end

section
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [IsDomain A] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.range_isChart_of_finiteType_of_integrallyClosed (hft : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A) (hic : IsIntegrallyClosed A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (IsScalarTower.toAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A (FractionRing A)).range := by
  set ι := IsScalarTower.toAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A (FractionRing A)
  have hinj : Function.Injective ι := IsFractionRing.injective A (FractionRing A)
  refine ⟨?_, ?_, ?_⟩
  · rw [← Algebra.map_top]
    exact hft.out.map ι
  · intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
    exact ⟨ι a, ⟨a, rfl⟩, ι b, ⟨b, rfl⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.algebraMap_fractionRing_ne_zero (nonZeroDivisors.ne_zero hb), rfl⟩
  · intro x hx
    obtain ⟨P, hPm, hP⟩ := hx
    let e : ι.range ≃ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p] A := (AlgEquiv.ofInjective ι hinj).symm
    have he : (algebraMap A (FractionRing A)).comp e.toRingEquiv.toRingHom = algebraMap ι.range (FractionRing A) := by
      ext z
      show ι (e z) = (z : FractionRing A)
      have := AlgEquiv.ofInjective_apply ι hinj (e z)
      rw [show (AlgEquiv.ofInjective ι hinj) (e z) = z from (AlgEquiv.ofInjective ι hinj).apply_symm_apply z] at this
      exact this.symm
    have hxA : IsIntegral A x := by
      refine ⟨P.map e.toRingEquiv.toRingHom, hPm.map _, ?_⟩
      rw [Polynomial.eval₂_map, he]
      exact hP
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hxA
    exact ⟨y, rfl⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.DegreeOneAdjoin
