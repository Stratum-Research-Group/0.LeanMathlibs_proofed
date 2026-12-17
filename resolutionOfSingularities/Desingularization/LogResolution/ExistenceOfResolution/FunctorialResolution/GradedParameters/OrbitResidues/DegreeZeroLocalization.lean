import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.HomogeneousSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.DegreeZeroLocalization
open IsLocalRing

universe u

section

section

variable {A : Type u} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜] (𝔭 : Ideal A) [𝔭.IsPrime]
  (R : Type u) [CommRing R] [Algebra A R] [IsLocalization.AtPrime R 𝔭]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.mem_homogeneousElementsSpan {c : ℤ} {a : A} (ha : a ∈ 𝒜 c) (hp : a ∈ 𝔭) : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.homogeneousElementsSpan 𝒜 𝔭 :=
  Ideal.subset_span ⟨⟨c, ha⟩, hp⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.quotientMap : A →+* R ⧸ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.homogeneousElementsSpan 𝒜 𝔭).map (algebraMap A R) :=
  (Ideal.Quotient.mk _).comp (algebraMap A R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.quotientMap_eq_zero_of_homogeneous_mem {c : ℤ} {a : A} (ha : a ∈ 𝒜 c) (hp : a ∈ 𝔭) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.quotientMap 𝒜 𝔭 R a = 0 := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.quotientMap, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_map_of_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.mem_homogeneousElementsSpan 𝒜 𝔭 ha hp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.quotientMap_isUnit_of_not_mem {a : A} (ha : a ∉ 𝔭) : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.quotientMap 𝒜 𝔭 R a) := by
  have h : IsUnit (algebraMap A R a) := (IsLocalization.AtPrime.isUnit_to_map_iff R 𝔭 a).2 ha
  exact h.map (Ideal.Quotient.mk _)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroSubring : Subring A := SetLike.GradeZero.subring 𝒜

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroPrime : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroSubring 𝒜) := 𝔭.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroSubring 𝒜).subtype

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.DegreeZeroLocalization := Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroPrime 𝒜 𝔭)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroMap : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroSubring 𝒜 →+* R ⧸ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.homogeneousElementsSpan 𝒜 𝔭).map (algebraMap A R) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.quotientMap 𝒜 𝔭 R).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroSubring 𝒜).subtype

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroMap_isUnit (y : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroPrime 𝒜 𝔭).primeCompl) : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroMap 𝒜 𝔭 R y) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.quotientMap_isUnit_of_not_mem 𝒜 𝔭 R (a := ((y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroSubring 𝒜) : A)) y.2

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.localizationMap : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.DegreeZeroLocalization 𝒜 𝔭 →+* R ⧸ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.homogeneousElementsSpan 𝒜 𝔭).map (algebraMap A R) :=
  IsLocalization.lift (M := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroPrime 𝒜 𝔭).primeCompl) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroMap_isUnit 𝒜 𝔭 R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.localizationMap_eq_zero_of_mem_maximalIdeal (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.DegreeZeroLocalization 𝒜 𝔭) (ha : a ∈ maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.DegreeZeroLocalization 𝒜 𝔭)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.localizationMap 𝒜 𝔭 R a = 0 := by
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroPrime 𝒜 𝔭).primeCompl a
  have hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroPrime 𝒜 𝔭 := (IsLocalization.AtPrime.mk'_mem_maximal_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.DegreeZeroLocalization 𝒜 𝔭) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.degreeZeroPrime 𝒜 𝔭) x s).1 ha
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.localizationMap 𝒜 𝔭 R (IsLocalization.mk' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.DegreeZeroLocalization 𝒜 𝔭) x s) = 0
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.localizationMap, IsLocalization.lift_mk'_spec, mul_zero]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.quotientMap_eq_zero_of_homogeneous_mem 𝒜 𝔭 R (c := 0) x.2 hx

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.residueFieldMap : ResidueField (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.DegreeZeroLocalization 𝒜 𝔭) →+* R ⧸ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.homogeneousElementsSpan 𝒜 𝔭).map (algebraMap A R) :=
  Ideal.Quotient.lift (maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.DegreeZeroLocalization 𝒜 𝔭)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.localizationMap 𝒜 𝔭 R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.localizationMap_eq_zero_of_mem_maximalIdeal 𝒜 𝔭 R)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.OrbitResidues.DegreeZeroLocalization
