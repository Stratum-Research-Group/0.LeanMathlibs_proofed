import Desingularization.SemistableReduction.PolydiscInvariance.PullbackSubalgebraIsPoint
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.ImageChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions MvPolynomial
universe u

variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

theorem normValuation_map (hP : IsIsometricEmbedding η P) (f : K) : ((normValuation Ω (P f) : ℝ≥0) : ℝ) = η.v f := by
  rw [PullbackChart.normValuation_apply, hP.2]

theorem normValuation_map_lt_one_iff (hP : IsIsometricEmbedding η P) (f : K) : normValuation Ω (P f) < 1 ↔ η.v f < 1 := by
  rw [← NNReal.coe_lt_coe, normValuation_map hP, NNReal.coe_one]

theorem normValuation_map_le_one_iff (hP : IsIsometricEmbedding η P) (f : K) : normValuation Ω (P f) ≤ 1 ↔ η.v f ≤ 1 := by
  rw [← NNReal.coe_le_coe, normValuation_map hP, NNReal.coe_one]

theorem normValuation_map_eq_one_iff (hP : IsIsometricEmbedding η P) (f : K) : normValuation Ω (P f) = 1 ↔ η.v f = 1 := by
  rw [← NNReal.coe_inj, normValuation_map hP, NNReal.coe_one]

section
variable (C : LogCoordinateSystem η)

theorem toFun_le_one_of_mem {f : K} (hf : f ∈ C.R) : η.v f ≤ 1 := (C.cen.2 f hf).1

theorem isUnitIn_iff_toFun_eq_one {f : K} (hf : f ∈ C.R) : Desingularization.LogRegularModels.IsUnitIn C.R f ↔ η.v f = 1 := by
  have h := C.cen.2 f hf
  constructor
  · intro hu
    exact le_antisymm h.1 (not_lt.1 fun hlt => h.2.1 hlt hu)
  · intro h1
    by_contra hu
    have := h.2.2 hu
    rw [h1] at this; exact lt_irrefl _ this

theorem mem_nonUnits_iff {f : K} : f ∈ Desingularization.LogRegularModels.nonUnits C.R ↔ f ∈ C.R ∧ η.v f < 1 := by
  constructor
  · rintro ⟨hf, hu⟩
    exact ⟨hf, ((C.cen.2 f hf).2).2 hu⟩
  · rintro ⟨hf, hl⟩
    exact ⟨hf, ((C.cen.2 f hf).2).1 hl⟩

theorem monomialCoord_mem_nonUnits (i : Fin C.r) : C.x i ∈ Desingularization.LogRegularModels.nonUnits C.R := by
  rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)

theorem regularCoord_mem_nonUnits (j : Fin C.c) : C.y j ∈ Desingularization.LogRegularModels.nonUnits C.R := by
  rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

theorem isUnitIn_residueCoord (l : Fin C.d) : Desingularization.LogRegularModels.IsUnitIn C.R (C.W l) := by
  have := C.res.1 (X l) (X_ne_zero l)
  simpa using this

theorem residueCoord_mem (l : Fin C.d) : C.W l ∈ C.R := (isUnitIn_residueCoord C l).1

theorem toFun_residueCoord_eq_one (l : Fin C.d) : η.v (C.W l) = 1 := (isUnitIn_iff_toFun_eq_one C (residueCoord_mem C l)).1 (isUnitIn_residueCoord C l)

def imageRing (P : K →ₐ[k] Ω) (C : LogCoordinateSystem η) : Subalgebra k Ω := C.R.map P

theorem mem_imageRing {z : Ω} : z ∈ imageRing P C ↔ ∃ f ∈ C.R, P f = z := Subalgebra.mem_map

theorem map_mem_imageRing {f : K} (hf : f ∈ C.R) : P f ∈ imageRing P C := (mem_imageRing C).2 ⟨f, hf, rfl⟩

theorem exists_isAffineModel_imageRing_eq (hP : IsIsometricEmbedding η P) (hL : IsImageField P L) :
    ∃ B : Subalgebra k Ω, IsAffineModel (normValuation Ω) L B ∧ (imageRing P C : Set Ω) = localizationSetAtCenter (normValuation Ω) B := by
  obtain ⟨A, hA, hRA⟩ := C.pt
  obtain ⟨-, hAR, hloc⟩ := (subalgebraSpectrumProperties k).spec_iff.1 hRA
  refine ⟨A.map P, ⟨hA.1.map P, ?_, fun z => ?_⟩, ?_⟩
  · rintro z ⟨a, ha, rfl⟩
    exact (normValuation_map_le_one_iff hP a).2 (toFun_le_one_of_mem C (hAR ha))
  · constructor
    · intro hz
      obtain ⟨x, rfl⟩ := (hL z).1 hz
      obtain ⟨a, ha, b, hb, -, rfl⟩ := hA.2.1 x
      exact ⟨P a, ⟨a, ha, rfl⟩, P b, ⟨b, hb, rfl⟩, map_div₀ P a b⟩
    · rintro ⟨g, ⟨a, -, rfl⟩, h, ⟨b, -, rfl⟩, rfl⟩
      exact (hL _).2 ⟨a / b, map_div₀ P a b⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := (mem_imageRing C).1 hz
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc x hx
      refine ⟨P a, ⟨a, ha, rfl⟩, P b, ⟨b, hb, rfl⟩, ?_, map_div₀ P a b⟩
      exact (normValuation_map_eq_one_iff hP b).2 ((isUnitIn_iff_toFun_eq_one C hbu.1).1 hbu)
    · rintro ⟨g, ⟨a, ha, rfl⟩, h, ⟨b, hb, rfl⟩, h1, rfl⟩
      have hbu : Desingularization.LogRegularModels.IsUnitIn C.R b := (isUnitIn_iff_toFun_eq_one C (hAR hb)).2 ((normValuation_map_eq_one_iff hP b).1 h1)
      have : a * b⁻¹ ∈ C.R := mul_mem (hAR ha) hbu.2.2
      refine (mem_imageRing C).2 ⟨a * b⁻¹, this, ?_⟩
      rw [map_mul, map_inv₀, div_eq_mul_inv]; rfl
end
end Desingularization.SemistableReduction.CubeTranslations.ImageChart
