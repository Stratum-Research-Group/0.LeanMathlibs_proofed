import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.PullbackChartFiniteness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ImageSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases MvPolynomial
universe u

variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

theorem normValuation_apply_eq_toFun (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (f : K) : ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (P f) : ℝ≥0) : ℝ) = η.v f := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.normValuation_apply, hP.2.1]

theorem normValuation_lt_one_iff (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (f : K) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (P f) < 1 ↔ η.v f < 1 := by
  rw [← NNReal.coe_lt_coe, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_apply_eq_toFun hP, NNReal.coe_one]

theorem normValuation_le_one_iff (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (f : K) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (P f) ≤ 1 ↔ η.v f ≤ 1 := by
  rw [← NNReal.coe_le_coe, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_apply_eq_toFun hP, NNReal.coe_one]

theorem normValuation_eq_one_iff (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (f : K) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (P f) = 1 ↔ η.v f = 1 := by
  rw [← NNReal.coe_inj, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_apply_eq_toFun hP, NNReal.coe_one]

section
variable (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η)

theorem toFun_le_one_of_mem_ring {f : K} (hf : f ∈ C.R) : η.v f ≤ 1 := (C.cen.2 f hf).1

theorem isUnitIn_ring_iff {f : K} (hf : f ∈ C.R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn C.R f ↔ η.v f = 1 := by
  have h := C.cen.2 f hf
  constructor
  · intro hu
    exact le_antisymm h.1 (not_lt.1 fun hlt => h.2.1 hlt hu)
  · intro h1
    by_contra hu
    have h2 := h.2.2 hu
    rw [h1] at h2
    exact lt_irrefl _ h2

theorem mem_nonunitsIn_iff {f : K} : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn C.R ↔ f ∈ C.R ∧ η.v f < 1 := by
  constructor
  · rintro ⟨hf, hu⟩
    exact ⟨hf, ((C.cen.2 f hf).2).2 hu⟩
  · rintro ⟨hf, hl⟩
    exact ⟨hf, ((C.cen.2 f hf).2).1 hl⟩

theorem boundaryCoord_mem_nonunitsIn (i : Fin C.r) : C.x i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn C.R := by
  rw [C.maxl]
  exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem interiorCoord_mem_nonunitsIn (j : Fin C.c) : C.y j ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn C.R := by
  rw [C.maxl]
  exact Submodule.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))

theorem isUnitIn_residueCoord (l : Fin C.d) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn C.R (C.W l) := by
  have hPr : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive vk (X l : MvPolynomial (Fin C.d) k) := by
    refine ⟨fun m => ?_, Finsupp.single l 1, by rw [coeff_X]; simp⟩
    rw [coeff_X']
    split_ifs <;> simp
  have h := C.res.1 (X l) hPr
  simpa using h

theorem residueCoord_mem (l : Fin C.d) : C.W l ∈ C.R := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.isUnitIn_residueCoord C l).1

theorem toFun_residueCoord_eq_one (l : Fin C.d) : η.v (C.W l) = 1 := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.isUnitIn_ring_iff C (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.residueCoord_mem C l)).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.isUnitIn_residueCoord C l)

def imageRing (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.imageSubalgebra hP C.R

theorem mem_imageRing_iff (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) {z : Ω} : z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C ↔ ∃ f ∈ C.R, P f = z := Iff.rfl

theorem mem_imageRing_of_mem (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) {f : K} (hf : f ∈ C.R) : P f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C :=
  (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_iff C hP).2 ⟨f, hf, rfl⟩

theorem exists_isAffineModel_imageRing_eq_localizationAtCenter (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) :
    ∃ B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L B ∧ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := by
  obtain ⟨A, hA, hRA⟩ := C.pt
  obtain ⟨-, hAR, hloc⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hRA
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.imageSubalgebra hP A, ⟨Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.fg_imageSubalgebra hP hA.1, ?_, fun z => ?_⟩, ?_⟩
  · rintro z ⟨a, ha, rfl⟩
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_le_one_iff hP a).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.toFun_le_one_of_mem_ring C (hAR ha))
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
      obtain ⟨x, hx, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_iff C hP).1 hz
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc x hx
      refine ⟨P a, ⟨a, ha, rfl⟩, P b, ⟨b, hb, rfl⟩, ?_, map_div₀ P a b⟩
      exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_eq_one_iff hP b).2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.isUnitIn_ring_iff C hbu.1).1 hbu)
    · rintro ⟨g, ⟨a, ha, rfl⟩, h, ⟨b, hb, rfl⟩, h1, rfl⟩
      have hbu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn C.R b := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.isUnitIn_ring_iff C (hAR hb)).2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_eq_one_iff hP b).1 h1)
      have hab : a * b⁻¹ ∈ C.R := mul_mem (hAR ha) hbu.2.2
      refine (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_iff C hP).2 ⟨a * b⁻¹, hab, ?_⟩
      rw [map_mul, map_inv₀, div_eq_mul_inv]
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart
