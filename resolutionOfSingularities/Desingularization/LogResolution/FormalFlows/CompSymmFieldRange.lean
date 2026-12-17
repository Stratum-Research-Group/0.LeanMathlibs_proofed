import Desingularization.LogResolution.FormalFlows.CenterSubalgebraAdjoin
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves Desingularization.LogResolution.AdditiveWords.EvaluationAlongAlgHom
namespace FieldRangeComposition
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

def equivFieldRange (Qb : L →ₐ[k] Ω) : L ≃ₐ[k] Qb.fieldRange := AlgEquiv.ofInjectiveField Qb

def compSymmFieldRange (Qb ϑ : L →ₐ[k] Ω) : Qb.fieldRange →ₐ[k] Ω := ϑ.comp (equivFieldRange Qb).symm.toAlgHom

theorem compSymmFieldRange_apply (Qb ϑ : L →ₐ[k] Ω) (x : Qb.fieldRange) (y : L) (h : (x : Ω) = Qb y) :
    compSymmFieldRange Qb ϑ x = ϑ y := by
  have e : x = equivFieldRange Qb y := Subtype.ext (by rw [h]; rfl)
  show ϑ ((equivFieldRange Qb).symm x) = ϑ y
  rw [e, AlgEquiv.symm_apply_apply]

theorem mem_adjoin_image_iff (φ : L →ₐ[k] Ω) (s : Set L) {x : Ω} :
    x ∈ Algebra.adjoin k ((fun f => φ f) '' s) ↔ ∃ y ∈ Algebra.adjoin k s, φ y = x := by
  rw [show (fun f => φ f) = (φ : L → Ω) from rfl, ← AlgHom.map_adjoin]
  exact Subalgebra.mem_map

theorem mem_centerLocalization_of_mem {B : Subalgebra k Ω} {x : Ω} (hx : x ∈ B) : x ∈ centerLocalization (normValuation Ω) B :=
  ⟨x, hx, 1, one_mem _, map_one _, (div_one x).symm⟩

theorem compSymmFieldRange_mem_fieldRange (Qb ϑ : L →ₐ[k] Ω) (x : Qb.fieldRange) : compSymmFieldRange Qb ϑ x ∈ ϑ.fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨_, rfl⟩

theorem exists_compSymmFieldRange_eq (Qb ϑ : L →ₐ[k] Ω) (y : Ω) (hy : y ∈ ϑ.fieldRange) : ∃ x, compSymmFieldRange Qb ϑ x = y := by
  obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  exact ⟨⟨Qb f, AlgHom.mem_fieldRange.2 ⟨f, rfl⟩⟩, compSymmFieldRange_apply Qb ϑ _ f rfl⟩

variable (Qb ϑ : L →ₐ[k] Ω) (H₀ : Set L)
  (B₀ : Subalgebra k Ω) (hB₀ : B₀ = Algebra.adjoin k ((fun f => Qb f) '' H₀))
  (hle : ∀ y ∈ Algebra.adjoin k H₀, ‖ϑ y‖ ≤ 1)
  (hlt : ∀ y ∈ Algebra.adjoin k H₀, ‖Qb y‖ < 1 → ‖ϑ y‖ < 1)
  (F : IntermediateField k Ω) (C' : ValuationChart (normValuation Ω) F)
  (hC' : (C'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' H₀)))

include hB₀ in
theorem mem_fieldRange_of_mem_subalgebra (x : Ω) (hx : x ∈ B₀) : x ∈ Qb.fieldRange := by
  rw [hB₀, mem_adjoin_image_iff] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact AlgHom.mem_fieldRange.2 ⟨y, rfl⟩

include hB₀ hle hlt in
theorem norm_compSymmFieldRange_le_one (x : Qb.fieldRange) (hx : (x : Ω) ∈ B₀) :
    ‖compSymmFieldRange Qb ϑ x‖ ≤ 1 ∧ (‖(x : Ω)‖ < 1 → ‖compSymmFieldRange Qb ϑ x‖ < 1) := by
  rw [hB₀, mem_adjoin_image_iff] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rw [compSymmFieldRange_apply Qb ϑ x y hyx.symm]
  exact ⟨hle y hy, fun h1 => hlt y hy (by rw [hyx]; exact h1)⟩

include hB₀ hC' in
theorem compSymmFieldRange_mem_centerRing (x : Qb.fieldRange) (hx : (x : Ω) ∈ B₀) : compSymmFieldRange Qb ϑ x ∈ C'.R := by
  rw [hB₀, mem_adjoin_image_iff] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rw [compSymmFieldRange_apply Qb ϑ x y hyx.symm]
  have : ϑ y ∈ (C'.R : Set Ω) := by
    rw [hC']
    exact mem_centerLocalization_of_mem ((mem_adjoin_image_iff ϑ _).2 ⟨y, hy, rfl⟩)
  exact this

include hB₀ hC' in
theorem exists_eq_div_compSymmFieldRange_of_mem_centerRing (y : Ω) (hy : y ∈ C'.R) : ∃ g h : Qb.fieldRange, (g : Ω) ∈ B₀ ∧ (h : Ω) ∈ B₀ ∧
    ‖compSymmFieldRange Qb ϑ h‖ = 1 ∧ y = compSymmFieldRange Qb ϑ g / compSymmFieldRange Qb ϑ h := by
  have hy' : y ∈ (C'.R : Set Ω) := hy
  rw [hC'] at hy'
  obtain ⟨g', hg', h', hh', hw, rfl⟩ := hy'
  obtain ⟨g0, hg0, rfl⟩ := (mem_adjoin_image_iff ϑ _).1 hg'
  obtain ⟨h0, hh0, rfl⟩ := (mem_adjoin_image_iff ϑ _).1 hh'
  refine ⟨⟨Qb g0, AlgHom.mem_fieldRange.2 ⟨g0, rfl⟩⟩,
    ⟨Qb h0, AlgHom.mem_fieldRange.2 ⟨h0, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [hB₀]; exact (mem_adjoin_image_iff Qb _).2 ⟨g0, hg0, rfl⟩
  · rw [hB₀]; exact (mem_adjoin_image_iff Qb _).2 ⟨h0, hh0, rfl⟩
  · rw [compSymmFieldRange_apply Qb ϑ _ h0 rfl]; exact norm_eq_one_of_normValuation_eq_one hw
  · exact (congrArg₂ (· / ·) (compSymmFieldRange_apply Qb ϑ _ g0 rfl) (compSymmFieldRange_apply Qb ϑ _ h0 rfl)).symm

end
end FieldRangeComposition
end Desingularization.LogResolution.AdditiveWords
