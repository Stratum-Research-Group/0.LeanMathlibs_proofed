import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOfForm
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOverDVRDefs
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.CommutativeAlgebraAtLevels

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem IsDiscreteBase.isDiscreteValuationRing_integer (hD : IsDiscreteBase vk) : IsDiscreteValuationRing vk.integer := by
  have := hD.isPrincipalIdealRing_integer
  have : ValuationRing vk.integer := ValuationRing.of_integers vk (Valuation.integer.integers vk)
  refine { not_a_field' := fun h => ?_ }
  have hlt : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) < 1 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt
  have hmem : (⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, hlt.le⟩ : vk.integer) ∈ IsLocalRing.maximalIdeal vk.integer := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have h1 : (u : vk.integer) * (u⁻¹ : (vk.integer)ˣ) = 1 := u.mul_inv
    have h2 : vk (((u : vk.integer) : k)) * vk ((((u⁻¹ : (vk.integer)ˣ) : vk.integer) : k)) = 1 := by
      rw [← map_mul]
      have h5 : ((u : vk.integer) : k) * (((u⁻¹ : (vk.integer)ˣ) : vk.integer) : k) = 1 :=
        congrArg Subtype.val h1
      rw [h5, map_one]
    rw [hu] at h2
    have h3 : vk ((((u⁻¹ : (vk.integer)ˣ) : vk.integer) : k)) ≤ 1 :=
      ((u⁻¹ : (vk.integer)ˣ) : vk.integer).2
    have h4 : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * vk ((((u⁻¹ : (vk.integer)ˣ) : vk.integer) : k)) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right zero_le h3) hlt
    exact absurd h2 h4.ne
  rw [h] at hmem
  exact Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk) (congrArg Subtype.val ((Ideal.mem_bot).1 hmem))

theorem normalizationIsFG_of_normalizationFiniteOverDVRCharZero (h : NormalizationFiniteOverDVRCharZero.{u}) [CharZero k] (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG vk := by
  classical
  intro K _ _ A hA hF
  have := hD.isDiscreteValuationRing_integer
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : FaithfulSMul vk.integer K := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b hab =>
    Subtype.ext ((algebraMap k K).injective hab)
  have hfin : Module.Finite A (integralClosure A K) := h vk.integer K A hA hF
  obtain ⟨t, ht⟩ := hfin.fg_top
  obtain ⟨c, hc, hc0, hct⟩ := exists_ne_zero_mul_mem_of_finset A hF (t.image fun y : integralClosure A K => (y : K))
  let C := integralClosure A K
  letI : CommRing A := A.toCommRing
  letI : CommRing C := C.toCommRing
  let aAC : Algebra A C := C.algebra
  letI : Algebra A C := aAC
  letI : SMul A C := aAC.toSMul
  letI : Module A C := aAC.toModule
  have hall : ∀ y : C, c * (y : K) ∈ A := fun y => by
    have hy : y ∈ Submodule.span A (t : Set (integralClosure A K)) := ht ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz => exact hct _ (Finset.mem_image.2 ⟨z, hz, rfl⟩)
    | zero => simp
    | add u w _ _ hu hw =>
      have : c * ((u + w : integralClosure A K) : K) = c * (u : K) + c * (w : K) := by
        push_cast; ring
      rw [this]; exact add_mem hu hw
    | smul a w _ hw =>
      have : c * ((a • w : C) : K) = (a : K) * (c * (w : K)) := by
        have h1 : ((a • w : C) : K) = (a : K) * (w : K) := rfl
        rw [h1]; ring
      rw [this]; exact A.mul_mem a.2 hw
  exact normalization_fg_of_common_denominator A hA (hD.isNoetherianRing_of_fg A hA) c hc0 fun y hy =>
    hall ⟨y, (Desingularization.SemistableReduction.LevelSubrings.memNormalizeIffIsIntegral k vk K A y).1 hy⟩
end

theorem normalizationIsFG_atAllLevels_of_normalizationFiniteOverDVRCharZero (h : NormalizationFiniteOverDVRCharZero.{u}) : IsTrueOnDiscreteSubfieldsCharZeroOfNormalizationIsFG.{u} fun _ _ vk _ _ => Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG vk :=
  fun _ _ g _ _ _ L =>
    have : CharZero L.E :=
      ⟨fun a b h => Nat.cast_injective (R := g.Eb) (by simpa using congrArg L.E.subtype h)⟩
    normalizationIsFG_of_normalizationFiniteOverDVRCharZero h (isDiscreteBase_discreteSubfieldOver L)

end Desingularization.SemistableReduction.LevelIdeals
