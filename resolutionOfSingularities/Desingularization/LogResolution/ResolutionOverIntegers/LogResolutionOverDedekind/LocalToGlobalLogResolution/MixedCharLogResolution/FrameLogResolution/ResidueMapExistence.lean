import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelConductorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem isLocalRing_of_mem_or_inv_mem {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] {O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) : IsLocalRing O := by
  have hunit : ∀ a : O, (a : K) ≠ 0 → (a : K)⁻¹ ∈ O → IsUnit a := fun a h0 hi =>
    ⟨⟨a, ⟨(a : K)⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h0 : (a : K) = 0
  · right
    have : a = 0 := Subtype.ext h0
    subst this
    simp
  by_cases hi : (a : K)⁻¹ ∈ O
  · exact Or.inl (hunit a h0 hi)
  right
  have hb0 : ((1 - a : O) : K) ≠ 0 := by
    intro hb
    have : (a : K) = 1 := by
      have := hb
      push_cast at this
      linear_combination -this
    exact hi (by rw [this, inv_one]; exact O.one_mem)
  refine hunit _ hb0 ?_
  have hab : (a : K) + ((1 - a : O) : K) = 1 := by push_cast; ring
  rcases hO ((a : K) / ((1 - a : O) : K)) with h | h
  · have : ((1 - a : O) : K)⁻¹ = (a : K) / ((1 - a : O) : K) + 1 := by
      field_simp
      linear_combination -hab
    rw [this]
    exact O.add_mem h O.one_mem
  · exfalso
    apply hi
    have : (a : K)⁻¹ = 1 + ((a : K) / ((1 - a : O) : K))⁻¹ := by
      rw [inv_div]
      field_simp
      linear_combination -hab
    rw [this]
    exact O.add_mem O.one_mem h

theorem existsResidueMap : ExistsResidueMap.{u} p := by
  intro K _ _ O hO
  have : IsLocalRing O := isLocalRing_of_mem_or_inv_mem p hO.1
  have : (IsLocalRing.maximalIdeal O).IsMaximal := IsLocalRing.maximalIdeal.isMaximal O
  refine ⟨O ⧸ IsLocalRing.maximalIdeal O, Ideal.Quotient.field _, inferInstance,
    Ideal.Quotient.mkₐ (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (IsLocalRing.maximalIdeal O),
    Ideal.Quotient.mkₐ_surjective _ _, ?_⟩
  intro x
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  constructor
  · intro hnu hU
    apply hnu
    exact ⟨⟨x, ⟨(x : K)⁻¹, hU.2.2⟩, Subtype.ext (mul_inv_cancel₀ hU.2.1),
      Subtype.ext (inv_mul_cancel₀ hU.2.1)⟩, rfl⟩
  · intro hnU hu
    apply hnU
    obtain ⟨w, hw⟩ := hu
    have hm : (x : K) * (((w⁻¹ : Oˣ) : O) : K) = 1 := by
      have := congrArg (fun y : O => (y : K)) w.mul_inv
      simpa [hw] using this
    have hx0 : (x : K) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact zero_ne_one hm
    have hinv : (x : K)⁻¹ = (((w⁻¹ : Oˣ) : O) : K) := inv_eq_of_mul_eq_one_right hm
    exact ⟨x.2, hx0, hinv ▸ ((w⁻¹ : Oˣ) : O).2⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
