import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.LocalizationCompatibility
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace CorrespondenceUnits
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceUnits.isUnit_iff_v_eq_one (V : PerfectCompleteValuation p O) (x : O) : IsUnit x ↔ V.v x = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    apply le_antisymm (V.le_one _)
    have h := congrArg V.v u.mul_inv
    rw [map_mul, map_one] at h
    calc (1 : NNReal) = V.v u * V.v ↑u⁻¹ := h.symm
      _ ≤ V.v u := mul_le_of_le_one_right (by positivity) (V.le_one _)
  · intro h
    exact isUnit_of_dvd_one (V.dvd_of_le 1 x (by rw [h, map_one]))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceUnits.isUnit_wittVector_iff_isUnit_coeff_zero (x : WittVector p O) : IsUnit x ↔ IsUnit (x.coeff 0) := by
  constructor
  · intro h
    simpa [WittVector.constantCoeff_apply] using
      (WittVector.constantCoeff : WittVector p O →+* O).isUnit_map h
  · rintro ⟨u, hu⟩
    exact (WittVector.mkUnit hu.symm).isUnit

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceUnits.correspondencePreservesUnits (V : PerfectCompleteValuation p O) : CorrespondencePreservesUnits V := by
  intro n S _ C j τ hD hC s
  obtain ⟨⟨-, hxal⟩, -, hs⟩ := hC
  obtain ⟨a, w, ha, -, hξ⟩ := hD
  have hmem := Ideal.mem_map_of_mem (WittVector.constantCoeff : WittVector p O →+* O) (hs s)
  rw [Ideal.map_span, Set.image_pair, Ideal.mem_span_pair] at hmem
  obtain ⟨c₁, c₂, hc⟩ := hmem
  have hFF : WittVector.constantCoeff (j (C.definingEquation p)) = a := by
    rw [hξ, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
      WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  have hT : WittVector.constantCoeff (WittVector.teichmuller p (boundaryMonomialAt C τ)) = boundaryMonomialAt C τ := by
    rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  rw [hFF, hT] at hc
  set d := WittVector.constantCoeff (j s - WittVector.teichmuller p (τ s)) with hd
  have hdv : V.v d < 1 := by
    rw [← hc]
    refine lt_of_le_of_lt (V.v.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _)) hxal
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _)) ha
  have hsplit : (j s).coeff 0 = τ s + d := by
    rw [hd, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero]
    ring
  rw [isUnit_wittVector_iff_isUnit_coeff_zero, isUnit_iff_v_eq_one V, isUnit_iff_v_eq_one V, hsplit]
  constructor
  · intro h
    by_contra hne
    have hlt : V.v (τ s) < 1 := lt_of_le_of_ne (V.le_one _) hne
    have := lt_of_le_of_lt (V.v.map_add _ _) (max_lt hlt hdv)
    rw [h] at this
    exact lt_irrefl _ this
  · intro h
    rw [Valuation.map_add_eq_of_lt_left V.v (by rw [h]; exact hdv), h]

end CorrespondenceUnits
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
