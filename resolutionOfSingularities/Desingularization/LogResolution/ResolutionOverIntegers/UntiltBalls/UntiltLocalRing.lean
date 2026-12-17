import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing

open WittVector NNReal

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isUnit_iff_v_eq_one (V : PerfectCompleteValuation p O) (x : O) : IsUnit x ↔ V.v x = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h2 := V.le_one (u : O)
    have h3 := V.le_one ((u⁻¹ : Oˣ) : O)
    have h4 : V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) ≤ V.v (u : O) :=
      mul_le_of_le_one_right zero_le h3
    rw [h1] at h4
    exact le_antisymm h2 h4
  · intro h
    exact isUnit_of_dvd_one (V.dvd_of_le 1 x (by rw [h, map_one]))

theorem mem_nonunits_iff_v_lt_one (V : PerfectCompleteValuation p O) (x : O) : x ∈ nonunits O ↔ V.v x < 1 := by
  rw [mem_nonunits_iff, isUnit_iff_v_eq_one]
  exact ⟨fun h => lt_of_le_of_ne (V.le_one x) h, fun h => ne_of_lt h⟩

theorem isLocalRing (V : PerfectCompleteValuation p O) : IsLocalRing O := by
  have : Nontrivial O := CharP.nontrivial_of_char_ne_one hp.out.one_lt.ne'
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  rw [mem_nonunits_iff_v_lt_one V] at ha hb ⊢
  exact lt_of_le_of_lt (V.v.map_add a b) (max_lt ha hb)

theorem isUnit_iff_isUnit_coeff_zero {R : Type*} [CommRing R] [CharP R p] (x : WittVector p R) :
    IsUnit x ↔ IsUnit (x.coeff 0) := by
  constructor
  · intro h
    simpa [constantCoeff_apply] using (constantCoeff : WittVector p R →+* R).isUnit_map h
  · rintro ⟨u, hu⟩
    exact (mkUnit hu.symm).isUnit

section

variable [IsLocalRing O]

open IsLocalRing

theorem charP_residueField : CharP (ResidueField O) p :=
  (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (residue O) p, CharP.cast_eq_zero, map_zero])

theorem residue_eq_zero_of_v_lt_one (V : PerfectCompleteValuation p O) (b : O) (hb : V.v b < 1) : residue O b = 0 :=
  (residue_eq_zero_iff b).2 ((mem_maximalIdeal _).2 ((mem_nonunits_iff_v_lt_one V b).2 hb))

theorem map_residue_teichmuller_add_p_mul (V : PerfectCompleteValuation p O) (b : O) (z : WittVector p O) (hb : V.v b < 1) :
    WittVector.map (residue O) (teichmuller p b + (p : WittVector p O) * z) =
      (p : WittVector p (ResidueField O)) * WittVector.map (residue O) z := by
  rw [map_add, map_mul, map_natCast, map_teichmuller, residue_eq_zero_of_v_lt_one V b hb, teichmuller_zero, zero_add]

theorem isUnit_of_isUnit_map_residue (w : WittVector p O) (h : IsUnit (WittVector.map (residue O) w)) :
    IsUnit w := by
  have := charP_residueField (p := p) (O := O)
  rw [isUnit_iff_isUnit_coeff_zero] at h ⊢
  rw [map_coeff] at h
  exact (isUnit_map_iff (residue O) _).1 h

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open WittVector NNReal IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isUnitOfDistinguishedDvd (V : PerfectCompleteValuation p O) : IsUnitOfDistinguishedDvd V := by
  intro ξ ξ' c hξ hξ' h
  obtain ⟨a, u, ha, -, rfl⟩ := hξ
  obtain ⟨a', u', ha', hu', rfl⟩ := hξ'
  have := isLocalRing V
  have := charP_residueField (p := p) (O := O)
  have hp0 : (p : WittVector p (ResidueField O)) ≠ 0 := p_nonzero p _
  have h2 : WittVector.map (residue O) u' =
      WittVector.map (residue O) u * WittVector.map (residue O) c := by
    have := congrArg (WittVector.map (residue O)) h
    rw [map_mul, map_residue_teichmuller_add_p_mul V a' u' ha', map_residue_teichmuller_add_p_mul V a u ha, mul_assoc] at this
    exact mul_left_cancel₀ hp0 this
  apply isUnit_of_isUnit_map_residue
  have hu'ρ := hu'.map (WittVector.map (residue O))
  rw [h2] at hu'ρ
  exact isUnit_of_mul_isUnit_right hu'ρ

theorem isDistinguishedSubTeichmuller (V : PerfectCompleteValuation p O) : IsDistinguishedSubTeichmuller V := by
  intro π₀ x hπ
  have := isLocalRing V
  have := charP_residueField (p := p) (O := O)
  set y : WittVector p O := (p : WittVector p O) - teichmuller p π₀ * x with hy
  set a : O := -(π₀ * x.coeff 0) with ha
  have hcy : constantCoeff y = a := by
    rw [hy, map_sub, map_mul, map_natCast, CharP.cast_eq_zero, constantCoeff_apply,
      constantCoeff_apply, teichmuller_coeff_zero, zero_sub]
  have hmem : y - teichmuller p a ∈ RingHom.ker (constantCoeff : WittVector p O →+* O) := by
    rw [RingHom.mem_ker, map_sub, hcy, constantCoeff_apply, teichmuller_coeff_zero, sub_self]
  rw [ker_constantCoeff, Ideal.mem_span_singleton] at hmem
  obtain ⟨w, hw⟩ := hmem
  have hva : V.v a < 1 := by
    rw [ha, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (V.le_one _)) hπ
  have hyw : y = teichmuller p a + (p : WittVector p O) * w := by rw [← hw]; ring
  refine ⟨a, w, hva, ?_, hyw⟩
  apply isUnit_of_isUnit_map_residue
  have hp0 : (p : WittVector p (ResidueField O)) ≠ 0 := p_nonzero p _
  have h1 : WittVector.map (residue O) y = (p : WittVector p (ResidueField O)) := by
    rw [hy, map_sub, map_mul, map_natCast, map_teichmuller, residue_eq_zero_of_v_lt_one V π₀ hπ, teichmuller_zero,
      zero_mul, sub_zero]
  have h2 := congrArg (WittVector.map (residue O)) hyw
  rw [h1, map_residue_teichmuller_add_p_mul V a w hva] at h2
  have h3 : WittVector.map (residue O) w = 1 :=
    (mul_left_cancel₀ hp0 (h2.symm.trans (mul_one _).symm))
  rw [h3]
  exact isUnit_one

theorem quotSpanEquivUntiltQuot_of_untiltNormIsValuation (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) : QuotSpanEquivUntiltQuot V := by
  intro ξ a hξ hpa
  obtain ⟨hT, -, -, hle, -⟩ := hN ξ hξ
  set J : Ideal (WittVector p O) := Ideal.span ({teichmuller p a, ξ} : Set (WittVector p O))
    with hJ
  let c : WittVector p O →+* O := constantCoeff
  have hc : Function.Surjective c := constantCoeff_surjective p
  have hcT : ∀ b, c (teichmuller p b) = b := fun b => by
    simp only [c, constantCoeff_apply, teichmuller_coeff_zero]
  let ψ0 : WittVector p O →+* WittVector p O ⧸ J := Ideal.Quotient.mk J
  have hker : ∀ x ∈ RingHom.ker c, ψ0 x = 0 := by
    intro x hx
    rw [ker_constantCoeff, Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    have hp0 : ψ0 (p : WittVector p O) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ((hle _ _).1 hpa)
    rw [map_mul, hp0, zero_mul]
  let ψ1 : O →+* WittVector p O ⧸ J := (Ideal.Quotient.lift (RingHom.ker c) ψ0 hker).comp
    (RingHom.quotientKerEquivOfSurjective hc).symm.toRingHom
  have hψ1 : ∀ w, ψ1 (c w) = ψ0 w := by
    intro w
    have h1 : (RingHom.quotientKerEquivOfSurjective hc).symm (c w) = Ideal.Quotient.mk _ w := by
      rw [RingEquiv.symm_apply_eq]; rfl
    simp only [ψ1, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h1,
      Ideal.Quotient.lift_mk]
  have hψ1T : ∀ b, ψ1 b = Ideal.Quotient.mk J (teichmuller p b) := by
    intro b
    have := hψ1 (teichmuller p b)
    rw [hcT] at this
    exact this
  have hsurj : Function.Surjective ψ1 := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨c x, hψ1 x⟩
  have hkerψ : RingHom.ker ψ1 = Ideal.span {a} := by
    ext b
    rw [RingHom.mem_ker, hψ1T, Ideal.Quotient.eq_zero_iff_mem, hJ, ← hle, hT,
      Ideal.mem_span_singleton]
    constructor
    · exact V.dvd_of_le b a
    · rintro ⟨t, rfl⟩
      rw [map_mul]
      exact mul_le_of_le_one_right zero_le (V.le_one t)
  refine ⟨(Ideal.quotEquivOfEq hkerψ.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj), ?_⟩
  intro b
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk,
    hψ1T]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
