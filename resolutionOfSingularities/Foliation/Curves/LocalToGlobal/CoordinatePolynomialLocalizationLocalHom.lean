import Foliation.Curves.LocalToGlobal.CoordinatePolynomialLocalizationRegular

open IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations StrictHenselianSetting LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem coordinatePolynomialLocalization_le_Osh (hS : S.IsStandard) : coordinatePolynomialLocalization S ≤ S.strictHenselization := (coordinatePolynomialLocalization_le_Osharp hS).trans hS.kummerNormalization_le

theorem isUnit_coordinatePolynomialLocalization_iff (hS : S.IsStandard) (x : coordinatePolynomialLocalization S) : IsUnit x ↔ S.residueEval (x : E) ≠ 0 := by
  constructor
  · intro hx; exact ev_ne_zero_of_isUnit_of_le_Osh hS (coordinatePolynomialLocalization_le_Osh hS) x hx
  · intro h0
    have hinv : (x : E)⁻¹ ∈ coordinatePolynomialLocalization S := StrictHenselianSetting.inv_mem_localizationAt hS (adjoin_liftField_coords_le_Osh hS) x.2 h0
    have hx0 : (x : E) ≠ 0 := fun h => h0 (by rw [h]; exact ev_map_zero hS)
    exact IsUnit.of_mul_eq_one (⟨_, hinv⟩ : coordinatePolynomialLocalization S) (Subtype.ext (mul_inv_cancel₀ hx0))

theorem isUnit_Osharp_iff_ev_ne_zero (hS : S.IsStandard) (x : S.kummerNormalization) : IsUnit x ↔ S.residueEval (x : E) ≠ 0 := by
  constructor
  · intro hx; exact ev_ne_zero_of_isUnit_of_le_Osh hS hS.kummerNormalization_le x hx
  · intro h0
    have hx0 : (x : E) ≠ 0 := fun h => h0 (by rw [h]; exact ev_map_zero hS)
    exact IsUnit.of_mul_eq_one (⟨_, inv_mem_Osharp_of_ev_ne_zero hS x.2 h0⟩ : S.kummerNormalization) (Subtype.ext (mul_inv_cancel₀ hx0))

theorem isLocalHom_coordinatePolynomialLocalization_Osharp (hS : S.IsStandard) :
    IsLocalHom (Subalgebra.inclusion (coordinatePolynomialLocalization_le_Osharp hS)).toRingHom := by
  refine ⟨fun x hx => ?_⟩
  rw [isUnit_coordinatePolynomialLocalization_iff hS]
  exact (isUnit_Osharp_iff_ev_ne_zero hS _).1 hx

theorem map_maximalIdeal_coordinatePolynomialLocalization_Osharp (hS : S.IsStandard) [IsLocalRing (coordinatePolynomialLocalization S)] [IsLocalRing S.kummerNormalization] :
    (maximalIdeal (coordinatePolynomialLocalization S)).map (Subalgebra.inclusion (coordinatePolynomialLocalization_le_Osharp hS)).toRingHom = maximalIdeal S.kummerNormalization := by
  obtain ⟨hreg, hspan, -⟩ := hS.kummerNormalization_regular
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_Osharp_iff_ev_ne_zero hS, not_not]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_coordinatePolynomialLocalization_iff hS, not_not] at hx
    exact hx
  · have e : maximalIdeal S.kummerNormalization = Ideal.span {a : S.kummerNormalization | ∃ i, (a : E) = S.regularParams i} := by
      rw [← hspan]
    rw [e, Ideal.span_le]
    rintro a ⟨i, hi⟩
    have hnC : S.regularParams i ∈ coordinatePolynomialLocalization S := adjoin_liftField_coords_le_coordinatePolynomialLocalization hS (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
    have hm : (⟨S.regularParams i, hnC⟩ : coordinatePolynomialLocalization S) ∈ maximalIdeal (coordinatePolynomialLocalization S) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_coordinatePolynomialLocalization_iff hS, not_not]
      exact ev_n_eq_zero hS i
    have := Ideal.mem_map_of_mem (Subalgebra.inclusion (coordinatePolynomialLocalization_le_Osharp hS)).toRingHom hm
    have ea : a = (Subalgebra.inclusion (coordinatePolynomialLocalization_le_Osharp hS)).toRingHom ⟨S.regularParams i, hnC⟩ := Subtype.ext hi
    rw [ea]; exact this

end Foliation.Curves.LocalToGlobal
