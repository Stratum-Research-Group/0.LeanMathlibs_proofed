import Foliation.Curves.LocalToGlobal.StrictHenselisationResidueMap
import Foliation.Curves.LocalToGlobal.StrictHenselDerivationFacts

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal

theorem existsStrictHenselizationInAlgClosure : ExistsStrictHenselizationInAlgClosure.{u} := by
  intro k Ω E _ _ _ _ _ _ _ _ _ O _ _ κ ρ hρmem hρsurj hρadd hρmul hρalg hρzero
  classical

  let A : LocalSubring E := @LocalSubring.mk E _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨V, hAV⟩ := LocalSubring.exists_le_valuationSubring A
  obtain ⟨hle, hlocal⟩ := LocalSubring.le_def.1 hAV
  have hS : ∀ s ∈ O, s ∈ V := fun s hs => hle hs
  have hinvV : ∀ x : E, V.valuation x = 1 → x⁻¹ ∈ V := fun x h1 => by
    rw [← Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem, map_inv₀, h1, inv_one]
  have hdom : ∀ s ∈ O, V.valuation s = 1 → s⁻¹ ∈ O := by
    intro s hs h1
    have hs0 : s ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1
    have hu : IsUnit (Subring.inclusion hle (⟨s, hs⟩ : O.toSubring)) :=
      IsUnit.of_mul_eq_one (⟨s⁻¹, hinvV s h1⟩ : V.toLocalSubring.toSubring)
        (Subtype.ext (mul_inv_cancel₀ hs0))
    obtain ⟨t, ht⟩ := (hlocal.map_nonunit _ hu).exists_right_inv
    have e : s * (t : E) = 1 := congrArg Subtype.val ht
    rw [← eq_inv_of_mul_eq_one_right e]
    exact t.2
  have htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1 := by
    intro c hc
    have h1 : algebraMap k E c ∈ V := hS _ (O.algebraMap_mem c)
    have h2 : (algebraMap k E c)⁻¹ ∈ V := by rw [← map_inv₀]; exact hS _ (O.algebraMap_mem c⁻¹)
    refine Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 h1) ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 h2) ?_
    rw [← _root_.map_mul, mul_inv_cancel₀ ((_root_.map_ne_zero_iff _ (algebraMap k E).injective).2 hc), _root_.map_one]
  have hac : IsAlgClosed E := inferInstance
  obtain ⟨ev, hmax, hadd, hmul, halg, hmem, hsurj, hevS⟩ :=
    StrictHenselisationInClosure.exists_residueMap_strictHenselizationAlongValuation (hac := hac) (htriv := htriv) (S := O) (hS := hS) (hSn := inferInstance) hdom κ ρ hρmem hρsurj
      hρadd hρmul hρalg hρzero
  have hIE := StrictHenselisationInClosure.localIndEtale_strictHenselizationAlongValuation (hac := hac) (htriv := htriv) (hS := hS) (hSn := inferInstance) hdom
  refine ⟨strictHenselizationAlongValuation hac htriv O hS inferInstance, ev, StrictHenselisationInClosure.le_strictHenselizationAlongValuation, ⟨StrictHenselisationInClosure.henselianLocalRing_strictHenselizationAlongValuation, fun h => hmax h⟩, hIE,
    ⟨StrictHenselisationInClosure.isLocalRing_strictHenselizationAlongValuation, ?_⟩, hadd, hmul, halg, hmem, hsurj, hevS⟩
  letI : Algebra O (strictHenselizationAlongValuation hac htriv O hS inferInstance) :=
    (Subalgebra.inclusion (StrictHenselisationInClosure.le_strictHenselizationAlongValuation (hac := hac) (htriv := htriv) (hS := hS) (hSn := inferInstance))).toRingHom.toAlgebra
  exact Local.Uniformization.map_maximalIdeal_of_localIndEtale hIE

end Foliation.Curves.LocalToGlobal
