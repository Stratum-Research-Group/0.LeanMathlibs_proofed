import Foliation.Curves.Local.Derivations.HenselRootConjugates
import Foliation.Curves.Local.Derivations.HenselRootPrimitiveElement
import Foliation.Curves.Local.Derivations.MinpolyDerivativeUnit

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem exists_isHenselRoot_mem_adjoinLocalization_of_root [CharZero k] [IsUltrametricDist Ω] (hac : IsAlgClosed Ω)
    (htriv1 : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) {S : Subalgebra k Ω}
    (hS : ∀ s ∈ S, ‖s‖ ≤ 1) (hSn : IsIntegrallyClosed S) {η1 η2 : Ω} (h1 : IsHenselRoot S η1)
    (B : Polynomial (Polynomial S)) (hB : B.Monic) (hB1 : ‖aeval η1 (B.coeff 1)‖ = 1)
    (hroot : (B.map (aeval η1).toRingHom).IsRoot η2) (hη2 : ‖η2‖ < 1) :
    ∃ η, IsHenselRoot S η ∧ η1 ∈ adjoinLocalization S η ∧ η2 ∈ adjoinLocalization S η := by
  obtain ⟨hη1, G1, hG1, hG1r, hG1c⟩ := h1
  obtain ⟨c, hc0, hc⟩ := exists_scalar_norm_add_smul_root_eq_one htriv1 hS hG1 hG1r hG1c hη1 B hB
  have hcc : ‖algebraMap k Ω c‖ = 1 := htriv1 c hc0
  have hηs : ‖η1 + algebraMap k Ω c * η2‖ < 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt hη1 (by rw [norm_mul, hcc, one_mul]; exact hη2))
  have hm1 : η1 ∈ IntermediateField.adjoin (fractionField S) {η1 + algebraMap k Ω c * η2} :=
    mem_adjoin_primitive_of_unique_common_root hac S hG1 hG1r B hB hroot c hc0 (fun r s hr hs hrs => by
      by_contra hne
      have := hc r s hr hs hne
      rw [hrs] at this
      linarith)
  have hm2 : η2 ∈ IntermediateField.adjoin (fractionField S) {η1 + algebraMap k Ω c * η2} := by
    have hc' : algebraMap k Ω c ∈ IntermediateField.adjoin (fractionField S) {η1 + algebraMap k Ω c * η2} := by
      rw [IsScalarTower.algebraMap_apply k (fractionField S) Ω c]
      exact IntermediateField.algebraMap_mem _ _
    have hηm := IntermediateField.mem_adjoin_simple_self (fractionField S) (η1 + algebraMap k Ω c * η2)
    have hne0 : algebraMap k Ω c ≠ 0 := by
      intro h; rw [h, norm_zero] at hcc; exact zero_ne_one hcc
    have e : η2 = ((η1 + algebraMap k Ω c * η2) - η1) / algebraMap k Ω c := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hne0]
    have := div_mem (sub_mem hηm hm1) hc'
    rwa [← e] at this
  have hint1 : IsIntegral S η1 := ⟨G1, hG1, by rw [← aeval_def]; exact hG1r⟩
  have hint2 : IsIntegral S η2 := by
    set A := integralClosure S Ω
    have hη1A : η1 ∈ A := hint1
    have hl : B.map (aeval η1).toRingHom ∈ lifts (algebraMap A Ω) := by
      refine (lifts_iff_coeff_lifts _).2 fun n => ?_
      refine ⟨⟨aeval η1 (B.coeff n), ?_⟩, by rw [coeff_map]; rfl⟩
      exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hη1A)
        (aeval_mem_adjoin_singleton S η1)
    obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl (hB.map _)
    have hA : IsIntegral A η2 := ⟨q, hqm, by rw [← eval_map, hq]; exact hroot⟩
    exact isIntegral_trans (R := S) _ hA
  have hcS : IsIntegral S (algebraMap k Ω c) := by
    rw [IsScalarTower.algebraMap_apply k S Ω c]; exact isIntegral_algebraMap
  have hint : IsIntegral S (η1 + algebraMap k Ω c * η2) := hint1.add (hcS.mul hint2)
  have hintK : IsIntegral (fractionField S) (η1 + algebraMap k Ω c * η2) :=
    ⟨(minpoly S _).map (toFractionField S), (minpoly.monic hint).map _, by
      rw [← aeval_def, aeval_map_toFractionField, minpoly.aeval]⟩
  have hconj := norm_conjugate_eq_one_of_add_smul htriv1 hS hG1r B hB hB1 hroot hη1 hη2 c hc0 hc hintK hm1 hm2
  obtain ⟨-, hd2, hd3⟩ := norm_aeval_derivative_minpoly_eq_one hac S hS hSn hint hηs hconj
  exact ⟨_, ⟨hηs, minpoly S _, minpoly.monic hint, minpoly.aeval S _, hd2⟩,
    hd3 η1 hm1 hint1, hd3 η2 hm2 hint2⟩

end Foliation.Curves.Local.Derivations
