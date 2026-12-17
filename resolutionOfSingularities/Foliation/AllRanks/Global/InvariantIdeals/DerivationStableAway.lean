import Foliation.AllRanks.Global.InvariantIdeals.NormalizedBlowupChartAlgebra
import Foliation.AllRanks.Global.InvariantIdeals.BasisExtensions

universe u

set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.CompleteModels
open Statement.RationalCharts

section Tools

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_mapsTo_awayE {C : Subalgebra k E} {θ : Derivation k E E} (hθC : ∀ c ∈ C, θ c ∈ C) {f : E} (hfC : f ∈ C)
    (hf0 : f ≠ 0) : ∀ c ∈ awayIn C f, θ c ∈ awayIn C f := by
  have hfi : f⁻¹ ∈ awayIn C f := Algebra.subset_adjoin (Or.inr rfl)
  have hCA : ∀ c ∈ C, c ∈ awayIn C f := fun c hc => Algebra.subset_adjoin (Or.inl hc)
  intro c hc
  unfold awayIn at hc
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact hCA _ (hθC x hx)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      have h1 : θ (f * f⁻¹) = 0 := by rw [mul_inv_cancel₀ hf0, Derivation.map_one_eq_zero]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
      have h2 : f * θ f⁻¹ = -(f⁻¹ * θ f) := by linear_combination h1
      have e : θ f⁻¹ = -(f⁻¹ * f⁻¹ * θ f) := by
        calc θ f⁻¹ = f⁻¹ * (f * θ f⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hf0, one_mul]
          _ = -(f⁻¹ * f⁻¹ * θ f) := by rw [h2]; ring
      rw [e]
      exact neg_mem (mul_mem (mul_mem hfi hfi) (hCA _ (hθC f hfC)))
  | algebraMap c =>
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem subset_integralClosureIdeal {C : Subalgebra k E} {I : Set E} (hI : I ⊆ C) : I ⊆ integralClosureIdeal C I := by
  classical
  intro x hx
  refine ⟨hI hx, 1, fun i => if i = 1 then -x else 0, one_pos, fun i => ?_, ?_⟩
  · show (if i = 1 then -x else 0) ∈ _
    split_ifs with h
    · subst h
      rw [pow_one]
      exact neg_mem (Submodule.subset_span hx)
    · exact zero_mem _
  · simp

theorem normalizedBlowupChart_fg_of_mem_spanIn [Desingularization.PerfectBaseField k] (C : Subalgebra k E) (hfg : C.FG) (I : Set E) (hI : I ⊆ C) (a : E)
    (haS : a ∈ spanIn C I) : (normalizedBlowupChart C I a).FG := by
  have hblF : ∀ d ∈ blowupChart C I a, d ∈ fractionFieldIn C := by
    intro d hd
    rw [← fractionFieldIn_blowupChart C I hI a haS]; exact mem_fractionFieldIn_of_mem _ hd
  set B' : Subalgebra k (fractionFieldIn C) := (blowupChart C I a).comap (fractionFieldIn C).val with hB'
  have hB'fg : B'.FG := by
    apply Subalgebra.fg_of_fg_map B' (fractionFieldIn C).val Subtype.val_injective
    have : B'.map (fractionFieldIn C).val = blowupChart C I a := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hz; exact ⟨⟨z, hblF z hz⟩, hz, rfl⟩
    rw [this]; exact blowupChart_fg C hfg I hI a
  have hB'frac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField B' := by
    intro x
    obtain ⟨r, hr, s, hs, hs0, hx⟩ := exists_div_ne_zero_of_mem_fractionFieldIn (x : E) x.2
    refine ⟨⟨r, mem_fractionFieldIn_of_mem C hr⟩, le_blowupChart C I a hr, ⟨s, mem_fractionFieldIn_of_mem C hs⟩, le_blowupChart C I a hs, ?_, ?_⟩
    · intro h; exact hs0 (congrArg Subtype.val h)
    · apply Subtype.ext; simpa using hx
  obtain ⟨hAch, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k) hB'fg hB'frac
  set A := normalization B' with hAdef
  have memA : ∀ x : fractionFieldIn C, x ∈ A ↔ (x : E) ∈ normalizedBlowupChart C I a := by
    intro x
    have h1 : x ∈ A ↔ IsIntegral B' x := by
      constructor
      · intro hx
        have hle : A ≤ (integralClosure B' (fractionFieldIn C)).restrictScalars k := by
          apply Algebra.adjoin_le
          intro z hz; exact hz
        exact hle hx
      · intro hx; exact Algebra.subset_adjoin hx
    rw [h1, isIntegral_comap_fractionFieldIn_iff C (blowupChart C I a) hblF x]
    constructor
    · intro hx; exact Algebra.mem_inf.2 ⟨hx, x.2⟩
    · intro hx; exact isIntegral_of_mem_normalizationIn hx
  have hmap : A.map (fractionFieldIn C).val = normalizedBlowupChart C I a := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact (memA w).1 hw
    · intro hz
      have hzF : z ∈ fractionFieldIn C := by
        rw [← fractionFieldIn_normalizedBlowupChart C I hI a haS]; exact mem_fractionFieldIn_of_mem _ hz
      exact ⟨⟨z, hzF⟩, (memA _).2 hz, rfl⟩
  rw [← hmap]
  exact hAch.1.map _

theorem finiteDimensional_extendScalars_congr' {L1 L2 L : IntermediateField k E} (h12 : L1 = L2) (h1 : L1 ≤ L) (h2 : L2 ≤ L)
    (hf : FiniteDimensional L1 (IntermediateField.extendScalars h1)) :
    FiniteDimensional L2 (IntermediateField.extendScalars h2) := by
  subst h12; exact hf

theorem finiteDimensional_extendScalars_of_le_of_le {L0 M L1 : IntermediateField k E} (h0M : L0 ≤ M) (hM1 : M ≤ L1) (h01 : L0 ≤ L1)
    (hf : FiniteDimensional L0 (IntermediateField.extendScalars h01)) :
    FiniteDimensional L0 (IntermediateField.extendScalars h0M) := by
  haveI := hf
  have hle : IntermediateField.extendScalars h0M ≤ IntermediateField.extendScalars h01 :=
    (IntermediateField.extendScalars_le_extendScalars_iff h0M h01).2 hM1
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).toRingHom.injective

end Tools

end Foliation.AllRanks.Global.InvariantIdeals
