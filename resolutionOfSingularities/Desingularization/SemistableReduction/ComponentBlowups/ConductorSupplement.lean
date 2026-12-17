import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.Conductor
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements

namespace Desingularization.SemistableReduction.RegularSncBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.NormalizationConditions
universe u

theorem conductorContainsPow (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : ConductorContainsPow k := by
  intro K _ _ O c hFG hFr hc hcO hyp
  have B := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨-, T, hTf, hTeq⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k hFG hFr
  have hTsub : T ⊆ LogRegularModels.normalization O := fun t ht => by
    rw [hTeq]; exact Submodule.subset_span ht
  have hN : ∀ g ∈ c, ∃ N : ℕ, ∀ t ∈ T, g ^ N * t ∈ O := by
    intro g hg
    have h := fun t (ht : t ∈ T) => _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.NormalizationConditions.exists_pow_mul_mem_of_mem_normalization B hcO hyp hTsub hg ht
    choose! n hn using h
    obtain ⟨M, hM⟩ := (hTf.image n).bddAbove
    refine ⟨M, fun t ht => ?_⟩
    have hle : n t ≤ M := hM ⟨t, ht, rfl⟩
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact O.mul_mem (O.pow_mem (hcO hg) _) (hn t ht)
  let Q : Ideal O :=
    { carrier := {a | ∀ t ∈ T, (a : K) * t ∈ O}
      add_mem' := fun {a b} ha hb t ht => by
        simpa [add_mul] using O.add_mem (ha t ht) (hb t ht)
      zero_mem' := fun t _ => by simp
      smul_mem' := fun b a ha t ht => by
        simpa [mul_assoc] using O.mul_mem b.2 (ha t ht) }
  let J : Ideal O := Ideal.span (((↑) : O → K) ⁻¹' c)
  have hJfg : J.FG := ⟨(hc.preimage Subtype.val_injective.injOn).toFinset, by simp [J]⟩
  have hJQ : J ≤ Q.radical := by
    rw [Ideal.span_le]
    intro a ha
    obtain ⟨N, hN'⟩ := hN _ ha
    exact ⟨N, fun t ht => by simpa using hN' t ht⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJQ hJfg
  have hmap : ∀ s : ℕ, (Submodule.span O c ^ s : Submodule O K) =
      Submodule.map (Algebra.ofId O K).toLinearMap (J ^ s) := by
    intro s
    rw [Submodule.map_pow]
    congr 1
    simp only [J, Ideal.span, Submodule.map_span]
    congr 1
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hcO hx⟩, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  refine ⟨n, fun s hs x hx h hh => ?_⟩
  rw [SetLike.mem_coe, hmap s] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hyQ : y ∈ Q := hn (Ideal.pow_le_pow_right hs hy)
  rw [← SetLike.mem_coe, hTeq] at hh
  change h ∈ Submodule.span O T at hh
  change (Algebra.ofId O K) y * h ∈ O
  simp only [Algebra.ofId_apply]
  induction hh using Submodule.span_induction with
  | mem t ht => simpa using hyQ t ht
  | zero => simp
  | add a b _ _ ha hb => simpa [mul_add] using O.add_mem ha hb
  | smul a b _ hb =>
    rw [Algebra.smul_def, mul_left_comm]
    exact O.mul_mem a.2 hb

end Desingularization.SemistableReduction.RegularSncBlowups

