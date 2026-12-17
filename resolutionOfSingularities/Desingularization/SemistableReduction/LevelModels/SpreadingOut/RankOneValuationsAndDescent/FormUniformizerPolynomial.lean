import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SmallValuationTranscendental
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
open Polynomial

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem embedding_aeval_formUniformizer (L : FunctionFieldForm g K) (f : kk[X]) : L.incl (aeval L.formUniformizer f) = algebraMap g.Eb K (aeval L.ϖ f) := by
  rw [aeval_def, aeval_def, hom_eval₂, hom_eval₂, L.embedding_formUniformizer_eq_uniformizer]
  congr 1
  ext c
  exact L.compat c

theorem aeval_formUniformizer_mem_subfieldIntegers_inv_mem (L : FunctionFieldForm g K) {f : kk[X]} (hf : f.coeff 0 ≠ 0) :
    aeval L.formUniformizer f ≠ 0 ∧ aeval L.formUniformizer f ∈ L.subfieldIntegers ∧ (aeval L.formUniformizer f)⁻¹ ∈ L.subfieldIntegers := by
  have hE : aeval L.ϖ f ∈ L.E :=
    (Algebra.adjoin_le (S := L.E.toSubalgebra) (Set.singleton_subset_iff.2 L.mem))
      (aeval_mem_adjoin_singleton kk L.ϖ)
  have h1 := valuation_aeval_eq_one_of_coeff_zero_ne_zero g L.lt hf
  refine ⟨fun h => ?_, ⟨_, hE, h1.le, embedding_aeval_formUniformizer L f⟩,
    ⟨_, L.E.inv_mem hE, by rw [map_inv₀, h1, inv_one], by rw [map_inv₀, map_inv₀, embedding_aeval_formUniformizer]⟩⟩
  have hc := embedding_aeval_formUniformizer L f
  rw [h, map_zero] at hc
  have h0 : aeval L.ϖ f = 0 := (map_eq_zero _).1 hc.symm
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

theorem aeval_formUniformizer_ne_zero (L : FunctionFieldForm g K) {f : kk[X]} (hf : f ≠ 0) : aeval L.formUniformizer f ≠ 0 := fun h => by
  have hc := embedding_aeval_formUniformizer L f
  rw [h, map_zero] at hc
  exact aeval_ne_zero_of_valuation_lt_one g L.ne L.lt hf ((map_eq_zero _).1 hc.symm)

theorem subfieldIntegers_subset_of_isUnitIn_aeval (L : FunctionFieldForm g K) {S : Subalgebra kk L.formField} (hn : ∀ x : L.formField, IsIntegral S x → x ∈ S)
    (hu : ∀ f : kk[X], f ≠ 0 → Desingularization.LogRegularModels.IsUnitIn S (aeval L.formUniformizer f)) : L.subfieldIntegers ⊆ (S : Set L.formField) := by
  rintro y ⟨x, -, -, hyx⟩
  obtain ⟨Q, hQ0, hQ⟩ := exists_eval₂_eq_zero_of_valuation_lt_one g L.ne L.lt x
  let φ : kk[X] →+* L.formField := ((aeval L.formUniformizer : kk[X] →ₐ[kk] L.formField) : kk[X] →+* L.formField)
  have hmem : ∀ f : kk[X], φ f ∈ S := fun f => by
    by_cases h : f = 0
    · rw [h, map_zero]
      exact S.zero_mem
    · exact (hu f h).1
  let ψ : kk[X] →+* S := φ.codRestrict S hmem
  have hψ : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun f hf => by
    by_contra h
    exact aeval_formUniformizer_ne_zero L h (congrArg Subtype.val hf)
  have h0 : eval₂ φ y Q = 0 := by
    apply L.incl.injective
    rw [map_zero, hom_eval₂, hyx]
    have hc : L.incl.comp φ =
        (algebraMap g.Eb K).comp ((aeval L.ϖ : kk[X] →ₐ[kk] g.Eb) : kk[X] →+* g.Eb) :=
      RingHom.ext fun f => embedding_aeval_formUniformizer L f
    rw [hc, ← hom_eval₂, hQ, map_zero]
  have h1 : aeval y (Q.map ψ) = 0 := by
    rw [aeval_def, eval₂_map]
    exact h0
  have h2 := isIntegral_leadingCoeff_smul (Q.map ψ) y h1
  rw [leadingCoeff_map_of_injective hψ] at h2
  have hl := hu Q.leadingCoeff (leadingCoeff_ne_zero.2 hQ0)
  have h4 : φ Q.leadingCoeff * y ∈ S := hn _ h2
  have hy : y = (φ Q.leadingCoeff)⁻¹ * (φ Q.leadingCoeff * y) :=
    (inv_mul_cancel_left₀ (show φ Q.leadingCoeff ≠ 0 from hl.2.1) y).symm
  rw [hy]
  exact S.mul_mem hl.2.2 h4

end Desingularization.SemistableReduction.LevelSubrings
