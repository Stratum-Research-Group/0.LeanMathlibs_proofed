import Desingularization.SemistableReduction.PolydiscInvariance.MonomialValuesAndResidues
import Desingularization.SemistableReduction.PolydiscInvariance.OptionElimEvaluation
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.PullbackChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions MvPolynomial
universe u

theorem aeval_mem_subalgebra {k A : Type u} [Field k] [CommRing A] [Algebra k A] (S : Subalgebra k A) {ι : Type}
    (t : ι → A) (ht : ∀ i, t i ∈ S) (p : MvPolynomial ι k) : aeval t p ∈ S := by
  have h := MvPolynomial.comp_aeval_apply (f := fun i => (⟨t i, ht i⟩ : S)) S.val p
  have e : (fun i => S.val (⟨t i, ht i⟩ : S)) = t := rfl
  rw [e] at h
  rw [← h]
  exact SetLike.coe_mem _

variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

def pullbackSubalgebra (P : K →ₐ[k] Ω) (C' : MonomialChart (normValuation Ω) L) : Subalgebra k K := C'.R.comap P

theorem mem_pullbackSubalgebra_iff (C' : MonomialChart (normValuation Ω) L) {f : K} : f ∈ pullbackSubalgebra P C' ↔ P f ∈ C'.R := Iff.rfl

theorem exists_apply_eq_of_mem_localRing (hL : IsImageField P L) (C' : MonomialChart (normValuation Ω) L) {z : Ω} (hz : z ∈ C'.R) : ∃ f, P f = z :=
  (hL z).1 (mem_of_mem_localRing C' z hz)

theorem apply_partialInv_of_mem_localRing (hL : IsImageField P L) (C' : MonomialChart (normValuation Ω) L) {z : Ω} (hz : z ∈ C'.R) : P (partialInv P z) = z :=
  map_partialInv_of_exists P (exists_apply_eq_of_mem_localRing hL C' hz)

theorem partialInv_mem_pullbackSubalgebra (hL : IsImageField P L) (C' : MonomialChart (normValuation Ω) L) {z : Ω} (hz : z ∈ C'.R) : partialInv P z ∈ pullbackSubalgebra P C' := by
  rw [mem_pullbackSubalgebra_iff, apply_partialInv_of_mem_localRing hL C' hz]
  exact hz

theorem isUnitIn_pullbackSubalgebra_iff (C' : MonomialChart (normValuation Ω) L) {f : K} (hf : f ∈ pullbackSubalgebra P C') : Desingularization.LogRegularModels.IsUnitIn (pullbackSubalgebra P C') f ↔ normValuation Ω (P f) = 1 := by
  rw [mem_pullbackSubalgebra_iff] at hf
  constructor
  · rintro ⟨-, h0, hi⟩
    rw [mem_pullbackSubalgebra_iff, map_inv₀] at hi
    exact eq_one_of_mem_localRing_of_inv_mem C' hf hi (by simpa using h0)
  · intro h1
    have h0 : P f ≠ 0 := by
      intro h
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    refine ⟨(mem_pullbackSubalgebra_iff C').2 hf, fun h => h0 (by rw [h, map_zero]), ?_⟩
    rw [mem_pullbackSubalgebra_iff, map_inv₀]
    exact inv_mem_localRing_of_eq_one C' _ hf h1

theorem mem_nonUnits_pullbackSubalgebra_iff (C' : MonomialChart (normValuation Ω) L) {f : K} : f ∈ Desingularization.LogRegularModels.nonUnits (pullbackSubalgebra P C') ↔ f ∈ pullbackSubalgebra P C' ∧ normValuation Ω (P f) < 1 := by
  constructor
  · rintro ⟨hf, hu⟩
    exact ⟨hf, lt_of_le_of_ne (le_one_of_mem_localRing C' _ ((mem_pullbackSubalgebra_iff C').1 hf)) fun h => hu ((isUnitIn_pullbackSubalgebra_iff C' hf).2 h)⟩
  · rintro ⟨hf, hl⟩
    exact ⟨hf, fun hu => absurd ((isUnitIn_pullbackSubalgebra_iff C' hf).1 hu) (ne_of_lt hl)⟩

theorem hasCenter_pullbackSubalgebra (hP : IsIsometricEmbedding η P) (C' : MonomialChart (normValuation Ω) L) : η.HasCenter (pullbackSubalgebra P C') := by
  refine ⟨by rw [hP.1]; exact le_top, fun f hf => ⟨?_, ?_⟩⟩
  · rw [toFun_eq_normValuation_map hP]
    exact_mod_cast le_one_of_mem_localRing C' _ ((mem_pullbackSubalgebra_iff C').1 hf)
  · rw [toFun_eq_normValuation_map hP, isUnitIn_pullbackSubalgebra_iff C' hf]
    constructor
    · intro h h'
      rw [h'] at h
      simp at h
    · intro h
      have := le_one_of_mem_localRing C' _ ((mem_pullbackSubalgebra_iff C').1 hf)
      exact_mod_cast lt_of_le_of_ne this h
end Desingularization.SemistableReduction.CubeTranslations.PullbackChart
