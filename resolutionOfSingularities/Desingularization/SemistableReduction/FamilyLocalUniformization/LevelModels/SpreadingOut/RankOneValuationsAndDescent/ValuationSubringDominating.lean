import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FormEtaleAndValuationExtension
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeLocalization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BareResidueField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FreeBasisExtension
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearDisjointSymm
import Mathlib.RingTheory.Valuation.LocalSubring
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {F : Type u} [Field F] [Algebra kk F]

theorem add_mem_nonUnits_of_forall_mem_or_inv_mem (O' : Subalgebra kk F) (hv : ∀ x : F, x ∈ O' ∨ x⁻¹ ∈ O') :
    ∀ a ∈ Desingularization.LogRegularModels.nonUnits O', ∀ b ∈ Desingularization.LogRegularModels.nonUnits O', a + b ∈ Desingularization.LogRegularModels.nonUnits O' := by
  rintro a ⟨haO, han⟩ b ⟨hbO, hbn⟩
  refine ⟨O'.add_mem haO hbO, fun ⟨_, hab0, habi⟩ => ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    exact hbn ⟨hbO, by simpa using hab0, by simpa using habi⟩
  by_cases hb0 : b = 0
  · subst hb0
    exact han ⟨haO, ha0, by simpa using habi⟩
  rcases hv (a * b⁻¹) with h | h
  · apply hbn
    refine ⟨hbO, hb0, ?_⟩
    have e : b⁻¹ = (a + b)⁻¹ * (1 + a * b⁻¹) := by field_simp; ring
    rw [e]
    exact O'.mul_mem habi (O'.add_mem O'.one_mem h)
  · apply han
    refine ⟨haO, ha0, ?_⟩
    have e : a⁻¹ = (a + b)⁻¹ * (1 + (a * b⁻¹)⁻¹) := by field_simp
    rw [e]
    exact O'.mul_mem habi (O'.add_mem O'.one_mem h)
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_valuationSubring_dominating (R : Subalgebra g.vE.integer K) [IsLocalRing R] :
    ∃ B : ValuationSubring K, (∀ z ∈ R, z ∈ B) ∧ ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R, z ≠ 0 → z⁻¹ ∉ B := by
  let L : LocalSubring K := @LocalSubring.mk K _ R.toSubring (inferInstanceAs (IsLocalRing R))
  obtain ⟨B, hB⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  refine ⟨B, fun z hz => hle hz, ?_⟩
  rintro f ⟨hfR, hfn⟩ hf0 hfi
  apply hfn
  refine ⟨hfR, hf0, ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfR⟩) :=
    IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  obtain ⟨w, hw⟩ := hloc.map_nonunit _ hu
  have h1 : f * ((↑w⁻¹ : L.toSubring) : K) = 1 := by
    have := congrArg Subtype.val w.mul_inv
    rw [hw] at this
    simpa using this
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (↑w⁻¹ : L.toSubring).2

theorem valuation_lt_one_iff_inv_not_mem (B : ValuationSubring K) {x : K} (hx : x ≠ 0) : B.valuation x < 1 ↔ x⁻¹ ∉ B := by
  rw [← B.valuation_le_one_iff, map_inv₀, not_le]
  constructor
  · intro h
    exact one_lt_inv_iff₀.mpr ⟨(Valuation.pos_iff _).mpr hx, h⟩
  · intro h
    exact (one_lt_inv_iff₀.mp h).2

theorem exists_valuationSubring_restricting_to (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (O' : Subalgebra kk L.formField) (hv : ∀ x : L.formField, x ∈ O' ∨ x⁻¹ ∈ O')
    (hO : L.subfieldIntegers ⊆ (O' : Set L.formField)) (hpi : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits O') :
    ∃ B : ValuationSubring K, (∀ c : g.Eb, g.vE c ≤ 1 → B.valuation (algebraMap g.Eb K c) ≤ 1) ∧
      (∀ c : g.Eb, g.vE c < 1 → B.valuation (algebraMap g.Eb K c) < 1) ∧
      ∀ y : L.formField, B.valuation (L.incl y) ≤ 1 ↔ y ∈ O' := by
  have hadd := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.add_mem_nonUnits_of_forall_mem_or_inv_mem O' hv
  obtain ⟨hmax, hdn, hvert, -⟩ := Desingularization.SemistableReduction.LevelSubrings.extendedMaximalIdealIsMaximal_of_linearDisjointSymm Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm kk g K L O' hO hpi hadd
  have : IsLocalRing (L.baseChangeLocalization O') := by unfold Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.baseChangeLocalization; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_localizationAt hmax.isPrime
  obtain ⟨B, hle, hnu⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuationSubring_dominating (L.baseChangeLocalization O')
  have hW1 : ∀ c : g.Eb, g.vE c ≤ 1 → algebraMap g.Eb K c ∈ B := fun c hc =>
    hle _ (L.mem_baseChangeLocalization_of_mem O' (L.algebraMap_mem_baseChangeSubalgebra O' hc))
  refine ⟨B, fun c hc => (B.valuation_le_one_iff _).mpr (hW1 c hc), ?_, ?_⟩
  · intro c hc
    by_cases hc0 : c = 0
    · subst hc0
      simp
    have hc0' : algebraMap g.Eb K c ≠ 0 := by simpa using hc0
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_lt_one_iff_inv_not_mem B hc0']
    intro hci
    have hπpos : 0 < g.vE g.π := (Valuation.pos_iff _).mpr g.π_ne
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hπpos hc
    have hπ0 : algebraMap g.Eb K g.π ≠ 0 := by simpa using g.π_ne
    apply hnu _ hvert hπ0
    have hcN : g.vE (c ^ N / g.π) ≤ 1 := by
      rw [map_div₀, map_pow]
      exact (div_le_one₀ hπpos).mpr hN.le
    have e : (algebraMap g.Eb K g.π)⁻¹ =
        ((algebraMap g.Eb K c)⁻¹) ^ N * algebraMap g.Eb K (c ^ N / g.π) := by
      rw [map_div₀, map_pow, inv_pow, div_eq_mul_inv, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero N hc0'), one_mul]
    rw [e]
    exact mul_mem (pow_mem hci N) (hW1 _ hcN)
  · intro y
    rw [B.valuation_le_one_iff]
    constructor
    · intro hy
      by_contra hyO
      have hy0 : y ≠ 0 := fun h => hyO (h ▸ O'.zero_mem)
      have hyi : y⁻¹ ∈ O' := (hv y).resolve_left hyO
      have hnuy : L.incl y⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangeLocalization O') := by
        refine ⟨L.mem_baseChangeLocalization_of_mem O' (L.embedding_mem_baseChangeSubalgebra O' hyi), fun ⟨_, _, hinv⟩ => hyO ?_⟩
        have hmem : y ∈ L.comapSubalgebra (L.baseChangeLocalization O') := by
          show L.incl y ∈ L.baseChangeLocalization O'
          rwa [map_inv₀, inv_inv] at hinv
        rwa [hdn] at hmem
      exact hnu _ hnuy (by simpa using hy0) (by rwa [map_inv₀, inv_inv])
    · intro hy
      exact hle _ (L.mem_baseChangeLocalization_of_mem O' (L.embedding_mem_baseChangeSubalgebra O' hy))
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
