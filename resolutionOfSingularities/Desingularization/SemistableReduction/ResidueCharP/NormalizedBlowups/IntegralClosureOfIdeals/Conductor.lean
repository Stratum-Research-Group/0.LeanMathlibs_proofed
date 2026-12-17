import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.IntegralClosureOfIdeals.IntegralClosureProperties
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers.ValuationSubalgebraNormalization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem normalization_le_of_isValuationSubalgebra (B : SpecLocalizationProperties vk) {O V : Subalgebra vk.integer K} (hV : IsValuationSubalgebra V) (hOV : O ≤ V) :
    GlobalPrincipalization.normalization O ≤ V := by
  unfold GlobalPrincipalization.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  exact (B.normal_val.1 hx) V hV hOV

theorem mem_spec_and_isUnitIn_of_mem_spec_away (B : SpecLocalizationProperties vk) {O R : Subalgebra vk.integer K} {g : K} (hg : g ∈ O) (hg0 : g ≠ 0)
    (hR : R ∈ spec (away O g)) : R ∈ spec O ∧ IsUnitIn R g := by
  obtain ⟨hloc, hle, hfr⟩ := B.spec_iff.1 hR
  have hOa : O ≤ away O g := fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have hgi : g⁻¹ ∈ away O g := Algebra.subset_adjoin (Set.mem_union_right _ rfl)
  have hOR : O ≤ R := le_trans hOa hle
  have hgiR : g⁻¹ ∈ R := hle hgi
  have hgR : g ∈ R := hOR hg
  have hpowi : ∀ m : ℕ, (g⁻¹) ^ m ∈ R := fun m => R.pow_mem hgiR m
  refine ⟨B.spec_iff.2 ⟨hloc, hOR, ?_⟩, ⟨hgR, hg0, hgiR⟩⟩
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
  obtain ⟨m, hm⟩ := (B.mem_away hg hg0).1 ha
  obtain ⟨n, hn⟩ := (B.mem_away hg hg0).1 hb
  obtain ⟨hbR, hb0, hbiR⟩ := hbU
  refine ⟨g ^ n * (g ^ m * a), O.mul_mem (O.pow_mem hg n) hm,
    g ^ m * (g ^ n * b), O.mul_mem (O.pow_mem hg m) hn, ⟨hOR (O.mul_mem (O.pow_mem hg m) hn), ?_, ?_⟩, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ hg0) (mul_ne_zero (pow_ne_zero _ hg0) hb0)
  · have : (g ^ m * (g ^ n * b))⁻¹ = (g⁻¹) ^ m * ((g⁻¹) ^ n * b⁻¹) := by
      rw [mul_inv, mul_inv, inv_pow, inv_pow]
    rw [this]
    exact R.mul_mem (hpowi m) (R.mul_mem (hpowi n) hbiR)
  · have hgm : g ^ m ≠ 0 := pow_ne_zero _ hg0
    have hgn : g ^ n ≠ 0 := pow_ne_zero _ hg0
    field_simp

theorem exists_pow_mul_mem_of_mem_normalization (B : SpecLocalizationProperties vk) {O : Subalgebra vk.integer K} {c T : Set K} (hcO : c ⊆ O)
    (hyp : ∀ R ∈ spec O, (∃ g ∈ c, IsUnitIn R g) → ∀ z : K, IsIntegral R z → z ∈ R)
    (hT : T ⊆ GlobalPrincipalization.normalization O) {g : K} (hg : g ∈ c) {t : K} (ht : t ∈ T) : ∃ n : ℕ, g ^ n * t ∈ O := by
  by_cases hg0 : g = 0
  · exact ⟨1, by simp [hg0]⟩
  have hgO : g ∈ O := hcO hg
  have hta : t ∈ away O g := by
    rw [B.mem_local]
    intro R hR
    obtain ⟨hRO, hU⟩ := mem_spec_and_isUnitIn_of_mem_spec_away B hgO hg0 hR
    have hOR : O ≤ R := (B.spec_iff.1 hRO).2.1
    refine hyp R hRO ⟨g, hg, hU⟩ t ?_
    refine B.normal_val.2 fun V hV hRV => ?_
    exact normalization_le_of_isValuationSubalgebra B hV (le_trans hOR hRV) (hT ht)
  exact (B.mem_away hgO hg0).1 hta

end Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers.ValuationSubalgebraNormalization

namespace Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers.ValuationSubalgebraNormalization
universe u

theorem conductorContainsPowOfNormalLocus_of_normalizationFiniteIn {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    (B : SpecLocalizationProperties vk) (hNF : Desingularization.SemistableReduction.LevelIdeals.NormalizationFiniteIn vk K) : ConductorContainsPowOfNormalLocus vk K := by
  intro O c hFG hFr hc hcO hyp
  obtain ⟨-, T, hTf, hTeq⟩ := hNF O hFG hFr
  have hTsub : T ⊆ GlobalPrincipalization.normalization O := fun t ht => by
    rw [hTeq]; exact Submodule.subset_span ht
  have hN : ∀ g ∈ c, ∃ N : ℕ, ∀ t ∈ T, g ^ N * t ∈ O := by
    intro g hg
    have h := fun t (ht : t ∈ T) => exists_pow_mul_mem_of_mem_normalization B hcO hyp hTsub hg ht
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

end Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers
