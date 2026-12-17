import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.RationalCones.ValuationOfSums
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.PolyhedralComplexOfStrata
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata

theorem UniformizerValuation.valuation_eq_uniformizer_zpow {kk : Type u} [Field kk] {g : RankOneBase kk} (L : DiscreteSubfield g) (x : g.Eb) (hx : x ∈ L.E) (hx0 : x ≠ 0) :
    ∃ k : ℤ, g.vE x = g.vE L.ϖ ^ k :=
  exists_valuation_eq_zpow_of_uniformizer g.vE (L.E : Set g.Eb) L.ϖ L.ne L.lt (fun _ h => L.E.inv_mem h) L.unif x hx hx0

theorem exists_eq_sum_range_mul_pow_of_mem_sup_closure {Ω : Type u} [Field Ω] (E₂ : Subfield Ω) (ϖ : Ω)
    (c : ℕ) (hc : 0 < c) (hb : ϖ ^ c ∈ E₂) (x : Ω) (hx : x ∈ E₂ ⊔ Subfield.closure {ϖ}) :
    ∃ a : ℕ → Ω, (∀ j, a j ∈ E₂) ∧ x = ∑ j ∈ Finset.range c, a j * ϖ ^ j := by
  have hle : E₂ ⊔ Subfield.closure {ϖ} ≤ (IntermediateField.adjoin E₂ {ϖ}).toSubfield :=
    sup_le (fun y hy => (IntermediateField.adjoin E₂ {ϖ}).algebraMap_mem ⟨y, hy⟩)
      ((Subfield.closure_le).2 (by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact IntermediateField.mem_adjoin_simple_self E₂ y))
  replace hx : x ∈ IntermediateField.adjoin E₂ {ϖ} := hle hx
  obtain ⟨a, ha⟩ := exists_eq_sum_pow_of_mem_adjoin (F := E₂) ϖ c hc ⟨ϖ ^ c, hb⟩ rfl x hx
  exact ⟨fun j => (a j : Ω), fun j => (a j).2, ha⟩

theorem zpow_sub_one_le_one_of_zpow_lt_one {q : ℝ≥0} (h0 : q ≠ 0) (h1 : q < 1) {k : ℤ} (hk : q ^ k < 1) : q ^ (k - 1) ≤ 1 := by
  have hpos : 0 < k := by
    by_contra hcon
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
    have e : k = -(n : ℤ) := by omega
    rw [e, zpow_neg, zpow_natCast] at hk
    have h2 : q ^ n ≤ 1 := pow_le_one₀ zero_le h1.le
    have h3 : (1 : ℝ≥0) ≤ (q ^ n)⁻¹ := (one_le_inv₀ (pos_iff_ne_zero.2 (pow_ne_zero n h0))).2 h2
    exact absurd hk (not_lt.2 h3)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
  rw [hn, zpow_natCast]
  exact pow_le_one₀ zero_le h1.le

theorem exists_discreteSubfield_uniformizer_pow_eq {kk : Type u} [Field kk] (g : RankOneBase kk) (L₂ : DiscreteSubfield g) (c : ℕ) (hc : 1 ≤ c) :
    ∃ L₀ : DiscreteSubfield g, L₀.ϖ ^ c = L₂.ϖ ∧ L₀.E = L₂.E ⊔ Subfield.closure {L₀.ϖ} := by
  classical
  have : IsAlgClosed g.Eb := g.ground.1
  obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq L₂.ϖ (by omega : 0 < c)
  have hne : ϖ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hϖ
    exact L₂.ne hϖ.symm
  have hlt : g.vE ϖ < 1 := by
    by_contra hcon
    have h1 : 1 ≤ g.vE ϖ := not_lt.1 hcon
    have h2 : 1 ≤ g.vE ϖ ^ c := one_le_pow₀ h1
    rw [← map_pow, hϖ] at h2
    exact absurd L₂.lt (not_lt.2 h2)
  have hmem : ϖ ∈ L₂.E ⊔ Subfield.closure {ϖ} :=
    (le_sup_right : Subfield.closure {ϖ} ≤ _) (Subfield.subset_closure rfl)
  refine ⟨{ E := L₂.E ⊔ Subfield.closure {ϖ}
            le := L₂.le.trans le_sup_left
            fin := ?_
            pim := (le_sup_left : L₂.E ≤ _) L₂.pim
            ϖ := ϖ
            mem := hmem
            ne := hne
            lt := hlt
            unif := ?_ }, hϖ, rfl⟩
  · obtain ⟨s₂, hs₂⟩ := L₂.fin
    refine ⟨insert ϖ s₂, ?_⟩
    conv_lhs => rw [hs₂]
    rw [← Subfield.closure_union]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Finset.coe_insert, Set.mem_insert_iff]
    tauto
  · intro x hx hx1
    refine ⟨x / ϖ, div_mem hx hmem, ?_, by field_simp⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · obtain ⟨a, ha, hxa⟩ := exists_eq_sum_range_mul_pow_of_mem_sup_closure L₂.E ϖ c (by omega) (by rw [hϖ]; exact L₂.mem) x hx
      obtain ⟨k, hk⟩ := exists_valuation_sum_eq_zpow_of_pow_eq g.vE (L₂.E : Set g.Eb) L₂.ϖ ϖ c hne hlt hϖ
        (fun y hy hy0 => UniformizerValuation.valuation_eq_uniformizer_zpow L₂ y hy hy0) a ha (by rw [← hxa]; exact hx0)
      rw [← hxa] at hk
      have hq0 : g.vE ϖ ≠ 0 := (g.vE.ne_zero_iff).2 hne
      rw [map_div₀, hk, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hq0]
      rw [hk] at hx1
      exact zpow_sub_one_le_one_of_zpow_lt_one hq0 hlt hx1

end Desingularization.SemistableReduction.LevelIdeals.PolyhedralComplexOfStrata
