import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.LocalUniformizationSetting
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.HenselizationMembership
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

def rootInHenselization {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω}
    (K : IntermediateField C Ω) (t : Ω) : Prop :=
  ∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ K ∧ w (G.coeff i) ≤ 1) ∧ G.eval t = 0 ∧
    w ((derivative G).eval t) = 1

def localUniformizationDatum (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω), IsSemistableShape w C x W θ →
    ∀ (N : ℕ) (x' : Fin r → Ω) (θ' : Ω) (F1 : IntermediateField C Ω), IsTamelyRamified p N w C x W θ x' θ' →
      (F1 : Set Ω) = henselization w (grothendieckGroup C x' W θ') → ∀ n : ℕ, 0 < n → ¬ p ∣ n →
      ∀ T : Finset Ω, (∀ t ∈ T, rootInHenselization w F1 t) →
      ∃ (x'' : Fin r → Ω) (θ'' : Ω) (F3 : IntermediateField C Ω), (∀ i, x'' i ^ n = x' i) ∧
        IsTamelyRamified p (N * n) w C x W θ x'' θ'' ∧ (F3 : Set Ω) = henselization w (grothendieckGroup C x'' W θ'') ∧
        F1 ≤ F3 ∧ (↑T : Set Ω) ⊆ F3

theorem isRoot_residueField_of (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hc : localUniformizationDatum p w C) : residueMap p w C := by
  intro hp hS r s x W θ hsh F1 hm G hG hco t ht hdt
  obtain ⟨N, x', θ', hT, hF1⟩ := hm
  obtain ⟨x'', θ'', F3, -, hT3, hF3, -, hRootTransfer⟩ := hc hp hS r s x W θ hsh N x' θ' F1 hT hF1 1 one_pos
    hp.not_dvd_one {t} (by
      intro t' ht'
      rw [Finset.mem_singleton] at ht'
      subst ht'
      exact ⟨G, hG, hco, ht, hdt⟩)
  exact ⟨F3, ⟨N * 1, x'', θ'', hT3, hF3⟩, t, hRootTransfer (by simp), by simp⟩

theorem variable_mem_baseField {Ω : Type u} [Field Ω] (C : Subfield Ω) {r s : ℕ} (x : Fin r → Ω) (W : Fin s → Ω)
    (θ : Ω) (i : Fin r) : x i ∈ grothendieckGroup C x W θ :=
  subset_adjoin C _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩))

theorem generator_mem_baseField {Ω : Type u} [Field Ω] (C : Subfield Ω) {r s : ℕ} (x : Fin r → Ω) (W : Fin s → Ω)
    (θ : Ω) (j : Fin s) : W j ∈ grothendieckGroup C x W θ :=
  subset_adjoin C _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨j, rfl⟩))

theorem root_mem_baseField {Ω : Type u} [Field Ω] (C : Subfield Ω) {r s : ℕ} (x : Fin r → Ω) (W : Fin s → Ω)
    (θ : Ω) : θ ∈ grothendieckGroup C x W θ :=
  subset_adjoin C _ (Set.mem_union_right _ rfl)

theorem mem_of_mem_baseField {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω}
    (L F' : IntermediateField C Ω) (hF' : (F' : Set Ω) = henselization w L) {a : Ω} (ha : a ∈ L) : a ∈ F' := by
  rw [← SetLike.mem_coe, hF']
  exact mem_henselization_of_mem w L ha

theorem isRoot_of_dvd (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hc : localUniformizationDatum p w C) : divisor p w C := by
  intro hp hS r s x W θ hsh F1 hm n hn a ha
  have : IsAlgClosed C := hS.2.2.2.1
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (h ▸ dvd_zero p)
  by_cases ha0 : a = 0
  · exact ⟨F1, hm, 0, F1.zero_mem, by rw [ha0, map_zero, zero_pow hn0.ne']⟩
  obtain ⟨N, x', θ', hT, hF1⟩ := hm
  have haH : a ∈ henselization w (grothendieckGroup C x' W θ') := by rw [← hF1]; exact ha
  have hwa : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha0)
  obtain ⟨c, hcK, hac⟩ := haH.2 (w a) hwa
  have hwc : w c = w a := Valuation.map_eq_of_sub_lt w (by rwa [Valuation.map_sub_swap])
  have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hwc; exact hwa.ne' hwc.symm
  obtain ⟨γ, e, -, hce⟩ := hT.2.2.2.1.2.2.2.1 c hcK hc0
  obtain ⟨x'', θ'', F3, hroot, hT3, hF3, -, -⟩ :=
    hc hp hS r s x W θ hsh N x' θ' F1 hT hF1 n hn0 hn ∅ (by simp)
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq γ hn0
  have hx'' : ∀ i, x'' i ∈ F3 := fun i => mem_of_mem_baseField w _ F3 hF3 (variable_mem_baseField C x'' W θ'' i)
  refine ⟨F3, ⟨N * n, x'', θ'', hT3, hF3⟩, (δ : Ω) * ∏ i, x'' i ^ e i,
    mul_mem (F3.algebraMap_mem δ) (prod_mem fun i _ => zpow_mem (hx'' i) _), ?_⟩
  rw [← hwc, hce, map_mul, map_prod, mul_pow, ← Finset.prod_pow]
  congr 1
  · rw [← map_pow, ← hδ]; norm_cast
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm (e i), zpow_mul, zpow_natCast, ← map_pow,
      hroot i]

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
