import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.Basic
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.RootContinuity

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_estimate (p : ℕ) [Fact p.Prime] (hp1 : w (p : Ω) < 1) (E : IntermediateField k Ω) (U τ : Ω) (ρ' : ℝ≥0) (j m' : ℕ)
    (hτ : IsIntegral E τ) (hρ : ρ' < LocalUniformization.dist w U E)
    (h : ∀ τ', aeval τ' (minpoly E τ) = 0 → w (U - τ') ≤ ρ') (hdeg : (minpoly E τ).natDegree = p ^ j * m')
    (hm' : ¬ p ∣ m') (c : Ω) (hc : c ∈ E) :
    ∃ a ∈ E, w ((U - c) ^ p ^ j - a) ≤ ρ' * w (U - c) ^ (p ^ j - 1) := by
  classical
  have hp : p.Prime := Fact.out
  set f := minpoly E τ with hfdef
  have hfm : f.Monic := minpoly.monic hτ
  have hP0 : f.map (algebraMap E Ω) ≠ 0 := (hfm.map _).ne_zero
  have hle : ∀ x ∈ (f.map (algebraMap E Ω)).roots, w (U - x) ≤ ρ' := by
    intro x hx
    apply h
    rw [← eval_map_algebraMap]
    exact (mem_roots hP0).mp hx
  have hcard : Multiset.card (f.map (algebraMap E Ω)).roots = f.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  set m := f.natDegree with hmdef
  set q := p ^ j with hqdef
  have hq0 : 0 < q := pow_pos hp.pos j
  have hm0 : m ≠ 0 := (minpoly.natDegree_pos hτ).ne'
  have hqle : q ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) ⟨m', hdeg⟩
  have hC : w ((m.choose q : ℕ) : Ω) = 1 := by
    rw [hdeg]; exact valuation_natCast_eq_one w hp hp1 (not_dvd_choose j hm')
  have hC0 : ((m.choose q : ℕ) : Ω) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hC; exact zero_ne_one hC
  have hcR : LocalUniformization.dist w U E ≤ w (U - c) := dist_root_le w E U c hc
  set R := w (U - c) with hR
  have hR0 : 0 < R := lt_of_le_of_lt zero_le (hρ.trans_le hcR)
  set t := (f.map (algebraMap E Ω)).roots.map fun x => x - c with ht
  have htcard : Multiset.card t = m := by simp [t, hcard]
  have hesymm : t.esymm q ∈ E := by
    have h1 := Multiset.prod_X_sub_C_coeff t (k := m - q) (by rw [htcard]; omega)
    rw [htcard, Nat.sub_sub_self hqle, prod_X_sub_C_comp_add E f hfm ⟨c, hc⟩, coeff_map] at h1
    have : t.esymm q = (-1) ^ q * algebraMap E Ω ((f.comp (X + C ⟨c, hc⟩)).coeff (m - q)) := by
      rw [h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [this]
    exact E.mul_mem (_root_.pow_mem (neg_mem (one_mem E)) q) (SetLike.coe_mem _)
  have h1 : ∀ x ∈ t, w x ≤ R := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := Multiset.mem_map.mp hx
    have : x₀ - c = (U - c) - (U - x₀) := by ring
    rw [this]; exact (w.map_sub _ _).trans (max_le le_rfl ((hle x₀ hx₀).trans (hρ.le.trans hcR)))
  have h2 : ∀ x ∈ t, w (x - (U - c)) ≤ ρ' := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := Multiset.mem_map.mp hx
    have : x₀ - c - (U - c) = -(U - x₀) := by ring
    rw [this, Valuation.map_neg]; exact hle x₀ hx₀
  have hbound := valuation_esymm_sub_le w R ρ' (U - c) le_rfl t h1 h2 q
  rw [htcard] at hbound
  refine ⟨t.esymm q / ((m.choose q : ℕ) : Ω), E.div_mem hesymm (_root_.natCast_mem E _), ?_⟩
  have e : (U - c) ^ q - t.esymm q / ((m.choose q : ℕ) : Ω) =
      (((m.choose q : ℕ) : Ω) * (U - c) ^ q - t.esymm q) / ((m.choose q : ℕ) : Ω) := by
    field_simp
  rw [e, map_div₀, hC, div_one, Valuation.map_sub_swap]
  refine le_of_mul_le_mul_right ?_ hR0
  calc w (t.esymm q - ((m.choose q : ℕ) : Ω) * (U - c) ^ q) * R ≤ ρ' * R ^ q := hbound
    _ = ρ' * R ^ (q - 1) * R := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hq0]

theorem valuation_bound_at_zero (p : ℕ) [Fact p.Prime] (hp1 : w (p : Ω) < 1) : IsAffineOneReducible k Ω w p := by
  intro E U τ ρ' j m' hτ hρ h hdeg hm'
  refine ⟨Nat.pos_of_ne_zero fun hj => ?_, fun c hc _ => valuation_estimate w p hp1 E U τ ρ' j m' hτ hρ h hdeg hm' c hc⟩
  obtain ⟨a, ha, hle⟩ := valuation_estimate w p hp1 E U τ ρ' j m' hτ hρ h hdeg hm' 0 E.zero_mem
  rw [hj] at hle
  simp only [pow_zero, pow_one, sub_zero, Nat.sub_self, mul_one] at hle
  exact absurd ((dist_root_le w E U a ha).trans hle) (not_le.2 hρ)

theorem valuation_bound_forall : AllAffineOneReducible.{u} := fun p _ _ _ _ _ _ _ _ w _ _ hp1 => valuation_bound_at_zero w p hp1

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness
