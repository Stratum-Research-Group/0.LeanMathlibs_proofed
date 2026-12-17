import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.DominatingValuationSubring
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem valuation_baseChangePoint_le_one_and_nonunits_lt_one (L : FunctionFieldForm g K) (O' : Subalgebra L.valuation.integer L.FormField) (B : ValuationSubring K)
    (hW1 : ∀ c : g.Eb, g.vE c ≤ 1 → B.valuation (algebraMap g.Eb K c) ≤ 1)
    (hW2 : ∀ c : g.Eb, g.vE c < 1 → B.valuation (algebraMap g.Eb K c) < 1)
    (hW3 : ∀ y : L.FormField, B.valuation (L.incl y) ≤ 1 ↔ y ∈ O') (S : Subalgebra L.valuation.integer L.FormField)
    (hS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O' S) :
    (∀ x ∈ L.baseChangePoint S, B.valuation x ≤ 1) ∧ ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangePoint S), B.valuation x < 1 := by
  obtain ⟨hSO, hSn⟩ := hS
  have hA : ∀ x ∈ L.baseChangeSubalgebra S, B.valuation x ≤ 1 := by
    intro x hx
    obtain ⟨n, c, t, hc, ht, rfl⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra S hx
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul]
    exact mul_le_one' (hW1 _ (hc i)) ((hW3 _).mpr (hSO (ht i)))
  have hnS : ∀ t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, B.valuation (L.incl t) < 1 := by
    intro t ht
    have ht' := hSn ht
    have hle := (hW3 t).mpr ht'.1
    refine lt_of_le_of_ne hle fun heq => ht'.2 ⟨ht'.1, ?_, ?_⟩
    · rintro rfl; simp at heq
    · apply (hW3 _).mp; rw [map_inv₀, map_inv₀, heq, inv_one]
  have hN : ∀ x ∈ L.extendedMaxIdeal S, B.valuation (x : K) < 1 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨t, ht, hxt⟩ | ⟨c, hc, hxc⟩
      · rw [← hxt]; exact hnS t ht
      · rw [hxc]; exact hW2 c hc
    | zero => simp
    | add x y _ _ hx hy => simpa using Valuation.map_add_lt _ hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, Subalgebra.coe_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hA _ a.2)) hx
  have hmaxS : (L.extendedMaxIdeal S).IsMaximal := L.extendedMaxIdeal_isMaximal_of_one_notMem S (fun h => by have := hN _ h; simp at this)
  have hunit : ∀ b : L.baseChangeSubalgebra S, b ∉ L.extendedMaxIdeal S → B.valuation (b : K) = 1 := by
    intro b hb
    obtain ⟨s, hs, hd⟩ := L.exists_sub_mem_extendedMaxIdeal S b
    have hsn : s ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := fun hsn =>
      hb (by simpa using (L.extendedMaxIdeal S).add_mem hd (L.inclusion_mem_extendedMaxIdeal_of_mem_nonunitsIn S hsn))
    obtain ⟨hs0, hsi⟩ := ne_zero_and_inv_mem_of_notMem_nonunitsIn S hs hsn
    have h1 : B.valuation (L.incl s) = 1 := by
      have a1 := (hW3 s).mpr (hSO hs)
      have a2 := (hW3 s⁻¹).mpr (hSO hsi)
      rw [map_inv₀, map_inv₀] at a2
      have hpos : 0 < B.valuation (L.incl s) :=
        (Valuation.pos_iff _).mpr ((map_ne_zero L.incl).mpr hs0)
      exact le_antisymm a1 ((inv_le_one₀ hpos).mp a2)
    have h2 := hN _ hd
    have : (b : K) = ((b - ⟨L.incl s, L.inclusion_mem_baseChangeSubalgebra S hs⟩ : L.baseChangeSubalgebra S) : K) + L.incl s := by
      push_cast; ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact h2), h1]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.baseChangeSubalgebra S) (L.extendedMaxIdeal S) := hx
    obtain ⟨a, b, hb, hab⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hmaxS.isPrime hx'
    have : B.valuation x = B.valuation (a : K) := by rw [← hab, map_mul, hunit b hb, mul_one]
    rw [this]; exact hA _ a.2
  · obtain ⟨hxP, hxn⟩ := hx
    have hx' : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.baseChangeSubalgebra S) (L.extendedMaxIdeal S) := hxP
    obtain ⟨a, b, hb, hab⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hmaxS.isPrime hx'
    have hb1 := hunit b hb
    have hva : B.valuation x = B.valuation (a : K) := by rw [← hab, map_mul, hb1, mul_one]
    refine lt_of_le_of_ne (hva ▸ hA _ a.2) fun heq => hxn ⟨hxP, ?_, ?_⟩
    · rintro rfl; simp at heq
    · have ha : a ∉ L.extendedMaxIdeal S := fun ha => by
        have := hN a ha; rw [← hva, heq] at this; exact lt_irrefl _ this
      have hb0 : (b : K) ≠ 0 := fun h => by rw [h, map_zero] at hb1; exact zero_ne_one hb1
      have : x⁻¹ = (b : K) * (a : K)⁻¹ := by
        rw [← hab, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
      rw [this]
      exact mul_mem (L.mem_baseChangePoint_of_mem_baseChangeSubalgebra S b.2) (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))

theorem valuationRingExtendsFromForm : ValuationRingExtendsFromForm.{u} := by
  intro kk _ g K _ _ L O' hv hpi
  obtain ⟨B, hW1, hW2, hW3⟩ := exists_valuationSubring_valuation_le_one_iff_mem L O' hv (L.integerImage_subset O') hpi
  let W : Subalgebra g.vE.integer K :=
    { B.toSubring with algebraMap_mem' := fun c => (B.valuation_le_one_iff _).mp (hW1 c c.2) }
  have hmemW : ∀ x : K, x ∈ W ↔ B.valuation x ≤ 1 := fun x => (B.valuation_le_one_iff x).symm
  refine ⟨W, fun x => B.mem_or_inv_mem x, ?_, ?_, ?_⟩
  · ext y
    show L.incl y ∈ W ↔ y ∈ O'
    rw [hmemW]; exact hW3 y
  · intro c hc
    exact ⟨(hmemW _).mpr (hW1 c hc.le), fun ⟨_, h0, hi⟩ => (valuation_lt_one_iff_inv_not_mem B h0).mp (hW2 c hc) hi⟩
  · intro S hS
    obtain ⟨h1, h2⟩ := valuation_baseChangePoint_le_one_and_nonunits_lt_one L O' B hW1 hW2 hW3 S hS
    exact ⟨fun x hx => (hmemW x).mpr (h1 x hx), fun x hx =>
      ⟨(hmemW x).mpr (h1 x hx.1), fun ⟨_, h0, hi⟩ => (valuation_lt_one_iff_inv_not_mem B h0).mp (h2 x hx) hi⟩⟩
end

end Desingularization.SemistableReduction.LevelIdeals
