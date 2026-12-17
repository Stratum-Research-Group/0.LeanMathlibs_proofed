import Foliation.AllRanks.Global.FieldCriterion.RootDescentStrictHenselization
import Foliation.AllRanks.Global.FieldCriterion.RootStepFromLocalEquation

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

variable (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)

def StrictHenselizationElementsInEtaleNbhd : Prop :=
  IsAlgClosed k → ∀ [CharZero k], ∀ (hac : IsAlgClosed E), Algebra.IsAlgebraic K E →
  ∀ (Y : Model k K), (∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) → ∀ y' : Subalgebra k K, IsClosedPointIn Y y' →
  ∀ (B₁ : Subalgebra k E) (Q₁ : Ideal B₁), Q₁.IsPrime → Stages.IsNormalDomE B₁ → Stages.LiesOverPoint K B₁ Q₁ y' →
  ∀ (N : InvariantIdeals.EtaleNeighborhood K Y) (B₃ : Subalgebra k E) (Q₃ : Ideal B₃), IsCompatibleEtNbhd y' B₁ Q₁ N B₃ Q₃ →
  ∃ hSn : IsIntegrallyClosed (Statement.mapToExtension K y'), ∀ (V : ValuationSubring E), (∀ b ∈ B₃, b ∈ V) →
    (∀ b ∈ B₃, (b ∈ Stages.idealSet Q₃ ↔ V.valuation b < 1)) →
    ∀ (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1) (hS : ∀ s ∈ Statement.mapToExtension K y', s ∈ V) (T : Finset E),
      (∀ x ∈ T, x ∈ Curves.LocalToGlobal.strictHenselizationAlongValuation hac htriv (Statement.mapToExtension K y') hS hSn) →
      ∃ (N' : InvariantIdeals.EtaleNeighborhood K Y) (B₄ : Subalgebra k E) (Q₄ : Ideal B₄), IsCompatibleEtNbhd y' B₁ Q₁ N' B₄ Q₄ ∧
        InvariantIdeals.fractionFieldIn N.etaleRing ≤ InvariantIdeals.fractionFieldIn N'.etaleRing ∧ ∀ x ∈ T, x ∈ InvariantIdeals.fractionFieldIn N'.etaleRing

theorem unitRootInRefinedEtaleNbhd_of_descent (hR : ∀ [CharZero k], RootInStrictHenselizationAdjoin k E) (hN : StrictHenselizationElementsInEtaleNbhd K X π) : UnitRootInRefinedEtaleNbhd K X π := by
  intro hk h0 hE halg Y hYW y' hy' B₁ Q₁ hQ₁ hB₁n hlo₁ hz N B₃ Q₃ hc L u w n huL hu1 hu2 hn hw
  haveI : CharZero k := h0
  obtain ⟨hSn, hNb⟩ := hN hk hE halg Y hYW y' hy' B₁ Q₁ hQ₁ hB₁n hlo₁ N B₃ Q₃ hc
  have hc' := hc
  obtain ⟨-, hQ₃p, hB₁B₃, -, -, htr₃, -, -⟩ := hc'
  obtain ⟨V, hB₃V, hQ₃V⟩ := exists_valuationSubring_dominating_prime hQ₃p
  by_cases hu0 : u = 0
  · refine ⟨N, B₃, Q₃, hc, le_rfl, ?_⟩
    have hw0 : w = 0 := (pow_eq_zero_iff hn.ne').1 (hw.trans hu0)
    rw [hw0]; exact zero_mem _
  have hB₁V : ∀ b ∈ B₁, b ∈ V := fun b hb => hB₃V b (hB₁B₃ hb)
  have hB₁unit : ∀ b : B₁, b ∉ Q₁ → V.valuation (b : E) = 1 := by
    intro b hbQ
    have hle := (V.valuation_le_one_iff (b : E)).2 (hB₁V b b.2)
    refine le_antisymm hle (not_lt.1 fun hlt => hbQ ?_)
    have h1 : (b : E) ∈ Stages.idealSet Q₃ := (hQ₃V b (hB₁B₃ b.2)).2 hlt
    have h2 : (b : E) ∈ Stages.idealSet Q₁ := by rw [← htr₃]; exact ⟨h1, b.2⟩
    exact (mem_idealSet_iff_mem_ideal Q₁ b.2).1 h2
  have hlocV : ∀ x ∈ Stages.locE B₁ Q₁, x ∈ V := by
    intro x hx
    obtain ⟨a, b, hbQ, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hQ₁).1 hx
    rw [← V.valuation_le_one_iff, map_div₀, hB₁unit b hbQ, div_one, V.valuation_le_one_iff]
    exact hB₁V a a.2
  have hunit : ∀ x ∈ Stages.locE B₁ Q₁, x⁻¹ ∈ Stages.locE B₁ Q₁ → x ≠ 0 → V.valuation x = 1 := by
    intro x hx hxi hx0
    have h1 := (V.valuation_le_one_iff _).2 (hlocV x hx)
    have h2 := (V.valuation_le_one_iff _).2 (hlocV _ hxi)
    exact Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V h1 h2 (by rw [← map_mul, mul_inv_cancel₀ hx0, map_one])
  have htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1 := by
    intro c hc0
    have hm : algebraMap k E c ∈ B₃ := B₃.algebraMap_mem c
    have hm' : (algebraMap k E c)⁻¹ ∈ B₃ := by rw [← map_inv₀]; exact B₃.algebraMap_mem c⁻¹
    have h1 := (V.valuation_le_one_iff _).2 (hB₃V _ hm)
    have h2 := (V.valuation_le_one_iff _).2 (hB₃V _ hm')
    exact Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V h1 h2
      (by rw [← map_mul, mul_inv_cancel₀ ((map_ne_zero _).2 hc0), map_one])
  have hS : ∀ s ∈ Statement.mapToExtension K y', s ∈ V := fun s hs => hlocV s (hlo₁.1 hs)

  obtain ⟨Mz, hMz, hzeq⟩ := hz
  have hdec : ∀ x ∈ Stages.locE B₁ Q₁, ∃ a b : E, IsIntegral (Statement.mapToExtension K y') a ∧ IsIntegral (Statement.mapToExtension K y') b ∧
      V.valuation b = 1 ∧ x = a / b := by
    intro x hx
    rw [hzeq] at hx
    obtain ⟨a, b, hbM, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hMz.isPrime).1 hx
    have hb0 : (b : E) ≠ 0 := by
      intro h0
      apply hbM
      have : b = 0 := Subtype.ext h0
      rw [this]; exact Mz.zero_mem
    have hbL : (b : E) ∈ Stages.locE B₁ Q₁ := by rw [hzeq]; exact InvariantIdeals.self_le_localizationAt _ Mz b.2
    have hbiL : (b : E)⁻¹ ∈ Stages.locE B₁ Q₁ := by rw [hzeq]; exact InvariantIdeals.inv_mem_localizationAt_of_not_mem b hbM
    exact ⟨a, b, (mem_integralClosure_iff _ _).1 a.2.1, (mem_integralClosure_iff _ _).1 b.2.1,
      hunit _ hbL hbiL hb0, rfl⟩
  obtain ⟨a, b, ha, hb, hbv, hu⟩ := hdec u hu1
  obtain ⟨a', b', ha', hb', hbv', hu'⟩ := hdec u⁻¹ hu2
  have hmain := hR hk hE V htriv (Statement.mapToExtension K y') hS hSn u w a b a' b' n ha hb hbv hu ha' hb' hbv' hu' hn hw
  obtain ⟨T, hTsub, hwT⟩ := IntermediateField.exists_finset_of_mem_adjoin hmain
  obtain ⟨N', B₄, Q₄, hc4, hle, hT'⟩ := hNb V hB₃V hQ₃V htriv hS
    (T.filter (· ∈ Curves.LocalToGlobal.strictHenselizationAlongValuation hE htriv (Statement.mapToExtension K y') hS hSn)) (fun x hx => (Finset.mem_filter.1 hx).2)
  refine ⟨N', B₄, Q₄, hc4, hle, ?_⟩
  have hsub : IntermediateField.adjoin k (T : Set E) ≤ InvariantIdeals.fractionFieldIn N'.etaleRing ⊔ L := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hTsub hx with hxH | hxu
    · exact (le_sup_left : InvariantIdeals.fractionFieldIn N'.etaleRing ≤ InvariantIdeals.fractionFieldIn N'.etaleRing ⊔ L)
        (hT' x (Finset.mem_filter.2 ⟨hx, hxH⟩))
    · rw [Set.mem_singleton_iff] at hxu
      rw [hxu]
      exact sup_le_sup_right hle L huL
  exact hsub hwT

theorem unitRootInRefinedEtaleNbhd_of_integralClosureLocal (hL : ∀ [CharZero k], IntegralClosureStrictHenselizationLocal k E) (hN : StrictHenselizationElementsInEtaleNbhd K X π) : UnitRootInRefinedEtaleNbhd K X π :=
  unitRootInRefinedEtaleNbhd_of_descent K X π (rootInStrictHenselizationAdjoin_of_integralClosureLocal hL) hN

end Foliation.AllRanks.Global.FieldCriterion
