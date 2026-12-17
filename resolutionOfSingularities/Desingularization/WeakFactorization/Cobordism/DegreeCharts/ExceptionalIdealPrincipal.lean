import Desingularization.WeakFactorization.Cobordism.DegreeCharts.UnitRatios
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Submodule Desingularization.WeakFactorization.Cobordism.DegreeCharts
universe u

end Desingularization.WeakFactorization.BirationalCobordism

namespace Desingularization.WeakFactorization.Cobordism.DegreeCharts
open Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Submodule DegreeCharts
universe u
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem spanIn_subset_spanIn {R : Subalgebra k L} {S T : Set L} (h : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T := by
  exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr h)

theorem monomial_ratio_zero_side (p G G' j : L) (hp : p ≠ 0) (hG : G ≠ 0) (hj : j ≠ 0) (c a a' : ℕ) (ha : a' ≤ a) :
    G' * p ^ ((1 : ℤ) * (c : ℤ)) / (G * p ^ a') =
      (G' * p ^ ((1 : ℤ) * (c : ℤ)) / j) * (G * p ^ ((1 : ℤ) * (a : ℤ)) / j)⁻¹ * p ^ (a - a') := by
  have hpa : (p ^ ((1 : ℤ) * (a : ℤ)) : L) = p ^ a' * p ^ (a - a') := by
    rw [one_mul, zpow_natCast, ← pow_add, Nat.add_sub_of_le ha]
  rw [hpa]
  have h1 : p ^ a' ≠ 0 := pow_ne_zero _ hp
  have h2 : p ^ (a - a') ≠ 0 := pow_ne_zero _ hp
  field_simp

theorem monomial_ratio_infinity_side (p G G' j : L) (hp : p ≠ 0) (hG : G ≠ 0) (hj : j ≠ 0) (c n b b' : ℕ) (hc : c ≤ n)
    (hb : b' ≤ b) (hbn : b' ≤ n) :
    G' * p ^ ((1 : ℤ) * (c : ℤ)) / (G * p ^ (n - b')) =
      (G' * p ^ ((-1 : ℤ) * ((n - c : ℕ) : ℤ)) / j) * (G * p ^ ((-1 : ℤ) * (b : ℤ)) / j)⁻¹ * (p⁻¹) ^ (b - b') := by
  have e5 : (p ^ ((1 : ℤ) * (c : ℤ)) : L) = p ^ (c : ℤ) := by rw [one_mul]
  have e1 : (p ^ (n - b') : L) = p ^ (n : ℤ) / p ^ (b' : ℤ) := by
    rw [← zpow_natCast, Nat.cast_sub hbn, zpow_sub₀ hp]
  have e2 : (p ^ ((-1 : ℤ) * ((n - c : ℕ) : ℤ)) : L) = p ^ (c : ℤ) / p ^ (n : ℤ) := by
    rw [Nat.cast_sub hc, show (-1 : ℤ) * ((n : ℤ) - c) = c - n by ring, zpow_sub₀ hp]
  have e3 : (p ^ ((-1 : ℤ) * (b : ℤ)) : L) = (p ^ (b : ℤ))⁻¹ := by rw [neg_one_mul, zpow_neg]
  have e4 : ((p⁻¹) ^ (b - b') : L) = p ^ (b' : ℤ) / p ^ (b : ℤ) := by
    rw [inv_pow, ← zpow_natCast, Nat.cast_sub hb, zpow_sub₀ hp, inv_div]
  rw [e5, e1, e2, e3, e4]
  have := zpow_ne_zero (n : ℤ) hp
  have := zpow_ne_zero (b : ℤ) hp
  have := zpow_ne_zero (b' : ℤ) hp
  have := zpow_ne_zero (c : ℤ) hp
  field_simp
end Desingularization.WeakFactorization.Cobordism.DegreeCharts

namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Submodule Desingularization.WeakFactorization.Cobordism.DegreeCharts
universe u

theorem exceptional_principal (k : Type u) [Field k] {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] :
    ∀ (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L),
      BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D := by
  intro F Y I a₀ b₀ J0 Jinf D h R' hR'
  have hz0 : F.gradingElement ≠ 0 := by
    intro h0
    apply F.transcendental
    rw [h0]
    exact isAlgebraic_zero
  obtain ⟨R, hRW, j, hjJ, hj0, A, hA, hR'A, hdom⟩ := hR'
  subst hA
  have hloc := ((Localizations.mem_spec_iff).1 hR'A).1
  have hAR' := Localizations.le_of_mem_spec hR'A
  have hRR' : R ≤ R' := hdom.1
  have hquot : ∀ f ∈ gradedIdeal F.embedding F.gradingElement Y J0 Jinf R, f / j ∈ R' := by
    intro f hf
    exact hAR' (le_normalize _ (Algebra.subset_adjoin (Set.mem_union_right _ ⟨f, hf, rfl⟩)))
  obtain ⟨R00, -, hchart, -⟩ := hRW
  rcases hjJ with ⟨hz, hjs⟩ | ⟨hz, hjs⟩
  · obtain ⟨x, hxG, hxu⟩ := exists_isUnitIn_ratio hloc hj0 (AwaySubalgebras.spanIn_mono hRR' _ hjs)
      (fun x hx => hquot x (Or.inl ⟨hz, Submodule.subset_span hx⟩))
    obtain ⟨a, -, R0, hR0, hlies, G, hG, rfl⟩ := hxG
    have hlies' := Localizations.dominates_trans hdom hlies
    have hiG0 : F.embedding G ≠ 0 := by
      intro h0
      apply hxu.2.1
      rw [h0, zero_mul, zero_div]
    have hG0 : G ≠ 0 := by
      intro h0
      apply hiG0
      rw [h0, map_zero]
    have hGa0 : G ∈ J0 a₀ R0 := by
      rcases le_total a a₀ with hle | hle
      · exact ideals_mono h.monomial_at_zero hle hR0 hG
      · rw [← h.generates_at_zero a hle R0 hR0]
        exact hG
    obtain ⟨a', ha'a, ha'a0, hGa'⟩ : ∃ a', a' ≤ a ∧ a' ≤ a₀ ∧ G ∈ J0 a' R0 := by
      rcases le_total a a₀ with hle | hle
      · exact ⟨a, le_rfl, hle, hG⟩
      · exact ⟨a₀, hle, le_rfl, hGa0⟩
    have hGE : G ∈ interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) a' R0 := by
      refine ⟨hGa', ?_⟩
      rw [h.generates_at_infinity (a₀ + b₀ + 1 - a') (by omega) R0 hR0, ← h.same_field R0 hR0]
      exact hGa0
    have hx'0 : F.embedding G * F.gradingElement ^ a' ≠ 0 := mul_ne_zero hiG0 (pow_ne_zero _ hz0)
    refine ⟨a', by omega, R0, hR0, hlies', G, hGE, hG0, ?_⟩
    unfold extendedIdeal
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn
      rintro y ⟨c, hc, R1, hR1, hlies1, G', hG', rfl⟩
      have e := base_unique h.is_variety F.embedding hloc hR1 hR0 hlies1 hlies'
      rw [e] at hG'
      rw [mem_spanIn_singleton_iff hx'0, monomial_ratio_zero_side _ _ _ _ hz0 hiG0 hj0 c a a' ha'a]
      refine mul_mem (mul_mem ?_ hxu.2.2) (pow_mem (hRR' hz) _)
      exact hquot _ (Or.inl ⟨hz, Submodule.subset_span ⟨c, trivial, R0, hR0, hlies, G', hG'.1, rfl⟩⟩)
    · apply spanIn_subset_spanIn
      rw [Set.singleton_subset_iff]
      apply Submodule.subset_span
      exact ⟨a', (by omega : a' ≤ a₀ + b₀ + 1), R0, hR0, hlies', G, hGE, by rw [one_mul, zpow_natCast]⟩
  · have hzinv : F.gradingElement⁻¹ ∈ R := by
      rcases hchart with hs | hs
      · exact absurd (Localizations.le_of_mem_spec hs
          (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _)))) hz
      · exact Localizations.le_of_mem_spec hs
          (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _)))
    obtain ⟨x, hxG, hxu⟩ := exists_isUnitIn_ratio hloc hj0 (AwaySubalgebras.spanIn_mono hRR' _ hjs)
      (fun x hx => hquot x (Or.inr ⟨hz, Submodule.subset_span hx⟩))
    obtain ⟨b, -, R0, hR0, hlies, G, hG, rfl⟩ := hxG
    have hlies' := Localizations.dominates_trans hdom hlies
    have hiG0 : F.embedding G ≠ 0 := by
      intro h0
      apply hxu.2.1
      rw [h0, zero_mul, zero_div]
    have hG0 : G ≠ 0 := by
      intro h0
      apply hiG0
      rw [h0, map_zero]
    have hGb0 : G ∈ Jinf b₀ R0 := by
      rcases le_total b b₀ with hle | hle
      · exact ideals_mono h.monomial_at_infinity hle hR0 hG
      · rw [← h.generates_at_infinity b hle R0 hR0]
        exact hG
    obtain ⟨b', hb'b, hb'b0, hGb'⟩ : ∃ b', b' ≤ b ∧ b' ≤ b₀ ∧ G ∈ Jinf b' R0 := by
      rcases le_total b b₀ with hle | hle
      · exact ⟨b, le_rfl, hle, hG⟩
      · exact ⟨b₀, hle, le_rfl, hGb0⟩
    have hGE : G ∈ interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) (a₀ + b₀ + 1 - b') R0 := by
      refine ⟨?_, ?_⟩
      · rw [h.generates_at_zero (a₀ + b₀ + 1 - b') (by omega) R0 hR0, h.same_field R0 hR0]
        exact hGb0
      · rw [show a₀ + b₀ + 1 - (a₀ + b₀ + 1 - b') = b' by omega]
        exact hGb'
    have hx'0 : F.embedding G * F.gradingElement ^ (a₀ + b₀ + 1 - b') ≠ 0 :=
      mul_ne_zero hiG0 (pow_ne_zero _ hz0)
    refine ⟨a₀ + b₀ + 1 - b', by omega, R0, hR0, hlies', G, hGE, hG0, ?_⟩
    unfold extendedIdeal
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn
      rintro y ⟨c, hc, R1, hR1, hlies1, G', hG', rfl⟩
      have e := base_unique h.is_variety F.embedding hloc hR1 hR0 hlies1 hlies'
      rw [e] at hG'
      rw [mem_spanIn_singleton_iff hx'0, monomial_ratio_infinity_side _ _ _ _ hz0 hiG0 hj0 c
        (a₀ + b₀ + 1) b b' hc hb'b (by omega)]
      refine mul_mem (mul_mem ?_ hxu.2.2) (pow_mem (hRR' hzinv) _)
      exact hquot _ (Or.inr ⟨hz, Submodule.subset_span
        ⟨a₀ + b₀ + 1 - c, trivial, R0, hR0, hlies, G', hG'.2, rfl⟩⟩)
    · apply spanIn_subset_spanIn
      rw [Set.singleton_subset_iff]
      apply Submodule.subset_span
      exact ⟨a₀ + b₀ + 1 - b', (by omega : a₀ + b₀ + 1 - b' ≤ a₀ + b₀ + 1), R0, hR0, hlies', G, hGE,
        by rw [one_mul, zpow_natCast]⟩

end Desingularization.WeakFactorization.BirationalCobordism
