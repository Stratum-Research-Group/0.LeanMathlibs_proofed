import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularLocalRingQuotient
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.IntegrallyClosedOfQuotient
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModelProperties
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
namespace IntegrallyClosedOfRegularModelPoint

theorem isIntegrallyClosed_of_maximalIdeal_eq_bot (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    (h : maximalIdeal R = ⊥) : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro y _
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) y
  have hb : IsUnit (b : R) := by
    by_contra hb
    have hm : (b : R) ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hb
    rw [h, Ideal.mem_bot] at hm
    exact nonZeroDivisors.ne_zero b.2 hm
  refine ⟨a * ↑hb.unit⁻¹, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_assoc]
  congr 1
  rw [IsUnit.val_inv_mul, mul_one]

theorem isIntegrallyClosed_of_forall_spanFinrank_lt (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (IH : ∀ (S : Type u) [CommRing S] [IsRegularLocalRing S],
      Submodule.spanFinrank (maximalIdeal S) < Submodule.spanFinrank (maximalIdeal R) →
        IsIntegrallyClosed S) :
    IsIntegrallyClosed R := by
  classical
  by_cases hsq : maximalIdeal R ≤ maximalIdeal R ^ 2
  · exact isIntegrallyClosed_of_maximalIdeal_eq_bot R
      (IsRegularLocalRing.maximalIdeal_eq_bot_of_le_sq R hsq)
  obtain ⟨x, hx, hx2⟩ : ∃ x, x ∈ maximalIdeal R ∧ x ∉ maximalIdeal R ^ 2 := by
    by_contra hc
    push Not at hc
    exact hsq fun y hy => hc y hy
  have := IsRegularLocalRing.isLocalRing_quotient_span_singleton hx
  have hrq : IsRegularLocalRing (R ⧸ Ideal.span ({x} : Set R)) :=
    IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hx hx2
  have hlt : Submodule.spanFinrank (maximalIdeal (R ⧸ Ideal.span ({x} : Set R))) <
      Submodule.spanFinrank (maximalIdeal R) := by
    have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_succ_le R hx hx2
    have h2 : Submodule.spanFinrank (maximalIdeal R)
        = Module.finrank (ResidueField R) (CotangentSpace R) := by
      rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    omega
  have hic := IH _ hlt
  have hdom : IsDomain (R ⧸ Ideal.span ({x} : Set R)) := inferInstance
  have hP : (Ideal.span ({x} : Set R)).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hdom
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx2 (Ideal.zero_mem _)
  exact isIntegrallyClosed_of_quotient_span_singleton hx hx0

theorem isIntegrallyClosed_of_spanFinrank_maximalIdeal_le : ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
    Submodule.spanFinrank (maximalIdeal R) ≤ n → IsIntegrallyClosed R := by
  intro n
  induction n with
  | zero =>
    intro R _ _ h
    exact isIntegrallyClosed_of_forall_spanFinrank_lt R fun S _ _ hS => absurd (lt_of_lt_of_le hS h) (Nat.not_lt_zero _)
  | succ n IH =>
    intro R _ _ h
    exact isIntegrallyClosed_of_forall_spanFinrank_lt R fun S _ _ hS => IH S (by omega)

theorem isIntegrallyClosed_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] : IsIntegrallyClosed R :=
  isIntegrallyClosed_of_spanFinrank_maximalIdeal_le _ R le_rfl

end IntegrallyClosedOfRegularModelPoint

theorem isIntegrallyClosed_of_regularModelPoint (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : IntegrallyClosedOfRegularModelPoint k := by
  intro K _ _ S _ M x hreg
  exact IntegrallyClosedOfRegularModelPoint.isIntegrallyClosed_of_isRegularLocalRing _

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
