import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.MonomialHasseSystem

open scoped BigOperators
open MvPowerSeries IsLocalRing

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion

namespace MonomialHasseSystem
variable {A : Type u} [CommRing A] [IsLocalRing A] {σ : Type} [Fintype σ] [DecidableEq σ] (S : MonomialHasseSystem A σ)

theorem finite_setOf_monomial_not_mem_maximalIdeal_pow (n : ℕ) : {p | S.Valid p ∧ S.mon p ∉ maximalIdeal A ^ n}.Finite := by
  classical
  obtain ⟨G, hG, hrep⟩ := S.gens
  refine (Set.finite_range (fun v : G → Fin n => ∑ g : G, ((v g : ℕ) • (g : ℤ × (σ → ℤ))))).subset ?_
  rintro p ⟨hp, hpn⟩
  obtain ⟨f, rfl⟩ := AddSubmonoid.mem_closure_finset'.1 (hrep p hp)
  have hmon := S.isExponent_sum_and_monomial_sum_eq_prod Finset.univ (fun g : G => (g : ℤ × (σ → ℤ))) f (fun g _ => (hG g g.2).1)
  have hmem : S.mon (∑ g : G, f g • (g : ℤ × (σ → ℤ))) ∈ maximalIdeal A ^ (∑ g : G, f g) := by
    rw [hmon.2]
    have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun g : G => maximalIdeal A ^ f g)
      (x := fun g : G => S.mon g ^ f g)
      (fun g _ => Ideal.pow_mem_pow (S.monomial_mem_maximalIdeal (hG g g.2).1 (hG g g.2).2) _)
    rwa [Finset.prod_pow_eq_pow_sum] at this
  have hlt : ∑ g : G, f g < n := by
    by_contra h
    exact hpn (Ideal.pow_le_pow_right (by omega) hmem)
  exact ⟨fun g => ⟨f g, lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)) hlt⟩,
    rfl⟩

section
variable [IsNoetherianRing A]

theorem mem_of_forall_mem_sup_maximalIdeal_pow (J : Ideal A) {x : A} (h : ∀ n, x ∈ J ⊔ maximalIdeal A ^ n) : x ∈ J := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (I := maximalIdeal A) (M := A ⧸ J)
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have hx : (Ideal.Quotient.mk J x) ∈ (⨅ i : ℕ, maximalIdeal A ^ i • (⊤ : Submodule A (A ⧸ J))) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h n)
    have : Ideal.Quotient.mk J (a + b) = b • (Ideal.Quotient.mk J 1) := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add, Algebra.smul_def, map_one, mul_one]
      rfl
    rw [this]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  rw [hK, Submodule.mem_bot] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.1 hx

end

theorem maximalIdeal_pow_le_span_monomial (i : ℕ) :
    maximalIdeal A ^ i ≤ Ideal.span {x | ∃ p, S.Valid p ∧ S.mon p ∈ maximalIdeal A ^ i ∧ x = S.mon p} := by
  induction i with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, S.valid_zero, Submodule.mem_top,
      S.mon_zero.symm⟩
  | succ i ih =>
    rw [pow_succ]
    calc maximalIdeal A ^ i * maximalIdeal A
        ≤ Ideal.span {x | ∃ p, S.Valid p ∧ S.mon p ∈ maximalIdeal A ^ i ∧ x = S.mon p} *
          Ideal.span {x | ∃ p, S.Valid p ∧ p ≠ 0 ∧ x = S.mon p} := by
          rw [← S.m_span]; exact Ideal.mul_mono_left ih
      _ ≤ _ := by
          rw [Ideal.span_mul_span', Ideal.span_le]
          rintro x ⟨a, ⟨p, hp, hpm, rfl⟩, b, ⟨q, hq, hq0, rfl⟩, rfl⟩
          refine Ideal.subset_span ⟨p + q, S.valid_add _ _ hp hq, ?_, (S.mon_add _ _ hp hq).symm⟩
          rw [S.mon_add _ _ hp hq]
          exact Ideal.mul_mem_mul hpm (S.monomial_mem_maximalIdeal hq hq0)

def HasUnitMonomialExpansion (n0 n j : ℕ) (x : A) : Prop :=
  ∃ (F : Finset (ℤ × (σ → ℤ))) (l : ℤ × (σ → ℤ) → A),
    (∀ p ∈ F, S.Valid p ∧ S.mon p ∈ maximalIdeal A ^ j ∧ S.mon p ∉ maximalIdeal A ^ n ∧ S.IsApproxConstant n0 (l p) ∧ IsUnit (l p)) ∧
    x - ∑ p ∈ F, l p * S.mon p ∈ maximalIdeal A ^ n

def monomialIdealModPow (I : Ideal A) (n : ℕ) : Ideal A :=
  Ideal.span {x | ∃ p, S.Valid p ∧ S.mon p ∈ I ⊔ maximalIdeal A ^ n ∧ x = S.mon p}

end MonomialHasseSystem

def UnitMonomialExpansionExists : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] (σ : Type) [Fintype σ] [DecidableEq σ] (S : MonomialHasseSystem A σ), S.HasApproxConstantLifts →
    ∀ (n0 j t : ℕ), ∀ x ∈ maximalIdeal A ^ j, S.HasUnitMonomialExpansion n0 (j + t) j x

def StableIdealSpannedByMonomials : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (σ : Type) [Fintype σ] [DecidableEq σ] (S : MonomialHasseSystem A σ), S.HasApproxConstantLifts →
    ∀ I : Ideal A, (∀ N, ∀ f ∈ I, S.D N f ∈ I) →
      I = Ideal.span {x | ∃ p, S.Valid p ∧ (∀ i, S.isY i = true → p.2 i = 0) ∧ S.mon p ∈ I ∧ x = S.mon p}

end Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
