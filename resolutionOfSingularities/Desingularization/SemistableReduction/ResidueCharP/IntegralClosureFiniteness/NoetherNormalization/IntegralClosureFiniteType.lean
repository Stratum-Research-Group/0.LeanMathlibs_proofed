import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.IntegerMaximalIdeal
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.AdjoinFractionField
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.VerticalDenominators
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

theorem integralClosureFiniteTypeOfPolynomialRing_true : IntegralClosureFiniteTypeOfPolynomialRing.{u} := by
  intro C _ vC _hg hF hN K _ _ A hA hf
  classical
  obtain ⟨b1, hb1, H1⟩ := exists_finset_nonzero_denominator_of_isIntegral hF A hA hf
  obtain ⟨b2, hb2, H2⟩ := exists_finset_denominator_not_mem_of_map_le hN A hA hf (essFiniteType_of_fg_of_generatesFractionField A hA hf)
  let T : Subalgebra vC.integer K := A ⊔ Algebra.adjoin vC.integer ((b1 ∪ b2 : Finset K) : Set K)
  have hAT : A ≤ T := le_sup_left
  have hbT : ((b1 ∪ b2 : Finset K) : Set K) ⊆ T :=
    fun z hz => (le_sup_right : _ ≤ T) (Algebra.subset_adjoin hz)
  have hTfg : T.FG := hA.sup (Subalgebra.fg_adjoin_finset _)
  have hb1T : (b1 : Set K) ⊆ T := fun z hz =>
    hbT (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hz)))
  have hb2T : (b2 : Set K) ⊆ T := fun z hz =>
    hbT (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hz)))
  have heq : integralClosure A = T := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      intro x hx
      have hx' : IsIntegral A x := hx
      let J : Ideal A :=
        { carrier := {a | (a : K) * x ∈ T}
          add_mem' := fun {a b} ha hb => by
            change ((a : K) + (b : K)) * x ∈ T
            rw [add_mul]; exact add_mem ha hb
          zero_mem' := by
            change ((0 : K)) * x ∈ T
            rw [zero_mul]; exact zero_mem _
          smul_mem' := fun c a ha => by
            change ((c : K) * (a : K)) * x ∈ T
            rw [mul_assoc]; exact mul_mem (hAT c.2) ha }
      by_contra hxT
      have hJ : J ≠ ⊤ := by
        intro h
        apply hxT
        have h1 : (1 : A) ∈ J := by rw [h]; trivial
        have h2 : ((1 : K)) * x ∈ T := h1
        rwa [one_mul] at h2
      obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal J hJ
      obtain ⟨c, hc, hcx⟩ := H1 T hAT hb1T x hx'
      have hv := map_integerMaximalIdeal_le_of_mem A P hPmax.isPrime c hc (hJP hcx)
      obtain ⟨s, hs, hsx⟩ := H2 T hAT hb2T P hPmax.isPrime hv x hx'
      exact hs (hJP hsx)
    · refine sup_le ?_ (Algebra.adjoin_le ?_)
      · intro a ha
        exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := (⟨a, ha⟩ : A)))
      · intro z hz
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with h | h
        · exact Algebra.subset_adjoin (hb1 z h)
        · exact Algebra.subset_adjoin (hb2 z h)
  rw [heq]
  exact hTfg

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
