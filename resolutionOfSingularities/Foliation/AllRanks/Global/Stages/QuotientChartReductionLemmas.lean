import Foliation.AllRanks.Global.Stages.QuotientChartClosedPoints
import Foliation.AllRanks.Global.FieldCriterion.DecompositionGroupSeparatingElement
import Mathlib.RingTheory.Jacobson.Ring
namespace Foliation.AllRanks.Global.Stages.QuotientChartReduction end Foliation.AllRanks.Global.Stages.QuotientChartReduction

noncomputable section

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Compat.Torification Stages Polynomial

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem _root_.Foliation.AllRanks.Global.Stages.QuotientChartReduction.awayE_one (B : Subalgebra k E) : awayE B 1 = B := by
  apply le_antisymm
  · unfold awayE
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | hy)
    · exact hy
    · rw [Set.mem_singleton_iff.1 hy, inv_one]; exact B.one_mem
  · exact subalgebra_le_awayE B 1

theorem _root_.Foliation.AllRanks.Global.Stages.QuotientChartReduction.existsUnique_lift_prime_awayE_liesOver (K : IntermediateField k E) {B : Subalgebra k E} {h : E} (hhB : h ∈ B) (hh0 : h ≠ 0)
    {x : Subalgebra k K} {Qx : Ideal B} (hQx : Qx.IsPrime) (hhQ : h ∉ idealSet Qx) (hlox : LiesOverPoint K B Qx x)
    (hQxu : ∀ Q : Ideal B, Q.IsPrime → LiesOverPoint K B Q x → h ∉ idealSet Q → Q = Qx) :
    ∃! Q : Ideal (awayE B h), Q.IsPrime ∧ LiesOverPoint K (awayE B h) Q x := by
  obtain ⟨Q3, hQ3, hQ3m⟩ := CentreLocus.exists_prime_awayE_over B hhB hh0 hQx hhQ
  have htr : idealSet Q3 ∩ (B : Set E) = idealSet Qx := CentreLocus.prime_awayE_trace_eq hhB hQx hhQ hQ3m
  refine ⟨Q3, ⟨hQ3, FieldCriterion.liesOver_of_le_of_inter_eq K (subalgebra_le_awayE B h) hQ3 htr hlox⟩, ?_⟩
  rintro Q'' ⟨hQ'', hlo''⟩
  have hq' : (Q''.comap (Subalgebra.inclusion (subalgebra_le_awayE B h))).IsPrime :=
    Ideal.IsPrime.comap _ (hK := hQ'')
  have hloq := (liesOver_awayE_iff K hhB hh0 Q'' hQ'' x).1 hlo''
  have hhq : h ∉ idealSet (Q''.comap (Subalgebra.inclusion (subalgebra_le_awayE B h))) := by
    rintro ⟨y, hy, hye⟩
    have hu : IsUnit (Subalgebra.inclusion (subalgebra_le_awayE B h) y) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨h⁻¹, inv_mem_awayE_self B h⟩, ?_⟩
      apply Subtype.ext
      show (y : E) * h⁻¹ = 1
      rw [hye, mul_inv_cancel₀ hh0]
    exact hQ''.ne_top (Ideal.eq_top_of_isUnit_mem _ hy hu)
  have hq'eq := hQxu _ hq' hloq hhq
  have hQ3c : Q3.comap (Subalgebra.inclusion (subalgebra_le_awayE B h)) = Qx := by
    ext y
    rw [Ideal.mem_comap, ← coe_mem_idealSet_iff' Qx, ← coe_mem_idealSet_iff' Q3, ← htr]
    exact ⟨fun h => ⟨h, y.2⟩, fun h => h.1⟩
  letI := (Subalgebra.inclusion (subalgebra_le_awayE B h)).toRingHom.toAlgebra
  haveI := awayE_isLocalization_away B h hhB hh0
  have e1 := IsLocalization.map_under (Submonoid.powers (⟨h, hhB⟩ : B)) (awayE B h) Q''
  have e2 := IsLocalization.map_under (Submonoid.powers (⟨h, hhB⟩ : B)) (awayE B h) Q3
  rw [← e1, ← e2]
  congr 1
  exact hq'eq.trans hQ3c.symm

theorem _root_.Foliation.AllRanks.Global.Stages.QuotientChartReduction.exists_maximal_ge_not_mem (B : Subalgebra k E) (hB : B.FG) (Q : Ideal B) (hQ : Q.IsPrime) {s : E} (hsB : s ∈ B)
    (hsQ : s ∉ idealSet Q) : ∃ M : Ideal B, M.IsMaximal ∧ Q ≤ M ∧ s ∉ idealSet M := by
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hB
  haveI : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  have hj : Q.jacobson = Q := IsJacobsonRing.out inferInstance hQ.isRadical
  have hs' : (⟨s, hsB⟩ : B) ∉ Q.jacobson := by
    rw [hj]; exact fun h => hsQ ⟨_, h, rfl⟩
  rw [Ideal.jacobson, Ideal.mem_sInf] at hs'
  push_neg at hs'
  obtain ⟨M, ⟨hQM, hM⟩, hsM⟩ := hs'
  refine ⟨M, hM, hQM, ?_⟩
  rintro ⟨y, hy, hye⟩
  apply hsM
  have : y = ⟨s, hsB⟩ := Subtype.ext hye
  rw [← this]; exact hy

end Foliation.AllRanks.Global.Stages.QuotientChart
