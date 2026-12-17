import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FrobeniusConditions.Frobenius
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.CyclotomicCotangent
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.GoodReduction.IntegralRoots
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction

theorem affineSpace_condition_of_roots {p : ℕ} {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0}
    {v : Valuation L ℝ≥0} (s : FormalSmoothness.FieldSetting p vC v) (hr : ∀ x : L, ∃ y : L, y ^ p = x) : FormalSmoothness.TorsionFreeDifferentials vC v s.ext := by
  let _ := FormalSmoothness.integralAlgebra vC v s.ext
  have := s.char0
  have := s.closed
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hpos := s.prime.pos
  have hltL : v (p : L) < 1 := by
    have := s.ext (p : C)
    rw [map_natCast] at this
    rw [this]; exact s.lt
  have hp0 : (p : v.integer) ≠ 0 := by
    intro h
    have h' := congrArg (Subtype.val : v.integer → L) h
    simp only [SubringClass.coe_natCast, ZeroMemClass.coe_zero, Nat.cast_eq_zero] at h'
    exact hpos.ne' h'
  have hV : ∀ a : v.integer, ∃ b : v.integer, b ^ p = a := by
    intro a
    obtain ⟨b, hb⟩ := hr (a : L)
    have hb1 : v b ≤ 1 := by
      have : v b ^ p ≤ 1 := by rw [← map_pow, hb]; exact a.2
      exact (pow_le_one_iff_of_nonneg zero_le hpos.ne').1 this
    exact ⟨⟨b, hb1⟩, Subtype.ext hb⟩
  obtain ⟨ϖ, hϖ⟩ := GoodReduction.mem_integers_of_isRoot hpos vC (p : vC.integer)
  refine condition_of_frobenius (p := p) (GoodReduction.mem_integers_of_isRoot_monic v hltL) (ringCondition_of_frobenius p vC.integer v.integer s.prime hp0
    (fun a => ?_) (fun a => ?_) ϖ (by rw [hϖ]) ?_)
  · obtain ⟨b, hb⟩ := GoodReduction.mem_integers_of_isRoot hpos vC a
    exact ⟨b, 0, by rw [hb]; ring⟩
  · obtain ⟨b, hb⟩ := hV a
    exact ⟨b, 0, by rw [hb]; ring⟩
  · intro x hx
    apply (Valuation.integer.integers v).dvd_of_le
    have h1 := (Valuation.integer.integers v).le_of_dvd hx
    have h2 : v (algebraMap v.integer L (algebraMap vC.integer v.integer ϖ)) ^ p = v (algebraMap v.integer L (p : v.integer)) := by
      rw [← map_pow, ← map_pow, ← map_pow, hϖ, map_natCast]
    rw [map_pow, map_pow, ← h2] at h1
    exact (pow_le_pow_iff_left₀ zero_le zero_le hpos.ne').1 h1

theorem affineSpace_condition_of_condition {p : ℕ} {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0}
    {v : Valuation L ℝ≥0} (s : FormalSmoothness.FieldSetting p vC v)
    (h : letI := FormalSmoothness.integralAlgebra vC v s.ext; Subsingleton (Algebra.H1Cotangent vC.integer v.integer)) : FormalSmoothness.VanishingFirstHomologyOfQuotient vC v s.ext := by
  let _ := FormalSmoothness.integralAlgebra vC v s.ext
  have := s.char0
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have : IsScalarTower vC.integer v.integer L := .of_algebraMap_eq fun _ => rfl
  intro n τ hτ
  apply FormalSmoothness.subsingleton_firstCotangentHomology_adjoin (L := L) h
  have h1 : AlgebraicIndependent vC.integer (fun i => (τ i : L)) :=
    AlgebraicIndependent.restrictScalars (R := vC.integer) (K := C) Subtype.val_injective hτ
  exact AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom vC.integer v.integer L) h1

theorem isAlgClosedNontrivialCountableValued_ambient {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    (w : Valuation Ω ℝ≥0) (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) (hp : w (p : Ω) < 1) (K : IntermediateField k Ω) :
    FormalSmoothness.FieldSetting p (w.comap (algebraMap k Ω)) (restrict w K) where
  prime := Fact.out
  char0 := inferInstance
  closed := hG.1
  ext := fun _ => rfl
  lt := by rw [Valuation.comap_apply, map_natCast]; exact hp

theorem subring_condition_of_isAlgClosedNontrivialCountableValued : ReductionToAlgClosed.{u} := by
  intro p _ k _ _ Ω _ _ _ w _ hG hp K hK
  refine affineSpace_condition_of_roots (isAlgClosedNontrivialCountableValued_ambient w hG hp K) fun x => ?_
  obtain ⟨y, hy, e⟩ := hK x x.2
  exact ⟨⟨y, hy⟩, Subtype.ext e⟩

theorem semistable_condition_of_ringCondition : ReductionToSemistable.{u} := by
  intro p _ k _ _ Ω _ _ _ w _ hG hp K hK
  exact affineSpace_condition_of_condition (isAlgClosedNontrivialCountableValued_ambient w hG hp K) hK

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction
