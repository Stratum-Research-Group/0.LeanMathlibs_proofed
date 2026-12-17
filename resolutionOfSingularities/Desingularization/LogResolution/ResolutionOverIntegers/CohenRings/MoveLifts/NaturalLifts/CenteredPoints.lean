import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.CharacterValueNorms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

namespace TwistedMoveLift.TeichmullerTwist

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

def IsCentredAt {ξ : WittVector p O} (R₁ : Subalgebra k K') (η₁ : R₁ →+* UntiltField Vp ξ) (R : Subalgebra k K') : Prop :=
  R ≤ R₁ ∧ ∀ f (h : f ∈ R₁), f ∈ R →
    untiltFieldNorm Vp ξ (η₁ ⟨f, h⟩) ≤ 1 ∧ (untiltFieldNorm Vp ξ (η₁ ⟨f, h⟩) < 1 ↔ ¬ IsUnitIn R f)

theorem isCenter_iff_isCenteredAt (P : UntiltPoint Vp k K' tt) (R : Subalgebra k K') :
    IsCenter P R ↔ IsCentredAt P.R (P.η : P.R →+* UntiltField Vp P.ξ) R := by
  constructor
  · rintro ⟨hR, h⟩
    refine ⟨hR, fun f hf hfR => ?_⟩
    have := h f hfR
    unfold UntiltPoint.seminorm at this
    rw [dif_pos hf] at this
    exact ⟨NNReal.coe_le_one.1 this.1, NNReal.coe_lt_one.symm.trans this.2⟩
  · rintro ⟨hR, h⟩
    refine ⟨hR, fun f hfR => ?_⟩
    have hf := hR hfR
    have := h f hf hfR
    unfold UntiltPoint.seminorm
    rw [dif_pos hf]
    exact ⟨NNReal.coe_le_one.2 this.1, NNReal.coe_lt_one.trans this.2⟩

theorem isCentredAt_of_norm_sub_lt_one (hC : UntiltFieldIsValued Vp) {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) {R₁ R₂ : Subalgebra k K'}
    (η₁ : R₁ →+* UntiltField Vp ξ) (η₂ : R₂ →+* UntiltField Vp ξ) (ker₂ : ∀ x : R₂, η₂ x = 0 ↔ ¬ IsUnitIn R₂ (x : K'))
    {A' : Subalgebra k K'} {q : Ideal A'} (hq : q.IsPrime)
    (hclose : ∀ a ∈ A', ∃ (h₁ : a ∈ R₁) (h₂ : a ∈ R₂), untiltFieldNorm Vp ξ (η₂ ⟨a, h₂⟩ - η₁ ⟨a, h₁⟩) < 1)
    (hc : IsCentredAt R₁ η₁ (localizationAt A' q)) : IsCentredAt R₂ η₂ (localizationAt A' q) := by
  have hmul := (hC ξ hξ).2.2.1
  have hadd := (hC ξ hξ).2.2.2.1
  have hzero := (hC ξ hξ).2.2.2.2.1
  have hA : ∀ a (ha : a ∈ A'), ∃ (h₁ : a ∈ R₁) (h₂ : a ∈ R₂), untiltFieldNorm Vp ξ (η₂ ⟨a, h₂⟩) ≤ 1 ∧
      (untiltFieldNorm Vp ξ (η₂ ⟨a, h₂⟩) < 1 ↔ untiltFieldNorm Vp ξ (η₁ ⟨a, h₁⟩) < 1) := by
    intro a ha
    obtain ⟨h₁, h₂, hd⟩ := hclose a ha
    have hb1 := (hc.2 a h₁ (AdjoinInverseChart.le_localizationAt A' q ha)).1
    have e1 : η₂ ⟨a, h₂⟩ = (η₂ ⟨a, h₂⟩ - η₁ ⟨a, h₁⟩) + η₁ ⟨a, h₁⟩ := by ring
    have e2 : η₁ ⟨a, h₁⟩ = -(η₂ ⟨a, h₂⟩ - η₁ ⟨a, h₁⟩) + η₂ ⟨a, h₂⟩ := by ring
    refine ⟨h₁, h₂, ?_, ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [e1]; exact (hadd _ _).trans (max_le hd.le hb1)
    · rw [e2]; exact lt_of_le_of_lt (hadd _ _) (max_lt (by rw [untiltFieldNorm_neg hC hξ]; exact hd) h)
    · rw [e1]; exact lt_of_le_of_lt (hadd _ _) (max_lt hd h)
  have hunit1 : ∀ b : A', b ∉ q → ∃ h₁ : (b : K') ∈ R₁, untiltFieldNorm Vp ξ (η₁ ⟨b, h₁⟩) = 1 := by
    intro b hb
    have hbU : IsUnitIn (localizationAt A' q) (b : K') := (AdjoinInverseChart.isUnitIn_localizationAt_iff hq b).2 hb
    have h₁ : (b : K') ∈ R₁ := hc.1 (AdjoinInverseChart.le_localizationAt A' q b.2)
    have hc1 := hc.2 b h₁ (AdjoinInverseChart.le_localizationAt A' q b.2)
    exact ⟨h₁, le_antisymm hc1.1 (not_lt.1 fun h => hc1.2.1 h hbU)⟩
  have hunit : ∀ b : A', b ∉ q → ∃ h₂ : (b : K') ∈ R₂, untiltFieldNorm Vp ξ (η₂ ⟨b, h₂⟩) = 1 ∧ IsUnitIn R₂ (b : K') := by
    intro b hb
    obtain ⟨h₁, h₂, hle, hiff⟩ := hA b b.2
    obtain ⟨h₁', hb1⟩ := hunit1 b hb
    have h1 : untiltFieldNorm Vp ξ (η₂ ⟨b, h₂⟩) = 1 :=
      le_antisymm hle (not_lt.1 fun h => by have := hiff.1 h; rw [hb1] at this; exact lt_irrefl _ this)
    refine ⟨h₂, h1, ?_⟩
    by_contra hn
    have h0 := (ker₂ ⟨b, h₂⟩).2 hn
    rw [h0, (hzero _).2 rfl] at h1
    exact zero_ne_one h1
  have hle : localizationAt A' q ≤ R₂ := by
    intro f hf
    obtain ⟨a, b, hb, rfl⟩ := (AdjoinInverseChart.mem_localizationAt_iff hq).1 hf
    obtain ⟨-, -, hbU⟩ := hunit b hb
    obtain ⟨-, h₂a, -⟩ := hA a a.2
    rw [div_eq_mul_inv]; exact mul_mem h₂a hbU.2.2
  refine ⟨hle, fun f h₂ hf => ?_⟩
  have h₁ : f ∈ R₁ := hc.1 hf
  obtain ⟨a, b, hb, hfab⟩ := (AdjoinInverseChart.mem_localizationAt_iff hq).1 hf
  obtain ⟨h₂b, hb1, hbU⟩ := hunit b hb
  obtain ⟨h₁b, hb1'⟩ := hunit1 b hb
  obtain ⟨h₁a, h₂a, hle_a, hiff_a⟩ := hA a a.2
  have hb0 : (b : K') ≠ 0 := hbU.2.1
  have e2 : (⟨f, h₂⟩ : R₂) * ⟨b, h₂b⟩ = ⟨a, h₂a⟩ :=
    Subtype.ext (show f * (b : K') = a by rw [hfab]; exact div_mul_cancel₀ _ hb0)
  have e1 : (⟨f, h₁⟩ : R₁) * ⟨b, h₁b⟩ = ⟨a, h₁a⟩ :=
    Subtype.ext (show f * (b : K') = a by rw [hfab]; exact div_mul_cancel₀ _ hb0)
  have n2 : untiltFieldNorm Vp ξ (η₂ ⟨f, h₂⟩) = untiltFieldNorm Vp ξ (η₂ ⟨a, h₂a⟩) := by
    have := congrArg (fun z => untiltFieldNorm Vp ξ (η₂ z)) e2
    simp only [map_mul, hmul, hb1, mul_one] at this; exact this
  have n1 : untiltFieldNorm Vp ξ (η₁ ⟨f, h₁⟩) = untiltFieldNorm Vp ξ (η₁ ⟨a, h₁a⟩) := by
    have := congrArg (fun z => untiltFieldNorm Vp ξ (η₁ z)) e1
    simp only [map_mul, hmul, hb1', mul_one] at this; exact this
  refine ⟨by rw [n2]; exact hle_a, ?_⟩
  rw [n2, hiff_a, ← n1]
  exact (hc.2 f h₁ hf).2

end

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {l : ℕ} (G : TorusGrading k K' l)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem norm_sub_lt_one_of_forall_piece (hC : UntiltFieldIsValued Vp) {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) {A' : Subalgebra k K'} (hA' : G.IsHomogeneous A')
    {R₁ R₂ : Subalgebra k K'} (η₁ : R₁ →+* UntiltField Vp ξ) (η₂ : R₂ →+* UntiltField Vp ξ)
    (hhom : ∀ v (x : K'), x ∈ A' → x ∈ G.pc v →
      ∃ (h₁ : x ∈ R₁) (h₂ : x ∈ R₂), untiltFieldNorm Vp ξ (η₂ ⟨x, h₂⟩ - η₁ ⟨x, h₁⟩) < 1) :
    ∀ a ∈ A', ∃ (h₁ : a ∈ R₁) (h₂ : a ∈ R₂), untiltFieldNorm Vp ξ (η₂ ⟨a, h₂⟩ - η₁ ⟨a, h₁⟩) < 1 := by
  letI := gradedRing G A' hA'
  intro a ha
  suffices H : ∀ x : A', ∃ (h₁ : (x : K') ∈ R₁) (h₂ : (x : K') ∈ R₂),
      untiltFieldNorm Vp ξ (η₂ ⟨x, h₂⟩ - η₁ ⟨x, h₁⟩) < 1 from H ⟨a, ha⟩
  intro x
  induction x using DirectSum.Decomposition.inductionOn (gradingPiece G A') with
  | zero =>
    refine ⟨by simp, by simp, ?_⟩
    have e1 : (⟨((0 : A') : K'), by simp⟩ : R₁) = 0 := Subtype.ext (by simp)
    have e2 : (⟨((0 : A') : K'), by simp⟩ : R₂) = 0 := Subtype.ext (by simp)
    rw [e1, e2, map_zero, map_zero, sub_zero, ((hC ξ hξ).2.2.2.2.1 _).2 rfl]
    exact zero_lt_one
  | @homogeneous i m => exact hhom i _ (m : A').2 m.2
  | add m m' hm hm' =>
    obtain ⟨a1, b1, c1⟩ := hm
    obtain ⟨a2, b2, c2⟩ := hm'
    have hm1 : ((m + m' : A') : K') ∈ R₁ := by simp only [Subalgebra.coe_add]; exact add_mem a1 a2
    have hm2 : ((m + m' : A') : K') ∈ R₂ := by simp only [Subalgebra.coe_add]; exact add_mem b1 b2
    refine ⟨hm1, hm2, ?_⟩
    have e1 : (⟨((m + m' : A') : K'), hm1⟩ : R₁) = ⟨_, a1⟩ + ⟨_, a2⟩ := Subtype.ext (by simp)
    have e2 : (⟨((m + m' : A') : K'), hm2⟩ : R₂) = ⟨_, b1⟩ + ⟨_, b2⟩ := Subtype.ext (by simp)
    rw [e1, e2, map_add, map_add, show ∀ x y z w : UntiltField Vp ξ, x + y - (z + w) = (x - z) + (y - w) from
      fun x y z w => by ring]
    exact lt_of_le_of_lt ((hC ξ hξ).2.2.2.1 _ _) (max_lt c1 c2)

end

end TwistedMoveLift.TeichmullerTwist

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
