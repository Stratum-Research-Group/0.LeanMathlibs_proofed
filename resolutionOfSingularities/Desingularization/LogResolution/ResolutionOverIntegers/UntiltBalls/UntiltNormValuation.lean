import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace UntiltNormSpan

variable (V : PerfectCompleteValuation p O)

lemma span_singleton_le_span_pair (ξ : WittVector p O) (d : O) :
    Ideal.span {ξ} ≤ Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O)) :=
  Ideal.span_mono (by simp)

lemma teichmuller_mem_span_pair (ξ : WittVector p O) (d : O) :
    WittVector.teichmuller p d ∈
      Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O)) :=
  Ideal.subset_span (by simp)

lemma right_mem_span_pair (ξ : WittVector p O) (d : O) :
    ξ ∈ Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O)) :=
  Ideal.subset_span (by simp)

lemma untiltNorm_le_of_mem_span {ξ x : WittVector p O} {d : O}
    (h : x ∈ Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O))) :
    untiltNorm V ξ x ≤ V.v d :=
  csInf_le (OrderBot.bddBelow _) ⟨d, h, rfl⟩

lemma mem_span_teichmuller_of_sub_mul_mem {ξ x w : WittVector p O} {c : O}
    (hx : x - WittVector.teichmuller p c * w ∈ Ideal.span {ξ}) :
    x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) := by
  have h1 : WittVector.teichmuller p c * w ∈
      Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
    Ideal.mul_mem_right _ _ (teichmuller_mem_span_pair ξ c)
  have h2 := span_singleton_le_span_pair ξ c hx
  have : x = WittVector.teichmuller p c * w + (x - WittVector.teichmuller p c * w) := by ring
  rw [this]; exact Ideal.add_mem _ h1 h2

lemma untiltNorm_eq_of_sub_mem_span {ξ x w : WittVector p O} {c : O} (hS : ValLeOfTeichmullerMulUnitMem V) (hξ : IsDistinguished V ξ)
    (hw : IsUnit w)
    (hx : x - WittVector.teichmuller p c * w ∈ Ideal.span {ξ}) : untiltNorm V ξ x = V.v c := by
  apply le_antisymm (untiltNorm_le_of_mem_span V (mem_span_teichmuller_of_sub_mul_mem hx))
  unfold untiltNorm
  refine le_csInf ⟨V.v c, c, mem_span_teichmuller_of_sub_mul_mem hx, rfl⟩ ?_
  rintro _ ⟨d, hd, rfl⟩
  apply hS ξ hξ c d w hw
  have hd' : x ∈ Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O)) := hd
  have : WittVector.teichmuller p c * w = x - (x - WittVector.teichmuller p c * w) := by ring
  rw [this]; exact Ideal.sub_mem _ hd' (span_singleton_le_span_pair ξ d hx)

lemma untiltNorm_le_iff_mem_span {ξ : WittVector p O} (hN : UntiltNormalForm V) (hS : ValLeOfTeichmullerMulUnitMem V) (hξ : IsDistinguished V ξ)
    (x : WittVector p O) (d : O) :
    untiltNorm V ξ x ≤ V.v d ↔
      x ∈ Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O)) := by
  refine ⟨fun h => ?_, untiltNorm_le_of_mem_span V⟩
  obtain ⟨c, w, hw, hx⟩ := hN ξ hξ x
  rw [untiltNorm_eq_of_sub_mem_span V hS hξ hw hx] at h
  obtain ⟨t, rfl⟩ := V.dvd_of_le c d h
  have h1 : WittVector.teichmuller p (d * t) * w ∈
      Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O)) := by
    rw [map_mul, mul_assoc]; exact Ideal.mul_mem_right _ _ (teichmuller_mem_span_pair ξ d)
  have : x = WittVector.teichmuller p (d * t) * w +
      (x - WittVector.teichmuller p (d * t) * w) := by ring
  rw [this]; exact Ideal.add_mem _ h1 (span_singleton_le_span_pair ξ d hx)

end UntiltNormSpan

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormSpan in
theorem untiltNormIsValuation_of_untiltNormalForm (V : PerfectCompleteValuation p O) (hN : UntiltNormalForm V) (hS : ValLeOfTeichmullerMulUnitMem V) :
    UntiltNormIsValuation V := by
  intro ξ hξ
  have key : ∀ {x w : WittVector p O} {c : O}, IsUnit w →
      x - WittVector.teichmuller p c * w ∈ Ideal.span {ξ} →
      untiltNorm V ξ x = V.v c := fun hw hx => untiltNorm_eq_of_sub_mem_span V hS hξ hw hx
  have liff := untiltNorm_le_iff_mem_span V hN hS hξ
  refine ⟨?teich, ?mul, ?add, liff, ?zero, ?one, ?congr, ?dvd, ?val, ?unit, ?pp⟩
  case teich =>
    intro c; exact key isUnit_one (by simp)
  case mul =>
    intro x y
    obtain ⟨c, w, hw, hx⟩ := hN ξ hξ x
    obtain ⟨c', w', hw', hy⟩ := hN ξ hξ y
    rw [key hw hx, key hw' hy, ← map_mul]
    refine key (c := c * c') (w := w * w') (hw.mul hw') ?_
    have : x * y - WittVector.teichmuller p (c * c') * (w * w') =
        (x - WittVector.teichmuller p c * w) * y +
          (WittVector.teichmuller p c * w) * (y - WittVector.teichmuller p c' * w') := by
      rw [map_mul]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_left _ _ hy)
  case add =>
    intro x y
    obtain ⟨c, w, hw, hx⟩ := hN ξ hξ x
    obtain ⟨c', w', hw', hy⟩ := hN ξ hξ y
    rw [key hw hx, key hw' hy]
    rcases le_total (V.v c) (V.v c') with h | h
    · rw [max_eq_right h]
      refine (liff _ _).2 (Ideal.add_mem _ ((liff _ _).1 ?_) ((liff _ _).1 ?_))
      · rw [key hw hx]; exact h
      · rw [key hw' hy]
    · rw [max_eq_left h]
      refine (liff _ _).2 (Ideal.add_mem _ ((liff _ _).1 ?_) ((liff _ _).1 ?_))
      · rw [key hw hx]
      · rw [key hw' hy]; exact h
  case zero =>
    intro x
    constructor
    · intro h
      obtain ⟨c, w, hw, hx⟩ := hN ξ hξ x
      rw [key hw hx] at h
      have hc := V.eq_zero c h
      subst hc
      simpa [WittVector.teichmuller_zero] using hx
    · intro h
      apply le_antisymm _ zero_le
      have := untiltNorm_le_of_mem_span V (d := 0) (span_singleton_le_span_pair ξ 0 h)
      simpa using this
  case one =>
    intro x
    have := (liff x 1).2 (by simp [Ideal.span_insert])
    simpa using this
  case congr =>
    intro x y hxy
    obtain ⟨c, w, hw, hy⟩ := hN ξ hξ y
    rw [key hw hy]
    refine key hw ?_
    have : x - WittVector.teichmuller p c * w =
        (x - y) + (y - WittVector.teichmuller p c * w) := by ring
    rw [this]; exact Ideal.add_mem _ hxy hy
  case dvd =>
    intro x y h
    obtain ⟨c, w, hw, hx⟩ := hN ξ hξ x
    obtain ⟨c', w', hw', hy⟩ := hN ξ hξ y
    rw [key hw hx, key hw' hy] at h
    obtain ⟨t, rfl⟩ := V.dvd_of_le c c' h
    refine ⟨WittVector.teichmuller p t * w * ↑hw'.unit⁻¹, ?_⟩
    have hu : w' * ↑hw'.unit⁻¹ = (1 : WittVector p O) := hw'.mul_val_inv
    have : x - y * (WittVector.teichmuller p t * w * ↑hw'.unit⁻¹) =
        (x - WittVector.teichmuller p (c' * t) * w) -
          (y - WittVector.teichmuller p c' * w') *
            (WittVector.teichmuller p t * w * ↑hw'.unit⁻¹) +
          WittVector.teichmuller p c' * WittVector.teichmuller p t * w *
            (1 - w' * ↑hw'.unit⁻¹) := by
      rw [map_mul]; ring
    rw [this, hu, sub_self, mul_zero, add_zero]
    exact Ideal.sub_mem _ hx (Ideal.mul_mem_right _ _ hy)
  case val =>
    intro x
    obtain ⟨c, w, hw, hx⟩ := hN ξ hξ x
    exact ⟨c, key hw hx⟩
  case unit =>
    intro x hx
    obtain ⟨c, w, hw, hxc⟩ := hN ξ hξ x
    rw [key hw hxc]
    apply le_antisymm (V.le_one c)
    have h1 := hS ξ hξ 1 c x hx (by rw [map_one, one_mul]; exact mem_span_teichmuller_of_sub_mul_mem hxc)
    simpa using h1
  case pp =>
    obtain ⟨a, w, ha, hw, hξeq⟩ := hξ
    refine lt_of_le_of_lt (untiltNorm_le_of_mem_span V (d := a) ?_) ha
    have : (p : WittVector p O) = (ξ - WittVector.teichmuller p a) * ↑hw.unit⁻¹ := by
      rw [hξeq, add_sub_cancel_left, mul_assoc, hw.mul_val_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.sub_mem _ (right_mem_span_pair ξ a) (teichmuller_mem_span_pair ξ a))

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
