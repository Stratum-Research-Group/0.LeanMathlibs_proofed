import Foliation.AllRanks.Local.Slicing.RestrictedFieldTransportExists

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem isMeromorphicContinuous_zero : Q.IsMeromorphicContinuous 0 :=
  ⟨1, one_ne_zero, 0, fun x => by rw [Derivation.zero_apply, Derivation.zero_apply, MulZeroClass.mul_zero, map_zero],
    fun N => ⟨0, fun x _ => by rw [Derivation.zero_apply]; exact Ideal.zero_mem _⟩⟩

theorem isMeromorphicContinuous_add {D₁ D₂ : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField} (h₁ : Q.IsMeromorphicContinuous D₁) (h₂ : Q.IsMeromorphicContinuous D₂) :
    Q.IsMeromorphicContinuous (D₁ + D₂) := by
  obtain ⟨g1, hg1, T1, hT1, c1⟩ := h₁
  obtain ⟨g2, hg2, T2, hT2, c2⟩ := h₂
  refine ⟨g1 * g2, mul_ne_zero hg1 hg2, g2 • T1 + g1 • T2, fun x => ?_, fun N => ?_⟩
  · rw [Derivation.add_apply, Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul,
      smul_eq_mul, RingHom.map_add, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul, ← hT1, ← hT2]
    ring
  · obtain ⟨M1, hM1⟩ := c1 N
    obtain ⟨M2, hM2⟩ := c2 N
    refine ⟨max M1 M2, fun x hx => ?_⟩
    have hx1 : x ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ M1 :=
      (Ideal.pow_le_pow_right (le_max_left M1 M2)) hx
    have hx2 : x ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ M2 :=
      (Ideal.pow_le_pow_right (le_max_right M1 M2)) hx
    have e : (g2 • T1 + g1 • T2) x = g2 * T1 x + g1 * T2 x := rfl
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hM1 x hx1)) (Ideal.mul_mem_left _ _ (hM2 x hx2))

set_option synthInstance.maxHeartbeats 150000 in
theorem isMeromorphicContinuous_smul (c : Q.ExtendedFractionField) {D₀ : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField} (h : Q.IsMeromorphicContinuous D₀) :
    Q.IsMeromorphicContinuous (c • D₀) := by
  obtain ⟨g, hg, T, hT, hc⟩ := h
  obtain ⟨⟨nn, dd⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors (SliceCompletionWithVariable Q.sliceChart)) c
  have hd0 : (dd : SliceCompletionWithVariable Q.sliceChart) ≠ 0 := nonZeroDivisors.ne_zero dd.2
  simp only at hnd
  refine ⟨g * dd, mul_ne_zero hg hd0, nn • T, fun x => ?_, fun N => ?_⟩
  · rw [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ← hT, ← hnd]
    ring
  · obtain ⟨M, hM⟩ := hc N
    exact ⟨M, fun x hx => by rw [Derivation.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_left _ _ (hM x hx)⟩

theorem isMeromorphicContinuous_sum {ι : Type*} (s : Finset ι) (D₀ : ι → Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField)
    (h : ∀ i ∈ s, Q.IsMeromorphicContinuous (D₀ i)) : Q.IsMeromorphicContinuous (∑ i ∈ s, D₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isMeromorphicContinuous_zero Q
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isMeromorphicContinuous_add Q (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem isMeromorphicContinuous_dU {dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart)} (hdU : Q.IsSliceVariableDerivative dU) :
    Q.IsMeromorphicContinuous ((Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU) :=
  ⟨1, one_ne_zero, dU, fun x => by rw [map_one, _root_.one_mul]; rfl, hdU.2.2.2⟩

def IsTransportedAlongCompletion (Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) : Prop :=
  ∃ Th : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, Q.IsMeromorphicContinuous Th ∧
    ∀ f, Th (Q.βb f) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (Y f))

theorem isTransportedAlongCompletion_zero : IsTransportedAlongCompletion Q 0 := ⟨0, isMeromorphicContinuous_zero Q, fun f => by
  rw [Derivation.zero_apply, Derivation.zero_apply, map_zero, map_zero]⟩

theorem IsTransportedAlongCompletion.add {Y₁ Y₂ : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (h₁ : IsTransportedAlongCompletion Q Y₁) (h₂ : IsTransportedAlongCompletion Q Y₂) :
    IsTransportedAlongCompletion Q (Y₁ + Y₂) := by
  obtain ⟨T1, m1, e1⟩ := h₁
  obtain ⟨T2, m2, e2⟩ := h₂
  exact ⟨T1 + T2, isMeromorphicContinuous_add Q m1 m2, fun f => by
    rw [Derivation.add_apply, e1, e2, Derivation.add_apply, RingHom.map_add, RingHom.map_add]⟩

set_option synthInstance.maxHeartbeats 150000 in
theorem IsTransportedAlongCompletion.smul (a : ChartCompletion P.chart) {Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (h : IsTransportedAlongCompletion Q Y) :
    IsTransportedAlongCompletion Q (a • Y) := by
  obtain ⟨T, m, e⟩ := h
  exact ⟨algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb a) • T, isMeromorphicContinuous_smul Q _ m, fun f => by
    rw [Derivation.smul_apply, e, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul]⟩

theorem isTransportedAlongCompletion_sum {ι : Type*} (s : Finset ι) (Y : ι → Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
    (h : ∀ i ∈ s, IsTransportedAlongCompletion Q (Y i)) : IsTransportedAlongCompletion Q (∑ i ∈ s, Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isTransportedAlongCompletion_zero Q
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact IsTransportedAlongCompletion.add Q (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem isTransportedAlongCompletion_of_mem_span (S : Set (Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))) (hS : ∀ Y ∈ S, IsTransportedAlongCompletion Q Y) :
    ∀ Y ∈ Submodule.span (ChartCompletion P.chart) S, IsTransportedAlongCompletion Q Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact isTransportedAlongCompletion_zero Q
  | add x y _ _ hx hy => exact hx.add Q hy
  | smul a x _ hx => exact hx.smul Q a

end Foliation.AllRanks.Local.Slicing
