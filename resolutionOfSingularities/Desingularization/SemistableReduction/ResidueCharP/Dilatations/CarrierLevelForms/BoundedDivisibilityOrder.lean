import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialBlowupIdealConditions
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartAxioms
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones

variable {kk : Type u} [Field kk] {K' : Type u} [Field K'] [Algebra kk K']

theorem exists_bound_of_div_pow_mem (hBase : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) {ξ : Subalgebra kk K'} (hd : IsDiscreteValuationRing ξ) {a : K'} (ha : a ∈ ξ) (ha0 : a ≠ 0) :
    ∃ N : ℕ, ∀ e ∈ Desingularization.LogRegularModels.nonUnits ξ, ∀ n : ℕ, a / e ^ n ∈ ξ → e ≠ 0 → n ≤ N := by
  have h1 := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal ξ) Ideal.IsPrime.ne_top'
  have h2 : (⟨a, ha⟩ : ξ) ∉ ⨅ i : ℕ, IsLocalRing.maximalIdeal ξ ^ i := by
    rw [h1, Ideal.mem_bot]
    intro h
    exact ha0 (congrArg Subtype.val h)
  rw [Submodule.mem_iInf] at h2
  push_neg at h2
  obtain ⟨N, hN⟩ := h2
  refine ⟨N, fun e he n hn he0 => ?_⟩
  by_contra hlt
  push_neg at hlt
  apply hN
  have e1 : (⟨a, ha⟩ : ξ) = (⟨e, he.1⟩ : ξ) ^ n * ⟨a / e ^ n, hn⟩ := by
    apply Subtype.ext
    show a = e ^ n * (a / e ^ n)
    rw [mul_div_cancel₀ _ (pow_ne_zero n he0)]
  have hem : (⟨e, he.1⟩ : ξ) ∈ IsLocalRing.maximalIdeal ξ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hBase.isU_iff]
    exact he.2
  rw [e1]
  exact Ideal.pow_le_pow_right hlt.le (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hem n))

theorem boundedDivisibilityOrder [Desingularization.PerfectBaseField kk] : BoundedDivisibilityOrder kk := by
  intro K' _ _ W hW z hz
  have hBase := Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.subalgebraSpectrumProperties kk
  have hKr := Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.krullProperty kk
  obtain ⟨⟨s, hsf, -, hch, hWeq⟩, -⟩ := hW
  have ex : ∀ A ∈ s, ∃ M : ℕ, ∀ T ∈ Desingularization.LogRegularModels.spec A, ∀ e ∈ Desingularization.LogRegularModels.nonUnits T, e ≠ 0 → ∀ n : ℕ, z / e ^ n ∈ T → n ≤ M := by
    intro A hA
    obtain ⟨a, ha, b, hb, hb0, hzab⟩ := (hch A hA).2.1 z
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hz (by rw [hzab, zero_div])
    have hfin := hKr.fin (hBase.chart (hch A hA)).1 ha ha0
    have exN : ∀ ξ : Subalgebra kk K', ∃ N : ℕ, (ξ ∈ Desingularization.LogRegularModels.spec A ∧ IsDiscreteValuationRing ξ ∧ ¬ Desingularization.LogRegularModels.IsUnitIn ξ a) →
        ∀ e ∈ Desingularization.LogRegularModels.nonUnits ξ, ∀ n : ℕ, a / e ^ n ∈ ξ → e ≠ 0 → n ≤ N := by
      intro ξ
      by_cases h : ξ ∈ Desingularization.LogRegularModels.spec A ∧ IsDiscreteValuationRing ξ ∧ ¬ Desingularization.LogRegularModels.IsUnitIn ξ a
      · obtain ⟨N, hN⟩ := exists_bound_of_div_pow_mem hBase h.2.1 ((hBase.spec_iff.1 h.1).2.1 ha) ha0
        exact ⟨N, fun _ => hN⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose N hN using exN
    obtain ⟨M, hM⟩ := (hfin.image N).bddAbove
    refine ⟨M, fun T hT e he he0 n hn => ?_⟩
    obtain _ | m := n
    · exact Nat.zero_le _
    obtain ⟨ξ, hξT, hξd, hξe⟩ := hKr.ex ⟨A, hch A hA, hT⟩ he he0
    have hξA : ξ ∈ Desingularization.LogRegularModels.spec A := hBase.trans hT hξT
    have hTξ : T ≤ ξ := (hBase.spec_iff.1 hξT).2.1
    have hAξ : A ≤ ξ := (hBase.spec_iff.1 hξA).2.1
    have hq : a / e ^ (m + 1) ∈ ξ := by
      have : a / e ^ (m + 1) = z / e ^ (m + 1) * b := by
        rw [hzab]
        field_simp
      rw [this]
      exact mul_mem (hTξ hn) (hAξ hb)
    have hau : ¬ Desingularization.LogRegularModels.IsUnitIn ξ a := by
      intro hu
      apply hξe
      refine ⟨hTξ he.1, he0, ?_⟩
      have : e⁻¹ = e ^ m * (a / e ^ (m + 1)) * a⁻¹ := by
        rw [pow_succ]
        field_simp
      rw [this]
      exact mul_mem (mul_mem (pow_mem (hTξ he.1) m) hq) hu.2.2
    exact (hN ξ ⟨hξA, hξd, hau⟩ e ⟨hTξ he.1, hξe⟩ (m + 1) hq he0).trans (hM ⟨ξ, ⟨hξA, hξd, hau⟩, rfl⟩)
  choose! M hM using ex
  obtain ⟨M0, hM0⟩ := (hsf.image M).bddAbove
  refine ⟨M0, fun T hT e he he0 n hn => ?_⟩
  rw [hWeq] at hT
  obtain ⟨A, hA, hTA⟩ := Set.mem_iUnion₂.1 hT
  exact (hM A hA T hTA e he he0 n hn).trans (hM0 ⟨A, hA, rfl⟩)

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
