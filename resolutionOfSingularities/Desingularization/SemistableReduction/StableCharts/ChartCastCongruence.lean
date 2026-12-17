import Desingularization.SemistableReduction.StableCharts.PushedInductionData
import Desingularization.SemistableReduction.StableCharts.MonomialDenominators
import Desingularization.SemistableReduction.StableCharts.DeformationMap
import Desingularization.SemistableReduction.StableCharts.CenterSubalgebraSupAdjoin
import Desingularization.SemistableReduction.StableCharts.TorusFamilies
import Desingularization.SemistableReduction.StableCharts.GaussTupleRestriction
import Desingularization.SemistableReduction.StableCharts.GaussTupleSwap
import Desingularization.SemistableReduction.StableCharts.CoordinateLineOfEquality
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedInductionDatum

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_norm_lt_coeff_mul_pow_of_radius_lt_radiusBound {L : IntermediateField k Ω} (A : FormalFlow L) (hth : 0 < A.radius) (hcap : A.radius < A.cap)
    {γ : ℝ≥0} (hγ : 1 < γ) : ∃ (f : L) (e : ℕ) (t : ℝ≥0), t < A.radius * γ ∧ ‖(f : Ω)‖₊ < ‖A.coeff e f‖₊ * t ^ e := by
  have hth1 : A.radius < 1 := hcap.trans A.cap_lt
  have hlt : A.radius < min (A.radius * γ) 1 := lt_min (lt_mul_of_one_lt_right hth hγ) hth1
  obtain ⟨t, ht1, ht2⟩ := exists_between hlt
  have hnf : ¬ A.IsNormNonincreasingOnDisc t := by
    intro hF
    have hbdd : BddAbove {t : ℝ≥0 | t ≤ 1 ∧ A.IsNormNonincreasingOnDisc t} := ⟨1, fun s hs => hs.1⟩
    have hle : t ≤ sSup {t : ℝ≥0 | t ≤ 1 ∧ A.IsNormNonincreasingOnDisc t} := le_csSup hbdd ⟨ht2.le.trans (min_le_right _ _), hF⟩
    have hth : A.radius = sSup {t : ℝ≥0 | t ≤ 1 ∧ A.IsNormNonincreasingOnDisc t} := by
      unfold FormalFlow.radius
      rcases le_total A.cap (sSup {t : ℝ≥0 | t ≤ 1 ∧ A.IsNormNonincreasingOnDisc t}) with h | h
      · exfalso
        have : A.radius = A.cap := by unfold FormalFlow.radius; exact min_eq_left h
        exact absurd this (ne_of_lt hcap)
      · exact min_eq_right h
    rw [← hth] at hle
    exact absurd ht1 (not_lt.2 hle)
  unfold FormalFlow.IsNormNonincreasingOnDisc at hnf
  push Not at hnf
  obtain ⟨f, e, hfe⟩ := hnf
  exact ⟨f, e, t, lt_of_lt_of_le ht2 (min_le_left _ _), hfe⟩

theorem scaledCoeffsInChart_congr {L : IntermediateField k Ω} {A A' : FormalFlow L} (h : ∀ e f, A.coeff e f = A'.coeff e f)
    (C : MonomialChart (normValuation Ω) L) (z : Ω) : ScaledCoeffsInChart A C z ↔ ScaledCoeffsInChart A' C z := by
  unfold ScaledCoeffsInChart; simp only [h]

theorem hasUnitScaledCoeff_congr {L : IntermediateField k Ω} {A A' : FormalFlow L} (h : ∀ e f, A.coeff e f = A'.coeff e f)
    (C : MonomialChart (normValuation Ω) L) (z : Ω) : HasUnitScaledCoeff A C z ↔ HasUnitScaledCoeff A' C z := by
  unfold HasUnitScaledCoeff; simp only [h]

theorem range_append_singleton {m : ℕ} (u : Ω) (b : Fin m → Ω) :
    Set.range (Fin.append ![u] b) = insert u (Set.range b) := by
  rw [ChartCast.range_append]
  ext x; simp [Set.mem_insert_iff, eq_comm]

theorem extendsTo_castCoordinate {L L₁ L₂ : IntermediateField k Ω} (A₀ : FormalFlow L) (h : L₁ = L₂) (h₁ : L ≤ L₁) (h₂ : L ≤ L₂)
    (Z : Set Ω) (A : FormalFlow L₁) (hA : A₀.ExtendsTo h₁ Z A) : A₀.ExtendsTo h₂ Z (ChartCast.castCoordinate h A) := by
  subst h; unfold ChartCast.castCoordinate; exact hA

theorem eqRec_eq_castChart {L L' : IntermediateField k Ω} (h : L = L') (C : MonomialChart (normValuation Ω) L) : h ▸ C = ChartCast.castChart h C := by
  subst h; unfold ChartCast.castChart; rfl

theorem isAffineModel_of_eq {L L' : IntermediateField k Ω} (h : L = L') {A : Subalgebra k Ω} (hA : IsAffineModel (normValuation Ω) L A) :
    IsAffineModel (normValuation Ω) L' A := h ▸ hA

theorem range_eq_union_of_eq_append_cast {m s t : ℕ} (b : Fin m → Ω) (u : Fin s → Ω) (hm : t = m + s) (B : Fin t → Ω)
    (hB : ∀ i, B i = Fin.append b u (Fin.cast hm i)) : Set.range B = Set.range b ∪ Set.range u := by
  rw [← ChartCast.range_append]
  ext x; constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, (hB i).symm⟩
  · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hm.symm i, by rw [hB]; rfl⟩

end PushedInductionDatum
end Desingularization.SemistableReduction.FormalFlows
