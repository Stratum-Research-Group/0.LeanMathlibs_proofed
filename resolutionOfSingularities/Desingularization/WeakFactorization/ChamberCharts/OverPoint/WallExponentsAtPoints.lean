import Desingularization.WeakFactorization.ChamberCharts.BoundaryExponents
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ChamberCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I} {C : Chamber F}

private theorem isUnitIn_left_of_mul_aux {M : Type u} [Field M] [Algebra k M] {R : Subalgebra k M} {x y : M}
    (hy : y ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y)) (hx : x ∈ R) : _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  obtain ⟨-, h2, h3⟩ := h
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h2
  have e : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_comm y x⁻¹, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  refine ⟨hx, left_ne_zero_of_mul h2, ?_⟩
  rw [e]
  exact R.mul_mem hy h3

private theorem not_isUnitIn_add_aux {M : Type u} [Field M] [Algebra k M] {R : Subalgebra k M}
    (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {a b : M} (ha : a ∈ R) (hb : b ∈ R)
    (hna : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R a) (hnb : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R b) : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (a + b) := by
  intro hu
  obtain ⟨-, hu2, hu3⟩ := hu
  have hx : a * (a + b)⁻¹ ∈ R := R.mul_mem ha hu3
  have hc : (a + b) * (a + b)⁻¹ = 1 := mul_inv_cancel₀ hu2
  have hsum : 1 - a * (a + b)⁻¹ = b * (a + b)⁻¹ := by linear_combination -hc
  rcases hloc _ hx with h | h
  · exact hna (isUnitIn_left_of_mul_aux hu3 h ha)
  · rw [hsum] at h
    exact hnb (isUnitIn_left_of_mul_aux hu3 h hb)

theorem exists_isUnitIn_of_one_mem_span [Desingularization.PerfectBaseField k] {M : Type u} [Field M] [Algebra k M] {R : Subalgebra k M}
    (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {X : Set M} (hX : X ⊆ R) (h1 : (1 : M) ∈ _root_.Desingularization.LogRegularModels.spanIn R X) : ∃ x ∈ X, _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  classical
  by_contra hne
  push Not at hne
  have key : ∀ y ∈ Submodule.span R X, y ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact ⟨hX hx, hne x hx⟩
    | zero =>
      refine ⟨R.zero_mem, fun h => ?_⟩
      obtain ⟨-, h0, -⟩ := h
      exact h0 rfl
    | add a b _ _ ha hb => exact ⟨R.add_mem ha.1 hb.1, not_isUnitIn_add_aux hloc ha.1 hb.1 ha.2 hb.2⟩
    | smul r a _ ha =>
      have e : r • a = (r : M) * a := rfl
      rw [e]
      refine ⟨R.mul_mem r.2 ha.1, fun h => ha.2 ?_⟩
      rw [mul_comm] at h
      exact isUnitIn_left_of_mul_aux r.2 h ha.1
  refine (key 1 h1).2 ?_
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

namespace OverPoint
variable {R1 R0 : Subalgebra k K} (o : OverPoint F Wd C R1 R0) {Ch : ToricChart k K}
variable (hadj : Wd.minus = C ∨ Wd.plus = C) (hd : _root_.Desingularization.LogRegularModels.Dominates R1 R0) (hCh : Ch.IsChartAt F Wd R0)
include hadj hd hCh

theorem exists_monomial_of_one_mem [Desingularization.PerfectBaseField k] (S : Set ℤ) (h1 : (1 : L) ∈ F.degreeIdeal Wd.charts S o.localAlgebra) :
    ∃ m ∈ Ch.exponentCone, Ch.weight m ∈ S ∧ -m ∈ Ch.invertedCone (o.invertedIndices Ch) ∧ _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (gradedMonomial F Ch m) := by
  classical
  have hR0R1 : R0 ≤ R1 := by
    obtain ⟨h, -⟩ := hd
    exact h
  have hspans : Ch.SpansWeightIdeals F Wd R0 := by
    obtain ⟨-, h, -⟩ := hCh
    exact h
  have hlocA := o.isLocalSubalgebra
  have hbase : o.localAlgebra ∈ Wd.base := mem_wall_of_mem_chamber hadj o.localAlgebra_mem_chamber
  have h0 : R0 ≤ F.degreeZero o.localAlgebra := by
    rw [o.contraction_localAlgebra]
    exact hR0R1
  have hW : o.localAlgebra ∈ _root_.Desingularization.LogRegularModels.spec o.wallChartAlgebra :=
    o.mem_spec_wallChartAlgebra hbase h0
  have hWle : o.wallChartAlgebra ≤ o.localAlgebra := le_of_mem_spec hW
  obtain ⟨-, -, -, -, hspan, -⟩ := Wd.cover
  have hsub : {f : L | ∃ A ∈ Wd.charts, o.localAlgebra ∈ _root_.Desingularization.LogRegularModels.spec A ∧ f ∈ A ∧
      ∃ n ∈ S, f ∈ F.homogeneousPart n} ⊆ (Submodule.span o.localAlgebra
        {f : L | f ∈ o.wallChartAlgebra ∧ ∃ n ∈ S, f ∈ F.homogeneousPart n} : Set L) := by
    rintro f ⟨A, hA, hRA, hfA, n, hn, hfn⟩
    have e := hspan A hA o.wallChartAlgebra o.wallChartAlgebra_mem_charts o.localAlgebra hRA hW n
    have hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn o.localAlgebra {f | f ∈ A ∧ f ∈ F.homogeneousPart n} :=
      Submodule.subset_span ⟨hfA, hfn⟩
    rw [e] at hf
    have hst : {f | f ∈ o.wallChartAlgebra ∧ f ∈ F.homogeneousPart n} ⊆
        {f : L | f ∈ o.wallChartAlgebra ∧ ∃ n ∈ S, f ∈ F.homogeneousPart n} := fun x hx => ⟨hx.1, n, hn, hx.2⟩
    exact Submodule.span_mono hst hf
  rw [GradedExtension.degreeIdeal] at h1
  have h1' := Submodule.span_le.mpr hsub h1
  obtain ⟨f, ⟨hfW, n, hn, hfn⟩, hfu⟩ := exists_isUnitIn_of_one_mem_span hlocA (by intro f hf; exact hWle hf.1) h1'
  obtain ⟨g, hg⟩ : ∃ g, f = F.embedding g * F.gradingElement ^ n := (F.mem_grading_iff n f).1 hfn
  have hgI : g ∈ weightIdeal F Wd.charts n R0 := by
    rw [weightIdeal]
    refine Submodule.subset_span ⟨o.wallChartAlgebra, o.wallChartAlgebra_mem_charts, o.wallBase_mem_spec, ?_⟩
    rw [← hg]
    exact Algebra.subset_adjoin (Set.mem_union_right _ hfW)
  rw [hspans n] at hgI
  rw [hg] at hfu
  obtain ⟨m, ⟨hmE, hmw⟩, hmu⟩ := Desingularization.WeakFactorization.ChamberCharts.exists_isUnitIn_gradedMonomial F Ch hlocA
    (fun r hr => o.embedding_mem (hR0R1 hr)) (X := {m | m ∈ Ch.exponentCone ∧ Ch.weight m = n})
    (fun m hm => o.gradedMonomial_mem_of_mem_cone hadj hd hCh hm.1) (fun m hm => hm.2) hgI hfu
  refine ⟨m, hmE, by rw [hmw]; exact hn, ?_, hmu⟩
  rw [ToricChart.invertedCone]
  intro j hj hjinv
  rw [ToricChart.exponentCone] at hmE
  show 0 ≤ -m j
  by_contra hpos
  push Not at hpos
  have hm1 : 1 ≤ m j := by linarith
  apply hjinv
  have hE1 : Pi.single j (1 : ℤ) ∈ Ch.exponentCone := by
    rw [ToricChart.exponentCone]
    intro i _
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_apply, hij]
  have hE2 : m - Pi.single j (1 : ℤ) ∈ Ch.exponentCone := by
    rw [ToricChart.exponentCone]
    intro i hi
    by_cases hij : i = j
    · subst hij; simp; linarith
    · simp [Pi.single_apply, hij]; exact hmE i hi
  have hprod : gradedMonomial F Ch m = gradedMonomial F Ch (Pi.single j 1) * gradedMonomial F Ch (m - Pi.single j 1) := by
    rw [← gradedMonomial_add]
    congr 1
    abel
  rw [hprod] at hmu
  have hu := isUnitIn_left_of_mul_aux (o.gradedMonomial_mem_of_mem_cone hadj hd hCh hE2) hmu
    (o.gradedMonomial_mem_of_mem_cone hadj hd hCh hE1)
  rw [OverPoint.invertedIndices]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hj, hu⟩

theorem exists_wall_exponent [Desingularization.PerfectBaseField k] (s : ℤ) (hs : s = 1 ∧ Wd.plus = C ∨ s = -1 ∧ Wd.minus = C) :
    ∃ κ, κ ∈ Ch.exponentCone ∧ -κ ∈ Ch.invertedCone (o.invertedIndices Ch) ∧ Ch.weight κ = s * Wd.weightBound := by
  have hC : o.localAlgebra ∈ C.base := o.localAlgebra_mem_chamber
  obtain ⟨hplus, hminus⟩ := Wd.weightBound_side
  have h1 : (1 : L) ∈ F.degreeIdeal Wd.charts {s * (Wd.weightBound : ℤ)} o.localAlgebra := by
    rcases hs with ⟨rfl, hpC⟩ | ⟨rfl, hmC⟩
    · have h := hplus o.localAlgebra (by rw [hpC]; exact hC)
      rw [GradedExtension.weightIdeal] at h
      rw [one_mul]
      exact h
    · have h := hminus o.localAlgebra (by rw [hmC]; exact hC)
      rw [GradedExtension.weightIdeal] at h
      rw [neg_one_mul]
      exact h
  obtain ⟨m, hmE, hmS, hmneg, -⟩ := exists_monomial_of_one_mem o hadj hd hCh _ h1
  exact ⟨m, hmE, hmneg, hmS⟩

theorem exists_index_on_side [Desingularization.PerfectBaseField k] (s : ℤ) (hs : s = 1 ∧ Wd.plus = C ∨ s = -1 ∧ Wd.minus = C) :
    ∃ j0 : Fin Ch.dim, ((j0 : ℕ) < Ch.numPolynomialCoords ∧ j0 ∈ o.invertedIndices Ch ∧ 0 < s * Ch.coordWeight j0) ∨ Ch.numPolynomialCoords ≤ (j0 : ℕ) := by
  classical
  obtain ⟨κ, hκE, hκneg, hκw⟩ := exists_wall_exponent o hadj hd hCh s hs
  by_cases hex : ∃ j0 : Fin Ch.dim, Ch.numPolynomialCoords ≤ (j0 : ℕ)
  · obtain ⟨j0, hj0⟩ := hex
    exact ⟨j0, Or.inr hj0⟩
  push Not at hex
  have hsum : Ch.weight κ = ∑ j, Ch.coordWeight j * κ j := by
    rw [ToricChart.weight, ToricChart.weightHom]
    rfl
  have hss : s * s = 1 := by
    rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hpos : 0 < ∑ j, s * Ch.coordWeight j * κ j := by
    have hb : (0 : ℤ) < Wd.weightBound := by exact_mod_cast Wd.weightBound_pos
    have e : ∑ j, s * Ch.coordWeight j * κ j = s * Ch.weight κ := by
      rw [hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e, hκw, ← mul_assoc, hss, one_mul]
    exact hb
  obtain ⟨j, -, hj⟩ : ∃ j ∈ (Finset.univ : Finset (Fin Ch.dim)), 0 < s * Ch.coordWeight j * κ j := by
    by_contra hcon
    push Not at hcon
    exact absurd (Finset.sum_nonpos hcon) (not_le.mpr hpos)
  rw [ToricChart.exponentCone] at hκE
  rw [ToricChart.invertedCone] at hκneg
  have hjP := hex j
  have hκj : 0 ≤ κ j := hκE j hjP
  refine ⟨j, Or.inl ⟨hjP, ?_, ?_⟩⟩
  · by_contra hjinv
    have h' : 0 ≤ (-κ) j := hκneg j hjP hjinv
    have : κ j = 0 := by simp at h'; omega
    rw [this, mul_zero] at hj
    exact lt_irrefl 0 hj
  · by_contra hle
    push Not at hle
    nlinarith

end OverPoint

end Desingularization.WeakFactorization.ChamberCharts
