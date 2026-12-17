import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def truncLe {σ : Type} (n : ℕ) (F : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun d => if d.degree ≤ n then coeff d F else 0

theorem coeff_truncLe {σ : Type} (n : ℕ) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (truncLe n F) = if d.degree ≤ n then coeff d F else 0 := by
  rw [coeff_apply]; rfl

theorem coeff_subst_eq_coeff_subst_truncLe {σ σ' : Type} [Finite σ] (c : σ → MvPowerSeries σ' K)
    (hc : ∀ i, constantCoeff (c i) = 0) (n : ℕ) (F : MvPowerSeries σ K) (d : σ' →₀ ℕ)
    (hd : d.degree ≤ n) : coeff d (subst c F) = coeff d (subst c (truncLe n F)) := by
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero hc
  have hF : F = truncLe n F + (F - truncLe n F) := by ring
  have hhi : ((n : ℕ∞) + 1) ≤ (F - truncLe n F).order := by
    apply le_order
    intro e he
    rw [map_sub, coeff_truncLe]
    have : e.degree ≤ n := by
      have h1 : e.degree < n + 1 := by exact_mod_cast he
      exact Nat.lt_succ_iff.mp h1
    simp [this]
  have hio : (1 : ℕ∞) ≤ ⨅ i, (c i).order := by
    refine le_iInf fun i => ?_
    exact (one_le_order_iff_constCoeff_eq_zero).mpr (hc i)
  have hsub : ((n : ℕ∞) + 1) ≤ (subst c (F - truncLe n F)).order := by
    refine le_trans ?_ (le_order_subst ha _)
    calc ((n : ℕ∞) + 1) ≤ (F - truncLe n F).order := hhi
      _ = 1 * (F - truncLe n F).order := (one_mul _).symm
      _ ≤ (⨅ i, (c i).order) * (F - truncLe n F).order := by gcongr
  have hz : coeff d (subst c (F - truncLe n F)) = 0 := by
    apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ hsub
    have : (d.degree : ℕ∞) ≤ n := by exact_mod_cast hd
    exact lt_of_le_of_lt this (by exact_mod_cast Nat.lt_succ_self n)
  conv_lhs => rw [hF, subst_add ha, map_add, hz, add_zero]

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder
