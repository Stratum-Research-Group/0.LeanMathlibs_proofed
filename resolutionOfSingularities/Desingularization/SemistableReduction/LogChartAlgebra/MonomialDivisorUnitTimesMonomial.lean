import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialIdealBoundsTaylor
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace NonUnitSubmodule
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_submodule_coe_eq_nonUnits {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) :
    ∃ P : Submodule R K, (P : Set K) = Desingularization.LogRegularModels.nonUnits R :=
  ⟨Submodule.span R _, C.maxl.symm⟩

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R (1 : K) :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem exists_isUnitIn_div_of_mem_spanIn {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) {m : K} (hm : m ≠ 0) {S : Set K}
    (hS : S ⊆ Desingularization.LogRegularModels.spanIn R {m}) (hmS : m ∈ Desingularization.LogRegularModels.spanIn R S) : ∃ s ∈ S, Desingularization.LogRegularModels.IsUnitIn R (m / s) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  obtain ⟨P, hP⟩ := exists_submodule_coe_eq_nonUnits C
  let N : Submodule R K := P.map (LinearMap.mulLeft R m)
  have hSN : S ⊆ (N : Set K) := by
    intro s hs
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hS hs)
    rw [Subalgebra.smul_def, smul_eq_mul] at ht
    have htR : (t : K) ∈ R := t.2
    by_cases hu : Desingularization.LogRegularModels.IsUnitIn R (t : K)
    · exfalso
      apply hno s hs
      have ht0 : (t : K) ≠ 0 := hu.2.1
      have : m / s = (t : K)⁻¹ := by rw [← ht]; field_simp
      rw [this]
      exact ⟨hu.2.2, inv_ne_zero ht0, by rw [inv_inv]; exact htR⟩
    · have htP : (t : K) ∈ (P : Set K) := by rw [hP]; exact ⟨htR, hu⟩
      exact ⟨t, htP, by simp [LinearMap.mulLeft_apply, ← ht, mul_comm]⟩
  have hmN : m ∈ N := by
    have : Submodule.span R S ≤ N := Submodule.span_le.2 hSN
    exact this hmS
  obtain ⟨t, htP, htm⟩ := hmN
  simp only [LinearMap.mulLeft_apply] at htm
  have ht1 : t = 1 := by
    have : m * t = m * 1 := by rw [mul_one]; exact htm
    exact mul_left_cancel₀ hm this
  have h1 : (1 : K) ∈ Desingularization.LogRegularModels.nonUnits R := by rw [← hP, ← ht1]; exact htP
  exact h1.2 (isUnitIn_one R)

end NonUnitSubmodule
open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NonUnitSubmodule

theorem monomialDivisorUnitTimesMonomial (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hTP : ExistsUniqueTaylorMapAtPoint k)
    (hTaylorPreservesMonomialDivisor : TaylorPreservesMonomialDivisor k) (hML : TaylorStableIdealMonomial k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) : MonomialDivisorUnitTimesMonomial k := by
  intro K _ _ π R hpt C m hm
  obtain ⟨τ, h0, hτ, -⟩ := (hTP K π R hpt C).1 1
  have hR := UnitsWithCoeffs.hasCoeffsIn_taylor_of_mem hTP hpt C τ h0 hτ
  have hcm := UnitsWithCoeffs.hasCoeffsIn_spanIn_taylor_of_mem_mono hSA hTaylorPreservesMonomialDivisor hpt C τ h0 hτ hR hm
  have hI : ∀ f ∈ Desingularization.LogRegularModels.spanIn R {m}, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {m}) (τ f) :=
    UnitsWithCoeffs.hasCoeffsIn_spanIn_of_mem_spanIn hSA τ hR (T := {m}) (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hcm)
  have hSpanSubsetRing : Desingularization.LogRegularModels.spanIn R {m} ⊆ R := fun f hf => MonomialSpanIdeals.mem_of_mem_spanIn (Set.singleton_subset_iff.2 hm.1) hf
  have hgen := hML K π R hpt C τ (Desingularization.LogRegularModels.spanIn R {m}) h0 hτ hSpanSubsetRing (MonomialSpanIdeals.spanIn_idem R {m}) hI
  have hmS : m ∈ Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R {m} ∩ {x | ∃ a ∈ C.Q, x = laurentMonomial C.e a}) := by
    rw [← hgen]; exact MonomialSpanIdeals.mem_spanIn_singleton_self R m
  obtain ⟨s, ⟨-, a, ha, rfl⟩, hu⟩ := exists_isUnitIn_div_of_mem_spanIn C hm.2.1 Set.inter_subset_left hmS
  exact ⟨a, ha, hu⟩

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
