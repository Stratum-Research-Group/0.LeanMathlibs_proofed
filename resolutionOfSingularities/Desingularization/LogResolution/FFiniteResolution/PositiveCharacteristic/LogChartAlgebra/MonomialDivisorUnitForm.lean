import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonomialIdealViaTaylorMap
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace NonunitsSubmodule
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_submodule_coe_eq_nonunits {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) :
    ∃ P : Submodule R K, (P : Set K) = nonUnitsIn R :=
  ⟨Submodule.span R _, C.maxl.symm⟩

theorem isUnit_one (R : Subalgebra k K) : IsUnitIn R (1 : K) :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem exists_mem_isUnit_div_of_mem_spanIn {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {m : K} (hm : m ≠ 0) {S : Set K}
    (hS : S ⊆ spanIn R {m}) (hmS : m ∈ spanIn R S) : ∃ s ∈ S, IsUnitIn R (m / s) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  obtain ⟨P, hP⟩ := exists_submodule_coe_eq_nonunits C
  let N : Submodule R K := P.map (LinearMap.mulLeft R m)
  have hSN : S ⊆ (N : Set K) := by
    intro s hs
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hS hs)
    rw [Subalgebra.smul_def, smul_eq_mul] at ht
    have htR : (t : K) ∈ R := t.2
    by_cases hu : IsUnitIn R (t : K)
    · exfalso
      apply hno s hs
      have ht0 : (t : K) ≠ 0 := hu.2.1
      have : m / s = (t : K)⁻¹ := by rw [← ht]; field_simp
      rw [this]
      exact ⟨hu.2.2, inv_ne_zero ht0, by rw [inv_inv]; exact htR⟩
    · have htP : (t : K) ∈ (P : Set K) := by rw [hP]; exact ⟨htR, hu⟩
      exact ⟨t, htP, by simp [LinearMap.mulLeft_apply, ← ht, mul_comm]⟩
  have hmN : m ∈ N := by
    have hle : Submodule.span R S ≤ N := Submodule.span_le.2 hSN
    exact hle hmS
  obtain ⟨t, htP, htm⟩ := hmN
  simp only [LinearMap.mulLeft_apply] at htm
  have ht1 : t = 1 := by
    have h' : m * t = m * 1 := by rw [mul_one]; exact htm
    exact mul_left_cancel₀ hm h'
  have h1 : (1 : K) ∈ nonUnitsIn R := by rw [← hP, ← ht1]; exact htP
  exact h1.2 (isUnit_one R)

end NonunitsSubmodule
open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.NonunitsSubmodule

theorem monomialDivisorEqUnitMulMonomial (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hTP : TaylorMapExistsUniqueAtPoint k)
    (hTaylorMapPreservesMonomialDivisors : TaylorMapPreservesMonomialDivisors k) (hML : TaylorStableIdealMonomial k) (hMonomialsMemMono : MonomialsMemMono k) (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) : MonomialDivisorEqUnitMulMonomial k := by
  intro K _ _ π R hpt C m hm
  obtain ⟨τ, h0, hτ, -⟩ := (hTP K π R hpt C).1 1
  have hR := MonomialCoefficients.hasCoeffsIn_of_isLogTaylorTranslation hTP hpt C τ h0 hτ
  have hcm := MonomialCoefficients.hasCoeffsIn_spanIn_of_mem_monomials hSA hTaylorMapPreservesMonomialDivisors hpt C τ h0 hτ hR hm
  have hI : ∀ f ∈ spanIn R {m}, HasCoeffsIn (spanIn R {m}) (τ f) :=
    MonomialCoefficients.hasCoeffsIn_spanIn_of_mem_spanIn hSA τ hR (T := {m}) (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hcm)
  have hSpanSubsetRing : spanIn R {m} ⊆ R := fun f hf => MonomialPrincipalIdeals.mem_of_mem_spanIn (Set.singleton_subset_iff.2 hm.1) hf
  have hgen := hML K π R hpt C τ (spanIn R {m}) h0 hτ hSpanSubsetRing (MonomialPrincipalIdeals.spanIn_spanIn R {m}) hI
  have hmS : m ∈ spanIn R (spanIn R {m} ∩ {x | ∃ a ∈ C.Q, x = laurentMonomial C.e a}) := by
    rw [← hgen]; exact MonomialPrincipalIdeals.mem_spanIn_singleton_self R m
  obtain ⟨s, ⟨-, a, ha, rfl⟩, hu⟩ := exists_mem_isUnit_div_of_mem_spanIn C hm.2.1 Set.inter_subset_left hmS
  exact ⟨a, ha, hu⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
