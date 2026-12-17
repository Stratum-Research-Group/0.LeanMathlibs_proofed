import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricAdicChartNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def MonomialNotNonUnitAtOtherFacets : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)
    {r₁ b : ℕ} (Q : AddSubmonoid (Fin (r₁ + b) → ℤ)) (Q₁ : AddSubmonoid (Fin r₁ → ℤ)) (e : Fin (r₁ + b) → Kˣ)
    (α₁ β₁ : Fin r₁ → ℤ),
  IsProdNatOrthant Q Q₁ → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e (Fin.append α₁ 0) (Fin.append β₁ 1) →
  (∃ R ∈ spec A, Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R A Q e ∧ unitMonomial e (Fin.append α₁ 0) ∈ nonUnitsIn R) →
  ∀ O ∈ spec A, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O → IsUnitIn O (unitMonomial e (Fin.append α₁ 0)) →
    (∏ j : Fin b, ((e (Fin.natAdd r₁ j) : Kˣ) : K)) ∈ nonUnitsIn O →
    unitMonomial (fun i => e (Fin.castAdd b i)) β₁ ∉ nonUnitsIn O

theorem chartRestrictsToSubBoundaryOfCentredNonunit_of_monomialNotNonUnitAtOtherFacets (h : MonomialNotNonUnitAtOtherFacets.{u} p) : ChartRestrictsToSubBoundaryOfCentredNonunit.{u} p := by
  intro K _ _ _ π m D S A r₁ b Q Q₁ e α₁ β₁ hQ T hB hR hcomp hspec hdisj hrest
  have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.isNoetherianRing p
  have : IsNoetherianRing A := isNoetherianRing_of_toricAdicChart T
  refine ⟨nonempty_toricAdicChart_of_isProdNatOrthant p A e α₁ β₁ hQ T, ?_⟩
  have hea := unitMonomial_append_zero e α₁
  have huw := unitMonomial_append_one e β₁
  have hβ0 : Fin.append β₁ (0 : Fin b → ℤ) ∈ Q := by
    rw [hQ]; refine ⟨?_, fun j => by simp⟩
    convert ((hQ _).1 T.βint.1).1 using 1; funext i; simp
  have hu : unitMonomial (fun i => e (Fin.castAdd b i)) β₁ ∈ A := by
    rw [← unitMonomial_append_zero]; exact unitMonomial_mem_of_toricAdicChart T hβ0
  have hw1 : Fin.append (0 : Fin r₁ → ℤ) (1 : Fin b → ℤ) ∈ Q := by
    rw [hQ]; refine ⟨by simp only [Fin.append_left]; exact Q₁.zero_mem, fun j => by simp⟩
  have hw : ∏ j : Fin b, ((e (Fin.natAdd r₁ j) : Kˣ) : K) ∈ A := by
    rw [← unitMonomial_zero_append_one]; exact unitMonomial_mem_of_toricAdicChart T hw1
  have hea' : unitMonomial e (Fin.append α₁ 0) ∈ A := unitMonomial_mem_of_toricAdicChart T T.αmem
  have hw0 : ∏ j : Fin b, ((e (Fin.natAdd r₁ j) : Kˣ) : K) ≠ 0 := by
    rw [← unitMonomial_zero_append_one]; exact unitMonomial_ne_zero _ _
  have hdiv : ∃ N : ℕ, unitMonomial (fun i => e (Fin.castAdd b i)) β₁ ^ N / unitMonomial e (Fin.append α₁ 0) ∈ A := by
    obtain ⟨n, hn⟩ := T.βint.2 _ T.αmem
    have h1 : n • β₁ - α₁ ∈ Q₁ := by convert ((hQ _).1 hn).1 using 1; funext i; simp
    have h2 : Fin.append (n • β₁ - α₁) (0 : Fin b → ℤ) ∈ Q := by
      rw [hQ]; refine ⟨?_, fun j => by simp⟩
      convert h1 using 1; funext i; simp
    refine ⟨n, ?_⟩
    have h3 := unitMonomial_mem_of_toricAdicChart T h2
    rw [unitMonomial_append_zero] at h3
    have h4 : unitMonomial (fun i => e (Fin.castAdd b i)) (n • β₁ - α₁) * unitMonomial (fun i => e (Fin.castAdd b i)) α₁ =
        unitMonomial (fun i => e (Fin.castAdd b i)) β₁ ^ n := by
      rw [← unitMonomial_add, sub_add_cancel, unitMonomial_nsmul]
    rw [hea, ← h4, mul_div_cancel_right₀ _ (unitMonomial_ne_zero _ _)]
    exact h3
  have hOF : ∀ j, j ∉ S → ∀ O ∈ D j, O ∈ spec A → unitMonomial (fun i => e (Fin.castAdd b i)) β₁ ∉ nonUnitsIn O := by
    intro j hj O hO hOs
    have hdvr := (hcomp j O hO).1
    have hAO := le_of_mem_spec hOs
    refine h K A Q Q₁ e α₁ β₁ hQ T hR O hOs hdvr ?_ ?_
    · have h1 := (hcomp j O hO).2
      rw [(hB O hOs).1] at h1
      obtain ⟨c, hc, hce⟩ := mem_spanIn_singleton_iff.1 h1
      refine ⟨hAO hea', unitMonomial_ne_zero _ _, ?_⟩
      rw [← eq_inv_of_mul_eq_one_left hce.symm]; exact hc
    · have h1 : ∏ j : Fin b, ((e (Fin.natAdd r₁ j) : Kˣ) : K) ∈ radicalIn O {∏ j : Fin b, ((e (Fin.natAdd r₁ j) : Kˣ) : K)} :=
        ⟨hAO hw, 1, by rw [pow_one]; exact Submodule.subset_span (Set.mem_singleton _)⟩
      rw [← hrest O hOs] at h1
      obtain ⟨_, n, hn⟩ := h1
      exact mem_nonUnitsIn_of_pow_mem (hAO hw)
        (spanIn_subset_nonUnitsIn (mem_or_inv_mem_of_isDVRSubalgebra hdvr) (by intro x hx; exact hx.2 O (mem_biUnion_compl_iff.2 ⟨j, hj, hO⟩) le_rfl) hn)
  have hB' : ∀ R' ∈ spec A, π R' = spanIn R' {unitMonomial e (Fin.append α₁ 0)} ∧
      radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R') = radicalIn R' {(unitMonomial (fun i => e (Fin.castAdd b i)) β₁ *
        ∏ j : Fin b, ((e (Fin.natAdd r₁ j) : Kˣ) : K))} :=
    fun R' hR' => ⟨(hB R' hR').1, by rw [(hB R' hR').2, huw]⟩
  intro R' hR'
  exact ⟨by rw [← hea]; exact (hB R' hR').1,
    radicalIn_boundaryIdealWithDivisors_restrictDivisors_eq hu hw hea' hw0 (unitMonomial_ne_zero _ _) hdiv hB' hcomp hspec hdisj hrest hOF R' hR'⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
