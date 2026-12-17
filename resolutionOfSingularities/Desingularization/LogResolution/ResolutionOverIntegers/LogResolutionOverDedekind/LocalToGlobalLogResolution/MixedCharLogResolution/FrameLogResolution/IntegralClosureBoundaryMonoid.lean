import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IntegralClosureMonomialIdealOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartMonomialExpansionPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FacetFunctional
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialIntegralClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn; rw [Submodule.span_eq]

theorem radicalIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : radicalIn R S ⊆ radicalIn R T := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hf, n, Submodule.span_mono h hn⟩

theorem spanIn_subset_spanIn_of_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := by
  intro x hx
  have : Submodule.span R S ≤ Submodule.span R T := Submodule.span_le.2 h
  exact this hx

theorem mem_spanIn_one {R : Subalgebra k K} {f : K} (hf : f ∈ R) : f ∈ spanIn R {(1 : K)} := by
  have : (⟨f, hf⟩ : R) • (1 : K) = f := by
    show (f : K) * 1 = f; ring
  rw [← this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem mul_mem_of_spanIn_eq {R : Subalgebra k K} {I : Set K} (hI : spanIn R I = I) {r x : K} (hr : r ∈ R) (hx : x ∈ I) :
    r * x ∈ I := by
  rw [← hI]
  have : (⟨r, hr⟩ : R) • x = r * x := rfl
  rw [← this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

theorem boundaryIdealWithDivisors_subset {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {R : Subalgebra k K} (hπ : π R ⊆ R) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R ⊆ R := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul
  apply IntegralClosureExponents.spanIn_subset_of_subset
  rintro f ⟨a, ha, b, hb, rfl⟩
  exact R.mul_mem (hπ ha) hb.1

theorem exists_pow_div_mem_of_radicalIn_eq {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {R : Subalgebra k K} {x g : K}
    (hx0 : x ≠ 0) (hxm : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R ⊆ radicalIn R {x}) (hg : g ∈ R)
    (hrad : radicalIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R) = radicalIn R {g}) : ∃ n : ℕ, g ^ n / x ∈ R := by
  have h1 : g ∈ radicalIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R) := by rw [hrad]; exact ToricLogChart.LogChartCombinatorics.mem_radicalIn_self hg rfl
  have h2 : radicalIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R) ⊆ radicalIn R {x} := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul
    apply ToricLogChart.LogChartCombinatorics.radicalIn_spanIn_subset
    intro f hf
    apply hxm
    unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul
    exact Submodule.subset_span hf
  obtain ⟨-, n, hn⟩ := h2 h1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  refine ⟨n, ?_⟩
  rw [← ha]
  show (a : K) * x / x ∈ R
  rw [mul_div_assoc, div_self hx0, mul_one]; exact a.2

theorem mem_radicalIn_singleton_trans {R : Subalgebra k K} {f h g : K} (hf : f ∈ radicalIn R {h}) (hh : h ∈ radicalIn R {g}) : f ∈ radicalIn R {g} := by
  have : radicalIn R (spanIn R {h}) ⊆ radicalIn R {g} := ToricLogChart.LogChartCombinatorics.radicalIn_spanIn_subset (by
    rintro y rfl; exact hh)
  exact this (radicalIn_mono (Submodule.subset_span) hf)

theorem idealIntegralClosure_eq_spanIn_inter_boundaryMonoid (hI : IntegralClosureProperties k) {π : IdealSheaf k K} {R : Subalgebra k K} {I T : Set K}
    (hT : idealIntegralClosure R I = spanIn R T) (hTi : T ⊆ idealIntegralClosure R I) (hTm : T ⊆ boundaryMonoid π R) :
    idealIntegralClosure R I = spanIn R (idealIntegralClosure R I ∩ boundaryMonoid π R) := by
  apply Set.Subset.antisymm
  · intro x hx; rw [hT] at hx
    exact spanIn_subset_spanIn_of_subset (fun y hy => Submodule.subset_span (show y ∈ idealIntegralClosure R I ∩ boundaryMonoid π R from ⟨hTi hy, hTm hy⟩)) hx
  · intro x hx
    rw [← hI.span.1]
    exact Submodule.span_mono Set.inter_subset_left hx

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialIntegralClosure
