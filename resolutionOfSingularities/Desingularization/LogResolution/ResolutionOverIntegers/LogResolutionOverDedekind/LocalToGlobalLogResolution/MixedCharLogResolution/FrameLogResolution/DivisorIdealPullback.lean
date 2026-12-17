import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MonomialExpansionMembership
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MonoidAdjoinDifferences
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ContractionSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartMonomialExpansionPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricChartPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem div_mem_of_mem_spanIn_singleton {R : Subalgebra k K} {x m : K} (hm : m ≠ 0) (h : x ∈ spanIn R {m}) : x / m ∈ R := by
  unfold spanIn at h
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at h
  obtain ⟨c, rfl⟩ := h
  rw [Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_right₀ _ hm]
  exact c.2

theorem spanIn_subset_radicalIn_singleton {R : Subalgebra k K} {X : Set K} {g : K} (hX : X ⊆ radicalIn R {g}) :
    spanIn R X ⊆ radicalIn R {g} := by
  intro x hx
  have hx' : x ∈ Submodule.span R X := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem z hz => exact hX hz
  | zero => exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.zero_mem_radicalIn
  | add z w _ _ hz hw => exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.add_mem_radicalIn hz hw
  | smul a z _ hz =>
    rw [Subalgebra.smul_def]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.mul_mem_radicalIn a.2 hz

theorem exists_pow_div_mem_of_mem_radicalIn {R : Subalgebra k K} {I : Set K} {m b : K} (hm0 : m ≠ 0) (hI : I ⊆ radicalIn R {m})
    (hb : b ∈ radicalIn R I) : ∃ n : ℕ, b ^ n / m ∈ R := by
  obtain ⟨-, n, hn⟩ := hb
  obtain ⟨-, n', hn'⟩ := spanIn_subset_radicalIn_singleton hI hn
  refine ⟨n * n', ?_⟩
  rw [pow_mul]
  exact div_mem_of_mem_spanIn_singleton hm0 hn'

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact R.mul_mem a.2 hx

theorem divisorIdeal_subset_of_le {Ds : Set (Subalgebra k K)} {R R' : Subalgebra k K} (h : R ≤ R') :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds R ⊆ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds R' :=
  fun _ hf => ⟨h hf.1, fun O hO hRO => hf.2 O hO (h.trans hRO)⟩

theorem boundaryIdealWithDivisors_subset_of_le {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {R R' : Subalgebra k K} (h : R ≤ R')
    (hπ : π R ⊆ π R') : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R ⊆ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R' := by
  intro x hx
  have hx' : x ∈ Submodule.span R {f | ∃ a ∈ π R, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R, f = a * b} := hx
  clear hx
  show x ∈ Submodule.span R' {f | ∃ a ∈ π R', ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R', f = a * b}
  induction hx' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    exact Submodule.subset_span ⟨a, hπ ha, b, divisorIdeal_subset_of_le h hb, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
  | smul a z _ hz =>
    have e : a • z = (⟨(a : K), h a.2⟩ : R') • z := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hz

theorem boundaryIdealWithDivisors_subset_of_subset {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {R : Subalgebra k K}
    (hπ : π R ⊆ R) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R ⊆ R :=
  spanIn_subset_of_subset (by rintro _ ⟨a, ha, b, hb, rfl⟩; exact R.mul_mem (hπ ha) hb.1)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem pullback_eq_spanIn_pullback_of_le (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {X V : PointSpace k K} {π₀ J : IdealSheaf k K}
    (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π₀) (hV : IsNormalVariety V) (hOv : LiesOver V X) (hJ : IsCoherentIdeal V J)
    {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ normalizedBlowup V J)
    (hle : R ≤ R') : pullback X π₀ R' = spanIn R' (pullback X π₀ R) := by
  obtain ⟨hloc, R₀, hR₀, hd, hle₀⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup hB hN hV hJ hR hR' hle
  have e1 : pullback X π₀ R' = spanIn R' (pullback X π₀ R₀) := by
    rw [← hI.pull_pull hX hV hOv hloc ⟨R₀, hR₀, hd⟩, hI.pull_at hV hR₀ hloc hd]
  have hidl : IsCoherentIdeal V (pullback X π₀) := (hI.pull_idl hX ⟨subset_rfl, fun _ h => hVar.pt hV h⟩ hOv hπ).1
  have e2 : pullback X π₀ R₀ = spanIn R₀ (pullback X π₀ R) := hI.gen hV hidl hR hR₀ hle₀
  rw [e1, e2, ToricResolution.SimplicialReduction.spanIn_spanIn_of_le hd.1]

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExpansion
