import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationAtUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.NormalVarietyBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DominatesUnitSpan

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_of_one_mem_spanIn_singleton {R : Subalgebra k K} {g : K} (hgR : g ∈ R) (hg : g ≠ 0)
    (h : (1 : K) ∈ spanIn R {g}) : IsUnitIn R g := by
  have h' : (1 : K) ∈ Submodule.span R ({g} : Set K) := h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h'
  rw [Subalgebra.smul_def, smul_eq_mul] at ha
  have hinv : g⁻¹ = (a : K) := (eq_inv_of_mul_eq_one_left ha).symm
  exact ⟨hgR, hg, hinv ▸ a.2⟩

theorem dominates_trans {O R₁ R : Subalgebra k K} (h1 : Dominates O R₁) (h2 : Dominates R₁ R) :
    Dominates O R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem spanIn_spanIn_singleton {R R₁ : Subalgebra k K} (hle : R ≤ R₁) (g : K) :
    spanIn R₁ (spanIn R {g}) = spanIn R₁ {g} := by
  apply le_antisymm
  · show (Submodule.span R₁ (spanIn R {g}) : Set K) ⊆ (Submodule.span R₁ ({g} : Set K) : Set K)
    apply Submodule.span_le.2
    intro x hx
    have hx' : x ∈ Submodule.span R ({g} : Set K) := hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx'
    rw [Subalgebra.smul_def, smul_eq_mul]
    have hmem := Submodule.smul_mem (Submodule.span R₁ ({g} : Set K)) (⟨(a : K), hle a.2⟩ : R₁)
      (Submodule.subset_span (Set.mem_singleton g))
    rw [Subalgebra.smul_def, smul_eq_mul] at hmem
    exact hmem
  · show (Submodule.span R₁ ({g} : Set K) : Set K) ⊆ (Submodule.span R₁ (spanIn R {g}) : Set K)
    apply Submodule.span_mono
    rintro x rfl
    exact Submodule.subset_span (Set.mem_singleton x)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DominatesUnitSpan

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem nonSncLiesOverZ : NonSncLiesOverZ.{u} p := by
  intro K _ _ _ F nD D V hV R hR hns h1
  obtain ⟨-, hcase⟩ := (hV.2.2.2.2 R hR).1
  rcases hcase with ⟨-, hs⟩ | ⟨A, r, Q, e, α, β, -, hRA, -, hB, hNU⟩
  · exact hns hs.1
  · have hπ := (hB R hRA).1
    rw [hπ] at h1
    exact hNU.2 (DominatesUnitSpan.isUnitIn_of_one_mem_spanIn_singleton hNU.1 (Units.ne_zero _) h1)

theorem pullbackPrincipalAtPoint : PullbackPrincipalAtPoint.{u} p := by
  intro K _ _ W J hW R hRW R₁ hpt hdom ⟨g, hg⟩ _
  obtain ⟨A, -, P, hP, rfl⟩ := hpt
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitMonomial.isLocalRing_localizationAt hP
  obtain ⟨O, hO, hOd⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.BaseDomination.exists_valuationSubalgebra_dominates (localizationAt A P)
  have hset : {f | ∃ R' ∈ W, Dominates (localizationAt A P) R' ∧ f ∈ J R'} = J R := by
    ext f
    constructor
    · rintro ⟨R', hR'W, hd', hf⟩
      have hEq : R' = R := hW.2 R' hR'W R hRW O hO (DominatesUnitSpan.dominates_trans hOd hd')
        (DominatesUnitSpan.dominates_trans hOd hdom)
      exact hEq ▸ hf
    · intro hf
      exact ⟨R, hRW, hdom, hf⟩
  refine ⟨g, ?_⟩
  show spanIn (localizationAt A P) {f | ∃ R' ∈ W, Dominates (localizationAt A P) R' ∧ f ∈ J R'} = _
  rw [hset, hg]
  exact DominatesUnitSpan.spanIn_spanIn_singleton hdom.1 g

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
