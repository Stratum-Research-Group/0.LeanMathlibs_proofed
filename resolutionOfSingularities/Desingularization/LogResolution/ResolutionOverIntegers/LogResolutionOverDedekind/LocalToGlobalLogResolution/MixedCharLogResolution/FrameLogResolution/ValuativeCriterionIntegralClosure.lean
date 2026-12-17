import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ValuativeIntegralClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem spanIn_subset_spanIn {R O : Subalgebra k K} (h : R ≤ O) {X Y : Set K} (hX : ∀ x ∈ X, x ∈ spanIn O Y) :
    spanIn R X ⊆ spanIn O Y := by
  intro z hz
  unfold spanIn at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hX x hx
  | zero => exact (Submodule.span O Y).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span O Y).add_mem hx hy
  | smul r x _ hx =>
    have e : (r • x : K) = (⟨(r : K), h r.2⟩ : O) • x := rfl
    rw [e]
    exact (Submodule.span O Y).smul_mem _ hx

theorem spanIn_spanIn_of_le {R O : Subalgebra k K} (h : R ≤ O) (S : Set K) : spanIn O (spanIn R S) = spanIn O S := by
  apply Set.Subset.antisymm
  · exact spanIn_subset_spanIn le_rfl (fun x hx => spanIn_subset_spanIn h (fun y hy => Submodule.subset_span hy) hx)
  · exact spanIn_subset_spanIn le_rfl (fun x hx => Submodule.subset_span (Submodule.subset_span hx))

theorem mem_integralClosure_of_forall_dominates (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) [FaithfulSMul k K]
    (V : PointSpace k K) (J I : IdealSheaf k K) (hVv : IsNormalVariety V) (hJ : IsCoherentIdeal V J) (R : Subalgebra k K) (hR : R ∈ V) (f : K)
    (hf : ∀ R₁ ∈ normalizedBlowup V J, Dominates R₁ R → f ∈ pullback V I R₁) : f ∈ idealIntegralClosure R (I R) := by
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  have hRloc : IsLocalSubalgebra R := (hB.spec_iff.mp hRA).1
  refine (hI.val_dom hRloc).2 ?_
  intro O hO hOR
  have hOloc : IsLocalSubalgebra O := AwayLocalization.isLocalSubalgebra_of_isValuationSubalgebra hO
  obtain ⟨S, hSf, -, ⟨s, hsS, -⟩, hJS⟩ := hJ A hA hAV
  obtain ⟨g, -, hg⟩ := AwayLocalization.exists_spanIn_eq_singleton_of_isValuationSubalgebra hO S hSf ⟨s, hsS⟩
  have hprinc : ∃ g, spanIn O (J R) = spanIn O {g} := ⟨g, by rw [hJS R hRA, spanIn_spanIn_of_le hOR.1, hg]⟩
  obtain ⟨R₁, hR₁, hOR₁⟩ := hN.up hVv hJ hR hOloc (AwayLocalization.isNormal_of_isValuationSubalgebra hO) hOR hprinc
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hR₁R₀⟩ := id hR₁
  have h0 : R₀ = R := hV.dom_eq hVv hR₀ hR hOloc (dominates_trans hOR₁ hR₁R₀) hOR
  rw [h0] at hR₁R₀
  have hf1 := hf R₁ hR₁ hR₁R₀
  unfold pullback at hf1
  refine spanIn_subset_spanIn hOR₁.1 ?_ hf1
  rintro x ⟨R'', hR'', hdom, hx⟩
  have h1 : R'' = R := hV.dom_eq hVv hR'' hR hOloc (dominates_trans hOR₁ hdom) hOR
  rw [h1] at hx
  exact Submodule.subset_span hx

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ValuativeIntegralClosure

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ValuativeIntegralClosure
universe u

theorem valuativeCriterionIntegralClosure (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : IntegralClosureValuativeCriterion.{u} p := by
  intro K _ _ _ V J I hVv hJ _ R hR f _ hf
  exact mem_integralClosure_of_forall_dominates (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p)
    (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.integralClosureProperties p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p) V J I hVv hJ R hR f hf

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
