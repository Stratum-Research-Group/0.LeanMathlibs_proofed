import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DvrPointsOverDifference
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

theorem logSncOfDominatingSncModel_of_stalkGeneralizationCorrespondence (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hK : StalkGeneralizationCorrespondence.{u}) :
    LogSncOfDominatingSncModel.{u} p := by
  intro K _ _ _ S S' _ _ M M' ν Z m D _ hV' hdom _ _ hD hfin hdist hoff hsnc hpr
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have : IsLocallyNoetherian S' := Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels.LocallyNoetherianModel.isLocallyNoetherian M'
  have : CompactSpace S' := by
    have := M'.qc
    exact QuasiCompact.compactSpace_of_compactSpace M'.s
  have : IsNoetherian S' := {}
  have hcl : IsClosed (ν.base ⁻¹' (Z : Set S)) := Z.2.preimage ν.base.hom.continuous
  obtain ⟨q, e, heinj, he, hcov⟩ := DiscreteValuationPointsOffClosed.exists_maximalPoints_of_isClosed S' _ hcl
  let V : Fin q → Closeds S' := fun j => ⟨closure {e j}, isClosed_closure⟩
  refine ⟨q, V, fun j => isIrreducible_singleton.closure, ?_, fun w => ?_⟩
  · apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun j => closure_minimal (Set.singleton_subset_iff.2 (he j).1) hcl
    · intro x hx
      obtain ⟨j, hj⟩ := hcov x hx
      exact Set.mem_iUnion.2 ⟨j, specializes_iff_mem_closure.mp hj⟩
  obtain ⟨hreg, n, r, hrsp, hr, J, N, hN⟩ := DiscreteValuationPointsOffClosed.exists_regularParameterSystem_of_isSncAt M' _ w (hsnc w).1
  refine DiscreteValuationPointsOffClosed.isStrictNormalCrossingsFamilyAt_of_generalizationPrime hK _ w hreg n r hrsp
    (Fin.append (fun j η => η = e j) (fun i η => η ∈ DiscreteValuationPointsOffClosed.dvrPointsOverSdiff M' ν Z (D i))) ?_ ?_
  · intro i i' η
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> refine Fin.addCases (fun j' => ?_) (fun j' => ?_) i' <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro h1 h2
    · rw [heinj (h1.symm.trans h2)]
    · exact absurd (he j).1 (h1 ▸ h2.2.1)
    · exact absurd (he j').1 (h2 ▸ h1.2.1)
    · rw [hdist j j' _ (DiscreteValuationPointsOffClosed.point_mem_dvrLocalRingsOffClosed_of_mem_dvrPointsOverSdiff M M' ν Z D hdom hoff j η h1) (DiscreteValuationPointsOffClosed.point_mem_dvrLocalRingsOffClosed_of_mem_dvrPointsOverSdiff M M' ν Z D hdom hoff j' η h2)]
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left, Fin.append_right] <;> intro hw
    · have h : e j ⤳ w := specializes_iff_mem_closure.mpr hw
      exact ⟨e j, h, rfl, hK.2.1 S' (V j) (e j) w isGenericPoint_closure h,
        DiscreteValuationPointsOffClosed.exists_generalizationPrime_eq_span_of_isPrincipalAt hK hB M M' ν Z D hV' hdom hoff w r hr J N hN (hpr w) (e j) h (he j).1 (he j).2⟩
    · obtain ⟨η, h, hη, hid⟩ := DiscreteValuationPointsOffClosed.exists_stalkIdeal_strictTransforms_eq_generalizationPrime hK hB M M' ν Z D hV' hdom hoff hD j (hfin j) w ((hsnc w).2 j) hw
      exact ⟨η, h, hη, hid, DiscreteValuationPointsOffClosed.exists_generalizationPrime_eq_span_of_mem_dvrPointsOverSdiff hK hB M M' ν Z D hV' hdom hoff w r hr J N hN j η h hη⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization
