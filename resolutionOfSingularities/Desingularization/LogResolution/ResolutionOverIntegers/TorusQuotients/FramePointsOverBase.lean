import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryComponentValuation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointLocalization
universe u

theorem idealNormPosOfMonomialGenerated_of_idealSheafProperties (k : Type u) [CommRing k] (hI : IdealSheafProperties k) : IdealNormPosOfMonomialGenerated k := by
  intro K _ _ _ j F J hJ hmon w hw
  obtain ⟨hwX, h1, R, hR, cR⟩ := hw
  obtain ⟨m, ⟨hmR, -, hπm⟩, hJm⟩ := hmon R hR
  obtain ⟨⟨g, hg, he⟩, -⟩ := ValuativePointProperties.exists_idealNorm_eq_toFun_and_le F.var hR cR (Set.finite_singleton m) (Set.singleton_nonempty m)
    (Set.singleton_subset_iff.2 hmR) hJm
  rw [Set.mem_singleton_iff.1 hg] at he
  rw [he]
  have hmw : m ∈ w.R := cR.1 hmR
  refine lt_of_le_of_ne (w.nonneg m) (fun h0 => ?_)
  have hmN : m ∈ nonUnitsIn w.R := ⟨hmw, (w.supp m hmw).1 h0.symm⟩
  have hπN : F.π R ⊆ nonUnitsIn w.R := by
    intro g hg
    obtain ⟨hgR, n, hn⟩ := hπm hg
    have hn' : g ^ n ∈ Submodule.span R {m} := hn
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn'
    have hrad : g ∈ radicalIn w.R {m} := by
      refine ⟨cR.1 hgR, n, ?_⟩
      show g ^ n ∈ Submodule.span w.R {m}
      rw [← ha]
      have : (a • m : K) = (⟨(a : K), cR.1 a.2⟩ : w.R) • m := rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact LocalToricChart.radicalIn_singleton_subset_nonUnitsIn hmN hrad
  rw [hI.gen F.var F.idl hR hwX cR.1] at h1
  have h1' : (1 : K) ∈ spanIn w.R (nonUnitsIn w.R) := Submodule.span_mono hπN h1
  rw [NormalAffineChart.spanIn_nonUnitsIn_eq (isLocalSubalgebra_point w)] at h1'
  exact h1'.2 ⟨w.R.one_mem, one_ne_zero, by rw [inv_one]; exact w.R.one_mem⟩

theorem framePointsLieOverBase_of_chartAxioms (k : Type u) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) : FramePointsLieOverBase k := by
  intro K K' _ _ _ _ _ _ _ F₀ l X' R' hR'
  have : FaithfulSMul k K' := faithfulSMul_of_faithfulSMul (K := K)
  obtain ⟨I, -, -, -, hop⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R₁, hR₁, j, -, -, A', -, hspec, hdom⟩ := hop.1 hR'
  obtain ⟨A, -, hAX, hR₁s⟩ := hR₁
  have hloc₁ : IsLocalSubalgebra R₁ := (hB.spec_iff.1 hR₁s).1
  have hle : A ≤ comapBase R₁ := by
    refine (ToricExtensionNormalizedBlowup.mapToExtensionField_le_iff).1 (le_trans (fun x hx => Algebra.subset_adjoin (Or.inl hx)) (CubeExtension.le_of_mem_spec hR₁s))
  obtain ⟨R, ⟨hRs, hdR⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase hloc₁) hle
  exact ⟨(hB.spec_iff.1 hspec).1, R, hAX hRs, dominates_trans (CubeVariety.dominates_comapBase hdom) hdR⟩

theorem cubeComapBaseMemOfBoundaryUnit_of_toricExtensionIsVariety (k : Type u) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hX : ToricExtensionIsVariety k) :
    CubeComapBaseMemOfBoundaryUnit k := by
  intro K _ _ _ j F c₀ hc K' _ _ _ _ μ htr hadj R' hR' h1
  exact (ToricExtensionTube.comapBase_mem_of_one_mem_pullToExtension hB hV hX F hc htr hadj hR' h1).1

theorem radiusTorsorPointsLieOver_of_restrictMemSpecOfMemChart (k : Type u) [CommRing k] (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hnf : NormalizationFinite k) (htr : RadiusTorsorRestrictMemSpecOfMemChart k) :
    RadiusTorsorPointsLieOver k := by
  intro K _ _ _ j F W V' N D r hMod hOpen hNe hInv hr hNI hDI hNinv hDinv hND hMono K' _ _ _ _ T hT hTK R' hR'
  have hH : RadiusTorsorHypotheses F W V' N D r := ⟨hMod, hOpen, hNe, hInv, hr, hNI, hDI, hNinv, hDinv, hND, hMono⟩
  obtain ⟨hloc, -, hdown⟩ := RadiusTorsor.isLocalSubalgebra_and_normal_of_mem_radiusTorsorOfIdeals hb hnf htr hH hT hTK R' hR'
  obtain ⟨A, m₁, m₂, hD, hRA⟩ := id hR'
  exact ⟨hloc, hD.2.2.1 (hdown A m₁ m₂ hD hRA)⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
