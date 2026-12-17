import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.BoundaryZariskiCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.ChartSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.SectionValues
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.AffineChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.SameCenterUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.PointRingValues
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {V Y : Scheme.{u}} (ρ : V ⟶ Y) (UB : Y.Opens) [IsIntegral UB] [IsIntegral (ρ ⁻¹ᵁ UB)]
  {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  (MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χB.c]
  {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.exists_point_ring_value_eq (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MV (ρ ∣_ UB)) (hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ UB) (hgen : genericPoint UB ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB)
    (hgenV : genericPoint (ρ ⁻¹ᵁ UB) ∈ (ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ (ρ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB))
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (jB : χB.S →+* WittVector p O) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χB jB)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MV P χ j) (s : χB.S) :
    ∃ hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField MB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB s) ∈ P.R,
      P.η ⟨_, hs⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (jB s)) := by
  obtain ⟨h, hR⟩ := hP
  have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.preimage_chartImage_eq_top ρ χB χ j jB hI h
  have hle : ρ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ ρ ⁻¹ᵁ UB := fun x hx => hsub hx
  obtain ⟨hs, he⟩ := hR.1 (ρ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) hle hU hgenV ((ρ.app (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB)).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections χB s))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.section_value_eq_untilt ρ χB Vp χ j jB hI h hU s] at he
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.section_value_eq_function ρ UB MB MV χB hC hgen hgenV s
  revert hs he
  rw [e]
  intro hs he
  exact ⟨hs, he⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isLift_boundaryZariskiChart (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MV (ρ ∣_ UB)) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety MB.pointSpace)
    (I : Y.IdealSheafData) (hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ UB) (hgen : genericPoint UB ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB)
    (hgenV : genericPoint (ρ ⁻¹ᵁ UB) ∈ (ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ (ρ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB))
    (hIs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χB.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χB.C.equation p}) (∏ i, χB.C.coord i ^ χB.C.α i)} : Set _))
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (jB : χB.S →+* WittVector p O) (τ : Fin χB.n → O)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp χB.C jB τ) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χB jB)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MV P χ j) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.boundaryZariskiChart χB UB MB hB hW I hsub hgen hIs) (IsScalarTower.toAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf Kf) P jB τ := by
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.exists_point_ring_value_eq ρ UB MB MV χB Vp hC hsub hgen hgenV χ j jB hI P hP
  refine ⟨?_, hL, ?_⟩
  · intro a ha
    obtain ⟨s, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartToFunctionAlgebra_surjective χB UB MB hsub hgen ⟨a, ha⟩
    have ha' : a = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField MB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB s) := (congrArg Subtype.val hs).symm
    subst ha'
    obtain ⟨hs', he⟩ := key s
    refine ⟨hs', ?_⟩
    show P.seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField MB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB s)) ≤ 1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm, dif_pos hs', he, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltFieldNorm_algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P.dist]
    exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one Vp _ _
  · intro s
    obtain ⟨hs', he⟩ := key s
    exact ⟨hs', he.symm⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.PointRingValues
