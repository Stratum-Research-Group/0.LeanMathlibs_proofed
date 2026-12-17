import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.BoundaryNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.BoundaryZariskiCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.ChartSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.IdealNormCongruence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.PointRingValues
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.AffineChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.SameCenterUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltIdealNormGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizedPointsInBalls
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.realized_points_in_ball (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizedPointsInBall.{u} p := by
  intro sB Bs s X ρ hOv _hCl K W ν hnbl hcrs UB _ _ _ Kf _ _ _ MB MV MW B hPkg O _ _ _ Vp _ hAC hSF χ L γ hχ χ' L' γ' hχ'
    j j' hj hj' hM hz P Q hP hQ hPt hQt
  obtain ⟨⟨hclo, hC, hX, hπ, hN, hp⟩, hCW⟩ := hPkg
  obtain ⟨χB, LB, γB, jB, jB', hχB, hoi, hjB, hjB', hI, hI', hSC, hd⟩ := hM
  obtain ⟨z, hz⟩ := hz
  have hyU : ρ.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z) ∈ UB := hz
  have hyO : ρ.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB := by
    obtain ⟨hh, he⟩ := hI
    have e1 : CommRingCat.ofHom (Ideal.quotEquivOfEq hh).toRingHom ≫
        CommRingCat.ofHom (Ideal.quotEquivOfEq hh).symm.toRingHom = 𝟙 _ := by
      ext x; simp
    set z' := (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hh).symm.toRingHom)).base z with hz'def
    have hz' : (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hh).toRingHom)).base z' = z := by
      change (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hh).symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hh).toRingHom)).base z = z
      rw [← Spec.map_comp, e1, Spec.map_id]; rfl
    have he' := congrArg (fun f => f.base z') he
    change ρ.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base ((Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hh).toRingHom)).base z')) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB).base z' at he'
    rw [hz'] at he'
    rw [he']
    exact ⟨_, trivial, rfl⟩
  have hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ UB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage_le_of_isClopen χB hχB.2.1 UB hclo _ hyO hyU
  have hgen : genericPoint UB ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.genericPoint_mem_of_mem (S := (UB : Scheme.{u})) (x := ⟨_, hyU⟩) hyO
  have hgenV : genericPoint (ρ ⁻¹ᵁ UB) ∈ (ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ (ρ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.genericPoint_mem_of_mem (S := ((ρ ⁻¹ᵁ UB : X.V.Opens) : Scheme.{u})) (x := ⟨_, hz⟩) hyO
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing _
  have hVr : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.varietyProperties _
  have hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety MB.pointSpace := hX ▸ B.F.var
  have hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal MB.pointSpace (MB.idealOfSheaf (Bs.X.π.comap UB.ι)) := hX ▸ hπ ▸ B.F.idl
  have hIs := hχB.2.2.2.2.1
  obtain ⟨⟨τ, hτ⟩, -⟩ := hjB
  obtain ⟨⟨τ', hτ'⟩, -⟩ := hjB'
  have hLP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isLift_boundaryZariskiChart ρ UB MB MV χB Vp hC hB hW Bs.X.π hsub hgen hgenV hIs χ j jB τ hτ hI P hP
  have hLQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isLift_boundaryZariskiChart ρ UB MB MV χB Vp hC hB hW Bs.X.π hsub hgen hgenV hIs χ' j' jB' τ' hτ' hI' Q hQ
  set c := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.boundaryZariskiChart χB UB MB hB hW Bs.X.π hsub hgen hIs with hcdef
  obtain ⟨R, hRX, hRc⟩ := hPt.2.2.1
  have hRX' : R ∈ MB.pointSpace := hX ▸ hRX
  have hle : P.seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField MB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB (∏ i, χB.C.coord i ^ χB.C.α i))) ≤
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm MB.pointSpace (MB.idealOfSheaf (Bs.X.π.comap UB.ι)) P := by
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.seminorm_le_untiltIdealNorm_of_mem_generators (K' := Kf) hB hVr hW hJ c.sub
      (S₀ := {((c.σ (∏ i, χB.C.coord i ^ χB.C.α i) : c.A) : Kf)}) (fun R hR => c.pi R hR) (W := MB.pointSpace) (P := P)
      (fun a ha => hLP.1 a ha) hRX' hRc hRX' (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.comapBase_self]; exact ⟨le_rfl, subset_rfl⟩) rfl
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.untiltIdealNorm_congr (fun R hR => (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.pullToExtension_self _ _ R).trans
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.idealSheafProperties _).pull_self hW hJ hR))] at h1
    rw [Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  have hval : P.seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField MB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB (∏ i, χB.C.coord i ^ χB.C.α i))) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jB (χB.C.equation p)) (jB (∏ i, χB.C.coord i ^ χB.C.α i)) : ℝ) := by
    obtain ⟨hs, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.exists_point_ring_value_eq ρ UB MB MV χB Vp hC hsub hgen hgenV χ j jB hI P hP (∏ i, χB.C.coord i ^ χB.C.α i)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm, dif_pos hs, he, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltFieldNorm_algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P.dist,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_span Vp (hP.1.symm.trans hI.1)]
  have hr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm MB.pointSpace (MB.idealOfSheaf (Bs.X.π.comap UB.ι)) P := by
    rw [hOv.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.untiltIdealNorm_comap_of_image_point Vp ρ Bs.X.π χ j χB jB hI]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.untiltIdealNorm_boundary_le_monomial Vp Bs.X χB hχB jB).trans (hval ▸ hle)
  have h0 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
    exact Real.sSup_nonneg (by rintro r ⟨s, -, rfl⟩; positivity)
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InBall (π := B.F.π) (U := B.F.X) (IsScalarTower.toAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf Kf) P Q
    (Real.toNNReal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm B.F.X B.F.π P ^ Bs.N)) true
  rw [hX, hπ]
  refine ⟨c, jB, jB', τ, τ', hLP, hLQ, hSC, ?_⟩
  rw [if_pos rfl, Real.lt_toNNReal_iff_coe_lt]
  calc (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp c.C jB jB' : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π ^ Bs.N := hd
    _ ≤ _ := pow_le_pow_left₀ h0 hr _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizedPointsInBalls
