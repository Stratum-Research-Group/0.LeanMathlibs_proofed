import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.StrictChartsAndLocalizedDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.BaseChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.CentresUnderLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.PointsFromValues
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentreInSupport
open AlgebraicGeometry CategoryTheory Opposite NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.image_top_le_of_range_subset {V : Scheme.{u}} {U : V.Opens} {p : ℕ} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c]
    (h : Set.range χ.c.base ⊆ (U : Set V)) : χ.c ''ᵁ ⊤ ≤ U := by
  intro z hz
  obtain ⟨w, -, rfl⟩ := hz
  exact h ⟨w, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.map_chartCentre_mem_support_and_isCentre {p : ℕ} [Fact p.Prime] {sB s : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s)
    (ρ : X.V ⟶ Bs.X.V) (hXπ : X.π = Bs.X.π.comap ρ) (UB : Bs.X.V.Opens) [IsIntegral UB] [IsIntegral (ρ ⁻¹ᵁ UB)]
    {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    (MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MV (ρ ∣_ UB))
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)]
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    (χ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) [IsOpenImmersion χ₀.c] (L₀ : Fin s → Finset (Fin χ₀.n)) (γ₀ : Fin χ₀.n → ℕ)
    (hχ₀ : χ₀.IsStrictWithColours X L₀ γ₀) (hsub₀ : χ₀.c ''ᵁ ⊤ ≤ ρ ⁻¹ᵁ UB) (j₀ : χ₀.S →+* WittVector p O)
    (hj₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₀ j₀) (P₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (hP₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MV P₀ χ₀ j₀)
    [IsLocalRing (WittVector p O ⧸ Ideal.span {P₀.ξ})] :
    ρ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ₀ j₀ hP₀.1) ∈ Bs.X.π.support ∧ ∃ hb : ρ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ₀ j₀ hP₀.1) ∈ UB,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P₀ (MB.point ⟨_, hb⟩) := by
  have hZ : ρ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ₀ j₀ hP₀.1) ∈ Bs.X.π.support := by
    have h1 : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom χ₀ j₀ hP₀.1)) ≫ χ₀.c).base (IsLocalRing.closedPoint _) ∈
        X.π.support := by
      refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chart_map_mem_support_iff X.π χ₀ hχ₀.2.2.2.2.1 j₀ hP₀.1 _).2 ?_
      show _ ∈ IsLocalRing.maximalIdeal _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.not_isUnit_monomial_image Vp χ₀ j₀ hj₀ hP₀.1 P₀.dist
    rw [hXπ, Scheme.IdealSheafData.support_comap] at h1
    exact h1
  have hb : ρ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ₀ j₀ hP₀.1) ∈ UB := hsub₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χ₀ j₀ hP₀.1)
  refine ⟨hZ, hb, ?_⟩
  obtain ⟨χB, LB, γB, hχB, hoiB, hbr, hrB⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point p) sB Bs.X UB _ hb hZ
  have := hoiB
  obtain ⟨jB, -, hB, -, hSig, hctr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_base_chartPoint_of_realized ρ X.π Bs.X.π hXπ UB MB MV hC Vp hAC hSF χ₀ hχ₀.2.2.2.2.1 hsub₀ j₀
    hj₀ P₀ hP₀ χB hχB.2.2.2.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.image_top_le_of_range_subset χB hrB) hbr
  have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isCentre_chartCentre MB P₀ χB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.image_top_le_of_range_subset χB hrB) jB hSig
  have e : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χB jB hSig.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.image_top_le_of_range_subset χB hrB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χB jB hSig.1)⟩ : (UB : Scheme.{u})) = ⟨_, hb⟩ :=
    Subtype.ext hctr
  rw [e] at hc
  exact hc

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentreInSupport
