import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.BoundaryNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.BoundaryZariskiCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.ChartSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.PointRingValues
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.StrictChartsAndLocalizedDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.UntiltNormConstantTerm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.BaseChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.CentresOfDomination
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentreInSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.IdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.PointsFromValues
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ValuationSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.BaseCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ChartDistanceProperties
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SamePointAndCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.AffineChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartSpectrum
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UniqueDominationSupportSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.MovesWithinCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.move_within_chart {p : ℕ} [Fact p.Prime] {sB s : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V)
    (hOver : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ) (UB : Bs.X.V.Opens) [IsIntegral UB] [IsIntegral (ρ ⁻¹ᵁ UB)]
    {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    (MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (hPk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.IsCompatibleBaseModel Bs X ρ UB MB MV B)
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)]
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (hχ : χ.IsStrictWithColours X L γ)
    (hoi : IsOpenImmersion χ.c) (hsub : Set.range χ.c.base ⊆ ((ρ ⁻¹ᵁ UB : X.V.Opens) : Set X.V))
    (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MV P χ j)
    (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove (some Bs.N) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B) P Q true) :
    ∃ (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Bs.X.V p) (LB : Fin sB → Finset (Fin χB.n)) (γB : Fin χB.n → ℕ)
      (jB jB' : χB.S →+* WittVector p O),
      χB.IsStrictWithColours Bs.X LB γB ∧ IsOpenImmersion χB.c ∧ Set.range χB.c.base ⊆ (UB : Set Bs.X.V) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χB jB ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χB jB' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χB jB ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MB Q χB jB' ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp jB jB' ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χB.C jB jB' : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π ^ Bs.N := by
  have := hoi
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp P.ξ P.dist
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp Q.ξ Q.dist
  have hsubc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.image_top_le_of_range_subset χ hsub
  have hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MV (ρ ∣_ UB) := hPk.2.1
  have hX : B.F.X = MB.pointSpace := hPk.2.2.1
  have hπ : B.F.π = MB.idealOfSheaf (Bs.X.π.comap UB.ι) := hPk.2.2.2.1
  have hXπ : X.π = Bs.X.π.comap ρ := hOver.2.1
  obtain ⟨hZP, hbP, hcP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.map_chartCentre_mem_support_and_isCentre Bs X ρ hXπ UB MB MV hC Vp hAC hSF χ L γ hχ hsubc j hj P hP
  have hIB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InBall (π := MB.idealOfSheaf (Bs.X.π.comap UB.ι)) (U := MB.pointSpace) (IsScalarTower.toAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf Kf)
      P Q (Real.toNNReal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm MB.pointSpace (MB.idealOfSheaf (Bs.X.π.comap UB.ι)) P ^ Bs.N)) true := by
    have h := hM.2.2.1
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InBall (π := B.F.π) (U := B.F.X) (IsScalarTower.toAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf Kf) P Q
      (Real.toNNReal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm B.F.X B.F.π P ^ Bs.N)) true at h
    rw [hX, hπ] at h
    exact h
  have hr1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm MB.pointSpace (MB.idealOfSheaf (Bs.X.π.comap UB.ι)) P < 1 := by
    have h := hM.1.2.2.2
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm B.F.X B.F.π P < 1 at h
    rw [hX, hπ] at h
    exact h
  obtain ⟨c, jc, jc', τc, τc', hLc, hLc', hSCc, hdc⟩ := hIB
  rw [if_pos rfl] at hdc
  have hAP : ∀ a ∈ c.A, a ∈ P.R ∧ P.seminorm a ≤ 1 := fun a ha => hLc.1 a ha
  have hAQ : ∀ a ∈ c.A, a ∈ Q.R ∧ Q.seminorm a ≤ 1 := fun a ha => hLc'.1 a ha
  obtain ⟨RP, hRPs, hRPc, hRPu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_isCentre_on P c.A hAP
  obtain ⟨RQ, hRQs, hRQc, hRQu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_isCentre_on Q c.A hAQ
  have hvP : ∀ s, P.seminorm (c.σ s) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp P.ξ (jc s) : ℝ) := fun s =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_untiltNorm_of_values P (a := ((c.σ s : c.A) : Kf)) ⟨(hLc.2.2 s).1, (hLc.2.2 s).2.symm⟩).2
  have hvQ : ∀ s, Q.seminorm (c.σ s) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp Q.ξ (jc' s) : ℝ) := fun s =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_untiltNorm_of_values Q (a := ((c.σ s : c.A) : Kf)) ⟨(hLc'.2.2 s).1, (hLc'.2.2 s).2.symm⟩).2
  have hPQ : ∀ a ∈ c.A, (P.seminorm a = 1 ↔ Q.seminorm a = 1) := by
    intro a ha
    obtain ⟨s, hs⟩ := c.surj ⟨a, ha⟩
    have ha' : a = c.σ s := (congrArg Subtype.val hs).symm
    rw [ha', hvP s, hvQ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.untiltNorm_eq_one_iff hAC P.ξ P.dist, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.untiltNorm_eq_one_iff hAC Q.ξ Q.dist,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.constantCoeff_valuation_lt_one_iff_of_sameCentre Vp hSCc s]
  have hRPQ : RP = RQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isCentre_on_unique P Q c.A hRPs hRQs hRPu hRQu hPQ
  obtain ⟨bc, hbc⟩ : ∃ bc, MB.point bc = RP := c.sub hRPs
  have e1 : (⟨_, hbP⟩ : (UB : Scheme.{u})) = bc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isCentre_unique MB P hcP (hbc ▸ hRPc)
  have hRP : RP = MB.point ⟨_, hbP⟩ := by rw [← hbc, ← e1]
  obtain ⟨χB, LB, γB, hχB, hoiB, hbr, hrB⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point p) sB Bs.X UB _ hbP hZP
  have := hoiB
  have hsubB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.image_top_le_of_range_subset χB hrB
  obtain ⟨jB, hjB, hBP, hImgP, hSigP, hctrP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_base_chartPoint_of_realized ρ X.π Bs.X.π hXπ UB MB MV hC Vp hAC hSF χ
    hχ.2.2.2.2.1 hsubc j hj P hP χB hχB.2.2.2.2.1 hsubB hbr
  have hcQ0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q (MB.point ⟨_, hbP⟩) := by rw [← hRP, hRPQ]; exact hRQc
  obtain ⟨jB', hjB', hQB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.realizes_base_chart Bs X ρ UB MB MV B hPk Vp hAC hSF χB LB γB hχB hoiB hrB ⟨_, hbP⟩ hbr Q hM.2.1 hcQ0
  have hSigQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.IsRealizedOnChart MB Q χB jB' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isRealizedOnChart_of_realizedChart MB Q χB hsubB jB' hQB
  have hBQ := hQB.1
  haveI : IsIntegral ((𝟙 Bs.X.V) ⁻¹ᵁ UB) := ‹IsIntegral UB›
  let MB' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel ((𝟙 Bs.X.V) ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf := MB
  have hC1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MB' (𝟙 Bs.X.V ∣_ UB) := by
    rw [morphismRestrict_id]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.compatible_id MB'
  have hB0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing _
  have hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety MB.pointSpace := hX ▸ B.F.var
  have hbuO : (⟨_, hbP⟩ : (UB : Scheme.{u})) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB := by
    obtain ⟨w, hw⟩ := hbr
    exact ⟨w, trivial, hw⟩
  have hgenB : genericPoint UB ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.genericPoint_mem_of_mem hbuO
  have hgenV : genericPoint (ρ ⁻¹ᵁ UB) ∈ (ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ (ρ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.genericPoint_mem_of_mem (S := ((ρ ⁻¹ᵁ UB : X.V.Opens) : Scheme.{u}))
      (x := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ j hP.1, hsubc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χ j hP.1)⟩) ?_
    obtain ⟨w, hw⟩ := hbr
    exact ⟨w, trivial, hw⟩
  obtain ⟨⟨τB, hτB⟩, hdB⟩ := hjB
  obtain ⟨⟨τB', hτB'⟩, hdB'⟩ := hjB'
  have hLP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isLift_boundaryZariskiChart ρ UB MB MV χB Vp hC hB0 hW Bs.X.π hsubB hgenB hgenV hχB.2.2.2.2.1 χ j jB τB
    hτB hImgP P hP
  have hLQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isLift_boundaryZariskiChart (𝟙 Bs.X.V) UB MB MB' χB Vp hC1 hB0 hW Bs.X.π hsubB hgenB hgenB hχB.2.2.2.2.1 χB jB'
    jB' τB' hτB' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPointLiesOver_id χB jB') Q hQB
  set zc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.boundaryZariskiChart χB UB MB hB0 hW Bs.X.π hsubB hgenB hχB.2.2.2.2.1 with hzc
  have hRzc : RP ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec zc.A := by
    rw [hRP]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.point_mem_spec_chart MB hB0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isAffineOpen_chartImageInOpen χB UB hsubB) _ hbuO
  have h1 : (1 : Kf) ∉ MB.idealOfSheaf (Bs.X.π.comap UB.ι) RP := by
    rw [hRP]
    intro h
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.notMemSupportOfOneMemIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf UB MB _ _ h ?_
    rw [Scheme.IdealSheafData.support_comap]
    exact hZP
  have hpt : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χB jB hSigP.1, hsubB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χB jB hSigP.1)⟩ : (UB : Scheme.{u})) = ⟨_, hbP⟩ :=
    Subtype.ext hctrP
  have hCz : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsCentredAt Vp zc jB RP := by
    intro s
    have hmem : ((zc.σ s : zc.A) : Kf) ∈ RP := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRzc (zc.σ s).2
    change Vp.v (WittVector.constantCoeff (jB (show χB.S from s))) < 1 ↔
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction MB χB hgenB (show χB.S from s) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn RP
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction MB χB hgenB (show χB.S from s) ∈ RP at hmem
    have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isUnit_chartSectionFraction_iff MB P χB hsubB jB hSigP hgenB (show χB.S from s)
    rw [hpt, ← hRP] at hu
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.untiltNorm_lt_one_iff_constantCoeff Vp hAC _ hdB]
    constructor
    · intro hlt
      refine ⟨hmem, fun hU => ?_⟩
      have := hu.1 hU
      rw [this] at hlt; exact lt_irrefl _ hlt
    · rintro ⟨-, hnu⟩
      have hle := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdB).2.2.2.2.2.1 (jB s)
      exact lt_of_le_of_ne hle fun h => hnu (hu.2 h)
  have hCc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsCentredAt Vp c jc RP := by
    intro s
    have hmem : ((c.σ s : c.A) : Kf) ∈ RP := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRPs (c.σ s).2
    rw [← not_iff_not, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.untiltNorm_eq_one_iff hAC P.ξ P.dist, ← hvP s, ← hRPu _ (c.σ s).2]
    exact ⟨fun h hn => hn.2 h, fun h => by_contra fun hn => h ⟨hmem, hn⟩⟩
  have hσc : ∀ (Q₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (j₀ : c.S →+* WittVector p O) (τ₀ : Fin c.n → O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (IsScalarTower.toAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf Kf) Q₀ j₀ τ₀ →
      Ideal.span {j₀ (c.C.equation p)} = Ideal.span {Q₀.ξ} := by
    intro Q₀ j₀ τ₀ hL
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.span_eq_span_of_values j₀ Q₀ (c.C.equation p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp c.n c.S c.C j₀ τ₀ hL.2.1)
      (c.A.val.toRingHom.comp c.σ) ?_ ⟨(hL.2.2 _).1, (hL.2.2 _).2.symm⟩
    have : c.C.equation p ∈ RingHom.ker c.σ := by rw [c.ker]; exact Ideal.subset_span rfl
    simp only [RingHom.comp_apply, RingHom.mem_ker.mp this, map_zero]
  have hSP : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DefinesSamePoint zc c jB jc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.samePoint_of_values zc c jB jc P hBP (hσc P jc τc hLc)
    (fun s => hSigP.2 hgenB s) (fun s => ⟨(hLc.2.2 s).1, (hLc.2.2 s).2.symm⟩)
  have hSQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DefinesSamePoint zc c jB' jc' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.samePoint_of_values zc c jB' jc' Q hBQ (hσc Q jc' τc' hLc')
    (fun s => hSigQ.2 hgenB s) (fun s => ⟨(hLc'.2.2 s).1, (hLc'.2.2 s).2.symm⟩)
  have hr0 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm MB.pointSpace (MB.idealOfSheaf (Bs.X.π.comap UB.ι)) P := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm
    exact Real.sSup_nonneg (by rintro t ⟨R, -, -, f, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_nonneg P f)
  have hrN : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm MB.pointSpace (MB.idealOfSheaf (Bs.X.π.comap UB.ι)) P ^ Bs.N < 1 :=
    pow_lt_one₀ hr0 hr1 (by have := Bs.one_le_N; omega)
  have hdc1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp c.C jc jc' < 1 := by
    have h := hdc
    rw [Real.lt_toNNReal_iff_coe_lt] at h
    exact_mod_cast h.trans hrN
  obtain ⟨hSCB, hdBeq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistanceIndependent (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf p (MB.idealOfSheaf (Bs.X.π.comap UB.ι)) MB.pointSpace MB.pointSpace
    zc c RP hRzc hRPs h1 O Vp hAC jB jB' jc jc' τB τB' τc τc' hτB hτB' hLc.2.1 hLc'.2.1 hCz hCc hSP hSQ hSCc hdc1
  have hrad : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm MB.pointSpace (MB.idealOfSheaf (Bs.X.π.comap UB.ι)) P = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.idealNorm_eq_chartIdealNorm MB P χB hsubB jB hSigP Bs.X.π, hXπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.untiltIdealNorm_comap_of_image_point Vp ρ Bs.X.π χ j χB jB hImgP]
  refine ⟨χB, LB, γB, jB, jB', hχB, hoiB, hrB, ⟨⟨τB, hτB⟩, hdB⟩, ⟨⟨τB', hτB'⟩, hdB'⟩, hImgP, hQB, hSCB, ?_⟩
  have h := hdc
  rw [Real.lt_toNNReal_iff_coe_lt, hrad] at h
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χB.C jB jB' = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp c.C jc jc' := hdBeq
  rw [e]
  exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.MovesWithinCharts
