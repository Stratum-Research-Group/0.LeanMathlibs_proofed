import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.ChartSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.PointRingValues
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.SameUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.CentresOfDomination
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartPointLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.AffineChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.BaseChartPoints
open AlgebraicGeometry CategoryTheory Opposite NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chart_map_mem_support_iff {Y : Scheme.{u}} (π : Y.IdealSheafData) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p)
    (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _))
    (j : χ.S →+* WittVector p O) {ξ : WittVector p O}
    (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ}) (y : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ}))) :
    (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom χ j h)) ≫ χ.c).base y ∈ π.support ↔
      Ideal.Quotient.mk (Ideal.span {ξ}) (j (∏ i, χ.C.coord i ^ χ.C.α i)) ∈ (y : PrimeSpectrum _).asIdeal := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_support_comap_chart_iff π χ hπ ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom χ j h))).base y)
  rw [Scheme.IdealSheafData.support_comap] at h1
  exact h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.monomial_image_ne_zero (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Y : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) {ξ : WittVector p O} (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ}) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    Ideal.Quotient.mk (Ideal.span {ξ}) (j (∏ i, χ.C.coord i ^ χ.C.α i)) ≠ 0 := by
  obtain ⟨τ₀, hτ, hne0, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ j hj
  intro h0
  rw [Ideal.Quotient.eq_zero_iff_mem] at h0
  have := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.1 _).2 h0
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_span Vp h, hτ] at this
  exact hne0 (Vp.eq_zero _ this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.not_isUnit_monomial_image (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Y : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) {ξ : WittVector p O} (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ}) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {ξ}) (j (∏ i, χ.C.coord i ^ χ.C.α i))) := by
  obtain ⟨τ₀, hτ, -, hlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ j hj
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp ξ hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_span Vp h, hτ]
  exact ne_of_lt hlt

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_base_chartPoint_of_realized {V Y : Scheme.{u}} (ρ : V ⟶ Y) (πV : V.IdealSheafData) (πB : Y.IdealSheafData)
    (hπ : πV = πB.comap ρ) (UB : Y.Opens) [IsIntegral UB] [IsIntegral (ρ ⁻¹ᵁ UB)]
    {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    (MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MV (ρ ∣_ UB))
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c]
    (hχπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (πV.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _))
    (hsub : χ.c ''ᵁ ⊤ ≤ ρ ⁻¹ᵁ UB) (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MV P χ j) [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χB.c]
    (hπB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (πB.comap χB.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χB.C.equation p}) (∏ i, χB.C.coord i ^ χB.C.α i)} : Set _))
    (hsubB : χB.c ''ᵁ ⊤ ≤ UB) (hin : ρ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ j hP.1) ∈ Set.range χB.c.base) :
    ∃ jB : χB.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χB jB ∧ ∃ hB : Ideal.span {jB (χB.C.equation p)} = Ideal.span {P.ξ},
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χB jB ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.IsRealizedOnChart MB P χB jB ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χB jB hB = ρ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ j hP.1) := by
  set g := (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom χ j hP.1)) ≫ χ.c) ≫ ρ with hgdef
  have hcl : ∃ y0, (∀ z, z ⤳ y0) ∧ g.base y0 ∈ Set.range χB.c.base ∧ g.base y0 ∈ πB.support := by
    refine ⟨IsLocalRing.closedPoint _, fun z => IsLocalRing.specializes_closedPoint z, hin, ?_⟩
    have h1 : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom χ j hP.1)) ≫ χ.c).base (IsLocalRing.closedPoint _) ∈ πV.support := by
      refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chart_map_mem_support_iff πV χ hχπ j hP.1 _).2 ?_
      show _ ∈ IsLocalRing.maximalIdeal _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.not_isUnit_monomial_image Vp χ j hj hP.1 P.dist
    rw [hπ, Scheme.IdealSheafData.support_comap] at h1
    exact h1
  have hgen : ∀ y : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})),
      (y : PrimeSpectrum _).asIdeal = ⊥ → g.base y ∉ πB.support := by
    intro y hy h1
    have h2 : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom χ j hP.1)) ≫ χ.c).base y ∈ πV.support := by
      rw [hπ, Scheme.IdealSheafData.support_comap]; exact h1
    have h3 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chart_map_mem_support_iff πV χ hχπ j hP.1 y).1 h2
    rw [hy, Ideal.mem_bot] at h3
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.monomial_image_ne_zero Vp χ j hj hP.1 P.dist h3
  obtain ⟨jB, hjB, hB, heq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_chartPoint_lift Vp hAC hSF πB χB hπB P.ξ P.dist g hcl hgen
  have hid : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hB.symm).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hB).toRingHom) = 𝟙 _ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.spec_map_quotEquivOfEq_comp hB hB.symm]
    have : CommRingCat.ofHom (Ideal.quotEquivOfEq (hB.trans hB.symm)).toRingHom = 𝟙 _ := by
      ext x
      rfl
    rw [this, Spec.map_id]
  have hImg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χB jB := by
    refine ⟨hP.1.trans hB.symm, ?_⟩
    have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB = Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hB.symm).toRingHom) ≫ g := by
      rw [← heq, ← Category.assoc, hid, Category.id_comp]
    rw [e2, hgdef, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotEquiv_comp_untiltPoint_eq χ j hP.1, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.spec_map_quotEquivOfEq_comp hP.1 hB.symm]
    simp only [Category.assoc]
  have hctrU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ j hP.1 ∈ ρ ⁻¹ᵁ UB := hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χ j hP.1)
  have hctrO : ρ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ j hP.1) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB := by
    obtain ⟨w, hw⟩ := hin
    exact ⟨w, trivial, hw⟩
  have hgenV : genericPoint (ρ ⁻¹ᵁ UB) ∈ (ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ (ρ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.genericPoint_mem_of_mem (S := ((ρ ⁻¹ᵁ UB : V.Opens) : Scheme.{u})) (x := ⟨_, hctrU⟩) hctrO
  refine ⟨jB, hjB, hB, hImg, ⟨hB, fun hgen s =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.exists_point_ring_value_eq ρ UB MB MV χB Vp hC hsubB hgen hgenV χ j jB hImg P hP s⟩, ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotEquiv_comp_untiltPoint_eq χB jB hB, heq]
  rfl

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.BaseChartPoints
