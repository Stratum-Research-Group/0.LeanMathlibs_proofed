import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.ClosedGraphModel
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.IdealNormProducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.IdealNormSums
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.TruncatedLogRatios
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint.RootedSetupChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeLogCoordinates
open AlgebraicGeometry CategoryTheory

universe u

section

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.isClosed_schemeAxiomaticCoordinates (W : Scheme.{u}) : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates W) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates
  have ev : ∀ x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex W, Continuous (fun φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex W → ℝ => φ x) := fun x => continuous_apply x
  refine ((IsClosed.inter ?_ ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun x => isClosed_Icc.preimage (ev x)
  · exact isClosed_iInter fun J => isClosed_iInter fun M => isClosed_iInter fun M' => isClosed_iInter fun _ =>
      isClosed_eq (ev _) ((ev _).min continuous_const)
  · exact isClosed_iInter fun J => isClosed_iInter fun J' => isClosed_iInter fun M =>
      isClosed_eq (ev _) ((ev _).min (ev _))
  · exact isClosed_iInter fun J => isClosed_iInter fun J' => isClosed_iInter fun M =>
      isClosed_eq (ev _) (((ev _).add (ev _)).min continuous_const)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates_subset_pi (W : Scheme.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates W ⊆ Set.pi Set.univ (fun x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex W => Set.Icc (0 : ℝ) x.2) := by
  intro φ hφ y _
  exact Set.mem_iInter.mp hφ.1.1.1 y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.isClosed_compatibleCoordinates (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {W : Scheme.{u}} (ρ : W ⟶ E.EE) (h1 : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E)) :
    IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.compatibleCoordinates E ρ) := by
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.compatibleCoordinates E ρ = (Prod.fst ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E ∩ Prod.snd ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates W) ∩
      ⋂ (J : E.EE.IdealSheafData) (M : ℕ),
        {z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E → ℝ) × (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex W → ℝ) | z.2 (J.comap ρ, M) = z.1 (J, M)} := by
    ext z
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.compatibleCoordinates, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    tauto
  rw [e]
  refine ((h1.preimage continuous_fst).inter ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.isClosed_schemeAxiomaticCoordinates W).preimage continuous_snd)).inter ?_
  exact isClosed_iInter fun J => isClosed_iInter fun M =>
    isClosed_eq ((continuous_apply _).comp continuous_snd) ((continuous_apply _).comp continuous_fst)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.isCompact_compatibleCoordinates (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {W : Scheme.{u}} (ρ : W ⟶ E.EE) (h1 : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E)) :
    IsCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.compatibleCoordinates E ρ) := by
  refine ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.isCompact_realizedCoordinates h1).prod (isCompact_univ_pi (fun x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex W => isCompact_Icc (a := (0 : ℝ)) (b := (x.2 : ℝ))))).of_isClosed_subset
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.isClosed_compatibleCoordinates E ρ h1) ?_
  intro z hz
  exact ⟨hz.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates_subset_pi W hz.2.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeLogCoordinates_eq_truncatedLogRatio {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E) {W : Scheme.{u}} (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p)
    (j' : χ'.S →+* WittVector p P.Coefficients) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex W) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeLogCoordinates P χ' j' x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio (P.boundaryNorm : ℝ) x.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation χ' j' x.1) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeLogCoordinates_mem {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E} (hP : P.IsAdmissible) {W : Scheme.{u}} (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p)
    (j' : χ'.S →+* WittVector p P.Coefficients) (hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint P.valuation χ' j') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeLogCoordinates P χ' j' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates W := by
  obtain ⟨ht0, ht1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radius_mem_Ioo_of_good hP
  have n0 := fun J => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_nonneg P.valuation χ' j' J
  have n1 := fun J => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_le_one P.valuation χ' j' J
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeLogCoordinates_eq_truncatedLogRatio]
  refine ⟨⟨⟨fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_mem_Icc ht0 ht1 x.2 (n0 _) (n1 _), ?_⟩, ?_⟩, ?_⟩
  · intro J M M' hMM
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_trunc ht0 ht1 hMM (n0 J)
  · intro J J' M
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.untilt_ideal_norm_sup p W P.Coefficients P.valuation χ' j' hch J J']
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_max ht0 ht1 M (n0 J) (n1 J) (n0 J') (n1 J')
  · intro J J' M
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.untilt_ideal_norm_mul p W P.Coefficients P.valuation χ' j' hch J J']
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio_mul ht0 ht1 M (n0 J) (n1 J) (n0 J') (n1 J')

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.model_graph_closure_functional {p : ℕ} [Fact p.Prime] (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedCoordinatesClosed.{u} p) (hpull : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltIdealNormComap.{u} p)
    (hdet : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCoordinatesDetermined.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelGraphClosureFunctional.{u} p := by
  intro E W ρ hρ K M _
  let Φ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E → ℝ) × (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex W → ℝ) → (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E → ℝ) × ℝ := fun z => (z.1, z.2 (K, M))
  have hΦ : Continuous Φ := continuous_fst.prodMk ((continuous_apply _).comp continuous_snd)
  have himg : IsClosed (Φ '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.compatibleCoordinates E ρ) := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.isCompact_compatibleCoordinates E ρ (h1 E)).image hΦ).isClosed
  have hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.coordinateGraph E ρ K M ⊆ Φ '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.compatibleCoordinates E ρ := by
    rintro z ⟨P, hP, χ', j', hch, hI, rfl⟩
    refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeLogCoordinates P χ' j'), ⟨⟨⟨P, hP⟩, rfl⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeLogCoordinates_mem hP χ' j' hch, fun J M' => ?_⟩, rfl⟩
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio (P.boundaryNorm : ℝ) M' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation χ' j' (J.comap ρ)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.truncatedLogRatio (P.boundaryNorm : ℝ) M' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation P.chart P.point J)
    rw [hpull W E.EE ρ P.Coefficients P.valuation χ' j' P.chart P.point hch hP.2.2.2.1 hI J]
  have hcl : closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.coordinateGraph E ρ K M) ⊆ Φ '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.compatibleCoordinates E ρ := closure_minimal hsub himg
  intro z₁ hz₁ z₂ hz₂ he
  obtain ⟨y₁, hy₁, rfl⟩ := hcl hz₁
  obtain ⟨y₂, hy₂, rfl⟩ := hcl hz₂
  have := hdet E W ρ hρ y₁ hy₁ y₂ hy₂ he
  show y₁.2 (K, M) = y₂.2 (K, M)
  rw [this]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeLogCoordinates
