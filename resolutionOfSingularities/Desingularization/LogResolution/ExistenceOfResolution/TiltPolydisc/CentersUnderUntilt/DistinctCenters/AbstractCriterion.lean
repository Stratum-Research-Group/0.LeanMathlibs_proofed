import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.DistinctOfValuation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.AbstractCriterion
section
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.distinct_abstract (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
    [Field kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O]
    (M : Submonoid ℤ) [IsLocalization M Λ] (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a)
    (hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite kb) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion kb) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb)
    {S' : Type u} [CommRing S'] {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S'} (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (hLΦ : L.Φ = Lb.Φ) (algΛ' : Λ →+* S')
    (hft : algΛ'.FiniteType)
    {B LL : Type u} [CommRing B] [IsDomain B] [IsLocalRing B] [IsRegularLocalRing B] [Field LL] [Algebra B LL]
    [IsFractionRing B LL] (ψ : S' →+* B) {z : Ideal S'} (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom (p : S') z ψ)
    (hrsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => ψ (C'.coord (C'.xs.orderEmbOfFin rfl i))))
    (ιK : Kb →+* LL)
    (hιK : ∀ (x : D.Rb) (s : D.S), D.ιb x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
    (Rb : Subalgebra kb Kb) (φ : Rb →+* B) (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsCompatibleLocalHom Rb ιK φ)
    (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace kb Kb) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety W) (hRW : Rb ∈ W)
    (hinj : ∀ (z₂ : Ideal S') (τ₂ : S' →+* O) (τQ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (Rb₂ : Subalgebra kb Kb),
      z₂.IsPrime → (p : S') ∈ z₂ → (∏ l, C'.coord l ^ C'.α l) ∈ z₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ₂ →
      (∀ s, V.v (τ₂ s) < 1 ↔ s ∈ z₂) → D.IsChartTiltOf V τQ₂ (τ₂.comp Lb.Φ) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint W τQ₂ Rb₂ →
      ∀ (z₃ : Ideal S') (τ₃ : S' →+* O) (τQ₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (Rb₃ : Subalgebra kb Kb),
        z₃.IsPrime → (p : S') ∈ z₃ → (∏ l, C'.coord l ^ C'.α l) ∈ z₃ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ₃ →
        (∀ s, V.v (τ₃ s) < 1 ↔ s ∈ z₃) → D.IsChartTiltOf V τQ₃ (τ₃.comp Lb.Φ) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint W τQ₃ Rb₃ →
        Rb₃ = Rb₂ → z₃ = z₂) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.HasDistinctCoordinateContractions C' φ ψ := by
  classical
  have hrsp' := hrsp
  set e := C'.xs.orderEmbOfFin rfl with he
  set x : Fin C'.xs.card → B := fun i => ψ (C'.coord (e i)) with hx
  obtain ⟨hxm, hli⟩ := hrsp'
  have hxs : ∀ l ∈ C'.xs, ∃ i, e i = l := fun l hl => by
    have : l ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hl
    exact this
  intro l hl l' hl' heq
  by_contra hne
  obtain ⟨i, rfl⟩ := hxs l hl
  obtain ⟨i', rfl⟩ := hxs l' hl'
  have hii' : i ≠ i' := fun h => hne (by rw [h])
  have K1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.distinct_of_valuation V hF1 M hkb hNF hVT hV D hch L Lb hLΦ algΛ' hft ψ hBz hrsp ιK hιK Rb φ hφ W hW hRW
  obtain ⟨z₁, τ₁, τQ₁, hz₁, hp₁, hx₁, ht₁, hv₁, hQ₁, hc₁, hm₁⟩ := K1 i
  obtain ⟨z₃, τ₃, τQ₃, hz₃, hp₃, hx₃, ht₃, hv₃, hQ₃, hc₃, hm₃⟩ := K1 i'
  have hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt Rb ((Ideal.span {ψ (C'.coord (e i'))}).comap φ) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt Rb ((Ideal.span {ψ (C'.coord (e i))}).comap φ) := by
    rw [heq]
  have hzz := hinj z₁ τ₁ τQ₁ _ hz₁ hp₁ hx₁ ht₁ hv₁ hQ₁ hc₁ z₃ τ₃ τQ₃ _ hz₃ hp₃ hx₃ ht₃ hv₃ hQ₃ hc₃ hR
  have hmem : C'.coord (e i') ∈ z₃ := (hm₃ _).2 (Ideal.mem_span_singleton_self _)
  rw [hzz, hm₁] at hmem
  exact _root_.IsRegularLocalRing.notMem_span_singleton x hxm hli hii' hmem

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.AbstractCriterion
