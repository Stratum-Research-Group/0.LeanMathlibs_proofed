import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.TiltPointOfValuation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.TiltValuationOfPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValuationPoints
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DistinctCoordinateContractions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormCenteredLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormLtOneIdeal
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
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.DistinctOfValuation
section
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.distinct_of_valuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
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
    (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace kb Kb) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety W) (hRW : Rb ∈ W) (j : Fin C'.xs.card) :
    ∃ (z₂ : Ideal S') (τ₂ : S' →+* O) (τQ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb),
      z₂.IsPrime ∧ (p : S') ∈ z₂ ∧ (∏ l, C'.coord l ^ C'.α l) ∈ z₂ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ₂ ∧
      (∀ s, V.v (τ₂ s) < 1 ↔ s ∈ z₂) ∧ D.IsChartTiltOf V τQ₂ (τ₂.comp Lb.Φ) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint W τQ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt Rb ((Ideal.span {ψ (C'.coord (C'.xs.orderEmbOfFin rfl j))}).comap φ)) ∧
      ∀ s, s ∈ z₂ ↔ ψ s ∈ Ideal.span {ψ (C'.coord (C'.xs.orderEmbOfFin rfl j))} := by
  classical
  have hBK : Function.Injective (algebraMap B LL) := IsFractionRing.injective B LL
  letI iK : Algebra kb LL := (ιK.comp (algebraMap kb Kb)).toAlgebra
  haveI : FaithfulSMul kb LL := (faithfulSMul_iff_algebraMap_injective kb LL).2
    (ιK.injective.comp (FaithfulSMul.algebraMap_injective kb Kb))
  set β : S' →+* LL := (algebraMap B LL).comp ψ with hβ
  have hsc : ∀ c : kb, ∃ y, algebraMap kb LL c = algebraMap B LL (ψ y) := by
    intro c
    obtain ⟨n, rfl⟩ := hkb c
    exact ⟨n, by rw [map_natCast, map_natCast, map_natCast]⟩
  obtain ⟨G, hG⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.exists_finset_adjoin_of_finiteType algΛ' hft β (fun r => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.exists_scalar_of_localization_int (k := kb) M (β.comp algΛ') r)
  have hβF : ψ (p : S') = 0 := hBz.1
  set e := C'.xs.orderEmbOfFin rfl with he
  set x : Fin C'.xs.card → B := fun i => ψ (C'.coord (e i)) with hx
  obtain ⟨hxm, hli⟩ := hrsp
  have hx0 : ∀ i, x i ≠ 0 := fun i h0 =>
    _root_.IsRegularLocalRing.notMem_maximalIdeal_sq x hxm hli i (by rw [h0]; exact Ideal.zero_mem _)
  have hxs : ∀ l ∈ C'.xs, ∃ i, e i = l := fun l hl => by
    have : l ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hl
    exact this
  have hxs0 : ∀ l ∈ C'.xs, ψ (C'.coord l) ≠ 0 := fun l hl => by
    obtain ⟨i, rfl⟩ := hxs l hl
    exact hx0 i
  have hπne : ψ (∏ l, C'.coord l ^ C'.α l) ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro l _
    rw [map_pow]
    by_cases hl : l ∈ C'.xs
    · exact pow_ne_zero _ (hxs0 l hl)
    · rw [C'.α_zero l hl, pow_zero]
      exact one_ne_zero
  haveI hpr : (Ideal.span {x j}).IsPrime := _root_.IsRegularLocalRing.isPrime_span_singleton x hxm hli j
  have h𝔮m : Ideal.span {x j} ≤ maximalIdeal B :=
    Ideal.span_le.2 (Set.singleton_subset_iff.2 (hxm j))
  have hne : Ideal.span {x j} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hx0 j
  obtain ⟨w, hw, hval⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.exists_tilt_valuation_of_prime hNF hVT hBz hsc G hG (Ideal.span {x j}) h𝔮m hne
  have top : ∀ y, y ∈ w.R := fun y => by rw [hw]; exact Algebra.mem_top
  have h1 : ∀ s, w.v (β s) ≤ 1 := fun s => (hval (ψ s)).1
  have hπ0 : 0 < w.v (β (∏ l, C'.coord l ^ C'.α l)) := by
    rcases (w.nonneg _).lt_or_eq with h | h
    · exact h
    · exact absurd ⟨top _, (map_ne_zero_iff _ hBK).2 hπne, top _⟩ ((w.supp _ (top _)).1 h.symm)
  have hπq : ψ (∏ l, C'.coord l ^ C'.α l) ∈ Ideal.span {x j} := by
    rw [Ideal.mem_span_singleton, map_prod]
    have hej : e j ∈ C'.xs := Finset.orderEmbOfFin_mem C'.xs rfl j
    refine (dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (C'.α_pos _ hej))).trans ?_
    rw [← map_pow]
    exact Finset.dvd_prod_of_mem (fun l => ψ (C'.coord l ^ C'.α l)) (Finset.mem_univ (e j))
  have hπ1 : w.v (β (∏ l, C'.coord l ^ C'.α l)) < 1 := (hval _).2.2 hπq
  have hβp : β (p : S') = 0 := by rw [hβ, RingHom.comp_apply, hβF, map_zero]
  obtain ⟨τ₂, ht, hτv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tilt_valuation_points V hF1 D.n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') kb LL β w hw hβp h1 hπ0 hπ1
  have hιK' : ∀ (x : D.Rb) (s : D.S), D.ιb x = Ideal.Quotient.mk _ s → ιK x = β (Lb.Φ s) :=
    fun x s hs => by rw [hιK x s hs, ← hLΦ]; rfl
  obtain ⟨τQ, w', hτQ, hOver, hvals⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.tiltPoint_of_valuation V hkb D hch Lb β ιK hιK' w hw τ₂ ht hτv
  have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminorm_centred_localizationAt Rb ιK φ hφ w hw (Ideal.span {x j}) hval
  haveI : ((Ideal.span {x j}).comap φ).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨hRjW, -⟩ := (hV.gen hW hRW).1 ⟨(Ideal.span {x j}).comap φ, inferInstance, rfl⟩
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminormLtOneIdeal β w hw h1, τ₂, τQ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isPrime_seminormLtOneIdeal _ w hw h1, ?_, hπ1, ht,
    fun s => ?_, hτQ, ⟨hRjW, w', hOver, fun f _ => (hvals f).1, fun f hf => ?_⟩,
    fun s => (hval (ψ s)).2⟩
  · change w.v (β (p : S')) < 1
    rw [hβp, (w.supp 0 (top 0)).2 (fun h => h.2.1 rfl)]
    exact one_pos
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.mem_seminormLtOneIdeal, ← hτv s, NNReal.coe_lt_one]
  · rw [(hvals f).2]
    exact hc f hf

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.DistinctOfValuation
