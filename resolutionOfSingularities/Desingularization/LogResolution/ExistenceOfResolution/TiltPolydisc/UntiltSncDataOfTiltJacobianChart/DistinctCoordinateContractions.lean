import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalQuotientDescent
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormCenteredLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormLtOneIdeal
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormOfPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DistinctCoordinateContractions
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.hasDistinctCoordinateContractions_of_setup (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) {Λ kb : Type u} [CommRing Λ]
    [CommRing kb] [Algebra Λ (WittVector p O)] [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ]
    (hCD : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimes V Λ kb) (hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ)
    {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    {jj : ℕ} {F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj} {Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj} {red : Λ →+* kb} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb}
    {T : Finset K} {Tb : Finset Kb} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K} {τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb} {R : Subalgebra Λ K} {Rb : Subalgebra kb Kb}
    (hset : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsMatchedCenterSetting V F Fb red D T Tb P τP R Rb)
    (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K))))
    {S' : Type u} [CommRing S'] {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S'} {L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C'} {Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')}
    {A' : Subalgebra kb Kb} {σ' : S' →+* A'} {z : Ideal S'} {δ : Fin D.n → ℕ} {f₀ : Kb}
    (hpack : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltChartPresentation D Tb Rb C' L Lb A' σ' z δ f₀)
    {B LL : Type u} [CommRing B] [IsDomain B] [IsLocalRing B] [IsRegularLocalRing B] [Field LL] [Algebra B LL]
    [IsFractionRing B LL] (ψ : S' →+* B) (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom (C'.equation p) z ψ)
    (hrsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => ψ (C'.coord (C'.xs.orderEmbOfFin rfl i))))
    (ιK : K →+* LL) (hιK : ∀ (x : D.R) (s : D.S), D.ι x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
    (φ : R →+* B) (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsCompatibleLocalHom R ιK φ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.HasDistinctCoordinateContractions C' φ ψ := by
  classical
  obtain ⟨hιbij, hιbbij, hft, hCR, hRX, hCRb, hRbX, hred, hRC, hπ, hπb, hMP, hCU, hRc, hRbc⟩ := hset
  have hCDu := hCD hAC K Kb jj F Fb red D T Tb hιbij hιbbij hft hCR hRX hCRb hRbX hred hRC hπ hπb hMP P τP R Rb
    hCU hRc hRbc S' C' L Lb A' σ' z δ f₀ hpack
  obtain ⟨-, -, -, -, -, -, -, ⟨algΛ', hftΛ', hΦΛ⟩, -⟩ := hpack
  obtain ⟨hΛd, -, hΛ0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isDomain_noetherian_charZero_of_localization Λ K M
  have hBK : Function.Injective (algebraMap B LL) := IsFractionRing.injective B LL
  have hΛinj : Function.Injective (ψ.comp algΛ') := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have e := hιK (algebraMap Λ D.R a) (D.algΛ a) (D.ιΛ a)
    rw [← RingHom.comp_apply L.Φ, hΦΛ] at e
    have h0 : ιK (algebraMap Λ K a) = 0 := by
      have : ((algebraMap Λ D.R a : D.R) : K) = algebraMap Λ K a := rfl
      rw [← this, e]; simp only [RingHom.comp_apply] at ha; rw [ha, map_zero]
    exact (FaithfulSMul.algebraMap_injective Λ K) (by rw [(map_eq_zero_iff ιK ιK.injective).1 h0, map_zero])
  have hβF : ψ (C'.equation p) = 0 := hBz.1
  have hβp : algebraMap B LL (ψ (p : S')) ≠ 0 := by
    rw [map_ne_zero_iff _ hBK]
    have : (p : S') = algΛ' (p : Λ) := (map_natCast algΛ' p).symm
    rw [this, ← RingHom.comp_apply, ← map_zero (ψ.comp algΛ')]
    intro h
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (hΛinj h)
  set e := C'.xs.orderEmbOfFin rfl with he
  set x : Fin C'.xs.card → B := fun i => ψ (C'.coord (e i)) with hx
  obtain ⟨hxm, hli⟩ := hrsp
  have hx0 : ∀ i, x i ≠ 0 := fun i h0 =>
    _root_.IsRegularLocalRing.notMem_maximalIdeal_sq x hxm hli i (by rw [h0]; exact Ideal.zero_mem _)
  have hxs : ∀ l ∈ C'.xs, ∃ i, e i = l := fun l hl => by
    have : l ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hl
    exact this
  have hxs0 : ∀ l ∈ C'.xs, ψ (C'.coord l) ≠ 0 := fun l hl => by
    obtain ⟨i, rfl⟩ := hxs l hl; exact hx0 i
  have hπne : ψ (∏ l, C'.coord l ^ C'.α l) ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro l _
    rw [map_pow]
    by_cases hl : l ∈ C'.xs
    · exact pow_ne_zero _ (hxs0 l hl)
    · rw [C'.α_zero l hl, pow_zero]; exact one_ne_zero
  letI iΛ : Algebra Λ LL := ((algebraMap B LL).comp (ψ.comp algΛ')).toAlgebra
  have hRW := hRc.1
  have key : ∀ j : Fin C'.xs.card, ∃ (z₂ : Ideal S') (j₂ : S' →+* WittVector p O) (τ₂ : Fin D.n → O)
      (P₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K),
      z₂.IsPrime ∧ C'.equation p ∈ z₂ ∧ (∏ l, C'.coord l ^ C'.α l) ∈ z₂ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j₂ τ₂ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₂ (C'.equation p)) ∧
      (∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (C'.equation p)) (j₂ s) < 1 ↔ s ∈ z₂) ∧ D.IsChartLiftOf V P₂ (j₂.comp L.Φ) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K))) P₂
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt R ((Ideal.span {x j}).comap φ)) ∧ ∀ s, s ∈ z₂ ↔ ψ s ∈ Ideal.span {x j} := by
    intro j
    haveI hpr : (Ideal.span {x j}).IsPrime := _root_.IsRegularLocalRing.isPrime_span_singleton x hxm hli j
    have h𝔮m : Ideal.span {x j} ≤ maximalIdeal B := Ideal.span_le.2 (Set.singleton_subset_iff.2 (hxm j))
    have hne : Ideal.span {x j} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hx0 j
    obtain ⟨w, hw, hval⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_seminorm_of_prime (LL := LL) hNF hVT hBz algΛ' hftΛ' hΛinj (Ideal.span {x j}) h𝔮m hne
    have top : ∀ y, y ∈ w.R := fun y => by rw [hw]; exact Algebra.mem_top
    have h1 : ∀ s, w.v (algebraMap B LL (ψ s)) ≤ 1 := fun s => (hval (ψ s)).1
    have hπ0 : 0 < w.v (algebraMap B LL (ψ (∏ l, C'.coord l ^ C'.α l))) := by
      rcases (w.nonneg _).lt_or_eq with h | h
      · exact h
      · exact absurd ⟨top _, (map_ne_zero_iff _ hBK).2 hπne, top _⟩ ((w.supp _ (top _)).1 h.symm)
    have hπq : ψ (∏ l, C'.coord l ^ C'.α l) ∈ Ideal.span {x j} := by
      rw [Ideal.mem_span_singleton, map_prod]
      have hej : e j ∈ C'.xs := Finset.orderEmbOfFin_mem C'.xs rfl j
      refine (dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (C'.α_pos _ hej))).trans ?_
      rw [← map_pow]
      exact Finset.dvd_prod_of_mem (fun l => ψ (C'.coord l ^ C'.α l)) (Finset.mem_univ (e j))
    have hπ1 : w.v (algebraMap B LL (ψ (∏ l, C'.coord l ^ C'.α l))) < 1 := (hval _).2.2 hπq
    haveI : ((Ideal.span {x j}).comap φ).IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨hRjW, -⟩ := (hV.gen hW hRW).1 ⟨(Ideal.span {x j}).comap φ, inferInstance, rfl⟩
    have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminorm_centred_localizationAt R ιK φ hφ w hw (Ideal.span {x j}) hval
    obtain ⟨j₂, τ₂, P₂, hl, hd, hn, hP, hU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_lift_of_seminorm V D C' L ψ ιK hιK M hAC hF1 hCR w hw hβF hβp h1 hπ0 hπ1
      _ _ hRjW hc
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminormLtOneIdeal ((algebraMap B LL).comp ψ) w hw h1, j₂, τ₂, P₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isPrime_seminormLtOneIdeal _ w hw h1, ?_, ?_, hl, hd, hn, hP,
      hU, fun s => ?_⟩
    · change w.v (algebraMap B LL (ψ (C'.equation p))) < 1
      rw [hβF, map_zero, (w.supp 0 (top 0)).2 (fun h => h.2.1 rfl)]; exact one_pos
    · exact hπ1
    · exact (hval (ψ s)).2
  intro l hl l' hl' heq
  by_contra hne
  obtain ⟨i, rfl⟩ := hxs l hl
  obtain ⟨i', rfl⟩ := hxs l' hl'
  have hii' : i ≠ i' := fun h => hne (by rw [h])
  obtain ⟨z₁, j₁, τ₁, P₁, hz₁, hF₁, hx₁, hl₁, hd₁, hn₁, hP₁, hU₁, hm₁⟩ := key i
  obtain ⟨z₃, j₃, τ₃, P₃, hz₃, hF₃, hx₃, hl₃, hd₃, hn₃, hP₃, hU₃, hm₃⟩ := key i'
  have hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt R ((Ideal.span {x i'}).comap φ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt R ((Ideal.span {x i}).comap φ) := by
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt R ((Ideal.span {ψ (C'.coord (e i'))}).comap φ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt R ((Ideal.span {ψ (C'.coord (e i))}).comap φ)
    rw [heq]
  have hzz := (hCDu z₁ j₁ τ₁ P₁ _ hz₁ hF₁ hx₁ hl₁ hd₁ hn₁ hP₁ hU₁).2 z₃ j₃ τ₃ P₃ _ hz₃ hF₃ hx₃ hl₃ hd₃ hn₃ hP₃ hU₃ hR
  have hmem : C'.coord (e i') ∈ z₃ := (hm₃ _).2 (Ideal.mem_span_singleton_self _)
  rw [hzz, hm₁] at hmem
  exact _root_.IsRegularLocalRing.notMem_span_singleton x hxm hli hii' hmem

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DistinctCoordinateContractions
