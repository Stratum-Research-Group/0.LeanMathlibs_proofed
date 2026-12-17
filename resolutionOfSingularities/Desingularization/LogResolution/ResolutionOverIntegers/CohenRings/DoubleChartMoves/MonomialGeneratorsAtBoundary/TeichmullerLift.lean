import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.ReadingHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TubePointLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)

universe u

namespace TeichmullerChartLift

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.TeichmullerChartLift.exists_isLift_teichmuller_of_isLift (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V) {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (j₀ : S →+* WittVector p O) (τ₀ : Fin n → O)
    (h₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j₀ τ₀) :
    ∃ (j : S →+* WittVector p O) (τ : Fin n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ ∧
      (∀ s, j s - j₀ s ∈ Ideal.span {ξ}) ∧ ∀ i, j (C.coord i) = WittVector.teichmuller p (τ i) := by
  have hon := sharpSurjectiveOfAlgClosed_of_wittIsAdicComplete V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (wittIsAdicComplete V) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormalForm V) hAC
  obtain ⟨a, w, ha, -, hξeq⟩ := id hξ
  obtain ⟨ϖ₀, hϖ₀0, hϖ₀1, hda, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.exists_common_divisor_valuation_lt_one V a a ha ha
  have hξJ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.mem_span_p_teichmuller_of_eq_add_mul hξeq hda
  have hI0 : Ideal.span ({WittVector.teichmuller p (0 : O), ξ} : Set (WittVector p O)) ≤
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} : Set (WittVector p O)) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets.span_teichmuller_zero_pair_eq, Ideal.span_le, Set.singleton_subset_iff]; exact hξJ
  have hT := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets.formalEtaleTarget_wittVector V hξ ϖ₀ 0 hϖ₀0 hϖ₀1 hI0
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets.span_teichmuller_zero_pair_eq] at hT
  let η : S →+* WittVector p O ⧸ Ideal.span {ξ} := (Ideal.Quotient.mk _).comp j₀
  have hτ : ∀ i, ∃ c : O, Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p c) = η (C.coord i) := by
    intro i
    obtain ⟨c, hc⟩ := hon ξ hξ (j₀ (C.coord i))
    exact ⟨c, (Ideal.Quotient.eq.2 hc).symm⟩
  choose τ hτ using hτ
  obtain ⟨j, hjη, hjt⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.formalEtaleLiftExists p S n _ C.fpair (WittVector p O) _ _ hT η
    (fun i => WittVector.teichmuller p (τ i)) hτ
  have hjt' : ∀ i, j (C.coord i) = WittVector.teichmuller p (τ i) := hjt
  have hcong : ∀ s, j s - j₀ s ∈ Ideal.span {ξ} := fun s => Ideal.Quotient.eq.1 (RingHom.congr_fun hjη s)
  have hprod : j (∏ i, C.coord i ^ C.α i) = WittVector.teichmuller p (∏ i, τ i ^ C.α i) := by
    simp only [map_prod, map_pow, hjt']
  obtain ⟨hTm, -, -, -, -, -, hcN, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have hv : V.v (∏ i, τ i ^ C.α i) = V.v (∏ i, τ₀ i ^ C.α i) := by
    rw [← hTm, ← hprod, hcN _ _ (hcong _)]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent V C hξ j₀ τ₀ (fun i hi => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_lift_coord V h₀ hξ i hi)
  refine ⟨j, τ, ⟨fun i _ => ⟨1, isUnit_one, by rw [hjt', mul_one]⟩, fun h => h₀.2.1 ?_, by rw [hv]; exact h₀.2.2⟩,
    hcong, hjt'⟩
  apply V.eq_zero
  rw [← hv, h, map_zero]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}
open  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization

set_option synthInstance.maxHeartbeats 400000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.TeichmullerChartLift.exists_isChartLift_of_isCenter (hAC : MonicPolynomialsHaveRoots Vp) {l : ℕ} (F : EquivariantBoundaryVariety k K l) (V : PointSpace k K)
    (hM : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) (P : UntiltPoint Vp k K t) (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube F V) (R : Subalgebra k K)
    (hRV : R ∈ V) (hcR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) V) (hRc : R ∈ spec c.A) :
    ∃ (j : c.S →+* WittVector p O) (τ : Fin c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) P j τ := by
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨hPX, hP1, -, hlt⟩ := hP
  obtain ⟨W, ⟨J, -, hWJ⟩, hVW⟩ := hM
  subst hWJ
  obtain ⟨R₀, hR₀, hd₀⟩ := exists_dominates_of_mem_normalizedBlowup (hVW.1 hRV)
  have hc₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := isCenter_of_dominates P hcR hd₀
  have hbdd : BddAbove {y | ∃ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ F.π R, y = P.seminorm f} := by
    refine ⟨1, ?_⟩
    rintro y ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
    exact (hc₁.2 f (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.subset_of_isCoherentIdeal F.var F.idl hR₁ hf)).1
  have hleX : ∀ R₁ ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ → ∀ f ∈ F.π R₁, P.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P :=
    fun R₁ hR₁ hc₁ f hf => le_csSup hbdd ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
  have hb0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P :=
    (seminorm_nonneg hC P _).trans (hleX R₀ hR₀ hc₀ _ (F.pπ R₀ hR₀))
  have hgen : ∀ R' : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R' →
      {f | ∃ R₁ ∈ F.X, Dominates R' R₁ ∧ f ∈ F.π R₁} ⊆ P.R ∧
      ∀ f ∈ {f | ∃ R₁ ∈ F.X, Dominates R' R₁ ∧ f ∈ F.π R₁}, ∃ R₁ ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ ∧ f ∈ F.π R₁ := by
    intro R' hc'
    refine ⟨?_, ?_⟩
    · rintro f ⟨R₁, hR₁, hd, hf⟩
      exact hc'.1 (hd.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.subset_of_isCoherentIdeal F.var F.idl hR₁ hf))
    · rintro f ⟨R₁, hR₁, hd, hf⟩
      exact ⟨R₁, hR₁, isCenter_of_dominates P hc' hd, hf⟩
  have hpullX : ∀ f ∈ pullback F.X F.π R, P.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by
    refine seminorm_le_of_mem_spanIn hC P hcR.1 (fun f hf => (hcR.2 f hf).1) (hgen R hcR).1 hb0 ?_
    intro t ht
    obtain ⟨R₁, hR₁, hc₁, ht⟩ := (hgen R hcR).2 t ht
    exact hleX R₁ hR₁ hc₁ t ht
  set mm : c.A := ∏ i, c.xA i ^ c.C.α i with hmm
  set g : K := (mm : K) with hg
  have hpi : pullback F.X F.π R = spanIn R {g} := c.pi R hRc
  have hgmem : g ∈ pullback F.X F.π R := by rw [hpi]; exact Submodule.subset_span rfl
  have hgR : g ∈ R := le_of_mem_spec hRc mm.2
  have ha : ∀ R₁ ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ → ∀ f ∈ F.π R₁, P.seminorm f ≤ P.seminorm g := by
    intro R₁ hR₁ hc₁ f hf
    have e := eq_of_isCenter_of_isCenter hC F.var P hR₁ hR₀ hc₁ hc₀
    subst e
    have hfm : f ∈ pullback F.X F.π R := Submodule.subset_span ⟨R₁, hR₁, hd₀, hf⟩
    rw [hpi] at hfm
    exact seminorm_le_of_mem_spanIn hC P hcR.1 (fun f hf => (hcR.2 f hf).1) (Set.singleton_subset_iff.2 (hcR.1 hgR))
      (seminorm_nonneg hC P g) (fun t ht => by rw [ht]) f hfm
  have hpos : 0 < P.seminorm g := by
    obtain ⟨A₀, hA₀c, hR₀A, hA₀X⟩ := exists_isNormalAffineChart_mem_spec F.var hR₀
    have hsp : P.R ∈ spec A₀ :=
      support_mem_spec_of_le hC F.var P hPX hA₀X ((le_of_mem_spec hR₀A).trans (hd₀.1.trans hcR.1))
    obtain ⟨S₀, -, hS₀, -, eS⟩ := F.idl A₀ hA₀c hA₀X
    have hS₀P : S₀ ⊆ P.R := fun s hs => le_of_mem_spec hsp (hS₀ hs)
    have h1 : (1 : K) ∈ spanIn P.R S₀ := by rw [← eS P.R hsp]; exact hP1
    obtain ⟨s, hs, hs0⟩ : ∃ s ∈ S₀, P.seminorm s ≠ 0 := by
      by_contra h
      push Not at h
      have := seminorm_eq_zero_of_mem_spanIn hC P hS₀P h 1 h1
      rw [seminorm_one hC P] at this
      exact one_ne_zero this
    have hsπ : s ∈ F.π R₀ := by rw [eS R₀ hR₀A]; exact Submodule.subset_span hs
    exact lt_of_lt_of_le ((seminorm_nonneg hC P s).lt_of_ne (Ne.symm hs0)) (ha R₀ hR₀ hc₀ s hsπ)
  have hglt : P.seminorm g < 1 := lt_of_le_of_lt (hpullX g hgmem) hlt
  have hA : ∀ a ∈ c.A, a ∈ P.R ∧ P.seminorm a ≤ 1 := fun a ha' =>
    ⟨hcR.1 (le_of_mem_spec hRc ha'), (hcR.2 a (le_of_mem_spec hRc ha')).1⟩
  have hxi : ∀ i ∈ c.C.xs, 0 < P.seminorm ((c.xA i : c.A) : K) := by
    intro i hi
    obtain ⟨w, hw⟩ : c.xA i ∣ mm := (dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (c.C.α_pos i hi))).trans
      (Finset.dvd_prod_of_mem (fun i => c.xA i ^ c.C.α i) (Finset.mem_univ i))
    refine (seminorm_nonneg hC P _).lt_of_ne fun h0 => ?_
    have e : g = ((c.xA i : c.A) : K) * (w : K) := by rw [hg, hw]; rfl
    rw [e, seminorm_mul hC P (hA _ (c.xA i).2).1 (hA _ w.2).1, ← h0, zero_mul] at hpos
    exact lt_irrefl _ hpos
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.exists_isChartLift_of_seminorm_monomial_lt_one Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hAC hC c P hA hxi hglt

end

end TeichmullerChartLift

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.existsTeichmullerLift_of_standingHypotheses (F₀ : InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (N : ℕ)
    (hAC : MonicPolynomialsHaveRoots Vp) (hS : StandingHypotheses p F₀ X' V Vp N) : ExistsTeichmullerLift p F₀ X' V Vp := by
  intro R c P hRV hP hcR hRc
  obtain ⟨j₀, τ₀, hL⟩ := TeichmullerChartLift.exists_isChartLift_of_isCenter hAC X'.F V hS.2.2.2 P hP R hRV hcR c hRc
  obtain ⟨j, τ, hlift, hcong, hjt⟩ := TeichmullerChartLift.exists_isLift_teichmuller_of_isLift Vp hAC c.C P.dist j₀ τ₀ hL.2.1
  refine ⟨j, τ, ⟨hL.1, hlift, fun a s hs => ?_⟩, hjt⟩
  obtain ⟨h, e⟩ := hL.2.2 a s hs
  refine ⟨h, ?_⟩
  rw [← e, Ideal.Quotient.eq.2 (hcong s)]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
