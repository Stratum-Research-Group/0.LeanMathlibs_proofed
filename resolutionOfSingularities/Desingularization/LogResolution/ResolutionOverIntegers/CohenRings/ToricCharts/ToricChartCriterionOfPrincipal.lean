import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RelativeUnitsAndSubalgebraChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogRegularPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwaySubalgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension KaehlerDifferential

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

theorem toricChartCriterion_of_existsToricChartOfPrincipal (hE : ExistsToricChartOfPrincipal Λ) (hbb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension.KrullDimAssociatedGradedEq.{u})
    (hreg : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.IsDomainOfRegularLocal.{u}) (hS : ExistsAwayOmegaSpanned Λ) (hCS : ToricChartOfRecentredChart Λ) : ToricChartCriterion Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K _ _ _ π A P _ Sg r c Q e α y hpu hA hSg hgen hQ hα hQA hyA hπR hαN hpR
    htR hΔ hU
  haveI : IsNoetherianRing Λ := hB.noeth
  have hBase := chartAxioms_of_isNoetherianRing Λ
  obtain ⟨s0, hs0A, hs0U, -, hπ0, hQ0, hy0, hU0⟩ := hS p κ red ee m sb t ph hB K π A P Sg Q e α y ∅ hA hSg hgen hα
    hQA hyA hπR hαN hpR htR hU Set.finite_empty (Set.empty_subset _)
  have hs00 : s0 ≠ 0 := hs0U.2.1
  obtain ⟨hA0, hspec0⟩ := hBase.away_chart hA hs0A hs00
  have hRA : localizationAt A P ∈ spec A := ⟨P, inferInstance, rfl⟩
  have hR0 : localizationAt A P ∈ spec (away A s0) := by rw [hspec0]; exact ⟨hRA, hs0U⟩
  obtain ⟨hA0R, P0, hP0, hRP0, hRloc, hRnoeth, -, hR0loc⟩ := exists_prime_eq_localizationAt_of_mem_spec hA0 hR0
  haveI := hRloc; haveI := hRnoeth; haveI := hP0
  set R := localizationAt A P with hRdef
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ R := fun q hq => hA0R (hQ0 q hq)
  have hyR : ∀ j, y j ∈ R := fun j => hA0R (hy0 j)
  have hU_R := kaehler_mem_span_D_of_le_localization (away A s0) R hA0R ⟨unitMonomial e α, hQ0 α hα.1⟩ Q e y hR0loc hU0
  have hpR' : ∃ x ∈ R, (p : K) = x * unitMonomial e α := by
    have h := hpR
    rw [hπR] at h
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨x, x.2, by rw [← hx]; rfl⟩
  obtain ⟨rb, f, pb, σ, γ, g, n, y', hr, hpσ, hdec, hgU, hbij, hG, -, hQbT, hQbS, hαb, hmem, hy'R, hmaxl, hdimq,
    hdim⟩ := exists_sharp_quotient_and_krullDim_eq p hbb R Q e α y hQ hα hQR hyR hαN hpR' hΔ hU_R
  obtain ⟨hmono, hinj⟩ := MonomialIdealWeights.logRegularMonomialUnique_of_krullDimAssociatedGradedEq hbb hreg Λ K R (Q.map pb) (recentredUnits e σ) y' hQbT hmem hy'R hmaxl hdimq hdim
  have huα : IsUnitIn R (unitMonomial e (∑ i, γ α i • g i)) := isUnitIn_unitMonomial_sum R e g hgU (γ α)
  have heq : unitMonomial e α = unitMonomial (recentredUnits e σ) (pb α) * unitMonomial e (∑ i, γ α i • g i) := by
    rw [unitMonomial_recentredUnits_projection e pb σ γ g hdec α, inv_mul_cancel_right₀ (unitMonomial_ne_zero _ _)]
  have hπb : π R = spanIn R {unitMonomial (recentredUnits e σ) (pb α)} := by rw [hπR, heq, spanIn_singleton_mul_of_isUnitIn R huα]
  let C : LogCoordinates R (π R) :=
    { r := rb, c := n, e := recentredUnits e σ, Q := Q.map pb, y := y', fg := hQbT.1, sat := hQbT.2.1, gen := hQbT.2.2,
      mem := hmem, yR := hy'R, maxl := hmaxl, dimq := hdimq, dim := hdim,
      mono := fun mm hmm hmm0 hπm => hmono (pb α) hαb.1 hαb.2 mm hmm hmm0 (by
        have h1 : unitMonomial (recentredUnits e σ) (pb α) ∈ π R := by rw [hπb]; exact Submodule.subset_span rfl
        exact hπm h1),
      inj := hinj,
      bdry := ⟨pb α, hαb.1, hαb.2, by rw [hπb, radicalIn_spanIn]; rfl⟩ }
  let Tg : Set K := Set.range (fun i => unitMonomial e (g i)) ∪ Set.range (fun i => (unitMonomial e (g i))⁻¹)
  have hTgf : Tg.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hTgR : Tg ⊆ localizationAt (away A s0) P0 := by
    rw [← hRP0]; rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (hgU i).1
    · exact (hgU i).2.2
  have hgen0 : IsGeneratedOn (away A s0) π Sg := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.isGeneratedOn_away hBase hA hs0A hs00 hgen
  have hU0' : ∀ ω : Ω[(away A s0 ⧸ Ideal.span {(⟨unitMonomial e α, hQ0 α hα.1⟩ : away A s0)})⁄ℤ], ∃ g : away A s0, g ∉ P0 ∧
      Ideal.Quotient.mk (Ideal.span {(⟨unitMonomial e α, hQ0 α hα.1⟩ : away A s0)}) g • ω ∈
        Submodule.span (away A s0 ⧸ Ideal.span {(⟨unitMonomial e α, hQ0 α hα.1⟩ : away A s0)})
          ({ω' | ∃ (q : Fin r → ℤ) (hq : q ∈ Q), ω' = D ℤ (away A s0 ⧸ Ideal.span {(⟨unitMonomial e α, hQ0 α hα.1⟩ : away A s0)})
              (Ideal.Quotient.mk _ ⟨unitMonomial e q, hQ0 q hq⟩)} ∪
            Set.range fun j => D ℤ (away A s0 ⧸ Ideal.span {(⟨unitMonomial e α, hQ0 α hα.1⟩ : away A s0)})
              (Ideal.Quotient.mk _ ⟨y j, hy0 j⟩)) := by
    intro ω
    refine ⟨1, fun h1 => hP0.ne_top ((Ideal.eq_top_iff_one _).2 h1), ?_⟩
    rw [map_one, one_smul, kaehlerD_union_range_eq_image_of_monomialParameterSet]
    exact hU0 ω
  obtain ⟨s1, hs1A0, hs1U, hTg1, hπ1, hQ1, hy1, hU1⟩ := hS p κ red ee m sb t ph hB K π (away A s0) P0 Sg Q e α y Tg
    hA0 hSg hgen0 hα hQ0 hy0 (hRP0 ▸ hπR) (hRP0 ▸ hαN) (hRP0 ▸ hpR) (hRP0 ▸ htR) hU0' hTgf hTgR
  rw [← hRP0] at hs1U
  have hs10 : s1 ≠ 0 := hs1U.2.1
  obtain ⟨hA1, hspec1⟩ := hBase.away_chart hA0 hs1A0 hs10
  have hR1 : R ∈ spec (away (away A s0) s1) := by rw [hspec1]; exact ⟨hR0, hs1U⟩
  have hgen1 : IsGeneratedOn (away (away A s0) s1) π Sg := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.isGeneratedOn_away hBase hA0 hs1A0 hs10 hgen0
  have h1R : (1 : K) ∉ π R := by
    rw [hπR]; intro h1
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 h1
    apply hαN.2
    have hx' : (x : K) * unitMonomial e α = 1 := hx
    refine ⟨hαN.1, unitMonomial_ne_zero e α, ?_⟩
    rw [inv_eq_of_mul_eq_one_left hx']; exact x.2
  obtain ⟨s2, hs2A1, hs2U, α', ⟨Tb, hTby⟩, hπ2⟩ := hE p κ red ee m sb t ph hB K π (away (away A s0) s1) R Sg hpu hA1
    hR1 hSg hgen1 (fun R' h => (hπ1 R' h).2.1) (fun R' h i => (hπ1 R' h).2.2 i) h1R ⟨unitMonomial e α, hπR⟩ C
  have hs20 : s2 ≠ 0 := hs2U.2.1
  obtain ⟨hA2, hspec2⟩ := hBase.away_chart hA1 hs2A1 hs20
  have hR2 : R ∈ spec (away (away (away A s0) s1) s2) := by rw [hspec2]; exact ⟨hR1, hs2U⟩
  have hα'Q : α' ∈ Q.map pb := Tb.αint.1
  have hα' : α' = pb α := by
    have h1 : spanIn R {unitMonomial (recentredUnits e σ) α'} = spanIn R {unitMonomial (recentredUnits e σ) (pb α)} := by
      rw [← hπb]; exact (hπ2 R hR2).symm
    obtain ⟨u, hu, hu'⟩ := exists_isUnitIn_mul_of_spanIn_eq R (hmem _ hα'Q) (hmem _ hαb.1) (unitMonomial_ne_zero _ _) h1
    exact hinj α' hα'Q (pb α) hαb.1 u hu hu'
  subst hα'
  obtain ⟨hA2R, P2, hP2, hRP2, -, -, -, -⟩ := exists_prime_eq_localizationAt_of_mem_spec hA2 hR2
  haveI := hP2
  have hle12 := le_away (away (away A s0) s1) s2
  have hQ2 : ∀ q ∈ Q, unitMonomial e q ∈ away (away (away A s0) s1) s2 := fun q hq => hle12 (hQ1 q hq)
  have hy2 : ∀ j, y j ∈ away (away (away A s0) s1) s2 := fun j => hle12 (hy1 j)
  have hU2 := kaehler_mem_span_D_of_le_localization (away (away A s0) s1) (away (away (away A s0) s1) s2) hle12 ⟨unitMonomial e α, hQ1 α hα.1⟩ Q e y
    (exists_isUnit_mul_eq_inclusion_away hs2A1 hs20) hU1
  have hunits : ∀ i, unitMonomial e (g i) ∈ away (away (away A s0) s1) s2 ∧
      (unitMonomial e (g i))⁻¹ ∈ away (away (away A s0) s1) s2 :=
    fun i => ⟨hle12 (hTg1 (Or.inl ⟨i, rfl⟩)), hle12 (hTg1 (Or.inr ⟨i, rfl⟩))⟩
  obtain ⟨T, hTy⟩ := hCS p κ red ee m sb t ph hB K (away (away (away A s0) s1) s2) P2 Q e α y pb σ γ g hpu hA2.1
    hQ hα hQ2 hy2 hr hpσ hdec hbij hG hunits (hRP2 ▸ hαN) (hRP2 ▸ hΔ) hU2 Tb
  obtain ⟨m1, hm1, heq1⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_away_away_eq hs0A hs1A0 hs00 hs10
  have hs01A : s0 * (s0 ^ m1 * s1) ∈ A := A.mul_mem hs0A hm1
  have hs010 : s0 * (s0 ^ m1 * s1) ≠ 0 := mul_ne_zero hs00 (mul_ne_zero (pow_ne_zero _ hs00) hs10)
  have hs2A' : s2 ∈ away A (s0 * (s0 ^ m1 * s1)) := heq1 ▸ hs2A1
  obtain ⟨m2, hm2, heq2⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_away_away_eq hs01A hs2A' hs010 hs20
  have hA2eq : away (away (away A s0) s1) s2 =
      away A (s0 * (s0 ^ m1 * s1) * ((s0 * (s0 ^ m1 * s1)) ^ m2 * s2)) := by rw [heq1, heq2]
  have hs01U : IsUnitIn R (s0 * (s0 ^ m1 * s1)) := isUnitIn_mul R hs0U (isUnitIn_mul R (isUnitIn_pow R hs0U m1) hs1U)
  refine ⟨_, A.mul_mem hs01A hm2, isUnitIn_mul R hs01U (isUnitIn_mul R (isUnitIn_pow R hs01U m2) hs2U),
    exists_subalgebraToricChart_of_eq p hA2eq T hTy, fun R' hR' => ?_⟩
  rw [← hA2eq, hspec2, hspec1] at hR'
  exact (hπ0 R' hR'.1.1).1

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
