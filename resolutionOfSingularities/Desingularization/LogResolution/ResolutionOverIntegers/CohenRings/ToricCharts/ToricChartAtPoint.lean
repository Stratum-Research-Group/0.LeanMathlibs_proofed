import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricLogCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartFaceIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceIdealPrimality
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ChartAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood (ExistsToricChartAtPointOfToricChartIsLogRegular ExistsFacePrimeOfToricChartMonomial)
universe u

theorem existsToricChartAtPointOfChartAxioms (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : ExistsToricChartAtPointOfToricChartIsLogRegular Λ := by
  intro p _ κ _ _ red ee m sb t ph hW hB hE hG
  intro K _ _ _ π A R p' hp hpu hA hR hS hpπ htπ hPS hgood C
  have hAR : A ≤ R := (hB.spec_iff.1 hR).2.1
  by_cases h1 : (1 : K) ∈ π R
  · obtain ⟨S, -, hSA, hgen⟩ := hS
    have h1' : (1 : K) ∈ spanIn R S := by rw [← hgen R hR]; exact h1
    obtain ⟨b, hbA, hbU, hbS⟩ := (hB.span_loc (hB.spec_iff.1 hR).2).1 h1'
    rw [mul_one] at hbS
    obtain ⟨hBc, hspec⟩ := hB.away_chart hA hbA hbU.2.1
    have hoff : ∀ R' ∈ spec (away A b), R' ∈ spec A ∧ (1 : K) ∈ spanIn R' (π R') := by
      intro R' hR'
      rw [hspec] at hR'
      obtain ⟨hR'A, hbR'⟩ := hR'
      refine ⟨hR'A, ?_⟩
      have hAR' : A ≤ R' := (hB.spec_iff.1 hR'A).2.1
      have : (1 : K) ∈ π R' := by
        rw [hgen R' hR'A]
        exact one_mem_spanIn_of_isUnitIn_mem hbR' (by
          unfold spanIn at hbS ⊢; rw [SetLike.mem_coe] at hbS ⊢
          exact mem_span_of_le hAR' S hbS)
      exact Submodule.subset_span this
    have hC0 : ∀ a ∈ C.Q, a = 0 := eq_zero_of_mem_monoid_of_one_mem_spanIn C (Submodule.subset_span h1)
    have hCall : ∀ a : Fin C.r → ℤ, a = 0 := by
      intro a
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_eq_sub_of_closure_eq_top C.gen a
      rw [hC0 c₁ hc₁, hC0 c₂ hc₂, sub_zero]
    refine ⟨b, hbA, hbU, hBc, C.fg, fun a _ => ?_, fun R' hR' => ?_⟩
    · rw [hCall a]; show unitMonomial C.e 0 ∈ away A b; rw [unitMonomial_zero]; exact (away A b).one_mem
    · obtain ⟨hR'A, h1R'⟩ := hoff R' hR'
      obtain ⟨C'⟩ := hgood R' hR'A
      exact exists_logCoordinates_monomial_of_one_mem_spanIn C' h1R' C.e C.Q (fun a => by rw [hCall a, unitMonomial_zero]; exact LogRegularLocus.isUnitIn_one R')
  · obtain ⟨s, hsA, hsU, d, W, a₀, hL⟩ :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure.hasToricLogCharts_toricChartStructure hW hE K π A R hA hR hS ⟨p', hp, hpu, hpπ⟩ htπ hPS h1 C
    have hL' := hL
    obtain ⟨hBc, -, -, hgenQ, -, hmemA, -, hord, hrad⟩ := hL'
    obtain ⟨-, hspec⟩ := hB.away_chart hA hsA hsU.2.1
    refine ⟨s, hsA, hsU, hBc, C.fg, hmemA, fun R' hR' => ?_⟩
    by_cases h1' : (1 : K) ∈ spanIn R' (π R')
    · have hR'A : R' ∈ spec A := by rw [hspec] at hR'; exact hR'.1
      obtain ⟨C'⟩ := hgood R' hR'A
      have hAR' : away A s ≤ R' := (hB.spec_iff.1 hR').2.1
      have hu : IsUnitIn R' (unitMonomial C.e a₀ : K) := by
        have h1r : (1 : K) ∈ radicalIn R' (π R') := one_mem_radicalIn_of_one_mem_spanIn h1'
        rw [hrad R' hR'] at h1r
        exact isUnitIn_of_one_mem_radicalIn (hAR' (hmemA a₀ (hL.2.2.2.2.2.2.1))) h1r
      exact exists_logCoordinates_monomial_of_one_mem_spanIn C' h1' C.e C.Q
        (isUnitIn_unitMonomial_of_isUnitIn (e := C.e) (Q := C.Q) (fun a ha => hAR' (hmemA a ha)) hord hgenQ hu)
    · obtain ⟨C', φ, -, hQ, -, hU⟩ :=
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure.existsLogCoordOfLogChart_toricChartStructure hW hG K π (away A s) C.r C.c d C.e C.Q C.y W a₀ hL R' hR' h1'
      exact ⟨C', φ, hQ, hU⟩

theorem existsFacePrimeOfChartAxioms (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : ExistsFacePrimeOfToricChartMonomial Λ := by
  intro p _ κ _ _ red ee m sb t ph hW hB hE hM
  intro K _ _ _ π A R p' hp hpu hA hR hS hpπ htπ hPS C F hFQ hface
  have hF := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartFaceIdealIsPrime_of_monomialProperties Λ hM
  by_cases h1 : (1 : K) ∈ π R
  · have hC0 : ∀ a ∈ C.Q, a = 0 := eq_zero_of_mem_monoid_of_one_mem_spanIn C (Submodule.subset_span h1)
    obtain ⟨-, -, hfrac, -⟩ := hB.pt ⟨A, hA, hR⟩
    refine ⟨⊤, hB.top hfrac, fun a ha => ?_, fun R' _ => ⟨fun _ => le_top, fun _ a ha haF => ?_⟩⟩
    · exact ⟨Algebra.mem_top, unitMonomial_ne_zero C.e a, Algebra.mem_top⟩
    · exact absurd (by rw [hC0 a ha]; exact F.zero_mem) haF
  · obtain ⟨s, hsA, hsU, d, W, α, hL⟩ :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure.hasToricLogCharts_toricChartStructure hW hE K π A R hA hR hS ⟨p', hp, hpu, hpπ⟩ htπ hPS h1 C
    obtain ⟨-, -, -, -, hok, -, -, -, -⟩ := hL
    obtain ⟨hpu', ⟨T⟩⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure.nonempty_subalgebraToricChart_of_isEtaleChart hW hok
    obtain ⟨-, hspec⟩ := hB.away_chart hA hsA hsU.2.1
    have hRs : R ∈ spec (away A s) := by rw [hspec]; exact ⟨hR, hsU⟩
    have hAR : away A s ≤ R := (hB.spec_iff.1 hRs).2.1
    have hunit : ∀ a ∈ C.Q, IsUnitIn R (unitMonomial C.e a) → a ∈ F := by
      intro a ha hU
      have : a = 0 := C.inj a ha 0 C.Q.zero_mem _ hU (by
        show unitMonomial C.e a = unitMonomial C.e a * unitMonomial C.e 0
        rw [unitMonomial_zero, mul_one])
      rw [this]; exact F.zero_mem
    have hPp := hF p κ red ee m sb t ph hW K (away A s) C.Q C.e α hpu' T R hRs F hFQ hface hunit
    set P := Ideal.span {x : R | ∃ a ∈ C.Q, a ∉ F ∧ (x : K) = unitMonomial C.e a} with hPdef
    obtain ⟨-, -, -, hd, -⟩ := hM p κ red ee m sb t ph hW K (away A s) C.Q C.e α hpu' T R hRs
    have hmemR : ∀ a ∈ C.Q, unitMonomial C.e a ∈ R := fun a ha => hAR (T.emem a ha)
    refine ⟨localizationAt R P, ⟨P, hPp, rfl⟩, fun a haF => ?_, fun R' hR' => ?_⟩
    · have ha : a ∈ C.Q := hFQ haF
      change IsUnitIn (localizationAt R P) ((⟨unitMonomial C.e a, hmemR a ha⟩ : R) : K)
      rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hPp]
      intro hmem
      let E : Set (Fin C.r → ℤ) := {b | b ∈ C.Q ∧ b ∉ F}
      have hE' : IsMonoidIdeal C.Q E := ⟨fun b hb => hb.1, fun b hb c hc =>
        ⟨C.Q.add_mem hb.1 hc, fun h => hb.2 (hface b hb.1 c hc h)⟩⟩
      have hin : unitMonomial C.e a ∈ monomialSpanOfSet R C.e E := by
        have h1 : ∀ y : R, (∃ b ∈ C.Q, b ∉ F ∧ (y : K) = unitMonomial C.e b) →
            (y : K) ∈ {f | ∃ q ∈ E, f = unitMonomial C.e q} := fun y ⟨b, hb, hbF, hy⟩ => ⟨b, ⟨hb, hbF⟩, hy⟩
        have hmem' : (⟨unitMonomial C.e a, hmemR a ha⟩ : R) ∈
            Ideal.span {y : R | (y : K) ∈ {f | ∃ q ∈ E, f = unitMonomial C.e q}} :=
          Ideal.span_mono (fun y hy => h1 y hy) hmem
        exact coe_mem_spanIn_of_mem_ideal_span hmem'
      obtain ⟨b, hb, hbU, hab⟩ := ((hd E hE' a ha).1 hin)
      exact hab.2 (F.add_mem haF (hunit b hb hbU))
    · obtain ⟨P', hP', rfl⟩ := hR'
      constructor
      · intro hnon
        apply localizationAt_le_localizationAt
        rw [hPdef, Ideal.span_le]
        rintro x ⟨a, ha, haF, hx⟩
        have hx' : x = ⟨unitMonomial C.e a, hmemR a ha⟩ := Subtype.ext hx
        have := hnon a ha haF
        rw [hx']
        by_contra hn
        exact this ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hP' _).2 hn)
      · intro hle a ha haF hU
        have hUη : IsUnitIn (localizationAt R P) (unitMonomial C.e a) := ⟨hle hU.1, hU.2.1, hle hU.2.2⟩
        change IsUnitIn (localizationAt R P) ((⟨unitMonomial C.e a, hmemR a ha⟩ : R) : K) at hUη
        rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hPp] at hUη
        exact hUη (Ideal.subset_span ⟨a, ha, haF, rfl⟩)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ChartAxioms
