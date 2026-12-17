import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialHullFaces
universe u
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ}
  {ee mt : ℕ} {sb : Fin ee → k} {t : Fin mt → k} {ph : k →+* k}
variable {K : Type u} [Field K] [Algebra k K]

theorem exists_mem_spec_le_and_isUnitIn_monomial_of (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) [FaithfulSMul k K] (hFa : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartFaceIdealIsPrime k)
    (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k)) {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α : Fin r → ℤ} {A1 A R : Subalgebra k K} (T1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p A1 Q e α) (hA1A : A1 ≤ A) (hAA1 : spec A ⊆ spec A1)
    (hRA : R ∈ spec A) (hface0 : ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → q = 0)
    {Sg : Finset (Fin r → ℤ)} (hSg : AddSubmonoid.closure (Sg : Set (Fin r → ℤ)) = Q)
    (hstrat : ∀ U ⊆ Sg, ∀ b ∈ A, b ∈ spanIn R (unitMonomial e '' (U : Set (Fin r → ℤ))) →
      b ∈ spanIn A (unitMonomial e '' (U : Set (Fin r → ℤ))))
    {R'' : Subalgebra k K} (hR'' : R'' ∈ spec A) :
    ∃ ξ ∈ spec A, R ≤ ξ ∧ R'' ≤ ξ ∧ ∀ b ∈ Q, IsUnitIn ξ (unitMonomial e b) → IsUnitIn R'' (unitMonomial e b) := by
  classical
  have hAR := le_of_mem_spec hRA
  have hAR'' := le_of_mem_spec hR''
  have hQR'' : ∀ q ∈ Q, unitMonomial e q ∈ R'' := fun q hq => le_of_mem_spec (hAA1 hR'') (T1.emem _ hq)
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ R := fun q hq => le_of_mem_spec (hAA1 hRA) (T1.emem _ hq)
  have hQA : ∀ q ∈ Q, unitMonomial e q ∈ A := fun q hq => hA1A (T1.emem _ hq)
  have hSgQ : ∀ g ∈ Sg, g ∈ Q := fun g hg => by rw [← hSg]; exact AddSubmonoid.subset_closure hg
  obtain ⟨F, hF⟩ : ∃ F, F = unitFace R'' e Q hQR'' := ⟨_, rfl⟩
  have hFmem : ∀ q, q ∈ F ↔ q ∈ Q ∧ IsUnitIn R'' (unitMonomial e q) := fun q => by rw [hF]; rfl
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin r → ℤ), U = Sg.filter (fun g => g ∉ F) := ⟨_, rfl⟩
  have hset : spanIn R {x | ∃ a ∈ Q, a ∉ F ∧ x = unitMonomial e a} = spanIn R (unitMonomial e '' (U : Set _)) := by
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset
      rintro _ ⟨a, ha, haF, rfl⟩
      obtain ⟨g, hg, hgF, hag⟩ := exists_generator_not_mem_sub_mem_of_not_mem hSg F a ha haF
      have h1 : unitMonomial e a = unitMonomial e (a - g) * unitMonomial e g := by
        rw [← ToricChart.ConvexFaceDuality.unitMonomial_add, sub_add_cancel]
      rw [h1]
      exact mul_mem_spanIn (hQR _ hag) (mem_spanIn_of_mem ⟨g, by rw [hU, Finset.coe_filter]; exact ⟨hg, hgF⟩, rfl⟩)
    · apply spanIn_subset_of_subset
      rintro _ ⟨g, hg, rfl⟩
      rw [hU] at hg
      have hg' := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
      exact mem_spanIn_of_mem ⟨g, hSgQ g hg'.1, hg'.2, rfl⟩
  have hpr := isPrime_span_monomials_not_mem_face hFa hW0 hpu T1 (hAA1 hRA) F (fun q hq => ((hFmem q).1 hq).1)
    (by rw [hF]; exact mem_unitFace_of_add_mem R'' e Q hQR'') (fun a ha hu => by rw [hface0 a ha hu]; exact F.zero_mem)
  rw [hset] at hpr
  obtain ⟨P, hPdef⟩ : ∃ P : Ideal A, P = contractSpanIdeal A R hAR (unitMonomial e '' (U : Set (Fin r → ℤ))) := ⟨_, rfl⟩
  have hPmem : ∀ b : A, b ∈ P ↔ (b : K) ∈ spanIn R (unitMonomial e '' (U : Set (Fin r → ℤ))) := fun b => by
    rw [hPdef]; rfl
  have hP : P.IsPrime := by rw [hPdef]; exact isPrime_of_spanIn_isPrime hAR hpr.1 hpr.2
  obtain ⟨p'', hp'', hiff'', hR''eq, -⟩ := hB.atPrime hAR'' hR''
  obtain ⟨pR, hpR, hiffR, hReq, -⟩ := hB.atPrime hAR hRA
  have hPp'' : P ≤ p'' := by
    intro b hb
    rw [hPmem] at hb
    rw [hiff'']
    have hbA := hstrat U (by rw [hU]; exact Finset.filter_subset _ _) b b.2 hb
    have hb2 : (b : K) ∈ spanIn R'' (unitMonomial e '' (U : Set _)) := spanIn_subset_spanIn_of_le hAR'' hbA
    rw [hR''eq] at hb2 ⊢
    refine ToricChart.UnitFace.not_isUnitIn_of_mem_spanIn hp'' ?_ hb2
    rintro _ ⟨g, hg, rfl⟩
    rw [hU] at hg
    have hg' := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
    have hgR := hQR'' g (hSgQ g hg'.1)
    rw [hR''eq] at hgR
    refine ⟨hgR, fun hu => hg'.2 ((hFmem g).2 ⟨hSgQ g hg'.1, ?_⟩)⟩
    rw [hR''eq]; exact hu
  have hPpR : P ≤ pR := by
    intro b hb
    rw [hPmem] at hb
    rw [hiffR]
    intro hu
    apply hpr.1
    have h := mul_mem_spanIn hu.2.2 (show (b : K) ∈ spanIn R (unitMonomial e '' (U : Set _)) from hb)
    rwa [inv_mul_cancel₀ hu.2.1] at h
  refine ⟨localizationAt A P, ⟨P, hP, rfl⟩, le_localizationAt_of_eq_of_le hReq hPpR, le_localizationAt_of_eq_of_le hR''eq hPp'', fun b hb hu => ?_⟩
  by_contra hnu
  have hbF : b ∉ F := fun h => hnu ((hFmem b).1 h).2
  have hbP : (⟨unitMonomial e b, hQA b hb⟩ : A) ∈ P := by
    rw [hPmem, ← hset]; exact mem_spanIn_of_mem ⟨b, hb, hbF, rfl⟩
  exact ((ToricChart.UnitFace.isUnitIn_localizationAt_iff hP ⟨unitMonomial e b, hQA b hb⟩).1 hu) hbP

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart
