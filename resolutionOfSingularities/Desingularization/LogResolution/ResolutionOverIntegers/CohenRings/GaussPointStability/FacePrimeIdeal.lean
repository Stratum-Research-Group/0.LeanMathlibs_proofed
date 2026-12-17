import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialHullFaces
universe u
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ}
  {ee mt : ℕ} {sb : Fin ee → k} {t : Fin mt → k} {ph : k →+* k}
variable {K : Type u} [Field K] [Algebra k K]

theorem monomial_mem_of_mem_spec {A R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}
    (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p A Q e α) (hR : R ∈ spec A) {q : Fin r → ℤ} (hq : q ∈ Q) : unitMonomial e q ∈ R :=
  le_of_mem_spec hR (T.emem q hq)

theorem isPrime_span_monomials_not_mem_face (hFa : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartFaceIdealIsPrime k) [FaithfulSMul k K] 
    (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k)) {A R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p A Q e α) (hR : R ∈ spec A) (F : AddSubmonoid (Fin r → ℤ))
    (hFQ : F ≤ Q) (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F) (hU : ∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → a ∈ F) :
    (1 : K) ∉ spanIn R {x | ∃ a ∈ Q, a ∉ F ∧ x = unitMonomial e a} ∧
    ∀ f ∈ R, ∀ g ∈ R, f * g ∈ spanIn R {x | ∃ a ∈ Q, a ∉ F ∧ x = unitMonomial e a} →
      f ∈ spanIn R {x | ∃ a ∈ Q, a ∉ F ∧ x = unitMonomial e a} ∨ g ∈ spanIn R {x | ∃ a ∈ Q, a ∉ F ∧ x = unitMonomial e a} := by
  have hP := hFa p κ red ee mt sb t ph hW0 K A Q e α hpu T R hR F hFQ hface hU
  have himg : Subtype.val '' {x : R | ∃ a ∈ Q, a ∉ F ∧ (x : K) = unitMonomial e a} =
      {x | ∃ a ∈ Q, a ∉ F ∧ x = unitMonomial e a} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · rintro ⟨a, ha, haF, rfl⟩
      exact ⟨⟨unitMonomial e a, le_of_mem_spec hR (T.emem _ ha)⟩, ⟨a, ha, haF, rfl⟩, rfl⟩
  refine ⟨fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_), fun f hf g hg hfg => ?_⟩
  · rw [mem_ideal_span_iff_mem_spanIn, himg]
    exact h1
  · have h := hP.mem_or_mem (x := (⟨f, hf⟩ : R)) (y := ⟨g, hg⟩)
      (by rw [mem_ideal_span_iff_mem_spanIn, himg]; exact hfg)
    rw [mem_ideal_span_iff_mem_spanIn, mem_ideal_span_iff_mem_spanIn, himg] at h
    exact h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart
