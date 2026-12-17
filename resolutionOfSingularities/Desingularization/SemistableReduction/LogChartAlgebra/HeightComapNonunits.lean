import Desingularization.SemistableReduction.LogChartAlgebra.LogChartMonomials
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem height_le_height_comap_of_nonUnits_le_span (hB : SubalgebraSpectrumProperties k) {A R P : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (hPA : P ≤ A)
    [IsNoetherianRing P] [IsNoetherianRing A] {G0 : Set K} (hG0P : G0 ⊆ P) (hmax : Desingularization.LogRegularModels.nonUnits R ⊆ Desingularization.LogRegularModels.spanIn R G0)
    (hG0 : G0 ⊆ Desingularization.LogRegularModels.nonUnits R) (p : Ideal A) [p.IsPrime] (hp : ∀ a : A, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R a) :
    p.height ≤ (p.comap (Subalgebra.inclusion hPA)).height := by
  classical
  have hloc : IsLocalizationOf A R := (hB.spec_iff.1 hR).2
  have hAR : A ≤ R := hloc.1
  set φ := Subalgebra.inclusion hPA
  set q := p.comap φ with hq
  obtain ⟨s, hs, hcard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing q
  have hsq : (Ideal.span (s : Set P)) ≤ q := hs.1.2
  have hG0q : ∀ g (hg : g ∈ G0), (⟨g, hG0P hg⟩ : P) ∈ q := by
    intro g hg
    show φ ⟨g, hG0P hg⟩ ∈ p
    rw [hp]; exact (hG0 hg).2
  have hmin : p ∈ (Ideal.span ((s.image φ : Finset A) : Set A)).minimalPrimes := by
    refine ⟨⟨inferInstance, ?_⟩, fun p' hp' hle => ?_⟩
    · rw [Ideal.span_le]
      intro z hz
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact hsq (Ideal.subset_span hw)
    · obtain ⟨hp'prime, hp'le⟩ := hp'
      have hq' : q ≤ p'.comap φ := by
        have h1 : Ideal.span (s : Set P) ≤ p'.comap φ := by
          rw [Ideal.span_le]
          intro w hw
          exact hp'le (Ideal.subset_span (by simp only [Finset.coe_image]; exact ⟨w, hw, rfl⟩))
        have h2 : p'.comap φ ≤ q := Ideal.comap_mono hle
        exact hs.2 ⟨Ideal.comap_isPrime φ p', h1⟩ h2
      intro x hx
      have hxN : (x : K) ∈ Desingularization.LogRegularModels.nonUnits R := ⟨hAR x.2, (hp x).1 hx⟩
      obtain ⟨b, hbA, hbU, hbx⟩ := (hB.span_loc hloc).1 (hmax hxN)
      have hG0A : G0 ⊆ A := fun g hg => hPA (hG0P hg)
      have hbxA : b * (x : K) ∈ A := A.mul_mem hbA x.2
      rw [mem_spanIn_iff_mem_span hG0A hbxA] at hbx
      have hspan : Ideal.span ((Subtype.val : A → K) ⁻¹' G0) ≤ p' := by
        rw [Ideal.span_le]
        intro z hz
        have := hq' (hG0q z hz)
        exact this
      have hprod : (⟨b, hbA⟩ : A) * x ∈ p' := by
        have := hspan hbx
        convert this using 1
      have hbp : (⟨b, hbA⟩ : A) ∉ p' := by
        intro h
        exact ((hp ⟨b, hbA⟩).1 (hle h)) hbU
      exact (hp'prime.mem_or_mem hprod).resolve_left hbp
  calc p.height ≤ ((s.image φ).card : ℕ∞) := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
    _ ≤ (s.card : ℕ∞) := by exact_mod_cast Finset.card_image_le
    _ = q.height := hcard

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts
