import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.PrincipalIdealSheafPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PrincipalSncFrame
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension 
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PrincipalSncFrame.spanIn_mul_of_isUnitIn {R : Subalgebra k K} {x u : K} (hu : IsUnitIn R u) : spanIn R {x * u} = spanIn R {x} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_span_singleton.2 ⟨⟨u, hu.1⟩, by simp [Subalgebra.smul_def, mul_comm]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.mem_span_singleton.2 ⟨⟨u⁻¹, hu.2.2⟩, ?_⟩
    simp only [Subalgebra.smul_def, smul_eq_mul]
    field_simp [hu.2.1]
end

variable {kb : Type u} [Field kb] {D : Type u} [CommRing D] [IsDomain D] [Algebra kb D] {n : ℕ}
  (𝒟 : (Fin n → ℤ) → Submodule kb D) [GradedAlgebra 𝒟]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PrincipalSncFrame.exists_isNormalAffineChart_spanIn_degree_zero (g : D) {d : Fin n → ℤ} (hgd : g ∈ 𝒟 d)
    (hS2 : ∀ Q : Ideal D, Q.IsPrime → ∃ (s t : D) (e : Fin n → ℤ), s ∉ Q ∧ t ∉ Q ∧ s ∈ 𝒟 e ∧ t ∈ 𝒟 (e - d))
    (hc : ToricExtension.IsNormalAffineChart (chartRing kb D)) {R : Subalgebra kb (FractionRing D)} (hR : R ∈ spec (chartRing kb D)) :
    ∃ A, ToricExtension.IsNormalAffineChart A ∧ (grading 𝒟).IsHomogeneous A ∧ R ∈ spec A ∧ spec A ⊆ spec (chartRing kb D) ∧
      ∃ S : Set (FractionRing D), S ⊆ A ∧
      (∀ f ∈ S, f ∈ (grading 𝒟).pc 0) ∧ ∀ R' ∈ spec A, principalIdealSheaf g R' = spanIn R' S := by
  obtain ⟨hle, p, hp, hpU, -⟩ := exists_isPrime_isLocalization_of_mem_spec hR
  let jR : D ≃+* chartRing kb D := (equivChartRing kb D).toRingEquiv
  obtain ⟨s, t, e, hs, ht, hse, hte⟩ := hS2 (p.comap jR) (Ideal.IsPrime.comap jR)
  have hsU : IsUnitIn R (algebraMap D (FractionRing D) s) := by
    have := (hpU (equivChartRing kb D s)).not.1 hs; rwa [not_not] at this
  have htU : IsUnitIn R (algebraMap D (FractionRing D) t) := by
    have := (hpU (equivChartRing kb D t)).not.1 ht; rwa [not_not] at this
  have hs0 : algebraMap D (FractionRing D) s ≠ 0 := hsU.2.1
  have ht0 : algebraMap D (FractionRing D) t ≠ 0 := htU.2.1
  set f : FractionRing D := algebraMap D (FractionRing D) s * algebraMap D (FractionRing D) t
    with hfdef
  have hf0 : f ≠ 0 := mul_ne_zero hs0 ht0
  have hfA : f ∈ chartRing kb D := by rw [hfdef, ← map_mul]; exact algebraMap_mem_chartRing _
  obtain ⟨hAc, hAspec⟩ := (chartAxioms_of_isNoetherianRing kb).away_chart hc hfA hf0
  have hfH : IsHomogeneous (grading 𝒟) f :=
    ⟨e + (e - d), mul_mem_piece_add 𝒟 _ _ _ _ (algebraMap_mem_piece 𝒟 hse) (algebraMap_mem_piece 𝒟 hte)⟩
  refine ⟨away (chartRing kb D) f, hAc, GradingProperties.isHomogeneous_away _ (isHomogeneous_chartRing 𝒟) hfH, ?_, ?_,
    {algebraMap D (FractionRing D) g * algebraMap D (FractionRing D) t /
      algebraMap D (FractionRing D) s}, ?_, ?_, ?_⟩
  · rw [hAspec]; exact ⟨hR, NormalAffineChart.IsUnitIn.mul hsU htU⟩
  · rw [hAspec]; exact fun R' h => h.1
  · rw [Set.singleton_subset_iff]
    have h1 : algebraMap D (FractionRing D) g * algebraMap D (FractionRing D) t /
        algebraMap D (FractionRing D) s = algebraMap D (FractionRing D) (g * t * t) * f⁻¹ := by
      rw [hfdef]; simp only [map_mul]; field_simp
    rw [h1]
    exact Subalgebra.mul_mem _ (GradingProperties.le_away _ _ (algebraMap_mem_chartRing _)) (GradingProperties.inv_mem_away _ _)
  · intro x hx
    rw [Set.mem_singleton_iff.1 hx, div_eq_mul_inv]
    have := mul_mem_piece_add 𝒟 _ _ _ _ (mul_mem_piece_add 𝒟 _ _ _ _ (algebraMap_mem_piece 𝒟 hgd) (algebraMap_mem_piece 𝒟 hte))
      (inv_mem_piece_neg 𝒟 _ _ (algebraMap_mem_piece 𝒟 hse))
    rw [show d + (e - d) + -e = 0 by abel] at this
    exact this
  · intro R' hR'
    rw [hAspec] at hR'
    have hle' : chartRing kb D ≤ R' := NormalAffineChart.le_of_mem_spec hR'.1
    have hsR : algebraMap D (FractionRing D) s ∈ R' := hle' (algebraMap_mem_chartRing s)
    have htR : algebraMap D (FractionRing D) t ∈ R' := hle' (algebraMap_mem_chartRing t)
    have hsU' : IsUnitIn R' (algebraMap D (FractionRing D) s) := NormalAffineChart.IsUnitIn.of_mul_left hR'.2 hsR htR
    have htU' : IsUnitIn R' (algebraMap D (FractionRing D) t) :=
      NormalAffineChart.IsUnitIn.of_mul_left (by rw [mul_comm]; exact hR'.2) htR hsR
    have hu : IsUnitIn R' (algebraMap D (FractionRing D) t * (algebraMap D (FractionRing D) s)⁻¹) :=
      NormalAffineChart.IsUnitIn.mul htU' (NormalAffineChart.IsUnitIn.inv hsU')
    unfold principalIdealSheaf
    rw [mul_div_assoc, div_eq_mul_inv, spanIn_mul_of_isUnitIn hu]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PrincipalSncFrame
