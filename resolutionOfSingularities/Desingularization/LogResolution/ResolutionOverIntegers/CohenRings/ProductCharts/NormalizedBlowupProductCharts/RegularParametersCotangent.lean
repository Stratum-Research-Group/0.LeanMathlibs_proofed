import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.PolynomialLocalizationHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.PolynomialLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent

open IsLocalRing

universe u

section
variable {A : Type*} [CommRing A] [IsLocalRing A]

theorem sum_smul_toCotangent {s : ℕ} (x : Fin s → A) (h : ∀ l, x l ∈ maximalIdeal A) (c : Fin s → A) :
    ∑ l, residue A (c l) • (maximalIdeal A).toCotangent ⟨x l, h l⟩ =
      (maximalIdeal A).toCotangent ⟨∑ l, c l * x l, Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (h l)⟩ := by
  have hterm : ∀ l, residue A (c l) • (maximalIdeal A).toCotangent ⟨x l, h l⟩ =
      (maximalIdeal A).toCotangent (c l • ⟨x l, h l⟩) := by
    intro l
    rw [map_smul]
    exact algebraMap_smul (ResidueField A) (c l) _
  simp only [hterm, ← map_sum]
  congr 1
  ext
  simp [smul_eq_mul]

theorem isPartOfRegularSystemOfParameters_iff_mem_maximalIdeal_sq {s : ℕ} (x : Fin s → A) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x ↔ (∀ l, x l ∈ maximalIdeal A) ∧
    ∀ c : Fin s → A, ∑ l, c l * x l ∈ maximalIdeal A ^ 2 → ∀ l, c l ∈ maximalIdeal A := by
  constructor
  · rintro ⟨h, hli⟩
    refine ⟨h, fun c hc l => ?_⟩
    rw [Fintype.linearIndependent_iff] at hli
    have hz := hli (fun l => residue A (c l))
      (by rw [sum_smul_toCotangent x h c, Ideal.toCotangent_eq_zero]; exact hc) l
    exact (residue_eq_zero_iff _).1 hz
  · rintro ⟨h, hc⟩
    refine ⟨h, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    choose c hcg using fun l => residue_surjective (R := A) (g l)
    have hg' : g = fun l => residue A (c l) := funext fun l => (hcg l).symm
    subst hg'
    rw [sum_smul_toCotangent x h c, Ideal.toCotangent_eq_zero] at hg
    exact (residue_eq_zero_iff _).2 (hc c hg l)

end

end AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
