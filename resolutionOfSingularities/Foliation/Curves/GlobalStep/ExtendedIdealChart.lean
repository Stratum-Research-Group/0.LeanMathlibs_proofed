import Foliation.Curves.GlobalStep.LyingOverGaloisConjugate
import Foliation.Curves.GlobalStep.IntegralClosureGaloisStable
import Foliation.Curves.GlobalStep.IntegralClosureInExtension
import Foliation.Compat.Algebra.NormalizedBlowupChart
import Foliation.Compat.Algebra.NormalizedBlowupMembership

namespace Foliation.Curves.GlobalStep
open Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem isIntegral_of_le_subalgebra {S T : Subalgebra k L} (h : S ≤ T) {x : L} (hx : IsIntegral S x) : IsIntegral T x :=
  IsIntegral.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id L) (RingHom.ext fun _ => rfl) hx

theorem blc_eq_integralClosureInField [Desingularization.PerfectBaseField k] (A : Subalgebra k K) (At : Subalgebra k L) (hAt : (At : Set L) = integralClosureInField A)
    (SA : Set K) (s : K) :
    (normalizedBlowupChart At (algebraMap K L '' SA) (algebraMap K L s) : Set L) = integralClosureInField (normalizedBlowupChart A SA s) := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  ext x
  rw [SetLike.mem_coe, normalizedBlowupChart, Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff, mem_integralClosureInField_iff_isIntegral_subalgebraImageInExtension, hb.normal_val, hb.normal_val]
  have key : ∀ O : Subalgebra k L, IsValuationSubalgebra O →
      (Algebra.adjoin k ((At : Set L) ∪ (fun f => f / algebraMap K L s) '' (algebraMap K L '' SA)) ≤ O ↔
        subalgebraImageInExtension (L := L) (normalizedBlowupChart A SA s) ≤ O) := by
    intro O hO
    obtain ⟨-, hON, -⟩ := hb.val hO
    constructor
    · intro h
      have hcO : IsValuationSubalgebra (contraction (K := K) O) := fun y => by
        rcases hO (algebraMap K L y) with h1 | h1
        · exact Or.inl (mem_contraction_iff_algebraMap_mem.2 h1)
        · exact Or.inr (mem_contraction_iff_algebraMap_mem.2 (by rwa [map_inv₀]))
      have hcN := (hb.val hcO).2.1
      have hle : Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' SA) ≤ contraction (K := K) O := by
        rw [Algebra.adjoin_le_iff]
        rintro y (hy | ⟨a, ha, rfl⟩)
        · exact mem_contraction_iff_algebraMap_mem.2 (h (Algebra.subset_adjoin (Or.inl (algebraMap_mem_of_coe_eq_integralClosureInField hAt hy))))
        · refine mem_contraction_iff_algebraMap_mem.2 ?_
          rw [map_div₀]
          exact h (Algebra.subset_adjoin (Or.inr ⟨_, ⟨a, ha, rfl⟩, rfl⟩))
      have hB : normalizedBlowupChart A SA s ≤ contraction (K := K) O := NormalizedBlowupChartDescription.normalize_le hb hle hcN
      intro y hy
      obtain ⟨b, hb', rfl⟩ := mem_subalgebraImageInExtension.1 hy
      exact mem_contraction_iff_algebraMap_mem.1 (hB hb')
    · intro h
      rw [Algebra.adjoin_le_iff]
      rintro y (hy | ⟨_, ⟨a, ha, rfl⟩, rfl⟩)
      · rw [hAt, mem_integralClosureInField_iff_isIntegral_subalgebraImageInExtension] at hy
        have hAB : subalgebraImageInExtension (L := L) A ≤ subalgebraImageInExtension (L := L) (normalizedBlowupChart A SA s) :=
          Subalgebra.map_mono (NormalizedBlowupChartDescription.le_normalizedBlowupChart A SA s)
        exact hON y (isIntegral_of_le_subalgebra (hAB.trans h) hy)
      · show algebraMap K L a / algebraMap K L s ∈ O
        rw [← map_div₀]
        refine h (mem_subalgebraImageInExtension.2 ⟨a / s, ?_, rfl⟩)
        exact NormalizedBlowupChartDescription.le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))
  constructor
  · intro H O hO hle; exact H O hO ((key O hO).2 hle)
  · intro H O hO hle; exact H O hO ((key O hO).1 hle)

end

end Foliation.Curves.GlobalStep
