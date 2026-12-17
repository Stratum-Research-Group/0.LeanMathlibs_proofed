import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MonomialNorms
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
open scoped NNReal IntermediateField

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

lemma norm_eq {K H : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField H] [Algebra K H] (hK : ∀ c : K, ‖algebraMap K H c‖ = ‖c‖) (y : H)
    (hy : IsIntegral K y) : ‖y‖ = spectralValue (minpoly K y) := by
  haveI := IntermediateField.isAlgebraic_adjoin_simple hy
  let f : AbsoluteValue K⟮y⟯ ℝ :=
    { toFun := fun z => ‖(z : H)‖
      map_mul' := fun a b => by simp
      nonneg' := fun a => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (a : H) b }
  have h := spectralNorm_unique_field_norm_ext (K := K) (L := K⟮y⟯) (f := f)
    (fun c => by simpa [f] using hK c) ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩
  simpa [f, spectralNorm, IntermediateField.minpoly_eq] using h

lemma norm_eq_of_minpoly {K H₁ H₂ : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedField H₁] [Algebra K H₁] [NormedField H₂] [Algebra K H₂]
    (h₁ : ∀ c : K, ‖algebraMap K H₁ c‖ = ‖c‖) (h₂ : ∀ c : K, ‖algebraMap K H₂ c‖ = ‖c‖)
    (y₁ : H₁) (y₂ : H₂) (hy : IsIntegral K y₁) (hm : minpoly K y₂ = minpoly K y₁) :
    ‖y₂‖ = ‖y₁‖ := by
  have hy2 : IsIntegral K y₂ := by
    by_contra h
    have h0 := minpoly.eq_zero h
    rw [hm] at h0
    exact minpoly.ne_zero hy h0
  rw [norm_eq h₁ y₁ hy, norm_eq h₂ y₂ hy2, hm]

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions
