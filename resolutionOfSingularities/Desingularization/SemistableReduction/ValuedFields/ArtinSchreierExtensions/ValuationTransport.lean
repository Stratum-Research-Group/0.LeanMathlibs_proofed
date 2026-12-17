import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
open scoped NNReal
open IsLocalRing

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AmbientCompletion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K']
  (e : K ≃ₐ[k] K') {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0} (he : ∀ x, v' (e x) = v x)
include he

theorem symm : ∀ x, v (e.symm x) = v' x := fun x => by rw [← he, e.apply_symm_apply]

theorem comap_eq : v'.comap (algebraMap k K') = v.comap (algebraMap k K) :=
  Valuation.ext fun c => by simp only [Valuation.comap_apply]; rw [← e.commutes c, he]

theorem isFunctionField_map (h : IsValuedFunctionFieldOverGround k v) : IsValuedFunctionFieldOverGround k v' := by
  obtain ⟨h1, h2, x, hx0, hx1⟩ := h
  refine ⟨(Algebra.EssFiniteType.iff_of_algEquiv e).1 h1, ?_, e x, by rwa [he], by rwa [he]⟩
  rw [comap_eq e he]; exact h2

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AmbientCompletion
