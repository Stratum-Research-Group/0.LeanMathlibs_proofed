import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FrobeniusConditions.TwoVariablePolynomial
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FrobeniusConditions.SubringCondition
open MvPolynomial Algebra
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction

theorem semistable_satisfies_condition : SemistableCondition.{u} := by
  intro O V _ _ _ _ x y γ e hγ hx
  let val : Fin 2 → Algebra.adjoin O {x, y} :=
    ![⟨x, Algebra.subset_adjoin (by simp)⟩, ⟨y, Algebra.subset_adjoin (by simp)⟩]
  have hval : ∀ F : MvPolynomial (Fin 2) O,
      ((aeval val F : Algebra.adjoin O {x, y}) : V) = aeval ![x, y] F := by
    intro F
    change (Algebra.adjoin O {x, y}).val (aeval val F) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    ext i
    fin_cases i <;> rfl
  have hs : Function.Surjective (aeval (R := O) val) := by
    rintro ⟨r, hr⟩
    have hr' : r ∈ (aeval ![x, y] : MvPolynomial (Fin 2) O →ₐ[O] V).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      have hrange : Set.range ![x, y] = {x, y} := by
        ext a
        simp [eq_comm, or_comm]
      rw [hrange]
      exact hr
    obtain ⟨F, rfl⟩ := hr'
    exact ⟨F, Subtype.ext (hval F)⟩
  let P : Generators O (Algebra.adjoin O {x, y}) (Fin 2) := Generators.ofSurjective val hs
  have hy : y ≠ 0 := fun h0 => hγ (by rw [← e, h0, mul_zero])
  refine CotangentHomology.firstCotangentHomology_subsingleton_hypersurface P (twoVariablePolynomial γ) ?_ 0 ?_
  · ext F
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, ← ker_semistable x y γ e hγ hx F, ← hval F]
    exact Subtype.ext_iff
  · have h1 : pderiv (0 : Fin 2) (twoVariablePolynomial γ) = X 1 := by
      simp [twoVariablePolynomial, pderiv_X]
    rw [h1]
    intro h0
    have h2 := hval (X 1)
    change ((aeval val (X 1) : Algebra.adjoin O {x, y}) : V) = _ at h2
    have h3 : aeval val (X 1 : MvPolynomial (Fin 2) O) = 0 := h0
    rw [h3] at h2
    simp at h2
    exact hy h2.symm

theorem ringCondition : BaseRing.{u} := ringCondition_of_isAlgClosedNontrivialCountableValued subring_satisfies_condition polynomial_satisfies_condition semistable_satisfies_condition

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction
