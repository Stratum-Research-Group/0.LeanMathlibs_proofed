import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdaptedBases
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
import Mathlib.RingTheory.Unramified.Field
import Mathlib.LinearAlgebra.Dual.Lemmas
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds

theorem isSeparable_of_derivative_ne_zero {K A : Type u} [Field K] [Field A] [Algebra K A]
    [Algebra.EssFiniteType K A] (h : ∀ D : Derivation K A A, D = 0) : Algebra.IsSeparable K A := by
  have hfu : Algebra.FormallyUnramified K A := by
    constructor
    constructor
    intro x y
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff A (x - y)).mp fun f => ?_
    have h0 : (KaehlerDifferential.linearMapEquivDerivation K A) f = 0 := h _
    have hf : f = 0 := by
      have := congrArg (KaehlerDifferential.linearMapEquivDerivation K A).symm h0
      rwa [LinearEquiv.symm_apply_apply, map_zero] at this
    simp [hf]
  exact Algebra.FormallyUnramified.isSeparable K A

theorem exists_generator {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    (l : IntermediateField k Ω) [Algebra.EssFiniteType k l] :
    ∃ S : Finset Ω, (↑S : Set Ω) ⊆ l ∧ ∀ E : IntermediateField k Ω, (↑S : Set Ω) ⊆ E → l ≤ E := by
  classical
  refine ⟨(Algebra.EssFiniteType.finset k l).image Subtype.val, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  · intro E hE x hx
    have key : ∀ z ∈ Algebra.EssFiniteType.subalgebra k l, ((z : l) : Ω) ∈ E := by
      intro z hz
      have hle : Algebra.EssFiniteType.subalgebra k l ≤ E.toSubalgebra.comap l.val := by
        refine Algebra.adjoin_le ?_
        intro y hy
        exact hE (by simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]; exact ⟨y, hy, rfl⟩)
      exact hle hz
    obtain ⟨⟨y, t⟩, hyt⟩ := IsLocalization.mk'_surjective (Algebra.EssFiniteType.submonoid k l)
      (⟨x, hx⟩ : l)
    dsimp only at hyt
    have hs := IsLocalization.mk'_spec l y t
    rw [hyt] at hs
    have ht : IsUnit (algebraMap _ l (t : Algebra.EssFiniteType.subalgebra k l)) := t.2
    have ht0 : ((t : Algebra.EssFiniteType.subalgebra k l) : l) ≠ 0 := ht.ne_zero
    have hx' : x = ((y : l) : Ω) / (((t : Algebra.EssFiniteType.subalgebra k l) : l) : Ω) := by
      have hc := congrArg (fun z : l => (z : Ω)) hs
      simp only [IntermediateField.coe_mul] at hc
      rw [eq_div_iff (by exact_mod_cast ht0)]
      exact hc
    rw [hx']
    exact E.div_mem (key _ y.2) (key _ t.1.2)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds
