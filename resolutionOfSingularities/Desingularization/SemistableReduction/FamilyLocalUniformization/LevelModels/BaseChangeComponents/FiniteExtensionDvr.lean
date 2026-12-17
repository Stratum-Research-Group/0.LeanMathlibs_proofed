import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.DvrOfUniformizer
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.CenterOfIntegralClosure
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.SemistableReductionAfterExtension
open scoped NNReal
open IntermediateField
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.CenterIntegralClosure

section
variable {k O Eb : Type u} [Field k] [CommRing O] [IsDomain O] [Algebra k O] [Field Eb] [Algebra k Eb] (ι : O →ₐ[k] Eb)
  (E₀ E : IntermediateField k Eb) [Algebra O E] [Algebra (FractionRing O) E] [IsScalarTower O (FractionRing O) E]

theorem isAlgebraic_fractionRing (hO : ∀ a : O, ((algebraMap O E a : E) : Eb) = ι a) (hinj : Function.Injective ι)
    (hE₀ : ∀ x : Eb, x ∈ E₀ ↔ ∃ a b : O, b ≠ 0 ∧ x = ι a / ι b) (halg : ∀ x : Eb, IsAlgebraic E₀ x) (x : E) :
    IsAlgebraic (FractionRing O) x := by
  have hmem : ∀ a, ι a ∈ E₀ := fun a => (hE₀ _).2 ⟨a, 1, one_ne_zero, by simp⟩
  let ι₀ : O →+* E₀ := (ι : O →+* Eb).codRestrict E₀ hmem
  have hι₀ : Function.Injective ι₀ := fun a b h => hinj (congrArg Subtype.val h)
  let f : FractionRing O →+* E₀ := IsFractionRing.lift hι₀
  have hf : ∀ a, f (algebraMap O (FractionRing O) a) = ι₀ a := IsFractionRing.lift_algebraMap hι₀
  refine IsAlgebraic.of_ringHom_of_comp_eq (f := f) (g := (algebraMap E Eb)) (halg x) ?_ (algebraMap E Eb).injective ?_
  · rintro ⟨y, hy⟩
    obtain ⟨a, b, hb, rfl⟩ := (hE₀ y).1 hy
    refine ⟨algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) b, Subtype.ext ?_⟩
    rw [map_div₀, hf, hf]
    rfl
  · refine IsLocalization.ringHom_ext (nonZeroDivisors O) (RingHom.ext fun a => ?_)
    show (algebraMap E₀ Eb) (f (algebraMap O (FractionRing O) a)) =
      (algebraMap E Eb) (algebraMap (FractionRing O) E (algebraMap O (FractionRing O) a))
    rw [hf, ← IsScalarTower.algebraMap_apply O (FractionRing O) E]
    exact (hO a).symm

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.CenterIntegralClosure
