import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.NormalizationOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.LiftToIntegralClosure
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.exists_lift_to_integral_of_normal {P B N : Scheme.{u}} (g : P ⟶ B) (ν : N ⟶ B) [IsIntegralHom ν]
    [IsLocallyNoetherian P] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme P) (V : B.Opens) [IsIso (ν ∣_ V)]
    (hd : Dense ((g ⁻¹ᵁ V : P.Opens) : Set P)) : ∃ φ : P ⟶ N, φ ≫ ν = g := by
  have : IsReduced P := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isReduced_of_normal hN
  set D := g ⁻¹ᵁ V with hDdef
  let a : (D : Scheme.{u}) ⟶ N := (g ∣_ V) ≫ inv (ν ∣_ V) ≫ (ν ⁻¹ᵁ V).ι
  have ha : D.ι ≫ g = a ≫ ν := by
    simp only [a, Category.assoc]
    rw [← morphismRestrict_ι g V, ← morphismRestrict_ι ν V, IsIso.inv_hom_id_assoc]
  let a' : (D : Scheme.{u}) ⟶ pullback g ν := pullback.lift D.ι a ha
  have ha' : D.ι ≫ 𝟙 P = a' ≫ pullback.fst g ν := by rw [Category.comp_id, pullback.lift_fst]
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isIso_normalizationOfOpenToSource (𝟙 P) D hN hd
  refine ⟨inv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.normalizationOfOpenToSource (𝟙 P) D) ≫
    (D.ι ≫ 𝟙 P).normalizationDesc a' (pullback.fst g ν) ha' ≫ pullback.snd g ν, ?_⟩
  rw [Category.assoc, Category.assoc, ← pullback.condition, Scheme.Hom.normalizationDesc_comp_assoc,
    IsIso.inv_comp_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.normalizationOfOpenToSource]
  congr 1
  rw [← Scheme.Hom.normalizationDesc_comp (D.ι ≫ 𝟙 P) D.ι (𝟙 P) rfl]
  exact Category.comp_id _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.LiftToIntegralClosure
