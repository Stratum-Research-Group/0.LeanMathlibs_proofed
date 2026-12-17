import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.SemistableReductionImplications
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def IsValuationRingOfDiscretelyValuedSubfield {k : Type u} [Field k] {O : Type u} [CommRing O] [Algebra k O] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb) (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g)
    (O' : Type u) [CommRing O'] [Algebra O O'] (j : O' →+* g.Eb) : Prop :=
  Function.Injective j ∧ (∀ a : O, j (algebraMap O O' a) = ι a) ∧
    ∀ x : g.Eb, (∃ y : O', j y = x) ↔ (x ∈ L₀.E ∧ g.vE x ≤ 1)

def ExistsStrictlySemistableBlowup {O : Type u} [CommRing O] (O' : Type u) [CommRing O'] [IsLocalRing O'] [Algebra O O']
    {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (CommRingCat.of O)) : Prop :=
  ∃ (a : (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))).IdealSheafData)
    (W : Scheme.{u})
    (π : W ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))
    (U : (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))).Opens),
    (∀ x, x ∈ U ↔ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) x ≠
        IsLocalRing.closedPoint O') ∧
    Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ (∀ x ∈ a.support, x ∉ U) ∧ IsProper π ∧ IsIso (π ∣_ U) ∧
    Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable (π ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
