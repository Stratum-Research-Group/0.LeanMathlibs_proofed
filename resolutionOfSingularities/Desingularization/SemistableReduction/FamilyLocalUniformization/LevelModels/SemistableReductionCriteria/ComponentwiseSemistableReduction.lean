import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.SemistableReductionAfterExtension
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def ExistsComponentwiseSemistableBlowup {O : Type u} [CommRing O] (O' : Type u) [CommRing O'] [IsLocalRing O'] [Algebra O O']
    {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (CommRingCat.of O)) : Prop :=
  IsLocallyNoetherian (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ∧
  ∃ (m : ℕ) (q : Fin m → (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))).IdealSheafData)
    (b : ∀ i, (q i).subscheme.IdealSheafData) (W : Fin m → Scheme.{u}) (π : ∀ i, W i ⟶ (q i).subscheme),
    (⨅ i, q i) = ⊥ ∧
    (∀ i, b i ≤ (⨅ (l : Fin m) (_ : l ≠ i), q l).comap (q i).subschemeι) ∧
    (∀ i, Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (π i) (b i)) ∧
    (∀ i, ∀ y ∈ (b i).support, Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))
      ((q i).subschemeι y) = IsLocalRing.closedPoint O') ∧
    ∀ i, Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable (π i ≫ (q i).subschemeι ≫
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))

def ComponentwiseToGlobalSemistableBlowup : Prop :=
  ∀ (O : Type u) [CommRing O] (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
    (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O)), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsComponentwiseSemistableBlowup O' f → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsStrictlySemistableBlowup O' f

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
