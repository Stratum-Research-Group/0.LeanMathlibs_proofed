import Desingularization.SemistableReduction.ResidueCharP.LogChartBlowups.SemistableLogCharts
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def SemistableBlowupOverExtension {O : Type u} [CommRing O] (O' : Type u) [CommRing O'] [IsLocalRing O'] [Algebra O O']
    {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (CommRingCat.of O)) : Prop :=
  ∃ (a : (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))).IdealSheafData)
    (W : Scheme.{u})
    (π : W ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))
    (U : (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))).Opens),
    (∀ x, x ∈ U ↔ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) x ≠
        IsLocalRing.closedPoint O') ∧
    Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ (∀ x ∈ a.support, x ∉ U) ∧ IsProper π ∧ IsIso (π ∣_ U) ∧
    Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable (π ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ∧
    IsLocallyEtaleOverStandardSemistableModel O' (π ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))

def ComponentwiseSemistableBlowup {O : Type u} [CommRing O] (O' : Type u) [CommRing O'] [IsLocalRing O'] [Algebra O O']
    {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (CommRingCat.of O)) : Prop :=
  IsLocallyNoetherian (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ∧
  ∃ (m : ℕ) (q : Fin m → (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))).IdealSheafData)
    (b : ∀ i, (q i).subscheme.IdealSheafData) (W : Fin m → Scheme.{u}) (π : ∀ i, W i ⟶ (q i).subscheme),
    (⨅ i, q i) = ⊥ ∧
    (∀ i, b i ≤ (⨅ (l : Fin m) (_ : l ≠ i), q l).comap (q i).subschemeι) ∧
    (∀ i, Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (π i) (b i)) ∧
    (∀ i, ∀ y ∈ (b i).support, Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))
      ((q i).subschemeι y) = IsLocalRing.closedPoint O') ∧
    (∀ i, Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable (π i ≫ (q i).subschemeι ≫
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))) ∧
    ∀ i, IsLocallyEtaleOverStandardSemistableModel O' (π i ≫ (q i).subschemeι ≫
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))

def ComponentwiseSemistableImpliesSemistableBlowup : Prop :=
  ∀ (O : Type u) [CommRing O] (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
    (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O)), ComponentwiseSemistableBlowup O' f → SemistableBlowupOverExtension O' f

end Desingularization.SemistableReduction.LevelIdeals
