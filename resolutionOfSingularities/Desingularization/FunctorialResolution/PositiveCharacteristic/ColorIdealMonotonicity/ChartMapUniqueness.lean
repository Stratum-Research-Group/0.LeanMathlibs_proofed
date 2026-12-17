import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GenericPointsAndLifts
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GoodOpensOfSubalgebras
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.ChartMapUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.chartMap_unique (hX : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)]
    (C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (φ φ' : Spec (CommRingCat.of C) ⟶ (R.tower W).Y j)
    (h1 : φ ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C)))
    (h2 : φ' ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C))) :
    φ = φ' := by
  obtain ⟨G, hiso, -, hsep, hgen⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_good_open R W hX
  have hp : φ ≫ (R.tower W).p j = φ' ≫ (R.tower W).p j := by
    rw [← cancel_mono W.variety.X.toSpecΓ, Category.assoc, Category.assoc, h1, h2]
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.isDominant_spec_algebraMap C (FractionRing Γ(W.variety.X, ⊤)) (fun a b h => Subtype.ext h)
  refine ext_of_isDominant_of_isSeparated ((R.tower W).p j) hp
    (Spec.map (CommRingCat.ofHom (algebraMap C (FractionRing Γ(W.variety.X, ⊤))))) ?_
  refine _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.eq_of_isIso_restrict ((R.tower W).p j) G _ _ (by rw [Category.assoc, Category.assoc, hp]) ?_
  apply hgen
  rw [Category.assoc, Category.assoc, h1, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.map_eq_span_singleton_of_span_eq {A : Type u} [CommRing A] [IsDomain A] (𝔞 : Ideal A) (C : Subalgebra A (FractionRing A))
    (t : FractionRing A) (htC : t ∈ C)
    (hspan : Submodule.span C (algebraMap A (FractionRing A) '' (𝔞 : Set A)) = Submodule.span C {t}) :
    Ideal.map (algebraMap A C) 𝔞 = Ideal.span {(⟨t, htC⟩ : C)} := by
  apply Submodule.map_injective_of_injective (f := Algebra.linearMap C (FractionRing A))
    (fun a b h => Subtype.ext h)
  rw [Ideal.map, Ideal.span, Ideal.span, Submodule.map_span, Submodule.map_span, Set.image_singleton,
    Set.image_image]
  convert hspan using 2
  all_goals rfl

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.ChartMapUniqueness
