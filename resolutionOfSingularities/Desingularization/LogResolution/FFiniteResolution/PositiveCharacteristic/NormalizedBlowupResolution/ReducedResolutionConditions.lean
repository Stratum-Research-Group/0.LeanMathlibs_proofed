import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.NormalizedBlowupResolutionConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
open Desingularization.SingleBlowup
universe u

def supportCompl {X : Scheme.{u}} (I : X.IdealSheafData) : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩

variable (k : Type u) [Field k]

def ExistsSimpleNormalCrossingsResolvingBlowupWithCenter : Prop := ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [IsSeparated f]
  [LocallyOfFiniteType f] [QuasiCompact f] (I₀ e : X.IdealSheafData),
  (∀ x, ¬ IsRegularLocalRing (X.presheaf.stalk x) → x ∈ I₀.support) → genericPoint X ∉ I₀.support →
  (e.support : Set X) ⊆ I₀.support →
  ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), Desingularization.Blowup.IsBlowupAlongIdealSheaf π a ∧ a ≤ e ∧
    (a.support : Set X) ⊆ I₀.support ∧ IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧
    IsProper π ∧ IsIso (π ∣_ supportCompl I₀) ∧ Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement W (π ⁻¹ᵁ supportCompl I₀)

def BlowupOfSplitIdealIsSigma : Prop := ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (m : ℕ) (q : Fin m → X.IdealSheafData)
  (a : X.IdealSheafData) (W : Fin m → Scheme.{u}) (π : ∀ i, W i ⟶ (q i).subscheme),
  (⨅ i, q i) = ⊥ → a = (⨆ i, (a ⊓ ⨅ (k : Fin m) (_ : k ≠ i), q k)) →
  (∀ i, Desingularization.Blowup.IsBlowupAlongIdealSheaf (π i) (a.comap (q i).subschemeι)) →
  Desingularization.Blowup.IsBlowupAlongIdealSheaf (Sigma.desc fun i => π i ≫ (q i).subschemeι) a

def ExtensionByZeroOfComponentIdeals : Prop := ∀ (X : Scheme.{u}) (m : ℕ) (q : Fin m → X.IdealSheafData)
  (b : ∀ i, (q i).subscheme.IdealSheafData),
  (∀ i, b i ≤ (⨅ (k : Fin m) (_ : k ≠ i), q k).comap (q i).subschemeι) →
  (∀ i, (⨆ j, ((b j).map (q j).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ j), q k)).comap (q i).subschemeι = b i) ∧
  (⨆ j, ((b j).map (q j).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ j), q k)) =
    ⨆ i, ((⨆ j, ((b j).map (q j).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ j), q k)) ⊓ ⨅ (k : Fin m) (_ : k ≠ i), q k)

def IrreducibleComponentsRegularLocus : Prop := ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [IsReduced X] [IsSeparated f]
  [LocallyOfFiniteType f] [QuasiCompact f],
  ∃ (m : ℕ) (Z : Fin m → Closeds X),
    (∀ i, IsIntegral (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme) ∧
    (⨅ i, Scheme.IdealSheafData.vanishingIdeal (Z i)) = ⊥ ∧ (∀ x : X, ∃ i, x ∈ Z i) ∧
    IsOpen {x : X | IsRegularLocalRing (X.presheaf.stalk x)} ∧
    Dense {x : X | IsRegularLocalRing (X.presheaf.stalk x)} ∧
    ∀ i (y : (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme),
      (IsRegularLocalRing (X.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι.base y)) ↔
        (IsRegularLocalRing ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme.presheaf.stalk y) ∧
          ∀ j ≠ i, (Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι.base y ∉ Z j))

def ExistsSncResolvingBlowupOfReduced : Prop := ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [IsReduced X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      Desingularization.Blowup.IsBlowupAlongIdealSheaf π a ∧ (a.support : Set X) ⊆ Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus X ∧
      (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      Dense (U : Set X) ∧ IsIso (π ∣_ U) ∧ (∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)) ∧
      Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement W (π ⁻¹ᵁ U)

def SplitOfEffectiveCartierPullback : Prop := ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (m : ℕ) (q : Fin m → X.IdealSheafData)
  (a : X.IdealSheafData) (T : Scheme.{u}) (g : T ⟶ X),
  (⨅ i, q i) = ⊥ → a = (⨆ i, (a ⊓ ⨅ (k : Fin m) (_ : k ≠ i), q k)) → Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap g) →
  ∃ V : Fin m → T.Opens, (∀ t : T, ∃ i, t ∈ V i) ∧ (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧
    (∀ i, q i ≤ ((V i).ι ≫ g).ker) ∧ ∀ i (V' : T.Opens), q i ≤ (V'.ι ≫ g).ker → V' ≤ V i

end Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
