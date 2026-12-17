import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TensorProduct IsLocalRing

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.IntegralClosureIdealSmoothBaseChange : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A] [Algebra.Smooth A B]
    (I : Ideal A), Ideal.span (algebraMap A B '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure I) = {x | x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure (I.map (algebraMap A B))}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.IntegralClosureSmoothTensorIsIntegrallyClosed : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B],
    IsIntegrallyClosed (TensorProduct A B (integralClosure A (FractionRing A)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.ReducedOfSmoothOverReduced : Prop :=
  ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [Smooth f] [IsReduced Y], IsReduced X

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.BlowupReducedAndDense : Prop :=
  ∀ (X Z : Scheme.{u}) (π : Z ⟶ X) (I : X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I → IsReduced X →
    IsReduced Z ∧ Dense (π ⁻¹' (I.support : Set X)ᶜ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.FromSpecStalkBaseChangeStalkIso : Prop :=
  ∀ (X Z : Scheme.{u}) (f : Z ⟶ X) (x : X) (z : (pullback f (X.fromSpecStalk x) : Scheme.{u})),
    IsIso ((pullback.fst f (X.fromSpecStalk x)).stalkMap z)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.NormalizationBlowupIntegralClosurePow : Prop :=
  ∀ (S W : Scheme.{u}) [IsNoetherian S] [IsReduced S] (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (K : S.IdealSheafData), IsNowhereDense (K.support : Set S) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ J : π.normalization.IdealSheafData,
      (∀ V : π.normalization.affineOpens,
        (J.ideal V : Set Γ(π.normalization, V)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure ((K.comap π.fromNormalization).ideal V ^ d)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π.toNormalization J

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.intrinsicSections {A : Type u} [CommRing A] (I₀ K : Ideal A) (s d : ℕ) : Set A :=
  {x | algebraMap A (integralClosure A (FractionRing A)) x ∈
    (I₀.map (algebraMap A (integralClosure A (FractionRing A)))) ^ s *
      Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure ((K.map (algebraMap A (integralClosure A (FractionRing A)))) ^ d))}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.IsIntrinsicIdeal {S : Scheme.{u}} (a I₀ K : S.IdealSheafData) (s d : ℕ) : Prop :=
  ∀ U : S.affineOpens, (a.ideal U : Set Γ(S, U.1)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.intrinsicSections (I₀.ideal U) (K.ideal U) s d

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.NormalizationEquivIntegralClosure : Prop :=
  ∀ (S X : Scheme.{u}) [IsNoetherian S] [IsReduced S] (π : X ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (K : S.IdealSheafData), IsNowhereDense (K.support : Set S) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K → ∀ U : S.affineOpens,
    ∃ φ : Γ(π.normalization, π.fromNormalization ⁻¹ᵁ U.1) ≃+*
        integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)),
      ∀ x, φ ((π.fromNormalization.app U.1).hom x) = algebraMap _ _ x

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.IntrinsicIdealLocalBaseChange : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X) (y : Y.X)
    (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y W) (ha : a.f y = w) (J I₀ K : (R.localScheme W w).IdealSheafData) (s d : ℕ),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.IsIntrinsicIdeal J I₀ K s d →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.IsIntrinsicIdeal (J.comap (R.localSchemeMapOfEq a y w ha)) (I₀.comap (R.localSchemeMapOfEq a y w ha)) (K.comap (R.localSchemeMapOfEq a y w ha)) s d

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.LocalNoetherianReduced : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X),
    IsNoetherian (R.localScheme W w) ∧ IsReduced (R.localScheme W w)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.LocalClosedFiberNowhereDense : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), R.IsGenericSingular W w →
    IsNowhereDense (R.localSchemeToSpecStalk W w ⁻¹' {IsLocalRing.closedPoint (W.X.presheaf.stalk w)})

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.LocalIntegralClosureFinite : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X) (U : (R.localScheme W w).affineOpens),
    Module.Finite Γ(R.localScheme W w, U.1) (integralClosure Γ(R.localScheme W w, U.1) (FractionRing Γ(R.localScheme W w, U.1)))

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
