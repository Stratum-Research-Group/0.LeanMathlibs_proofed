import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom {p : ℕ} [Fact p.Prime] {E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (f : E'.EE ⟶ E.EE) : Prop :=
  Smooth f ∧ (∃ v : Γ(E'.EE, ⊤), IsUnit v ∧ f.appTop E.T = v * E'.T) ∧ E'.I = E.I.comap f

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup {S W : Scheme.{u}} (π : W ⟶ S) (I : S.IdealSheafData) : Prop :=
  ∃ (B : Scheme.{u}) (b : B ⟶ S) (ν : W ⟶ B), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b I ∧ ν ≫ b = π ∧ IsFinite ν ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W ∧ ∃ U : B.Opens, Dense (U : Set B) ∧ IsIso (ν ∣_ U) ∧ Dense ((ν ⁻¹ᵁ U : W.Opens) : Set W)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExistsLocallyCanonicalOfNormalizedBlowup : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), R.IsGenericSingular W w →
    ∀ (K I₀ : (R.localScheme W w).IdealSheafData) (Xp : Scheme.{u}) (π : Xp ⟶ R.localScheme W w), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K →
    (∀ x : Xp, IsRegularLocalRing (Xp.presheaf.stalk x)) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I₀.comap π) →
    (∀ x : R.localScheme W w, ¬ (IsDomain ((R.localScheme W w).presheaf.stalk x) ∧
      IsIntegrallyClosed ((R.localScheme W w).presheaf.stalk x)) → x ∈ I₀.support) →
    (K.support : Set (R.localScheme W w)) ⊆ I₀.support →
    (I₀.support : Set (R.localScheme W w)) ⊆ R.localSchemeToSpecStalk W w ⁻¹' {IsLocalRing.closedPoint (W.X.presheaf.stalk w)} →
    R.IsLocalInvariant W w K → R.IsLocalInvariant W w I₀ →
    ∃ J : (R.localScheme W w).IdealSheafData, R.HasRegularBlowupOverClosedPoint W w J ∧ R.IsLocalInvariant W w J

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode (p : ℕ) [Fact p.Prime] (R : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⧸
    Ideal.span {MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) - MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord (p : ℕ) [Fact p.Prime] (R : ℕ) (i : Fin 2) : Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R, ⊤) :=
  (Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr i)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleNeighborhood (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (R : ℕ) (e : E.EE ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R), IsOpenImmersion e →
    e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = E.T →
    ∀ (F : Scheme.{u}) (a b : F ⟶ E.I.subscheme), Etale a → Etale b →
      (a ≫ E.I.subschemeι ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = (b ≫ E.I.subschemeι ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) →
      (a ≫ E.I.subschemeι ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) = (b ≫ E.I.subschemeι ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) →
      ∀ z : F, ∃ (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (al be : U.EE ⟶ E.EE) (ι : U.I.subscheme ⟶ F),
        Etale al ∧ Etale be ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom al ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom be ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver U.s ∧
        IsOpenImmersion ι ∧ z ∈ Set.range ι ∧
        U.I.subschemeι ≫ al = ι ≫ a ≫ E.I.subschemeι ∧ U.I.subschemeι ≫ be = ι ≫ b ≫ E.I.subschemeι

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComp : Prop :=
  ∀ (X W₁ W₂ : Scheme.{u}) [IsNoetherian X] [IsReduced X] (π₁ : W₁ ⟶ X) (π₂ : W₂ ⟶ W₁) [IsProper π₁]
    (I : X.IdealSheafData) (J : W₁.IdealSheafData),
    IsNowhereDense (I.support : Set X) → IsNowhereDense (J.support : Set W₁) →
    (∀ x : X, x ∉ I.support → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) →
    (J.support : Set W₁) ⊆ (I.comap π₁).support →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₁ I → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₂ J → ∃ d₀ : ℕ, ∀ d ≥ d₀,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (π₂ ≫ π₁) (Scheme.Hom.ker (((I.comap π₁) ^ d * J).subschemeι ≫ π₁))

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
