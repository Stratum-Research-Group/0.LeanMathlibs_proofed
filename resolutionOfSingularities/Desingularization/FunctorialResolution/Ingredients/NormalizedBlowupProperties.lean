import Desingularization.FunctorialResolution.FunctorialBlowupTower.Defs
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe u

namespace Desingularization.FunctorialResolution.Ingredients

def integralClosureSet {A : Type u} [CommRing A] (I : Ideal A) : Set A :=
  {x | IsIntegral (reesAlgebra I) (monomial 1 x : A[X])}

def IsNormalScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

def IsNormalizedBlowup {S W : Scheme.{u}} (π : W ⟶ S) (I : S.IdealSheafData) : Prop :=
  ∃ (B : Scheme.{u}) (b : B ⟶ S) (ν : W ⟶ B), Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong b I ∧ ν ≫ b = π ∧ IsFinite ν ∧
    IsNormalScheme W ∧ ∃ U : B.Opens, Dense (U : Set B) ∧ IsIso (ν ∣_ U) ∧ Dense ((ν ⁻¹ᵁ U : W.Opens) : Set W)

def NormalSmoothAscent : Prop :=
  ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [Smooth f] [IsLocallyNoetherian Y], IsNormalScheme Y → IsNormalScheme X

def IntegralClosureIdealSmoothBaseChange : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A] [Algebra.Smooth A B]
    (I : Ideal A), Ideal.span (algebraMap A B '' integralClosureSet I) = {x | x ∈ integralClosureSet (I.map (algebraMap A B))}

def NormalizedBlowupSmoothBaseChange : Prop :=
  ∀ (X X' W : Scheme.{u}) (π : W ⟶ X) (I : X.IdealSheafData) (f : X' ⟶ X) [Smooth f] [IsLocallyNoetherian X],
    IsNormalizedBlowup π I → IsNormalizedBlowup (pullback.snd π f) (I.comap f)

def NormalizedBlowupComp : Prop :=
  ∀ (X W₁ W₂ : Scheme.{u}) [IsNoetherian X] [IsReduced X] (π₁ : W₁ ⟶ X) (π₂ : W₂ ⟶ W₁) [IsProper π₁]
    (I : X.IdealSheafData) (J : W₁.IdealSheafData),
    IsNowhereDense (I.support : Set X) → IsNowhereDense (J.support : Set W₁) →
    (∀ x : X, x ∉ I.support → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) →
    (J.support : Set W₁) ⊆ (I.comap π₁).support →
    IsNormalizedBlowup π₁ I → IsNormalizedBlowup π₂ J → ∃ d₀ : ℕ, ∀ d ≥ d₀,
      IsNormalizedBlowup (π₂ ≫ π₁) (Scheme.Hom.ker (((I.comap π₁) ^ d * J).subschemeι ≫ π₁))

def KernelFlatBaseChangeQcqs : Prop :=
  ∀ (Z Y Y' : Scheme.{u}) (f : Z ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (g : Y' ⟶ Y) [Flat g],
    (Scheme.Hom.ker f).comap g = Scheme.Hom.ker (pullback.snd f g)

def NormalizationSmoothBaseChange : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B],
    IsIntegrallyClosed (TensorProduct A B (integralClosure A (FractionRing A)))

def SmoothOfRegularOverPerfect : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A],
    (∀ (p : Ideal A) [p.IsPrime], IsRegularLocalRing (Localization.AtPrime p)) → Algebra.Smooth k A

noncomputable def specIdealSheafOfIdeal {A : Type u} [CommRing A] (I : Ideal A) : (Spec (CommRingCat.of A)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)

def NormalizedBlowupAffineCharts : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [IsReduced A] [Algebra k A]
    [Algebra.FiniteType k A] (m : ℕ) (c : Fin m → A),
    IsNowhereDense ((specIdealSheafOfIdeal (Ideal.span (Set.range c)) :
      (Spec (CommRingCat.of A)).IdealSheafData).support : Set (Spec (CommRingCat.of A))) →
    ∃ (X : Scheme.{u}) (π : X ⟶ Spec (CommRingCat.of A)),
      IsNormalizedBlowup π (specIdealSheafOfIdeal (Ideal.span (Set.range c))) ∧
      ∃ ι : ∀ i : Fin m, Spec (CommRingCat.of (integralClosure
          (Algebra.adjoin A (Set.range fun l => (algebraMap A (Localization.Away (c i)) (c l)) *
            (IsLocalization.Away.invSelf (c i) : Localization.Away (c i))))
          (FractionRing (Localization.Away (c i))))) ⟶ X,
        (∀ i, IsOpenImmersion (ι i)) ∧ (⋃ i, Set.range (ι i)) = Set.univ

end Desingularization.FunctorialResolution.Ingredients
