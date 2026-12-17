import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open scoped NNReal

universe u

namespace Desingularization

def IsEffectiveCartier {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def IsBlowup {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  IsEffectiveCartier (I.comap π) ∧
    ∀ (T : Scheme.{u}) (g : T ⟶ X), IsEffectiveCartier (I.comap g) → ∃! h : T ⟶ X', h ≫ π = g

noncomputable abbrev affineBlowupAlgebra {R : Type u} [CommRing R] {m : ℕ} (g : Fin m → R) (i : Fin m) :
    Subalgebra R (Localization.Away (g i)) :=
  Algebra.adjoin R (Set.range fun k => IsLocalization.mk' (Localization.Away (g i)) (g k)
    (⟨g i, Submonoid.mem_powers _⟩ : Submonoid.powers (g i)))

def HasAffineBlowupCharts {X W : Scheme.{u}} (π : W ⟶ X) (J : X.IdealSheafData) : Prop :=
  ∀ U : X.affineOpens, ∃ (m : ℕ) (g : Fin m → Γ(X, U.1)),
    Ideal.span (Set.range g) = J.ideal U ∧
    ∃ V : Fin m → W.Opens, (⨆ i, V i) = π ⁻¹ᵁ U.1 ∧
      ∀ i, ∃ e : (V i).toScheme ≅ Spec (CommRingCat.of (affineBlowupAlgebra g i)),
        e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (affineBlowupAlgebra g i))) ≫
          U.2.fromSpec = (V i).ι ≫ π

def BlowupChartsTheorem : Prop :=
  ∀ (X W : Scheme.{u}) [IsLocallyNoetherian X] (π : W ⟶ X) (J : X.IdealSheafData), IsBlowup π J →
    HasAffineBlowupCharts π J

def BlowupExistenceTheorem : Prop :=
  ∀ (X : Scheme.{u}) (I : X.IdealSheafData), ∃ (W : Scheme.{u}) (π : W ⟶ X), IsBlowup π I

def BlowupProperTheorem : Prop :=
  ∀ (X W : Scheme.{u}) [IsNoetherian X] (π : W ⟶ X) (J : X.IdealSheafData), IsBlowup π J → IsProper π

def IsRegular (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

def singularLocus (X : Scheme.{u}) : Set X :=
  {x | ¬ IsRegularLocalRing (X.presheaf.stalk x)}

def IsRegularSystemOfParameters (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def IsStrictNormalCrossingsAt {Y : Scheme.{u}} (D : Y.IdealSheafData) (y : Y) : Prop :=
  IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      IsRegularSystemOfParameters (Y.presheaf.stalk y) n (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def IsStrictNormalCrossings {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsStrictNormalCrossingsAt D y

noncomputable def idealAt {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U)

def HasGeometricallyRegularFibers (A : Type u) (B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∀ (P : Ideal A) [P.IsPrime] (K : Type u) [Field K] [Algebra P.ResidueField K] [Algebra A K]
    [IsScalarTower A P.ResidueField K], (⊤ : IntermediateField P.ResidueField K).FG →
    IsNoetherianRing (B ⊗[A] K) ∧
      ∀ (Q : Ideal (B ⊗[A] K)) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)

def IsQuasiExcellentRing (A : Type u) [CommRing A] : Prop :=
  IsNoetherianRing A ∧
  (∀ (P : Ideal A) [P.IsPrime],
    Module.Flat (Localization.AtPrime P)
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)) ∧
    HasGeometricallyRegularFibers (Localization.AtPrime P)
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P))) ∧
  (∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra.FiniteType A B],
    IsOpen {Q : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)})

def IsQuasiExcellent (X : Scheme.{u}) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ IsQuasiExcellentRing Γ(X, U.1)

def HasFFiniteResidueFieldAt (X : Scheme.{u}) (x : X) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP (X.residueField x) p], (frobenius (X.residueField x) p).Finite

def IsStrictLogResolution {X W : Scheme.{u}} (B : TopologicalSpace.Closeds X) (J : X.IdealSheafData)
    (π : W ⟶ X) : Prop :=
  (J.support : Set X) ⊆ B ∧ IsBlowup π J ∧ IsProper π ∧ IsRegular W ∧
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
      ⟨π.base ⁻¹' (B : Set X), IsClosed.preimage π.base.hom.continuous B.2⟩) ∧
    (∀ x : X, IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) x →
      ∃ f ∈ nonZeroDivisors (X.presheaf.stalk x), idealAt J x = Ideal.span {f}) ∧
    ∃ U : X.Opens, (U : Set X) = {x : X | IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) x} ∧
      IsIso (π ∣_ U)

def StrictLogResolutionTheorem : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], IsQuasiExcellent X → IsReduced X →
    ∀ B : TopologicalSpace.Closeds X, singularLocus X ⊆ B → interior (B : Set X) = ∅ →
      (∀ x ∈ (B : Set X), HasFFiniteResidueFieldAt X x) →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), IsStrictLogResolution B J π

def ResolutionTheorem : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], IsQuasiExcellent X → IsReduced X →
    (∀ x ∈ singularLocus X, HasFFiniteResidueFieldAt X x) →
    ∃ U : X.Opens, (U : Set X) = (singularLocus X)ᶜ ∧ Dense (U : Set X) ∧
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
        (J.support : Set X) ⊆ singularLocus X ∧ IsBlowup π J ∧ IsProper π ∧ IsRegular W ∧
        IsIso (π ∣_ U) ∧
        IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
          ⟨π.base ⁻¹' (U : Set X)ᶜ, IsClosed.preimage π.base.hom.continuous U.isOpen.isClosed_compl⟩)

def LogResolutionOfPairsTheorem : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], IsQuasiExcellent X → IsReduced X →
    ∀ Z : TopologicalSpace.Closeds X, interior (Z : Set X) = ∅ →
      (∀ x ∈ (Z : Set X) ∪ singularLocus X, HasFFiniteResidueFieldAt X x) →
      ∃ (U : X.Opens) (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
        (U : Set X) = ((Z : Set X) ∪ singularLocus X)ᶜ ∧
        (J.support : Set X) ⊆ (Z : Set X) ∪ singularLocus X ∧ IsBlowup π J ∧ IsProper π ∧ IsRegular W ∧
        IsIso (π ∣_ U) ∧
        IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
          ⟨π.base ⁻¹' (U : Set X)ᶜ, IsClosed.preimage π.base.hom.continuous U.isOpen.isClosed_compl⟩)

def PrincipalizationTheorem : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], IsQuasiExcellent X → IsReduced X →
    (∀ x : X, HasFFiniteResidueFieldAt X x) →
    ∀ I : X.IdealSheafData,
      ∃ (U : X.Opens) (X₁ W : Scheme.{u}) (π₁ : X₁ ⟶ X) (J : X₁.IdealSheafData) (π₂ : W ⟶ X₁),
        (U : Set X) = ((I.support : Set X) ∪ singularLocus X)ᶜ ∧
        IsBlowup π₁ I ∧ IsBlowup π₂ J ∧ (∀ y ∈ J.support, π₁ y ∉ U) ∧
        IsProper (π₂ ≫ π₁) ∧ IsRegular W ∧ IsIso ((π₂ ≫ π₁) ∣_ U) ∧
        IsEffectiveCartier (I.comap (π₂ ≫ π₁)) ∧
        IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
          ⟨(π₂ ≫ π₁).base ⁻¹' (U : Set X)ᶜ,
            IsClosed.preimage (π₂ ≫ π₁).base.hom.continuous U.isOpen.isClosed_compl⟩)

def DominatesLocalRingAt {X : Scheme.{u}} [IsIntegral X] (V : ValuationSubring X.functionField) (x : X) : Prop :=
  ∀ a : X.presheaf.stalk x,
    (X.presheaf.stalkSpecializes (genericPoint_specializes x)).hom a ∈ V ∧
      (a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) →
        V.valuation ((X.presheaf.stalkSpecializes (genericPoint_specializes x)).hom a) < 1)

def HasCenterAt {X W : Scheme.{u}} [IsIntegral X] (V : ValuationSubring X.functionField) (π : W ⟶ X) (w : W) :
    Prop :=
  ∃ c : Spec (CommRingCat.of V) ⟶ W,
    Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ c ≫ π = X.fromSpecStalk (genericPoint X) ∧
      c (IsLocalRing.closedPoint V) = w

def LocalUniformizationTheorem : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X], IsQuasiExcellent X →
    (∀ y ∈ singularLocus X, HasFFiniteResidueFieldAt X y) →
    ∀ (V : ValuationSubring X.functionField) (x : X), DominatesLocalRingAt V x →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (w : W),
        (J.support : Set X) ⊆ singularLocus X ∧ IsBlowup π J ∧ HasCenterAt V π w ∧ π w = x ∧
          IsRegularLocalRing (W.presheaf.stalk w)

def LogResolutionOver (R : Type u) [CommRing R] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    [IsReduced X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∀ B : TopologicalSpace.Closeds X, singularLocus X ⊆ B → interior (B : Set X) = ∅ →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), IsStrictLogResolution B J π

def ResolutionOver (R : Type u) [CommRing R] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    [IsReduced X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (S : TopologicalSpace.Closeds X) (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
      (S : Set X) = singularLocus X ∧ IsStrictLogResolution S J π

def LogResolutionOverQuasiExcellent : Prop :=
  ∀ (R : Type u) [CommRing R], IsQuasiExcellentRing R →
    (∀ x : Spec (CommRingCat.of R), HasFFiniteResidueFieldAt (Spec (CommRingCat.of R)) x) →
    LogResolutionOver R

def LogResolutionPerfectCharP : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p], LogResolutionOver k

def ResolutionPerfectCharP : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p], ResolutionOver k

def LogResolutionFFiniteField : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p], (frobenius k p).Finite → LogResolutionOver k

def ResolutionFFiniteField : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p], (frobenius k p).Finite → ResolutionOver k

def LogResolutionCharZeroField : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k], LogResolutionOver k

def ResolutionCharZeroField : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k], ResolutionOver k

def LogResolutionNumberField : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], LogResolutionOver K

def ResolutionNumberField : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], ResolutionOver K

def LogResolutionInt : Prop := LogResolutionOver (ULift.{u} ℤ)

def ResolutionInt : Prop := ResolutionOver (ULift.{u} ℤ)

def LogResolutionRingOfIntegers : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], LogResolutionOver (NumberField.RingOfIntegers K)

def ResolutionRingOfIntegers : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], ResolutionOver (NumberField.RingOfIntegers K)

def LogResolutionWittVectors : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [PerfectField k] [CharP k p], LogResolutionOver (WittVector p k)

def ResolutionWittVectors : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [PerfectField k] [CharP k p], ResolutionOver (WittVector p k)

def LogResolutionCompleteDVRCharZero : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O],
    IsAdicComplete (IsLocalRing.maximalIdeal O) O →
    (∀ (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p],
      (frobenius (IsLocalRing.ResidueField O) p).Finite) →
    LogResolutionOver O

def ResolutionCompleteDVRCharZero : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O],
    IsAdicComplete (IsLocalRing.maximalIdeal O) O →
    (∀ (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p],
      (frobenius (IsLocalRing.ResidueField O) p).Finite) →
    ResolutionOver O

def LogResolutionPadicIntegers : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], LogResolutionOver ℤ_[p]

def ResolutionPadicIntegers : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ResolutionOver ℤ_[p]

def StrictNormalCrossingsModelRingOfIntegers : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers K))) [IsIntegral X] [Flat f] [IsProper f]
    (T : Finset (Ideal (NumberField.RingOfIntegers K))),
    (∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥) →
    (∀ x : X, (f x).asIdeal ∉ T → IsRegularLocalRing (X.presheaf.stalk x)) →
    ∃ (B : TopologicalSpace.Closeds X) (U : X.Opens) (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
      (B : Set X) = {x | (f x).asIdeal ∈ T} ∧ (U : Set X) = {x | (f x).asIdeal ∉ T} ∧
      (J.support : Set X) ⊆ B ∧ IsBlowup π J ∧ IsProper π ∧ IsRegular W ∧ IsIso (π ∣_ U) ∧
      IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
        ⟨π.base ⁻¹' (B : Set X), IsClosed.preimage π.base.hom.continuous B.2⟩)

abbrev NormalCrossingModel (O : Type u) [CommRing O] (r : ℕ) (ϖ : O) : Type u :=
  MvPolynomial (Fin (r + 1)) O ⧸
    Ideal.span {(∏ i : Fin (r + 1), (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) O)) - MvPolynomial.C ϖ}

abbrev StandardSemistableModel (O : Type u) [CommRing O] (r s : ℕ) (ϖ : O) : Type u :=
  MvPolynomial (Fin s) (NormalCrossingModel O r ϖ)

def IsRegularSemistable {W S : Scheme.{u}} (g : W ⟶ S) : Prop :=
  ∀ w : W, IsRegularLocalRing (W.presheaf.stalk w) ∧
    ∀ ϖ : S.presheaf.stalk (g w), Irreducible ϖ →
      ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (I : Finset (Fin m)) (e : (W.presheaf.stalk w)ˣ),
        I.Nonempty ∧ Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (W.presheaf.stalk w) ∧
        ringKrullDim (W.presheaf.stalk w) = m ∧
        (g.stalkMap w).hom ϖ = (e : W.presheaf.stalk w) * ∏ i ∈ I, z i

def IsLocallyStandardSemistable (O : Type u) [CommRing O] {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of O)) :
    Prop :=
  ∀ w : W, ∃ (V : W.Opens) (r s : ℕ) (ϖ : O)
    (h : (V : Scheme.{u}) ⟶ Spec (CommRingCat.of (StandardSemistableModel O r s ϖ))),
    w ∈ V ∧ Irreducible ϖ ∧ Etale h ∧
    h ≫ Spec.map (CommRingCat.ofHom (algebraMap O (StandardSemistableModel O r s ϖ))) = V.ι ≫ g

def SemistableReduction (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
    Smooth (Limits.pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) →
    ∃ (E : Type u) (_ : Field E) (_ : Algebra O E) (_ : Algebra (FractionRing O) E)
      (_ : IsScalarTower O (FractionRing O) E) (_ : FiniteDimensional (FractionRing O) E)
      (M : Ideal (integralClosure O E)) (_ : M.IsMaximal)
      (_ : IsDiscreteValuationRing (Localization.AtPrime M))
      (J : (Limits.pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M))))).IdealSheafData)
      (W : Scheme.{u})
      (π : W ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M)))))
      (U : (Limits.pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M))))).Opens),
      (∀ x, x ∈ U ↔ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M)))) x ≠
          IsLocalRing.closedPoint (Localization.AtPrime M)) ∧
      IsBlowup π J ∧ (∀ x ∈ J.support, x ∉ U) ∧ IsProper π ∧ IsIso (π ∣_ U) ∧
      IsRegularSemistable (π ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M))))) ∧
      IsLocallyStandardSemistable (Localization.AtPrime M) (π ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M)))))

def SemistableReductionResidueCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    (p : O) ∈ IsLocalRing.maximalIdeal O → SemistableReduction O

def SemistableReductionResidueCharZero : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    CharZero (IsLocalRing.ResidueField O) → SemistableReduction O

def SemistableReductionTheorem : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], SemistableReduction O

def SemistableReductionPowerSeries : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p], SemistableReduction (PowerSeries k)

def SemistableReductionWittVectors : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [PerfectField k] [CharP k p],
    SemistableReduction (WittVector p k)

def SemistableReductionPadicIntegers : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], SemistableReduction ℤ_[p]

def SemistableReductionNumberField : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime] (hP : P ≠ ⊥),
    haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (NumberField.RingOfIntegers K) hP (Localization.AtPrime P)
    SemistableReduction (Localization.AtPrime P)

def SemistableReductionFamilies : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (S X : Scheme.{u}) (σ : S ⟶ Spec (CommRingCat.of k)) (f : X ⟶ S)
    [IsIntegral S] [IsSeparated σ] [LocallyOfFiniteType σ] [QuasiCompact σ]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
    (∀ s : S, IsRegularLocalRing (S.presheaf.stalk s) ∧ ringKrullDim (S.presheaf.stalk s) ≤ 1) →
    (∃ U₀ : S.Opens, (U₀ : Set S).Nonempty ∧ Smooth (f ∣_ U₀)) →
    ∃ (S' : Scheme.{u}) (q : S' ⟶ S) (J : (Limits.pullback f q).IdealSheafData) (W : Scheme.{u})
      (π : W ⟶ Limits.pullback f q) (U : S'.Opens),
      IsIntegral S' ∧ IsFinite q ∧ Surjective q ∧ IsRegular S' ∧ (U : Set S').Nonempty ∧
      IsBlowup π J ∧ IsProper π ∧ IsIso (π ∣_ (Limits.pullback.snd f q ⁻¹ᵁ U)) ∧
      IsRegularSemistable (π ≫ Limits.pullback.snd f q)

abbrev SemistableChartModel (O : Type u) [CommRing O] (r c s : ℕ) (ϖ : O) : Type u :=
  MvPolynomial (Fin c ⊕ Fin s) (NormalCrossingModel O r ϖ)

noncomputable def SemistableChartModel.x (O : Type u) [CommRing O] (r c s : ℕ) (ϖ : O) (i : Fin (r + 1)) :
    SemistableChartModel O r c s ϖ :=
  MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X i))

noncomputable def SemistableChartModel.y (O : Type u) [CommRing O] (r c s : ℕ) (ϖ : O) (j : Fin c) :
    SemistableChartModel O r c s ϖ :=
  MvPolynomial.X (Sum.inl j)

noncomputable def SemistableChartModel.W (O : Type u) [CommRing O] (r c s : ℕ) (ϖ : O) (l : Fin s) :
    SemistableChartModel O r c s ϖ :=
  MvPolynomial.X (Sum.inr l)

def IsAlgClosedCountablyValuedField {C : Type u} [Field C] (vC : Valuation C ℝ≥0) : Prop :=
  IsAlgClosed C ∧ (∃ t : C, vC t ≠ 0 ∧ vC t ≠ 1) ∧ (Set.range vC).Countable

def IsValuedFunctionField {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) : Prop :=
  Algebra.EssFiniteType C L ∧ ∀ a : C, v (algebraMap C L a) = vC a

def AreValueIndependent {C L : Type u} [Field C] [Field L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) {m : ℕ} (x : Fin m → L) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ (a : Fin m → ℤ) (γ : C), γ ≠ 0 → ∏ i, v (x i) ^ a i = vC γ → a = 0

def AreResiduallyIndependent {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) {m : ℕ} (W : Fin m → L) : Prop :=
  ∀ P : MvPolynomial (Fin m) C, (∀ d, vC (P.coeff d) ≤ 1) → (∃ d, vC (P.coeff d) = 1) →
    v (MvPolynomial.aeval W P) = 1

def IsRelativeRationalRank {C L : Type u} [Field C] [Field L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) (r : ℕ) : Prop :=
  (∃ x : Fin r → L, AreValueIndependent vC v x) ∧ ¬ ∃ x : Fin (r + 1) → L, AreValueIndependent vC v x

def IsResidueTranscendenceDegree {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) (s : ℕ) : Prop :=
  (∃ W : Fin s → L, AreResiduallyIndependent vC v W) ∧
    ¬ ∃ W : Fin (s + 1) → L, AreResiduallyIndependent vC v W

def IsTranscendenceDegree (C L : Type u) [Field C] [Field L] [Algebra C L] (n : ℕ) : Prop :=
  ∃ b : Fin n → L, IsTranscendenceBasis C b

def IsSemistableChart {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) {r c s : ℕ} (ϖ : vC.integer) (R : Subalgebra vC.integer L)
    (x : Fin (r + 1) → L) (y : Fin c → L) (W : Fin s → L) : Prop :=
  ϖ ≠ 0 ∧ vC (ϖ : C) < 1 ∧
  (∃ (E : Subalgebra vC.integer L) (f : SemistableChartModel vC.integer r c s ϖ →ₐ[vC.integer] E),
    f.toRingHom.Etale ∧
    (∀ i, ((f (SemistableChartModel.x vC.integer r c s ϖ i) : E) : L) = x i) ∧
    (∀ j, ((f (SemistableChartModel.y vC.integer r c s ϖ j) : E) : L) = y j) ∧
    (∀ l, ((f (SemistableChartModel.W vC.integer r c s ϖ l) : E) : L) = W l) ∧
    (∀ e ∈ E, v e ≤ 1) ∧
    ∀ g : L, g ∈ R ↔ ∃ a ∈ E, ∃ b ∈ E, v b = 1 ∧ g = a / b) ∧
  IsFractionRing R L ∧
  (∀ i, v (x i) < 1) ∧ (∀ j, v (y j) < 1) ∧ AreResiduallyIndependent vC v W ∧
  AreValueIndependent vC v (fun i : Fin r => x i.succ)

def IsChartMonomial {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0}
    (R : Subalgebra vC.integer L) {r : ℕ} (x : Fin (r + 1) → L) (ψ : L) : Prop :=
  ∃ (γ : C) (a : Fin r → ℤ) (u : L), γ ≠ 0 ∧ u ≠ 0 ∧ u ∈ R ∧ u⁻¹ ∈ R ∧
    ψ = algebraMap C L γ * (∏ i : Fin r, x i.succ ^ a i) * u

def IsSmallConstantMultiple {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0}
    (R : Subalgebra vC.integer L) (ψ : L) : Prop :=
  ∃ ε : C, vC ε < 1 ∧ ∃ g ∈ R, ψ = algebraMap C L ε * g

def IsMonomializedInChart {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0}
    (v : Valuation L ℝ≥0) (R : Subalgebra vC.integer L) {r : ℕ} (x : Fin (r + 1) → L)
    (ψ : L) : Prop :=
  IsChartMonomial R x ψ ∧ (v ψ ≤ 1 → ψ ∈ R) ∧ (v ψ < 1 → IsSmallConstantMultiple R ψ)

def IsMonomialLocalizationOf {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0}
    (A R : Subalgebra vC.integer L) {r : ℕ} (x : Fin (r + 1) → L) : Prop :=
  A ≤ R ∧ ∀ g ∈ R, ∃ a ∈ A, ∃ b ∈ A, IsChartMonomial R x b ∧ g = a / b

def SemistableLocalUniformizationWeak {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) : Prop :=
  ∃ r s c : ℕ, IsRelativeRationalRank vC v r ∧ IsResidueTranscendenceDegree vC v s ∧
    IsTranscendenceDegree C L (r + s + c) ∧
    ∀ A : Subalgebra vC.integer L, A.FG → (∀ g ∈ A, v g ≤ 1) → IsFractionRing A L →
      ∀ Ψ : Finset L, (0 : L) ∉ Ψ →
        ∃ (ϖ : vC.integer) (R : Subalgebra vC.integer L) (x : Fin (r + 1) → L)
          (y : Fin c → L) (W : Fin s → L),
          IsSemistableChart vC v ϖ R x y W ∧ A ≤ R ∧ ∀ ψ ∈ Ψ, IsMonomializedInChart v R x ψ

def SemistableLocalUniformization {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) : Prop :=
  ∃ r s c : ℕ, IsRelativeRationalRank vC v r ∧ IsResidueTranscendenceDegree vC v s ∧
    IsTranscendenceDegree C L (r + s + c) ∧
    ∀ A : Subalgebra vC.integer L, A.FG → (∀ g ∈ A, v g ≤ 1) → IsFractionRing A L →
      ∀ Ψ : Finset L, (0 : L) ∉ Ψ →
        ∃ (ϖ : vC.integer) (R : Subalgebra vC.integer L) (x : Fin (r + 1) → L)
          (y : Fin c → L) (W : Fin s → L),
          IsSemistableChart vC v ϖ R x y W ∧ IsMonomialLocalizationOf A R x ∧
            ∀ ψ ∈ Ψ, IsMonomializedInChart v R x ψ

def SemistableLocalUniformizationEqualCharWeak : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type u) [Field C] [CharP C p] (vC : Valuation C ℝ≥0),
    IsAlgClosedCountablyValuedField vC → ∀ (L : Type u) [Field L] [Algebra C L] (v : Valuation L ℝ≥0),
      IsValuedFunctionField vC v → SemistableLocalUniformizationWeak vC v

def SemistableLocalUniformizationEqualChar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type u) [Field C] [CharP C p] (vC : Valuation C ℝ≥0),
    IsAlgClosedCountablyValuedField vC → ∀ (L : Type u) [Field L] [Algebra C L] (v : Valuation L ℝ≥0),
      IsValuedFunctionField vC v → SemistableLocalUniformization vC v

def SemistableLocalUniformizationMixedChar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type u) [Field C] [CharZero C] (vC : Valuation C ℝ≥0),
    IsAlgClosedCountablyValuedField vC → vC (p : C) < 1 →
      ∀ (L : Type u) [Field L] [Algebra C L] (v : Valuation L ℝ≥0),
        IsValuedFunctionField vC v → SemistableLocalUniformization vC v

def SemistableLocalUniformizationResidueCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type u) [Field C] (vC : Valuation C ℝ≥0),
    IsAlgClosedCountablyValuedField vC → vC (p : C) < 1 →
      ∀ (L : Type u) [Field L] [Algebra C L] (v : Valuation L ℝ≥0),
        IsValuedFunctionField vC v → SemistableLocalUniformization vC v

section CharZero

open Opposite

noncomputable section

structure BlowupSequence (X : Scheme.{u}) : Type (u + 1) where

  length : ℕ

  tower : ℕᵒᵖ ⥤ Scheme.{u}

  isoZero : tower.obj (op 0) ≅ X

  center : ∀ i : ℕ, (tower.obj (op i)).IdealSheafData

  isBlowup : ∀ i : ℕ, i < length → IsBlowup (tower.map (homOfLE (Nat.le_succ i)).op) (center i)

namespace BlowupSequence

variable {X : Scheme.{u}}

abbrev obj (s : BlowupSequence X) (i : ℕ) : Scheme.{u} := s.tower.obj (op i)

def down (s : BlowupSequence X) {i i' : ℕ} (h : i ≤ i') : s.obj i' ⟶ s.obj i :=
  s.tower.map (homOfLE h).op

def blowupMap (s : BlowupSequence X) (i : ℕ) : s.obj (i + 1) ⟶ s.obj i :=
  s.down (Nat.le_succ i)

def structMap (s : BlowupSequence X) (i : ℕ) : s.obj i ⟶ X :=
  s.down (Nat.zero_le i) ≫ s.isoZero.hom

abbrev top (s : BlowupSequence X) : Scheme.{u} := s.obj s.length

def topMap (s : BlowupSequence X) : s.top ⟶ X := s.structMap s.length

theorem structMap_down (s : BlowupSequence X) {i i' : ℕ} (h : i ≤ i') :
    s.down h ≫ s.structMap i = s.structMap i' :=
  Eq.trans (Category.assoc (s.down h) (s.down (Nat.zero_le i)) s.isoZero.hom).symm
    (congrArg (fun g => g ≫ s.isoZero.hom)
      (show s.down h ≫ s.down (Nat.zero_le i) = s.down (Nat.zero_le i') from
        (s.tower.map_comp (homOfLE h).op (homOfLE (Nat.zero_le i)).op).symm))

def pullbackMap (s : BlowupSequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ} (h : i ≤ i') :
    pullback φ (s.structMap i') ⟶ pullback φ (s.structMap i) :=
  pullback.map φ (s.structMap i') φ (s.structMap i) (𝟙 X') (s.down h) (𝟙 X)
    ((Category.comp_id φ).trans (Category.id_comp φ).symm)
    ((Category.comp_id (s.structMap i')).trans (s.structMap_down h).symm)

def CentersOver (s : BlowupSequence X) (S : Set X) : Prop :=
  ∀ i : ℕ, i < s.length → ∀ x ∈ (s.center i).support, (s.structMap i).base x ∈ S

end BlowupSequence

def nonSmoothLocus {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    TopologicalSpace.Closeds X :=
  ⟨(f.smoothLocus : Set X)ᶜ, isClosed_compl_iff.mpr f.smoothLocus.isOpen⟩

def reducedPreimage {X X' : Scheme.{u}} (f : X' ⟶ X) (S : TopologicalSpace.Closeds X) : X'.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨f.base ⁻¹' (S : Set X), IsClosed.preimage f.base.hom.continuous S.2⟩

def IsPullbackSequence {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequence X') (s : BlowupSequence X) : Prop :=
  ∃ (r : ℕ → ℕ)
    (e : ∀ i, i ≤ s'.length → @Iso Scheme.{u} _ (s'.obj i) (pullback φ (s.structMap (r i)))),
    (∀ i, i < s'.length → r i < s.length) ∧
    (∀ i j, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i, i < s.length →
      ((∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structMap i))).support) ↔
        ∃ j, j < s'.length ∧ r j = i)) ∧
    (∀ i, ∀ hi : i ≤ s'.length, (e i hi).hom ≫ pullback.fst φ (s.structMap (r i)) = s'.structMap i) ∧
    (∀ i, ∀ hi : i < s'.length, ∀ hr : r i ≤ r (i + 1),
      s'.blowupMap i ≫ (e i hi.le).hom = (e (i + 1) hi).hom ≫ s.pullbackMap φ hr) ∧
    (∀ i, ∀ hi : i < s'.length,
      s'.center i = (s.center (r i)).comap ((e i hi.le).hom ≫ pullback.snd φ (s.structMap (r i))))

abbrev specFieldExtension (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

abbrev fieldBaseChange {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : Scheme.{u} :=
  pullback f (specFieldExtension k K)

abbrev fieldBaseChangeProj {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : fieldBaseChange f K ⟶ X :=
  pullback.fst f (specFieldExtension k K)

abbrev fieldBaseChangeStructMap {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : fieldBaseChange f K ⟶ Spec (CommRingCat.of K) :=
  pullback.snd f (specFieldExtension k K)

abbrev ResolutionRuleCharZero : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X], BlowupSequence X

def IsResolutionRuleCharZero (R : ResolutionRuleCharZero.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X],
    Smooth ((R k X f).topMap ≫ f) ∧ IsProper (R k X f).topMap ∧
    IsIso (morphismRestrict (R k X f).topMap f.smoothLocus) ∧
    Dense ((R k X f).topMap.base ⁻¹' (f.smoothLocus : Set X)) ∧
    (R k X f).CentersOver ((nonSmoothLocus f : TopologicalSpace.Closeds X) : Set X) ∧
    IsStrictNormalCrossings (reducedPreimage (R k X f).topMap (nonSmoothLocus f))

def IsSmoothFunctorialRule (R : ResolutionRuleCharZero.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X]
    [LocallyOfFiniteType f'] [QuasiCompact f'] [IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [SmoothOfRelativeDimension r φ],
    φ ≫ f = f' → IsPullbackSequence φ (R k X' f') (R k X f)

def IsFieldExtensionFunctorialRule (R : ResolutionRuleCharZero.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X]
    (K : Type u) [Field K] [CharZero K] [Algebra k K] [IsReduced (fieldBaseChange f K)],
    IsPullbackSequence (fieldBaseChangeProj f K)
      (R K (fieldBaseChange f K) (fieldBaseChangeStructMap f K)) (R k X f)

def FunctorialResolutionCharZero : Prop :=
  ∃ R : ResolutionRuleCharZero.{u},
    IsResolutionRuleCharZero R ∧ IsSmoothFunctorialRule R ∧ IsFieldExtensionFunctorialRule R

end

end CharZero

noncomputable section

def IsNonzeroOnComponents {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ T ∈ irreducibleComponents X, ¬ T ⊆ (I.support : Set X)

abbrev affineSpaceOverField (k : Type u) [Field k] (m : ℕ) : Scheme.{u} :=
  AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))

def coordinateSubspaceIdeal (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (affineSpaceOverField k m).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.span ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) '' (S : Set (Fin m))))

def IsSmoothDivisor {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (D : X.IdealSheafData) : Prop :=
  IsEffectiveCartier D ∧ Smooth (D.subschemeι ≫ p)

def HasSimpleNormalCrossingsAt {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (E : List X.IdealSheafData) (x : X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : U.toScheme ⟶ affineSpaceOverField k m)
    (_ : c ≫ (affineSpaceOverField k m ↘ Spec (CommRingCat.of k)) = U.ι ≫ p) (_ : Etale c)
    (a : ℕ → Option (Fin m)),
    (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
    (∀ i, ∀ h : i < E.length, a i = none → (E[i]'h).comap U.ι = ⊤) ∧
    (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      (E[i]'h).comap U.ι = (coordinateSubspaceIdeal k m {t}).comap c)

def HasSimpleNormalCrossings {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (E : List X.IdealSheafData) : Prop :=
  (∀ D ∈ E, IsSmoothDivisor p D) ∧ ∀ x : X, HasSimpleNormalCrossingsAt p E x

def HasSimpleNormalCrossingsWith {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) : Prop :=
  ∀ x ∈ Z.support,
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : U.toScheme ⟶ affineSpaceOverField k m)
      (_ : c ≫ (affineSpaceOverField k m ↘ Spec (CommRingCat.of k)) = U.ι ≫ p) (_ : Etale c)
      (a : ℕ → Option (Fin m)) (S : Finset (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → (E[i]'h).comap U.ι = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        (E[i]'h).comap U.ι = (coordinateSubspaceIdeal k m {t}).comap c) ∧
      Z.comap U.ι = (coordinateSubspaceIdeal k m S).comap c

def strictTransform {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) : X'.IdealSheafData :=
  (((J.comap f).subschemeι ⁻¹ᵁ (Z.comap f).support.compl).ι ≫ (J.comap f).subschemeι).ker

def BlowupSequence.exceptionalProduct {X : Scheme.{u}} (s : BlowupSequence X) : ∀ i : ℕ, (s.obj i).IdealSheafData
  | 0 => ⊤
  | i + 1 => (s.exceptionalProduct i).comap (s.blowupMap i) * (s.center i).comap (s.blowupMap i)

def IsPrincipalizingSequence {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (E : List X.IdealSheafData) (s : BlowupSequence X) : Prop :=
  ∃ (ideal : ∀ i : ℕ, (s.obj i).IdealSheafData) (boundary : ∀ i : ℕ, List (s.obj i).IdealSheafData),
    ideal 0 = I.comap (s.structMap 0) ∧
    boundary 0 = E.map (fun D => D.comap (s.structMap 0)) ∧
    (∀ i, i < s.length → Smooth ((s.center i).subschemeι ≫ s.structMap i ≫ p)) ∧
    (∀ i, i < s.length → HasSimpleNormalCrossingsWith (s.structMap i ≫ p) (s.center i) (boundary i)) ∧
    (∀ i, i < s.length → ideal i ≤ s.center i) ∧
    (∀ i, i < s.length →
      (s.center i).comap (s.blowupMap i) * ideal (i + 1) = (ideal i).comap (s.blowupMap i)) ∧
    (∀ i, i < s.length → boundary (i + 1) =
      (boundary i).map (strictTransform (s.blowupMap i) (s.center i)) ++ [(s.center i).comap (s.blowupMap i)]) ∧
    ideal s.length = ⊤ ∧
    I.comap s.topMap = s.exceptionalProduct s.length ∧
    (∀ i, i ≤ s.length → Smooth (s.structMap i ≫ p)) ∧
    (∀ i, i ≤ s.length → HasSimpleNormalCrossings (s.structMap i ≫ p) (boundary i))

abbrev PrincipalizationRuleCharZero : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p] (I : X.IdealSheafData), IsNonzeroOnComponents I →
      ∀ E : List X.IdealSheafData, HasSimpleNormalCrossings p E → BlowupSequence X

def IsPrincipalizationRuleCharZero (R : PrincipalizationRuleCharZero.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    (I : X.IdealSheafData) (hI : IsNonzeroOnComponents I) (E : List X.IdealSheafData)
    (hE : HasSimpleNormalCrossings p E),
    IsPrincipalizingSequence p I E (R k X p I hI E hE)

def IsSmoothFunctorialPrincipalizationRule (R : PrincipalizationRuleCharZero.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    (I : X.IdealSheafData) (hI : IsNonzeroOnComponents I) (E : List X.IdealSheafData)
    (hE : HasSimpleNormalCrossings p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k)) [Smooth p'] [LocallyOfFiniteType p'] [QuasiCompact p']
    (φ : X' ⟶ X) [Smooth φ], φ ≫ p = p' →
    ∀ (hI' : IsNonzeroOnComponents (I.comap φ)) (hE' : HasSimpleNormalCrossings p' (E.map fun D => D.comap φ)),
      IsPullbackSequence φ (R k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) hE') (R k X p I hI E hE)

def IsFieldExtensionFunctorialPrincipalizationRule (R : PrincipalizationRuleCharZero.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    (I : X.IdealSheafData) (hI : IsNonzeroOnComponents I) (E : List X.IdealSheafData)
    (hE : HasSimpleNormalCrossings p E) (K : Type u) [Field K] [CharZero K] [Algebra k K]
    (hI' : IsNonzeroOnComponents (I.comap (fieldBaseChangeProj p K)))
    (hE' : HasSimpleNormalCrossings (fieldBaseChangeStructMap p K)
      (E.map fun D => D.comap (fieldBaseChangeProj p K))),
    IsPullbackSequence (fieldBaseChangeProj p K)
      (R K (fieldBaseChange p K) (fieldBaseChangeStructMap p K) (I.comap (fieldBaseChangeProj p K)) hI'
        (E.map fun D => D.comap (fieldBaseChangeProj p K)) hE')
      (R k X p I hI E hE)

def FunctorialPrincipalizationCharZero : Prop :=
  ∃ R : PrincipalizationRuleCharZero.{u},
    IsPrincipalizationRuleCharZero R ∧ IsSmoothFunctorialPrincipalizationRule R ∧
      IsFieldExtensionFunctorialPrincipalizationRule R

end

end Desingularization
