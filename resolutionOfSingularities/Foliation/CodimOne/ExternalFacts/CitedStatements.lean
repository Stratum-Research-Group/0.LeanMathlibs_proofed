import Mathlib
import Foliation.Compat.Blowups.StrictTransform
import Foliation.Compat.Blowups.AffineBlowupCartier
import ResolutionCharZero.StatementExtra

universe u v

noncomputable section

namespace Foliation.CodimOne.ExternalFacts

section Temkin

open CategoryTheory Limits Opposite AlgebraicGeometry Hironaka

noncomputable def stalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    Ideal (X.presheaf.stalk x) :=
  ⨆ (U : X.affineOpens) (h : x ∈ (U : X.Opens)),
    Ideal.map (X.presheaf.germ (U : X.Opens) x h).hom (I.ideal U)

def IsLocalSNC (R : Type*) [CommRing R] [IsLocalRing R] (semi : Bool) (L : List (Ideal R)) : Prop :=
  IsRegularLocalRing R ∧ ∃ (n : ℕ) (t : Fin n → R),
    Ideal.span (Set.range t) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R ∧
    ∃ c : Fin L.length → Option (Fin n), (∀ i j a, c i = some a → c j = some a → i = j) ∧
      ∀ i : Fin L.length, (∀ a, c i = some a → L.get i = Ideal.span {t a}) ∧
        (c i = none → L.get i = ⊤ ∨ (semi = true ∧ L.get i = ⊥))

def IsSNCAt {X : Scheme.{u}} (Bd : List X.IdealSheafData) (x : X) : Prop :=
  IsLocalSNC (X.presheaf.stalk x) false (Bd.map (stalkIdeal · x))

def IsSemiRegularAt {X : Scheme.{u}} (Bd : List X.IdealSheafData) (x : X) : Prop :=
  IsLocalSNC (X.presheaf.stalk x) true (Bd.map (stalkIdeal · x))

def nonSemiRegularLocus {X : Scheme.{u}} (Bd : List X.IdealSheafData) : Set X :=
  {x | ¬ IsSemiRegularAt Bd x}

def IsLocallyPrincipal {X : Scheme.{u}} (D : X.IdealSheafData) : Prop :=
  ∀ x : X, (stalkIdeal D x).IsPrincipal

def IsRegularCenter {X : Scheme.{u}} (Z : X.IdealSheafData) : Prop :=
  ∀ y : Z.subscheme, IsRegularLocalRing (Z.subscheme.presheaf.stalk y)

def IsRegularHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) : Prop :=
  φ.Flat ∧ ∀ (q : Ideal S) [q.IsPrime],
    IsRegularLocalRing (Localization.AtPrime q ⧸
      (q.comap φ).map ((algebraMap S (Localization.AtPrime q)).comp φ))

def IsRegularMorphism {X Y : Scheme.{u}} (g : Y ⟶ X) : Prop :=
  ∀ y : Y, IsRegularHom (g.stalkMap y).hom

def IsAdicFiniteTypeAlgebra (Λ : Type u) [CommRing Λ] (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ ∃ (_ : Algebra Λ R) (I : Ideal R),
    IsAdicComplete I R ∧ Algebra.FiniteType Λ (R ⧸ I)

def IsLocalizationOfAdicFiniteTypeAlgebra (Λ : Type u) [CommRing Λ] (A : Type u) [CommRing A] : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : Algebra R A) (M : Submonoid R),
    IsAdicFiniteTypeAlgebra Λ R ∧ IsLocalization M A

def IsLocallyAdicFiniteTypeScheme (Λ : Type u) [CommRing Λ] (X : Scheme.{u}) : Prop :=
  IsLocallyNoetherian X ∧ CompactSpace X ∧
    ∀ x : X, ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ IsAdicFiniteTypeAlgebra Λ Γ(X, U)

def IsCompleteTransform {X : Scheme.{u}} (s : BlowupSeq X) (Bd : List X.IdealSheafData)
    (Bd' : List s.top.IdealSheafData) : Prop :=
  Bd'.length = Bd.length + s.length ∧
  (∀ i : Fin Bd.length, ∀ y : s.top, ∃ e : Fin s.length → ℕ,
    stalkIdeal ((Bd.get i).comap s.topMap) y =
      stalkIdeal (Bd'.getD i ⊤) y *
        ∏ l : Fin s.length, stalkIdeal (Bd'.getD (Bd.length + (l : ℕ)) ⊤) y ^ e l) ∧
  (∀ j : Fin s.length, ∀ y : s.top, ∃ e : Fin s.length → ℕ, (∀ l, e l ≠ 0 → j < l) ∧
    stalkIdeal ((Desingularization.Blowup.exceptionalIdeal (s.blowupMap j) (s.center j)).comap
        (s.down (Nat.succ_le_of_lt j.isLt))) y =
      stalkIdeal (Bd'.getD (Bd.length + (j : ℕ)) ⊤) y *
        ∏ l : Fin s.length, stalkIdeal (Bd'.getD (Bd.length + (l : ℕ)) ⊤) y ^ e l)

def FunctorialBoundaryDesingularization : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [Algebra ℚ Λ],
  ∃ FF : ∀ X : Scheme.{u}, List X.IdealSheafData → BlowupSeq X,
    (∀ (X : Scheme.{u}) (Bd : List X.IdealSheafData), IsLocallyAdicFiniteTypeScheme Λ X →
      (∀ D ∈ Bd, IsLocallyPrincipal D) →
      (∀ i, i < (FF X Bd).length → IsRegularCenter ((FF X Bd).center i)) ∧
      (FF X Bd).CentersOver (nonSemiRegularLocus Bd) ∧
      ∃ Bd' : List (FF X Bd).top.IdealSheafData,
        IsCompleteTransform (FF X Bd) Bd Bd' ∧ ∀ y, IsSemiRegularAt Bd' y) ∧
    (∀ (X Y : Scheme.{u}) (g : Y ⟶ X) (Bd : List X.IdealSheafData),
      IsLocallyAdicFiniteTypeScheme Λ X → IsLocallyAdicFiniteTypeScheme Λ Y → (∀ D ∈ Bd, IsLocallyPrincipal D) →
      IsRegularMorphism g →
      IsPullbackSeq g (FF Y (Bd.map fun D => D.comap g)) (FF X Bd))

def BoundaryDesingularization : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [Algebra ℚ Λ]
    (X : Scheme.{u}) (Bd : List X.IdealSheafData), IsLocallyAdicFiniteTypeScheme Λ X →
    (∀ D ∈ Bd, IsLocallyPrincipal D) →
    ∃ s : BlowupSeq X, (∀ i, i < s.length → IsRegularCenter (s.center i)) ∧
      s.CentersOver (nonSemiRegularLocus Bd) ∧
      ∃ Bd' : List s.top.IdealSheafData, IsCompleteTransform s Bd Bd' ∧ ∀ y, IsSemiRegularAt Bd' y

theorem boundaryDesingularization_of_functorial (h : FunctorialBoundaryDesingularization.{u}) : BoundaryDesingularization.{u} := by
  intro Λ _ _ _ _ _ X Bd hX hBd
  obtain ⟨FF, h1, -⟩ := h Λ
  exact ⟨FF X Bd, h1 X Bd hX hBd⟩

def RegularOfFlatWithRegularClosedFibres : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [Algebra ℚ Λ]
    (A B : Type u) [CommRing A] [CommRing B] [IsNoetherianRing B] (φ : A →+* B),
    IsLocalizationOfAdicFiniteTypeAlgebra Λ A → φ.Flat →
    (∀ (m : Ideal B) [m.IsMaximal], IsRegularLocalRing (Localization.AtPrime m ⧸
      (m.comap φ).map ((algebraMap B (Localization.AtPrime m)).comp φ))) →
    IsRegularHom φ

end Temkin

section WJPart

open IsLocalRing

section WJ

variable {R : Type*} [CommRing R]

def cotangentClass (P : Ideal R) [P.IsPrime] (f : R) (hf : f ∈ P) :
    CotangentSpace (Localization.AtPrime P) :=
  (maximalIdeal (Localization.AtPrime P)).toCotangent
    ⟨algebraMap R _ f, (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P f).mpr hf⟩

def residueAtPrime (P : Ideal R) [P.IsPrime] (f : R) : ResidueField (Localization.AtPrime P) :=
  residue _ (algebraMap R (Localization.AtPrime P) f)

def WeakJacobianAt (P : Ideal R) [P.IsPrime] {ι : Type*} (D : ι → R → R) : Prop :=
  ∀ (r : ℕ) (f : Fin r → R) (hf : ∀ k, f k ∈ P),
    LinearIndependent (ResidueField (Localization.AtPrime P)) (fun k => cotangentClass P (f k) (hf k)) →
    LinearIndependent (ResidueField (Localization.AtPrime P))
      (fun k => fun d : ι => residueAtPrime P (D d (f k)))

def WeakJacobianQuotientAt (P aa : Ideal R) [P.IsPrime] {ι : Type*} (D : ι → R → R) : Prop :=
  ∀ hle : aa ≤ P,
    IsRegularLocalRing (Localization.AtPrime P ⧸ aa.map (algebraMap R (Localization.AtPrime P))) →
    ∀ (r : ℕ) (f : Fin r → R) (hf : ∀ k, f k ∈ P),
      LinearIndependent (ResidueField (Localization.AtPrime P))
        ((Submodule.span (ResidueField (Localization.AtPrime P))
            {c | ∃ (g : R) (hg : g ∈ aa), c = cotangentClass P g (hle hg)}).mkQ ∘
          fun k => cotangentClass P (f k) (hf k)) →
      LinearIndependent (ResidueField (Localization.AtPrime P))
        ((Submodule.span (ResidueField (Localization.AtPrime P))
            {w | ∃ g ∈ aa, w = fun d : ι => residueAtPrime P (D d g)}).mkQ ∘
          fun k => fun d : ι => residueAtPrime P (D d (f k)))

def mvPowerSeriesPartialDeriv {σ : Type*} {K : Type*} [CommRing K] (i : σ) (f : MvPowerSeries σ K) :
    MvPowerSeries σ K :=
  fun n => ((n i + 1 : ℕ) : K) * f (n + Finsupp.single i 1)

def coeffwisePartialDeriv {σ τ : Type*} {K : Type*} [CommRing K] (i : σ)
    (p : MvPolynomial τ (MvPowerSeries σ K)) : MvPolynomial τ (MvPowerSeries σ K) :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (mvPowerSeriesPartialDeriv i (p.coeff m))

abbrev PowerSeriesPolynomialRing (K0 : Type*) [CommRing K0] (σ τ : Type*) := MvPolynomial τ (MvPowerSeries σ K0)

def powerSeriesPolynomialPartialDerivs (K0 : Type*) [CommRing K0] (σ τ : Type*) : σ ⊕ τ → PowerSeriesPolynomialRing K0 σ τ → PowerSeriesPolynomialRing K0 σ τ
  | .inl i => coeffwisePartialDeriv i
  | .inr j => fun p => MvPolynomial.pderiv j p

def WeakJacobianPowerSeriesPolynomial : Prop :=
  ∀ (K0 : Type u) [Field K0] [CharZero K0] (σ τ : Type u) [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] (P : Ideal (PowerSeriesPolynomialRing K0 σ τ)) [P.IsPrime],
    WeakJacobianAt P (powerSeriesPolynomialPartialDerivs K0 σ τ)

def WeakJacobianPowerSeriesPolynomialQuotient : Prop :=
  ∀ (K0 : Type u) [Field K0] [CharZero K0] (σ τ : Type u) [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] (aa P : Ideal (PowerSeriesPolynomialRing K0 σ τ)) [P.IsPrime],
    WeakJacobianQuotientAt P aa (powerSeriesPolynomialPartialDerivs K0 σ τ)

end WJ

section Cofinal

variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra A R]

def applyDerivationList : List (Derivation A R R) → R → R
  | [], f => f
  | D :: Ds, f => D (applyDerivationList Ds f)

def differentialPower (Th : Set (Derivation A R R)) (J : Ideal R) (N : ℕ) : Set R :=
  {f | ∀ Ds : List (Derivation A R R), (∀ D ∈ Ds, D ∈ Th) → Ds.length < N → applyDerivationList Ds f ∈ J}

def DifferentialPowersCofinal : Prop :=
  ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra A R] [Algebra ℚ R] [IsRegularRing R]
    (Th : Set (Derivation A R R)) (J : Ideal R), J.IsRadical →
    (∀ (P : Ideal R) [P.IsPrime], P ∈ J.minimalPrimes →
      WeakJacobianAt P (fun θ : Th => ((θ : Derivation A R R) : R → R))) →
    ∀ N : ℕ, ∃ N' : ℕ, differentialPower Th J N' ⊆ ((J ^ N : Ideal R) : Set R)

example (Th : Set (Derivation A R R)) (J : Ideal R) : differentialPower Th J 0 = Set.univ := by
  ext f; simp [differentialPower]

example (Th : Set (Derivation A R R)) (J : Ideal R) : differentialPower Th J 1 = (J : Set R) := by
  ext f
  constructor
  · intro h; exact h [] (by simp) (by simp)
  · intro h Ds _ hl
    have : Ds = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; exact h

end Cofinal

example : IsRegularRing ℚ := inferInstance

end WJPart

section TorPart

open AlgebraicGeometry CategoryTheory

def natPairing {r : ℕ} (m v : Fin r → ℕ) : ℕ := ∑ j, m j * v j

def InNatCone {r : ℕ} (σ : Finset (Fin r → ℕ)) (v : Fin r → ℕ) : Prop :=
  ∃ a : (Fin r → ℕ) → ℕ, v = ∑ ρ ∈ σ, a ρ • ρ

def InRelativeInterior {r : ℕ} (σ : Finset (Fin r → ℕ)) (v : Fin r → ℕ) : Prop :=
  ∃ a : (Fin r → ℕ) → ℕ, (∀ ρ ∈ σ, 1 ≤ a ρ) ∧ v = ∑ ρ ∈ σ, a ρ • ρ

def IsRegularOrthantFan {r : ℕ} (F : Finset (Finset (Fin r → ℕ))) : Prop :=
  (∀ σ ∈ F, ∀ τ ⊆ σ, τ ∈ F) ∧
  (∀ σ ∈ F, ∃ b : Module.Basis (Fin r) ℤ (Fin r → ℤ),
      ∀ ρ ∈ σ, (fun j => (ρ j : ℤ)) ∈ Set.range b) ∧
  (∀ v : Fin r → ℕ, ∃! σ, σ ∈ F ∧ InRelativeInterior σ v)

def IsStrictSupportFunction {r : ℕ} (F : Finset (Finset (Fin r → ℕ))) (φ : (Fin r → ℕ) → ℕ) : Prop :=
  (∀ σ ∈ F, ∀ a : (Fin r → ℕ) → ℕ, φ (∑ ρ ∈ σ, a ρ • ρ) = ∑ ρ ∈ σ, a ρ * φ ρ) ∧
  (∀ v w, φ v + φ w ≤ φ (v + w)) ∧
  (∀ v w, φ (v + w) = φ v + φ w → ∃ σ ∈ F, InNatCone σ v ∧ InNatCone σ w)

def monomialIdealOfSupport {A : Type*} [CommRing A] {r : ℕ} (z : Fin r → A) (φ : (Fin r → ℕ) → ℕ) :
    Ideal A :=
  Ideal.span {a | ∃ m : Fin r → ℕ, (∀ v, φ v ≤ natPairing m v) ∧ a = ∏ j, z j ^ m j}

def IsSNCCoordinates (A : Type*) [CommRing A] {r : ℕ} (z : Fin r → A) : Prop :=
  ∀ (p : Ideal A) (_ : p.IsPrime),
    IsRegularLocalRing (Localization.AtPrime p) ∧
    ∃ (n : ℕ) (t : Fin n → Localization.AtPrime p),
      Ideal.span (Set.range t) = IsLocalRing.maximalIdeal (Localization.AtPrime p) ∧
      (n : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime p) ∧
      ∃ c : {j : Fin r // z j ∈ p} → Fin n, Function.Injective c ∧
        ∀ j, algebraMap A (Localization.AtPrime p) (z j.1) = t (c j)

noncomputable def toStalkOfSpecHom {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of A)) (s : Y) : A →+* Y.presheaf.stalk s :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ π.appTop ≫
    Y.presheaf.germ ⊤ s trivial).hom

def ToroidalBlowupRegularSNC : Prop :=
  ∀ (r : ℕ) (F : Finset (Finset (Fin r → ℕ))) (φ : (Fin r → ℕ) → ℕ),
    IsRegularOrthantFan F → IsStrictSupportFunction F φ →
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [Algebra ℚ A] (z : Fin r → A),
        IsSNCCoordinates A z →
        ∀ (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of A)),
          Desingularization.Blowup.IsBlowupAlongIdealSheaf π (Desingularization.Blowup.specIdealSheaf (monomialIdealOfSupport z (fun v => n * φ v))) →
          ∀ s : Y,
            IsRegularLocalRing (Y.presheaf.stalk s) ∧
            ∃ σ ∈ F, ∃ (N : ℕ) (t : Fin N → Y.presheaf.stalk s) (e : σ → Fin N),
              Ideal.span (Set.range t) = IsLocalRing.maximalIdeal (Y.presheaf.stalk s) ∧
              (N : WithBot ℕ∞) = ringKrullDim (Y.presheaf.stalk s) ∧
              Function.Injective e ∧
              ∀ j : Fin r, ∃ w : (Y.presheaf.stalk s)ˣ,
                toStalkOfSpecHom π s (z j) =
                  (w : Y.presheaf.stalk s) * ∏ ρ : σ, t (e ρ) ^ ((ρ : Fin r → ℕ) j)

def IsLocalIsoAt {X X' : Scheme.{u}} (f : X' ⟶ X) (y : X') : Prop :=
  ∃ V : X'.Opens, y ∈ V ∧ IsOpenImmersion (V.ι ≫ f)

def exceptionalSet {X X' : Scheme.{u}} (f : X' ⟶ X) : Set X' := {y | ¬ IsLocalIsoAt f y}

def PurityOfExceptionalLocus : Prop :=
  ∀ (X X' : Scheme.{u}) (f : X' ⟶ X) [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral X'] [IsLocallyNoetherian X]
    [LocallyOfFiniteType f] [IsSeparated f],
    (∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) →
    (∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (f ∣_ U)) →
    ∀ y ∈ exceptionalSet f, ∃ η ∈ exceptionalSet f, η ⤳ y ∧ ringKrullDim (X'.presheaf.stalk η) = 1

end TorPart

section AlgPart

open IsLocalRing

def CohenNormalization : Prop :=
  ∀ (K1 C : Type u) [Field K1] [CharZero K1] [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    [IsAdicComplete (maximalIdeal C) C] [Algebra K1 C] (r : ℕ) (x : Fin r → C),
    Function.Bijective ((residue C).comp (algebraMap K1 C)) →
    (∀ i, x i ∈ maximalIdeal C) →
    (r : WithBot ℕ∞) = ringKrullDim C →
    maximalIdeal C ≤ (Ideal.span (Set.range x)).radical →
    ∃ φ : MvPowerSeries (Fin r) K1 →ₐ[K1] C,
      (∀ i, φ (MvPowerSeries.X i) = x i) ∧ Function.Injective φ ∧
        (φ : MvPowerSeries (Fin r) K1 →+* C).Finite

def algebraicPowerSeriesSet (κ : Type u) [Field κ] (N : ℕ) : Set (MvPowerSeries (Fin N) κ) :=
  {f | IsAlgebraic (MvPolynomial (Fin N) κ) f}

def IsHenselianLocalSubalgebra {κ : Type u} [Field κ] {N : ℕ} (H : Subalgebra κ (MvPowerSeries (Fin N) κ)) : Prop :=
  ∃ _ : HenselianLocalRing H, ∀ h : H,
    h ∈ maximalIdeal H ↔ (h : MvPowerSeries (Fin N) κ) ∈ maximalIdeal (MvPowerSeries (Fin N) κ)

def AlgebraicPowerSeriesIsHenselization : Prop :=
  ∀ (κ : Type u) [Field κ] [CharZero κ] (N : ℕ),
    (∃ H : Subalgebra κ (MvPowerSeries (Fin N) κ),
        (H : Set (MvPowerSeries (Fin N) κ)) = algebraicPowerSeriesSet κ N ∧ IsHenselianLocalSubalgebra H) ∧
    ∀ H : Subalgebra κ (MvPowerSeries (Fin N) κ),
      Set.range (fun p : MvPolynomial (Fin N) κ => (p : MvPowerSeries (Fin N) κ)) ⊆ H →
      IsHenselianLocalSubalgebra H → algebraicPowerSeriesSet κ N ⊆ H

def AnalyticNormality : Prop :=
  ∀ (F S : Type u) [Field F] [CharZero F] [CommRing S] [IsDomain S] [IsLocalRing S] [Algebra F S]
    [Algebra.EssFiniteType F S],
    IsIntegrallyClosed S →
      IsDomain (AdicCompletion (maximalIdeal S) S) ∧
        IsIntegrallyClosed (AdicCompletion (maximalIdeal S) S)

def ZariskiRiemannSpace (k K : Type u) [Field k] [Field K] [Algebra k K] : Type u :=
  {V : ValuationSubring K // Set.range (algebraMap k K) ⊆ (V : Set K)}

instance ZariskiRiemannSpace.zariskiTopology (k K : Type u) [Field k] [Field K] [Algebra k K] : TopologicalSpace (ZariskiRiemannSpace k K) :=
  TopologicalSpace.generateFrom {U | ∃ a : K, U = {V | a ∈ V.1}}

def zariskiRiemannRestrict (k K L : Type u) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] : ZariskiRiemannSpace k L → ZariskiRiemannSpace k K := fun V =>
  ⟨V.1.comap (algebraMap K L), by
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact V.2 ⟨c, rfl⟩⟩

def ZariskiRiemannRestrictIsOpenMap : Prop :=
  ∀ (k K L : Type u) [Field k] [Field K] [Field L] [CharZero k] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [FiniteDimensional K L],
    IsOpenMap (zariskiRiemannRestrict k K L)

example : ∃ (F S : Type) (_ : Field F) (_ : CharZero F) (_ : CommRing S) (_ : IsDomain S) (_ : IsLocalRing S)
    (_ : Algebra F S), Algebra.EssFiniteType F S ∧ IsIntegrallyClosed S :=
  ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

example : IsLocalRing (MvPowerSeries (Fin 2) ℚ) := inferInstance

end AlgPart

end Foliation.CodimOne.ExternalFacts
