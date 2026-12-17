import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.PowerSeriesLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.CompleteLocalLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.FiniteTypeLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.PartialDerivativesOverPowerSeries
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

noncomputable def polynomialVariable (κ : Type u) [Field κ] (m N : ℕ) : Fin m ⊕ Fin N → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.MvPolynomialOverPolynomial κ m N :=
  Sum.elim (fun i => MvPolynomial.C (MvPolynomial.X i)) (fun j => MvPolynomial.X j)

noncomputable def elkikIdealOutside {κ : Type u} [Field κ] {m N : ℕ} (J : Ideal (PolynomialRingOverPowerSeries κ m N)) (S : Set (Fin m ⊕ Fin N)) : Ideal (PolynomialRingOverPowerSeries κ m N) :=
  Ideal.span {y | ∃ (l : ℕ) (F : Fin l → PolynomialRingOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N) (h : PolynomialRingOverPowerSeries κ m N), (∀ i, F i ∈ J) ∧
    (∀ g ∈ J, h * g ∈ Ideal.span (Set.range F)) ∧ (∀ j, s j ∉ S) ∧ y = h * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.jacobianDet (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m N ∘ s) F}

noncomputable def markedElkikIdeal {κ : Type u} [Field κ] {m N : ℕ} {B : Type u} [CommRing B] (φ : PolynomialRingOverPowerSeries κ m N →+* B) {c : ℕ} (col : Fin c → Fin N)
    (I : Finset (Fin c)) : Ideal B :=
  (elkikIdealOutside (RingHom.ker φ) (Sum.inr '' (col '' (I : Set (Fin c))))).map φ ⊔
    Ideal.span ((fun i => φ (MvPolynomial.X (col i))) '' (I : Set (Fin c)))

noncomputable def prodMarkedElkikIdeal {κ : Type u} [Field κ] {m N : ℕ} {B : Type u} [CommRing B] (φ : PolynomialRingOverPowerSeries κ m N →+* B) {c : ℕ}
    (col : Fin c → Fin N) : Ideal B :=
  ∏ I : Finset (Fin c), markedElkikIdeal φ col I

def MarkedElkikIdealNotLeOfRegularSnc : Prop :=
  ∀ (κ : Type u) [Field κ] [CharZero κ] (m N : ℕ) (B : Type u) [CommRing B] (φ : PolynomialRingOverPowerSeries κ m N →+* B), Function.Surjective φ →
    ∀ (c : ℕ) (col : Fin c → Fin N), Function.Injective col → ∀ (Q : Ideal B) [Q.IsPrime],
    IsRegularLocalRing (Localization.AtPrime (Q.comap φ)) →
    IsSncIdealFamily (Localization.AtPrime Q) ⊤ (fun j => Ideal.span {algebraMap B (Localization.AtPrime Q) (φ (MvPolynomial.X (col j)))}) →
    ∀ I : Finset (Fin c), ¬ markedElkikIdeal φ col I ≤ Q

def MarkedJacobianDivisibilityOnPrincipalChart : Prop :=
  ∀ (κ : Type u) [Field κ] (m N : ℕ) (B B₁ : Type u) [CommRing B] [CommRing B₁] (φ : PolynomialRingOverPowerSeries κ m N →+* B) (β : B →+* B₁) (c : ℕ)
    (col : Fin c → Fin N) (j' : Ideal B) (g : B₁), g ∈ nonZeroDivisors B₁ → (prodMarkedElkikIdeal φ col * j').map β = Ideal.span {g} →
    ∀ (Q : Ideal B₁) [Q.IsPrime], ∃ (I : Finset (Fin c)) (a : B₁), a ∉ Q ∧
      (∀ i, i ∉ I → β (φ (MvPolynomial.X (col i))) ∣ g * a) ∧
      ∃ (l : ℕ) (F : Fin l → PolynomialRingOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N) (h : PolynomialRingOverPowerSeries κ m N), (∀ i, F i ∈ RingHom.ker φ) ∧
        (∀ f ∈ RingHom.ker φ, h * f ∈ Ideal.span (Set.range F)) ∧ (∀ j, ∀ i ∈ I, s j ≠ Sum.inr (col i)) ∧
        β (φ (h * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.jacobianDet (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m N ∘ s) F)) ∣ g * a

def NewtonLiftFixingOtherVariables : Prop :=
  ∀ (κ : Type u) [Field κ] (m N : ℕ) (E : Type u) [CommRing E] (π : E), IsAdicComplete (Ideal.span {π}) E →
    ∀ (φ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.MvPolynomialOverPolynomial κ m N →+* E) (l : ℕ) (F : Fin l → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.MvPolynomialOverPolynomial κ m N) (s : Fin l → Fin m ⊕ Fin N) (a n : ℕ),
      2 * a < n → φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.jacobianDet (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPolynomial κ m N ∘ s) F) ∣ π ^ a → (∀ i, π ^ n ∣ φ (F i)) →
      ∃ ψ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.MvPolynomialOverPolynomial κ m N →+* E, (∀ i, ψ (F i) = 0) ∧ (∀ c : κ, ψ (algebraMap κ _ c) = φ (algebraMap κ _ c)) ∧
        (∀ f, π ^ (n - a) ∣ ψ f - φ f) ∧ ∀ v, v ∉ Set.range s → ψ (polynomialVariable κ m N v) = φ (polynomialVariable κ m N v)

def CompletionAlgebraizationWithMarkedVariables : Prop :=
  ∀ (κ : Type u) [Field κ] [CharZero κ] (m N l : ℕ) (F : Fin l → PolynomialRingOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N) (π : PolynomialRingOverPowerSeries κ m N) (M : ℕ)
    (ι : Type) (col : ι → Fin N), Function.Injective col → (∀ j i, s j ≠ Sum.inr (col i)) →
  (∀ i, parameter κ N i ∈ Ideal.span {π} ⊔ Ideal.span (Set.range F)) →
  π ^ M ∈ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.jacobianDet (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m N ∘ s) F} ⊔ Ideal.span (Set.range F) →
  ∃ (D : Type u) (_ : CommRing D) (_ : Algebra κ D) (_ : Algebra.FiniteType κ D) (π₀ : D) (ξ : ι → D), IsSncAwayFrom π₀ ξ ∧
    ∃ e : AdicCompletion (Ideal.span {Ideal.Quotient.mk (Ideal.span (Set.range F)) π}) (PolynomialRingOverPowerSeries κ m N ⧸ Ideal.span (Set.range F)) ≃+*
        AdicCompletion (Ideal.span {π₀}) D,
      Associated (e (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span (Set.range F)) π))) (algebraMap D _ π₀) ∧
      ∀ i, e (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span (Set.range F)) (MvPolynomial.X (col i)))) = algebraMap D _ (ξ i)

def LocalLogResolutionOfFiniteType : Prop :=
  ∀ (κ D : Type u) [Field κ] [CharZero κ] [CommRing D] [Algebra κ D] [Algebra.FiniteType κ D] (π : D) (ι : Type) [Finite ι]
    (ξ : ι → D), IsSncAwayFrom π ξ → SpecHasLogResolutionAfterBlowup D π ξ

def LocalLogResolutionOfCompleteIntersection : Prop :=
  ∀ (κ : Type u) [Field κ] [CharZero κ] (m N l : ℕ) (F : Fin l → PolynomialRingOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N) (π : PolynomialRingOverPowerSeries κ m N) (M : ℕ)
    (ι : Type) (col : ι → Fin N), Function.Injective col → (∀ j i, s j ≠ Sum.inr (col i)) →
  (∀ i, parameter κ N i ∈ Ideal.span {π} ⊔ Ideal.span (Set.range F)) →
  π ^ M ∈ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.jacobianDet (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m N ∘ s) F} ⊔ Ideal.span (Set.range F) →
  SpecHasLogResolutionAfterBlowup (PolynomialRingOverPowerSeries κ m N ⧸ Ideal.span (Set.range F)) (Ideal.Quotient.mk _ π) (fun i => Ideal.Quotient.mk _ (MvPolynomial.X (col i)))

def LocalLogResolutionOfLocalizedCompleteIntersection : Prop :=
  LocalLogResolutionOfCompleteIntersection.{u} → ∀ (κ : Type u) [Field κ] [CharZero κ] (m N : ℕ)
    (B B₂ : Type u) [CommRing B] [CommRing B₂] (φ : PolynomialRingOverPowerSeries κ m N →+* B), Function.Surjective φ → ∀ (β : B →+* B₂) (c π : B),
    IntermediateLocalization.IsIntermediateLocalizationAway β c → ∀ (M l : ℕ) (F : Fin l → PolynomialRingOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N) (h : PolynomialRingOverPowerSeries κ m N), (∀ i, φ (F i) = 0) →
    (∀ g, φ g = 0 → h * g ∈ Ideal.span (Set.range F)) → β c ∣ β π ^ M →
    β (φ (h * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.jacobianDet (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m N ∘ s) F)) ∣ β π ^ M →
    (∀ i, φ (parameter κ N i) ∈ Ideal.span {π}) →
    ∀ (ι : Type) (col : ι → Fin N), Function.Injective col → (∀ j i, s j ≠ Sum.inr (col i)) →
      SpecHasLogResolutionAfterBlowup B₂ (β π) (fun i => β (φ (MvPolynomial.X (col i))))

def GoodAtBlowupOfMarkedElkikIdeal : Prop :=
  LocalLogResolutionOfCompleteIntersection.{u} → ∀ (κ : Type u) [Field κ] [CharZero κ] (m N : ℕ) (B : Type u) [CommRing B] (φ : PolynomialRingOverPowerSeries κ m N →+* B),
  Function.Surjective φ → ∀ (c : ℕ) (col : Fin c → Fin N), Function.Injective col → ∀ (π : B) (M : ℕ) (j' : Ideal B),
  (∀ i, φ (parameter κ N i) ∈ Ideal.span {π}) → π ^ M ∈ prodMarkedElkikIdeal φ col * j' →
  ∀ (Y₁ : Scheme.{u}) (b : Y₁ ⟶ Spec (CommRingCat.of B)),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf b (Desingularization.Blowup.specIdealSheaf (prodMarkedElkikIdeal φ col * j')) → π ∈ nonZeroDivisors B →
    ∀ y : Y₁, b.base y ∈ zeroLocus π →
      HasLogResolutionNear Y₁ ((idealSheafSpanSingleton π).comap b) (comapFamily (fun i => idealSheafSpanSingleton (φ (MvPolynomial.X (col i)))) b) y

def LogResolutionOverFieldOfGoodOffSupport : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] (E : Y.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E → ∀ (ι : Type) [Finite ι]
    (dd : ι → Y.IdealSheafData), (∀ j y, (stalkIdeal (dd j) y).IsPrincipal) → (∀ y, y ∉ E.support → IsSncAt E dd y) → HasLogResolution Y E dd

def ExistsBlowupIsSncAtAlongSpecialFiber : Prop :=
  ∀ (κ : Type u) [Field κ] [CharZero κ] (m : ℕ) (Y : Scheme.{u})
    [IsNoetherian Y] (f : Y ⟶ Spec (CommRingCat.of (PowerSeriesRing κ m))) [LocallyOfFiniteType f] (E : Y.IdealSheafData),
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E →
    (∀ i : Fin m, (Desingularization.Blowup.specIdealSheaf (Ideal.span {(MvPowerSeries.X i : PowerSeriesRing κ m)})).comap f ≤ E) →
    ∀ (c : ℕ) (dd : Fin c → Y.IdealSheafData), (∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (dd j)) →
    (∀ y, y ∉ E.support → IsSncAt E dd y) → ∀ V : Y.Opens, (∀ y ∈ V, IsSncAt E dd y ∧ IsSncAt ⊤ dd y) →
    ∃ (a : Y.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ Y), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧ (a.support : Set Y) ⊆ E.support ∧
      (∀ y ∈ V, IsInvertibleAt a y) ∧ ∀ w : W, ρ.base w ∈ E.support → IsSncAt (E.comap ρ) (comapFamily dd ρ) w

def LogResolutionOverPowerSeries : Prop :=
  ∀ (κ : Type u) [Field κ] [CharZero κ] (m₀ : ℕ) (X : Scheme.{u})
    [IsNoetherian X] (f : X ⟶ Spec (CommRingCat.of (PowerSeriesRing κ m₀))) [LocallyOfFiniteType f], IsIntegral X →
    ∀ (E : X.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E →
    (∀ i : Fin m₀, (Desingularization.Blowup.specIdealSheaf (Ideal.span {(MvPowerSeries.X i : PowerSeriesRing κ m₀)})).comap f ≤ E) →
    ∀ (m : ℕ) (D : Fin m → TopologicalSpace.Closeds X), (∀ i, closure ((D i : Set X) \ (E.support : Set X)) = D i) →
      (∀ x : X, x ∉ E.support → IsStrictNormalCrossingsFamilyAt X D x) →
    ∀ (V : X.Opens), (∀ x ∈ V, IsLocallySncUnionAt X (E.support : Set X) D x) →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (ν : W ⟶ X),
        (J.support : Set X) ⊆ E.support ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf ν J ∧ IsIso (ν ∣_ V) ∧ IsNormalCrossingsWithStrictTransforms ν (E.support : Set X) D

def LogResolutionOverCompleteLocalRing : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → CharZero (ResidueField A) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType f] [QuasiCompact f], IsIntegral X →
    ∀ (E : X.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E → (Desingularization.Blowup.specIdealSheaf (maximalIdeal A)).comap f ≤ E →
    ∀ (m : ℕ) (D : Fin m → TopologicalSpace.Closeds X), (∀ i, closure ((D i : Set X) \ (E.support : Set X)) = D i) →
      (∀ x : X, x ∉ E.support → IsStrictNormalCrossingsFamilyAt X D x) →
    ∀ (V : X.Opens), (∀ x ∈ V, IsLocallySncUnionAt X (E.support : Set X) D x) →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (ν : W ⟶ X),
        (J.support : Set X) ⊆ E.support ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf ν J ∧ IsIso (ν ∣_ V) ∧ IsNormalCrossingsWithStrictTransforms ν (E.support : Set X) D

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
