import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SncIdealFamilyDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.IdealSheafSpanSingleton
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.IntermediateLocalizationAway
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

def IsSncAt {Y : Scheme.{u}} (E : Y.IdealSheafData) {ι : Type} (dd : ι → Y.IdealSheafData) (y : Y) : Prop :=
  IsSncIdealFamily (Y.presheaf.stalk y) (stalkIdeal E y) (fun j => stalkIdeal (dd j) y)

def IsInvertibleAt {Y : Scheme.{u}} (a : Y.IdealSheafData) (y : Y) : Prop := IsInvertibleIdeal (Y.presheaf.stalk y) (stalkIdeal a y)

noncomputable def comapFamily {W Y : Scheme.{u}} {ι : Type} (dd : ι → Y.IdealSheafData) (ρ : W ⟶ Y) : ι → W.IdealSheafData :=
  fun j => (dd j).comap ρ

def HasLogResolution (Y : Scheme.{u}) (E : Y.IdealSheafData) {ι : Type} (dd : ι → Y.IdealSheafData) : Prop :=
  ∃ (a : Y.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ Y), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧ (a.support : Set Y) ⊆ E.support ∧
    (∀ y, IsSncAt E dd y → IsInvertibleAt a y) ∧ ∀ w : W, ρ.base w ∈ E.support → IsSncAt (E.comap ρ) (comapFamily dd ρ) w

def SpecHasLogResolutionAfterBlowup (B : Type u) [CommRing B] (π : B) {ι : Type} (h : ι → B) : Prop :=
  ∀ (S' : Scheme.{u}) (b : S' ⟶ Spec (CommRingCat.of B)) (J : (Spec (CommRingCat.of B)).IdealSheafData),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf b J → (J.support : Set _) = zeroLocus π → HasLogResolution S' ((idealSheafSpanSingleton π).comap b) (comapFamily (fun j => idealSheafSpanSingleton (h j)) b)

def HasLogResolutionAfterBlowup (V : Scheme.{u}) (E : V.IdealSheafData) {ι : Type} (dd : ι → V.IdealSheafData) : Prop :=
  ∀ (S' : Scheme.{u}) (b : S' ⟶ V) (J : V.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf b J → (J.support : Set V) ⊆ E.support →
    HasLogResolution S' (E.comap b) (comapFamily dd b)

def HasLogResolutionNear (Y : Scheme.{u}) (E : Y.IdealSheafData) {ι : Type} (dd : ι → Y.IdealSheafData) (y : Y) : Prop :=
  ∃ (V : Scheme.{u}) (j : V ⟶ Y) (_ : IsOpenImmersion j), y ∈ Set.range j.base ∧ HasLogResolutionAfterBlowup V (E.comap j) (comapFamily dd j)

def ExistsGeneralizationOfPrimeStalk : Prop :=
  ∀ (X : Scheme.{u}) (x : X) (q : Ideal (X.presheaf.stalk x)) [q.IsPrime], ∃ (t : X) (h : t ⤳ x),
    q = (maximalIdeal (X.presheaf.stalk t)).comap (X.presheaf.stalkSpecializes h).hom

def StalkIsLocalizationOfGeneralization : Prop :=
  ∀ (X : Scheme.{u}) (t x : X) (h : t ⤳ x),
    letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
    IsLocalization.AtPrime (X.presheaf.stalk t)
      ((maximalIdeal (X.presheaf.stalk t)).comap (X.presheaf.stalkSpecializes h).hom)

def StalkIdealGeneralizationEqMap : Prop :=
  ∀ (X : Scheme.{u}) (I : X.IdealSheafData) (t x : X) (h : t ⤳ x),
    stalkIdeal I t = (stalkIdeal I x).map (X.presheaf.stalkSpecializes h).hom

def MemSupportIffStalkIdealNeTop : Prop := ∀ (X : Scheme.{u}) (I : X.IdealSheafData) (x : X), x ∈ I.support ↔ stalkIdeal I x ≠ ⊤

def MemStalkVanishingIdealIff : Prop :=
  ∀ (X : Scheme.{u}) (T : TopologicalSpace.Closeds X) (x : X) (f : X.presheaf.stalk x),
    f ∈ stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T) x ↔
      ∀ (t : X) (h : t ⤳ x), t ∈ T → X.presheaf.stalkSpecializes h f ∈ maximalIdeal (X.presheaf.stalk t)

def IsSncAtOfSpecializes : Prop :=
  ∀ (Y : Scheme.{u}) (E : Y.IdealSheafData) (ι : Type) (dd : ι → Y.IdealSheafData) (t y : Y), t ⤳ y →
    IsSncAt E dd y → IsSncAt E dd t

def IsSncAtIffOfIsIsoStalkMap : Prop :=
  ∀ (W Y : Scheme.{u}) (ρ : W ⟶ Y) (w : W), IsIso (ρ.stalkMap w) →
    (∀ (E : Y.IdealSheafData) (ι : Type) (dd : ι → Y.IdealSheafData),
      IsSncAt (E.comap ρ) (comapFamily dd ρ) w ↔ IsSncAt E dd (ρ.base w)) ∧
    ∀ a : Y.IdealSheafData, IsInvertibleAt (a.comap ρ) w ↔ IsInvertibleAt a (ρ.base w)

def IsIsoRestrictOfIsInvertibleAt : Prop :=
  ∀ (Y W : Scheme.{u}) [IsLocallyNoetherian Y] (ρ : W ⟶ Y) (a : Y.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a →
    ∀ V : Y.Opens, (∀ y ∈ V, IsInvertibleAt a y) → IsIso (ρ ∣_ V)

def IsInvertibleAtOfIsIsoRestrict : Prop :=
  ∀ (Y W : Scheme.{u}) (ρ : W ⟶ Y) (a : Y.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a →
    ∀ V : Y.Opens, IsIso (ρ ∣_ V) → ∀ y ∈ V, IsInvertibleAt a y

def IsInvertibleAtNhds : Prop :=
  ∀ (Y : Scheme.{u}) [IsLocallyNoetherian Y] (a : Y.IdealSheafData) (y : Y), IsInvertibleAt a y →
    ∃ V : Y.Opens, y ∈ V ∧ ∀ y' ∈ V, IsInvertibleAt a y'

def IsInvertibleAtIffIsEffectiveCartier : Prop :=
  ∀ (Y : Scheme.{u}) [IsLocallyNoetherian Y] (a : Y.IdealSheafData), (∀ y, IsInvertibleAt a y) ↔ Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor a

def IsInvertibleAtBlowupComp : Prop :=
  ∀ (Y W W' : Scheme.{u}) [IsLocallyNoetherian Y] (ρ : W ⟶ Y) (ρ' : W' ⟶ W) (a K : Y.IdealSheafData) (a' : W.IdealSheafData),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a → Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ' a' → Desingularization.Blowup.IsBlowupAlongIdealSheaf (ρ' ≫ ρ) K →
    ∀ y : Y, IsInvertibleAt a y → (∀ w, ρ.base w = y → IsInvertibleAt a' w) → IsInvertibleAt K y

def IsInvertibleAtMapOfOpenImmersion : Prop :=
  ∀ (V Y : Scheme.{u}) [IsLocallyNoetherian Y] (j : V ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] (a : V.IdealSheafData) (y : Y),
    IsRegularLocalRing (Y.presheaf.stalk y) → (∀ v : V, j.base v ⤳ y → IsInvertibleAt a v) → IsInvertibleAt (a.map j) y

def ExistsEqMulOfLeEffectiveCartier : Prop :=
  ∀ (Y : Scheme.{u}) [IsLocallyNoetherian Y] (a l : Y.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor l → a ≤ l →
    ∃ a' : Y.IdealSheafData, a = l * a'

def IsBlowupOfIsBlowupMulCartier : Prop :=
  ∀ (Y W : Scheme.{u}) [IsLocallyNoetherian Y] (ρ : W ⟶ Y) (l a : Y.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor l →
    Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ (l * a) → Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a

def HasLogResolutionAfterBlowupOfSpec : Prop :=
  ∀ (B : Type u) [CommRing B] [IsNoetherianRing B] (π : B) (ι : Type) (h : ι → B), π ∈ nonZeroDivisors B →
    SpecHasLogResolutionAfterBlowup B π h → HasLogResolutionAfterBlowup (Spec (CommRingCat.of B)) (idealSheafSpanSingleton π) (fun j => idealSheafSpanSingleton (h j))

def SpecHasLogResolutionIffQuotientTorsion : Prop :=
  ∀ (R R' : Type u) [CommRing R] [CommRing R'] [IsNoetherianRing R] (φ : R →+* R') (π : R) (N : ℕ) (ι : Type) (h : ι → R),
    Function.Surjective φ → (∀ x, φ x = 0 → π ^ N * x = 0) → (SpecHasLogResolutionAfterBlowup R π h ↔ SpecHasLogResolutionAfterBlowup R' (φ π) (fun j => φ (h j)))

def SpecHasLogResolutionIffAdicCompletion : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (π : R) (ι : Type) (h : ι → R),
    SpecHasLogResolutionAfterBlowup R π h ↔ SpecHasLogResolutionAfterBlowup (AdicCompletion (Ideal.span {π}) R) (algebraMap R _ π) (fun j => algebraMap R _ (h j))

def SpecHasLogResolutionOfRingEquiv : Prop :=
  ∀ (R R' : Type u) [CommRing R] [CommRing R'] (e : R ≃+* R') (π : R) (π' : R') (ι : Type) (h : ι → R) (h' : ι → R'),
    Associated (e π) π' → (∀ j, Associated (e (h j)) (h' j)) → SpecHasLogResolutionAfterBlowup R π h → SpecHasLogResolutionAfterBlowup R' π' h'

def SpecHasLogResolutionOfDvdPow : Prop :=
  ∀ (B : Type u) [CommRing B] (π : B) (ι : Type) (h : ι → B) (I : Set ι), (∀ i, i ∉ I → ∃ c : ℕ, h i ∣ π ^ c) →
    SpecHasLogResolutionAfterBlowup B π (fun i : I => h i) → SpecHasLogResolutionAfterBlowup B π h

def SpecHasLogResolutionOfFiniteType : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ D : Type u) [Field κ] [CharP κ p] [CommRing D] [Algebra κ D] [Algebra.FiniteType κ D],
    (frobenius κ p).Finite → ∀ (π : D) (ι : Type) [Finite ι] (ξ : ι → D), IsSncAwayFrom π ξ → SpecHasLogResolutionAfterBlowup D π ξ

def SpecHasLogResolutionOfJacobian : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p], (frobenius κ p).Finite →
  ∀ (m N l : ℕ) (F : Fin l → PolynomialRingOverPowerSeries κ m N) (Dr : Fin l → IntDerivation (PolynomialRingOverPowerSeries κ m N)) (π : PolynomialRingOverPowerSeries κ m N) (M : ℕ) (ι : Type) (col : ι → Fin N),
  Function.Injective col → (∀ j i, (Dr j).1 (MvPolynomial.X (col i)) = 0) →
  (∀ i, parameter κ N i ∈ Ideal.span {π} ⊔ Ideal.span (Set.range F)) →
  π ^ M ∈ Ideal.span {jacobianDet Dr F} ⊔ Ideal.span (Set.range F) →
  SpecHasLogResolutionAfterBlowup (PolynomialRingOverPowerSeries κ m N ⧸ Ideal.span (Set.range F)) (Ideal.Quotient.mk _ π) (fun i => Ideal.Quotient.mk _ (MvPolynomial.X (col i)))

def SpecHasLogResolutionOfLocalizationSub : Prop :=
  SpecHasLogResolutionOfJacobian.{u} → ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p], (frobenius κ p).Finite → ∀ (m N : ℕ)
    (B B₂ : Type u) [CommRing B] [CommRing B₂] (φ : PolynomialRingOverPowerSeries κ m N →+* B), Function.Surjective φ → ∀ (β : B →+* B₂) (c π : B),
    IntermediateLocalization.IsIntermediateLocalizationAway β c → ∀ (M l : ℕ) (F : Fin l → PolynomialRingOverPowerSeries κ m N) (D : Fin l → IntDerivation (PolynomialRingOverPowerSeries κ m N)) (h : PolynomialRingOverPowerSeries κ m N), (∀ i, φ (F i) = 0) →
    (∀ g, φ g = 0 → h * g ∈ Ideal.span (Set.range F)) → β c ∣ β π ^ M → β (φ (h * jacobianDet D F)) ∣ β π ^ M →
    (∀ i, φ (parameter κ N i) ∈ Ideal.span {π}) →
    ∀ (ι : Type) (col : ι → Fin N), Function.Injective col → (∀ j i, (D j).1 (MvPolynomial.X (col i)) = 0) →
      SpecHasLogResolutionAfterBlowup B₂ (β π) (fun i => β (φ (MvPolynomial.X (col i))))

def HasLogResolutionNearOfBlowupProdElkik : Prop :=
  SpecHasLogResolutionOfJacobian.{u} → ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p], (frobenius κ p).Finite →
  ∀ (m N : ℕ) (B : Type u) [CommRing B] (φ : PolynomialRingOverPowerSeries κ m N →+* B), Function.Surjective φ → ∀ (c : ℕ) (col : Fin c → Fin N),
  Function.Injective col → ∀ (π : B) (M : ℕ) (j' : Ideal B), (∀ i, φ (parameter κ N i) ∈ Ideal.span {π}) →
  π ^ M ∈ prodElkikIdealWithVars φ (fun i => MvPolynomial.X (col i)) * j' →
  ∀ (Y₁ : Scheme.{u}) (b : Y₁ ⟶ Spec (CommRingCat.of B)),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf b (Desingularization.Blowup.specIdealSheaf (prodElkikIdealWithVars φ (fun i => MvPolynomial.X (col i)) * j')) → π ∈ nonZeroDivisors B →
    ∀ y : Y₁, b.base y ∈ zeroLocus π →
      HasLogResolutionNear Y₁ ((idealSheafSpanSingleton π).comap b) (comapFamily (fun i => idealSheafSpanSingleton (φ (MvPolynomial.X (col i)))) b) y

def HasLogResolutionOfNear : Prop :=
  ∀ (Y : Scheme.{u}) [IsNoetherian Y] (E : Y.IdealSheafData) (ι : Type) (dd : ι → Y.IdealSheafData),
    (∀ y ∈ E.support, HasLogResolutionNear Y E dd y) → HasLogResolution Y E dd

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
