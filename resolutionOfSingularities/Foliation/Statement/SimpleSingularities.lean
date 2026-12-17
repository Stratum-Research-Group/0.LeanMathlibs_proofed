import Mathlib
import Foliation.Statement.CurvesReduction

open AlgebraicGeometry CategoryTheory Foliation.Statement

universe u

namespace Foliation.Statement

noncomputable def coordinateIdeal (k : Type*) [Field k] (m : ℕ) : Ideal (MvPowerSeries (Fin m) k) :=
  RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries (Fin m) k →+* k)

abbrev FormalMeromorphic (k : Type*) [Field k] (m : ℕ) : Type _ := FractionRing (MvPowerSeries (Fin m) k)

noncomputable def formalCoordinate {k : Type*} [Field k] {m : ℕ} (j : Fin m) : FormalMeromorphic k m :=
  algebraMap (MvPowerSeries (Fin m) k) (FormalMeromorphic k m) (MvPowerSeries.X j)

def IsFormalCoordinates {k A : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A] {m : ℕ}
    (ι : A →ₐ[k] MvPowerSeries (Fin m) k) : Prop :=
  ∀ N : ℕ, Function.Surjective ((Ideal.Quotient.mk (coordinateIdeal k m ^ N)).comp ι.toRingHom) ∧
    RingHom.ker ((Ideal.Quotient.mk (coordinateIdeal k m ^ N)).comp ι.toRingHom) = IsLocalRing.maximalIdeal A ^ N

def IsLocalEquation {W : Scheme.{u}} {e p : W} (h : e ⤳ p) (g : W.presheaf.stalk p) : Prop :=
  Ideal.span {g} = Ideal.comap (W.presheaf.stalkSpecializes h).hom (IsLocalRing.maximalIdeal (W.presheaf.stalk e))

def NonResonant {k : Type*} [Field k] {m : ℕ} (I : Finset (Fin m)) (lam : Fin m → k) : Prop :=
  ∀ mm : Fin m → ℕ, (∀ j, j ∉ I → mm j = 0) → mm ≠ 0 → ∑ j ∈ I, (mm j : k) * lam j ≠ 0

def IsLogarithmicNormalForm {k : Type*} [Field k] {m : ℕ} (I : Finset (Fin m)) (lam : Fin m → k) (a : Fin m → FormalMeromorphic k m) :
    Prop :=
  (∀ j, a j = if j ∈ I then algebraMap k (FormalMeromorphic k m) (lam j) / formalCoordinate j else 0) ∧ NonResonant I lam

def IsPoleNormalForm {k : Type*} [Field k] {m : ℕ} (I : Finset (Fin m)) (lam : Fin m → k) (n : Fin m → ℕ)
    (a : Fin m → FormalMeromorphic k m) : Prop :=
  (∀ j, j ∉ I → n j = 0) ∧ n ≠ 0 ∧
  (∀ j, a j = if j ∈ I then
      (algebraMap k (FormalMeromorphic k m) (lam j) - (n j : FormalMeromorphic k m) * (∏ i, formalCoordinate i ^ n i)⁻¹) / formalCoordinate j else 0) ∧
  ∀ mm : Fin m → ℕ, (∀ j, mm j ≠ 0 → j ∈ I ∧ n j = 0) → mm ≠ 0 → ∑ j ∈ I, (mm j : k) * lam j ≠ 0

def IsIntegrableForm {k K : Type*} [Field k] [Field K] [Algebra k K] (ω : Ω[K⁄k]) : Prop :=
  ∀ A B C : Derivation k K K,
    let ev : Derivation k K K → K := fun D => D.liftKaehlerDifferential ω
    let dω : Derivation k K K → Derivation k K K → K := fun D D' => D (ev D') - D' (ev D) - ev ⁅D, D'⁆
    ev A * dω B C - ev B * dω A C + ev C * dω A B = 0

def IsSNCDivisor {W : Scheme.{u}} {r : ℕ} (E : Fin r → W) : Prop :=
  Function.Injective E ∧ (∀ i, ringKrullDim (W.presheaf.stalk (E i)) = 1) ∧
  ∀ w : W, ∃ g : Fin r → W.presheaf.stalk w, (∀ i (h : E i ⤳ w), IsLocalEquation h (g i)) ∧
    ∀ a : Fin r → W.presheaf.stalk w, (∀ i, ¬ E i ⤳ w → a i = 0) →
      ∑ i, a i * g i ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk w) ^ 2 →
      ∀ i, a i ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk w)

def sncSupport {W : Scheme.{u}} {r : ℕ} (E : Fin r → W) : Set W := ⋃ i, closure {E i}

def exceptionalLocus {W X : Scheme.{u}} (π : W ⟶ X) : Set W :=
  {w | ¬ ∃ U : X.Opens, π w ∈ U ∧ IsIso (π ∣_ U)}

def IsSimpleSingularityAt {k : Type u} [Field k] {X W : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k)) (π : W ⟶ X)
    (ω₀ : letI := functionFieldAlgebra f; Ω[X.functionField⁄k]) {r : ℕ} (E : Fin r → W) (p : W) : Prop :=
  letI := functionFieldAlgebra f
  letI := stalkAlgebra (π ≫ f) p
  ∃ (m : ℕ) (ι : W.presheaf.stalk p →ₐ[k] MvPowerSeries (Fin m) k), IsFormalCoordinates ι ∧
  ∃ J : Fin r → Fin m,
    (∀ i (h : E i ⤳ p), ∃ g, IsLocalEquation h g ∧
      ∃ u : (MvPowerSeries (Fin m) k)ˣ, ι g = (u : MvPowerSeries (Fin m) k) * MvPowerSeries.X (J i)) ∧
    (∀ i i', E i ⤳ p → E i' ⤳ p → J i = J i' → i = i') ∧
  ∃ ιK : X.functionField →+* FormalMeromorphic k m,
    (∀ a : X.presheaf.stalk (π p), ιK (algebraMap _ X.functionField a) =
      algebraMap (MvPowerSeries (Fin m) k) (FormalMeromorphic k m) (ι ((π.stalkMap p).hom a))) ∧
  letI := ιK.toAlgebra
  ∃ φ : Fin m → (Ω[X.functionField⁄k] →ₗ[X.functionField] FormalMeromorphic k m),
    (∀ j (a : X.presheaf.stalk (π p)), φ j (KaehlerDifferential.D k X.functionField (algebraMap _ _ a)) =
      algebraMap (MvPowerSeries (Fin m) k) (FormalMeromorphic k m)
        (MvPowerSeries.pderiv (R := k) j (ι ((π.stalkMap p).hom a)))) ∧
  ∃ (I : Finset (Fin m)) (lam : Fin m → k) (c : FormalMeromorphic k m),
    I.Nonempty ∧ {j | j ∈ I ∧ ∀ i, E i ⤳ p → J i ≠ j}.Subsingleton ∧ c ≠ 0 ∧
    (IsLogarithmicNormalForm I lam (fun j => c * φ j ω₀) ∨ ∃ n, IsPoleNormalForm I lam n (fun j => c * φ j ω₀))

def ExistsSimpleModel : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [AlgebraicGeometry.IsIntegral X] [IsProper f],
  letI := functionFieldAlgebra f
  ∀ ω₀ : Ω[X.functionField⁄k], ω₀ ≠ 0 → IsIntegrableForm ω₀ →
  ∃ (W : Scheme.{u}) (π : W ⟶ X) (V : X.Opens),
    IsProper π ∧ (V : Set X).Nonempty ∧ IsIso (π ∣_ V) ∧ Dense ((⇑π) ⁻¹' (V : Set X)) ∧ Smooth (π ≫ f) ∧
    ∃ (r : ℕ) (E : Fin r → W), IsSNCDivisor E ∧
      ∀ p : W, IsClosed ({p} : Set W) → IsSimpleSingularityAt f π ω₀ E p

def ExistsSimpleModelWithBoundary : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [AlgebraicGeometry.IsIntegral X] [IsProper f],
  letI := functionFieldAlgebra f
  ∀ ω₀ : Ω[X.functionField⁄k], ω₀ ≠ 0 → IsIntegrableForm ω₀ →
  ∀ Sig : Set X, IsClosed Sig → Sig ≠ Set.univ →
  ∃ (W : Scheme.{u}) (π : W ⟶ X) (V : X.Opens),
    IsProper π ∧ (V : Set X).Nonempty ∧ IsIso (π ∣_ V) ∧ Dense ((⇑π) ⁻¹' (V : Set X)) ∧ Smooth (π ≫ f) ∧
    ∃ (r : ℕ) (E : Fin r → W), IsSNCDivisor E ∧
      (∀ p : W, IsClosed ({p} : Set W) → IsSimpleSingularityAt f π ω₀ E p) ∧
      (∃ S : Set (Fin r), (⇑π) ⁻¹' Sig = ⋃ i ∈ S, closure {E i}) ∧
      exceptionalLocus π ⊆ sncSupport E

end Foliation.Statement
