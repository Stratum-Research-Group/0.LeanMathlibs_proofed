import Mathlib

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Statement

noncomputable def globalSectionsHom {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    k →+* Γ(X, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

@[instance_reducible] noncomputable def functionFieldAlgebra {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (.of k)) : Algebra k X.functionField :=
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  ((X.germToFunctionField ⊤).hom.comp (globalSectionsHom f)).toAlgebra

@[instance_reducible] noncomputable def stalkAlgebra {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) :
    Algebra k (X.presheaf.stalk x) :=
  ((X.presheaf.germ ⊤ x trivial).hom.comp (globalSectionsHom f)).toAlgebra

@[instance_reducible] noncomputable def specFunctionFieldAlgebra (B : Type u) [CommRing B] [IsDomain B] :
    Algebra B (Spec (.of B)).functionField :=
  haveI : Nonempty (⊤ : (Spec (.of B)).Opens) := ⟨⟨genericPoint (Spec (.of B)), trivial⟩⟩
  ((Spec (.of B)).germToFunctionField ⊤).hom.comp (Scheme.ΓSpecIso (.of B)).inv.hom |>.toAlgebra

@[instance_reducible] noncomputable def specFunctionFieldKAlgebra (k B : Type u) [Field k] [CommRing B] [IsDomain B] [Algebra k B] :
    Algebra k (Spec (.of B)).functionField :=
  letI := specFunctionFieldAlgebra B
  ((algebraMap B (Spec (.of B)).functionField).comp (algebraMap k B)).toAlgebra

def LogCanonicalAt {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
    (θ : Derivation k B B) (p : Ideal B) : Prop :=
  (∃ b, θ b ∉ p) ∨ ∀ n : ℕ, ∃ x ∈ p, (⇑θ)^[n] x ∉ p ^ 2

def GeneratesSaturation {k A L : Type*} [CommRing k] [CommRing A] [CommRing L] [Algebra k A] [Algebra k L]
    [Algebra A L] (D : Derivation k L L) (θ : Derivation k A A) : Prop :=
  ∀ η : Derivation k A A,
    (∃ c : L, ∀ a : A, algebraMap A L (η a) = c * D (algebraMap A L a)) ↔ ∃ b : A, η = b • θ

def FoliationLogCanonicalAt {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    (D : letI := functionFieldAlgebra f; Derivation k X.functionField X.functionField) (x : X) : Prop :=
  letI := functionFieldAlgebra f
  letI := stalkAlgebra f x
  ∃ θ : Derivation k (X.presheaf.stalk x) (X.presheaf.stalk x),
    GeneratesSaturation D θ ∧ LogCanonicalAt θ (IsLocalRing.maximalIdeal (X.presheaf.stalk x))

def FoliationByCurvesReduction : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X] [IsProper f],
  letI := functionFieldAlgebra f
  ∀ D : Derivation k X.functionField X.functionField, D ≠ 0 →
  ∃ (W : Scheme.{u}) (π : W ⟶ X) (V : X.Opens),
    IsProper π ∧ (V : Set X).Nonempty ∧ IsIso (π ∣_ V) ∧ Dense ((⇑π) ⁻¹' (V : Set X)) ∧

    (Smooth f → ∀ x : X, IsClosed ({x} : Set X) → FoliationLogCanonicalAt f D x → x ∈ V) ∧

    ∃ (ι : Type u) (_ : Finite ι) (B : ι → Type u) (_ : ∀ i, CommRing (B i)) (_ : ∀ i, IsDomain (B i))
      (_ : ∀ i, Algebra k (B i)) (G : ι → Type u) (_ : ∀ i, CommGroup (G i)) (_ : ∀ i, Finite (G i))
      (_ : ∀ i, MulSemiringAction (G i) (B i)) (_ : ∀ i, SMulCommClass (G i) k (B i))
      (e : ∀ i, Spec (.of (FixedPoints.subring (B i) (G i))) ⟶ W),
      (∀ i, Etale (e i)) ∧ (∀ w : W, ∃ i, w ∈ Set.range ⇑(e i)) ∧
      ∀ i, Algebra.Smooth k (B i) ∧ Algebra.FiniteType k (B i) ∧
        let φ : Spec (.of (B i)) ⟶ X :=
          Spec.map (CommRingCat.ofHom (FixedPoints.subring (B i) (G i)).subtype) ≫ e i ≫ π
        φ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (B i))) ∧
        letI := specFunctionFieldAlgebra (B i)
        letI := specFunctionFieldKAlgebra k (B i)
        ∃ (ιK : X.functionField →+* (Spec (.of (B i))).functionField)
          (Dt : Derivation k (Spec (.of (B i))).functionField (Spec (.of (B i))).functionField)
          (θ : Derivation k (B i) (B i)),

          (∀ (U : X.Opens) [Nonempty U] [Nonempty (φ ⁻¹ᵁ U)] (s : Γ(X, U)),
             ιK (X.germToFunctionField U s) = (Spec (.of (B i))).germToFunctionField (φ ⁻¹ᵁ U) (φ.app U s)) ∧

          (∀ a, Dt (ιK a) = ιK (D a)) ∧

          GeneratesSaturation Dt θ ∧

          ∀ p : Ideal (B i), p.IsMaximal → LogCanonicalAt θ p

end Foliation.Statement
