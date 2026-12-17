import Mathlib
import Foliation.Statement.CurvesReduction
import Foliation.Statement.RationalCharts

open AlgebraicGeometry CategoryTheory IsLocalRing Foliation.Statement RationalCharts Foliation.CodimOne.PowerSeries

universe u

namespace Foliation.Statement

def foliationStalk {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (x : X) :
    letI := stalkAlgebra f x
    Submodule (X.presheaf.stalk x) (Derivation k (X.presheaf.stalk x) (X.presheaf.stalk x)) :=
  letI := functionFieldAlgebra f
  letI := stalkAlgebra f x
  { carrier := {θ | ∃ D ∈ F, ∀ a : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField (θ a) = D (algebraMap (X.presheaf.stalk x) X.functionField a)}
    add_mem' := by
      rintro θ η ⟨D, hD, h⟩ ⟨E, hE, h'⟩
      exact ⟨D + E, F.add_mem hD hE, fun a => by simp [h, h']⟩
    zero_mem' := ⟨0, F.zero_mem, fun a => by simp⟩
    smul_mem' := by
      rintro c θ ⟨D, hD, h⟩
      exact ⟨algebraMap (X.presheaf.stalk x) X.functionField c • D, F.smul_mem _ hD, fun a => by simp [h, Algebra.smul_def]⟩ }

def IsFreeStronglyGoodStalk {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (x : X) : Prop :=
  letI := stalkAlgebra f x
  Module.Free (X.presheaf.stalk x) (foliationStalk f F x) ∧ Module.Finite (X.presheaf.stalk x) (foliationStalk f F x) ∧
    IsStronglyGood (foliationStalk f F x)

def IsGoodPoint {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (x : X) : Prop :=
  IsRegularLocalRing (X.presheaf.stalk x) ∧ IsFreeStronglyGoodStalk f F x

def badLocus {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField)) :
    Set X :=
  {x | ¬ IsGoodPoint f F x}

def IsRegularPointOfFoliation {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (x : X) : Prop :=
  IsRegularLocalRing (X.presheaf.stalk x) ∧
    letI := stalkAlgebra f x
    ∃ C : Submodule (X.presheaf.stalk x) (Derivation k (X.presheaf.stalk x) (X.presheaf.stalk x)),
      IsCompl (foliationStalk f F x) C

def singularLocus {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField)) :
    Set X :=
  {x | ¬ IsRegularPointOfFoliation f F x}

def derivationBaseChangeSpan {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] (ιK : K →+* L)
    (F : Submodule K (Derivation k K K)) : Submodule L (Derivation k L L) :=
  Submodule.span L {Dt | ∃ D ∈ F, ∀ a : K, Dt (ιK a) = ιK (D a)}

def derivationsInBaseChange {k K B L : Type*} [Field k] [Field K] [CommRing B] [Field L] [Algebra k K] [Algebra k B] [Algebra k L]
    [Algebra B L] (ιK : K →+* L) (F : Submodule K (Derivation k K K)) : Submodule B (Derivation k B B) where
  carrier := {θ | ∃ η ∈ derivationBaseChangeSpan ιK F, ∀ b : B, η (algebraMap B L b) = algebraMap B L (θ b)}
  add_mem' := by
    rintro θ θ' ⟨η, hη, h⟩ ⟨η', hη', h'⟩
    exact ⟨η + η', Submodule.add_mem _ hη hη', fun b => by simp [h, h']⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, fun b => by simp⟩
  smul_mem' := by
    rintro c θ ⟨η, hη, h⟩
    exact ⟨algebraMap B L c • η, Submodule.smul_mem _ _ hη, fun b => by simp [h, Algebra.smul_def]⟩

def logFoliationOnChart {k K B L : Type*} [Field k] [Field K] [CommRing B] [Field L] [Algebra k K] [Algebra k B] [Algebra k L]
    [Algebra B L] (ιK : K →+* L) (F : Submodule K (Derivation k K K)) {r : ℕ} (x : Fin r → B) :
    Submodule B (Derivation k B B) :=
  logDerivations k B x ⊓ derivationsInBaseChange ιK F

def localizeDerivationModule {k B : Type*} [Field k] [CommRing B] [Algebra k B] (TT : Submodule B (Derivation k B B)) (p : Ideal B)
    [p.IsPrime] :
    Submodule (Localization.AtPrime p) (Derivation k (Localization.AtPrime p) (Localization.AtPrime p)) :=
  Submodule.span (Localization.AtPrime p)
    {θ' | ∃ θ ∈ TT, ∀ b : B, θ' (algebraMap B (Localization.AtPrime p) b) = algebraMap B (Localization.AtPrime p) (θ b)}

def IsSncAt {B : Type*} [CommRing B] {r : ℕ} (x : Fin r → B) (p : Ideal B) : Prop :=
  ∀ c : Fin r → B, (∀ j, x j ∉ p → c j = 0) → ∑ j, c j * x j ∈ p ^ 2 → ∀ j, c j ∈ p

def HasReductionOver {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (Z : Set X) (hZ : IsClosed Z) : Prop :=
  letI := functionFieldAlgebra f
  let U : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  ∃ (W : Scheme.{u}) (π : W ⟶ X),
    IsProper π ∧ IsIso (π ∣_ U) ∧ Dense ((⇑π) ⁻¹' (U : Set X)) ∧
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
        ∃ (ιK : X.functionField →+* (Spec (.of (B i))).functionField) (r : ℕ) (x : Fin r → B i),

          (∀ (V : X.Opens) [Nonempty V] [Nonempty (φ ⁻¹ᵁ V)] (s : Γ(X, V)),
             ιK (X.germToFunctionField V s) = (Spec (.of (B i))).germToFunctionField (φ ⁻¹ᵁ V) (φ.app V s)) ∧

          (∀ q : Spec (.of (B i)), φ q ∈ Z ↔ ∃ j, x j ∈ q.asIdeal) ∧

          (∀ p : Ideal (B i), p.IsMaximal → IsSncAt x p) ∧

          (∀ (g : G i) (j : Fin r) (p : Ideal (B i)), p.IsMaximal → x j ∈ p → g • x j ∈ p →
             ∃ s ∉ p, s * (g • x j) ∈ Ideal.span {x j}) ∧

          Nonempty (Module.Basis (Fin (Module.finrank X.functionField F)) (B i) (logFoliationOnChart ιK F x)) ∧

          ∀ (p : Ideal (B i)) [p.IsMaximal], IsStronglyGood (localizeDerivationModule (logFoliationOnChart ιK F x) p)

def FoliationReductionAnyRank : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [IsProper f] [Smooth f],
  letI := functionFieldAlgebra f
  ∀ F : Submodule X.functionField (Derivation k X.functionField X.functionField), (∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) →
  ∀ (Z : Set X) (hZ : IsClosed Z), Z ≠ Set.univ → (∀ x : X, x ∉ Z → IsFreeStronglyGoodStalk f F x) →
    HasReductionOver f F Z hZ

def FoliationReductionAnyRankBadLocus : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [IsProper f],
  letI := functionFieldAlgebra f
  ∀ F : Submodule X.functionField (Derivation k X.functionField X.functionField), (∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) →
    ∃ hB : IsClosed (badLocus f F), badLocus f F ≠ Set.univ ∧ HasReductionOver f F (badLocus f F) hB

def FoliationReductionAnyRankSingularLocus : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [IsProper f],
  letI := functionFieldAlgebra f
  ∀ F : Submodule X.functionField (Derivation k X.functionField X.functionField), (∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) →
    ∃ hS : IsClosed (singularLocus f F), singularLocus f F ≠ Set.univ ∧ HasReductionOver f F (singularLocus f F) hS

end Foliation.Statement
