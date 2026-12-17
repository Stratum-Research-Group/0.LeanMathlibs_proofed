import Mathlib

noncomputable section

universe u

open AlgebraicGeometry

namespace LargeCharacteristic

abbrev Laurent (R : Type*) [CommRing R] (r : ℕ) :=
  AddMonoidAlgebra R (Fin r → ℤ)

variable {R : Type*} [CommRing R] {r : ℕ}

namespace Laurent

def IsHomogeneousOfDegree (x : Laurent R r) (l : Fin r → ℤ) : Prop :=
  ∀ m, m ≠ l → x.coeff m = 0

def IsHomogeneous (x : Laurent R r) : Prop :=
  ∃ l, x.IsHomogeneousOfDegree l

def monomial (l : Fin r → ℤ) (a : R) : Laurent R r :=
  AddMonoidAlgebra.single l a

def tau (j : Fin r) : Laurent R r :=
  monomial (Pi.single j 1) 1

def component (x : Laurent R r) (l : Fin r → ℤ) : Laurent R r :=
  monomial l (x.coeff l)

theorem monomial_isHomogeneousOfDegree (l : Fin r → ℤ) (a : R) :
    (monomial l a).IsHomogeneousOfDegree l := by
  classical
  intro m hm
  simp [monomial, AddMonoidAlgebra.coeff_single, Ne.symm hm]

end Laurent

def IsGradedSubalgebra (S : Subalgebra R (Laurent R r)) : Prop :=
  ∀ x ∈ S, ∀ l, Laurent.component x l ∈ S

def IsHomogeneousIdealOf {S : Subalgebra R (Laurent R r)} (I : Ideal S) : Prop :=
  ∀ x ∈ I, ∀ l (h : Laurent.component (x : Laurent R r) l ∈ S), (⟨_, h⟩ : S) ∈ I

def degreeSet {S : Subalgebra R (Laurent R r)} (Q : Ideal S) : Set (Fin r → ℤ) :=
  {l | ∃ x : S, (x : Laurent R r).IsHomogeneousOfDegree l ∧ x ∉ Q}

def degreeGroup {S : Subalgebra R (Laurent R r)} (Q : Ideal S) : AddSubgroup (Fin r → ℤ) :=
  AddSubgroup.closure (degreeSet Q)

def IsGoodPrime {S : Subalgebra R (Laurent R r)} (lam : Fin r → ℤ) (Q : Ideal S) : Prop :=
  lam ∈ degreeSet Q

def IsStagePoint {S : Subalgebra R (Laurent R r)} (lam : Fin r → ℤ) (Q : Ideal S) : Prop :=
  Q.IsPrime ∧ IsHomogeneousIdealOf Q ∧ IsGoodPrime lam Q

structure AffineStage (R : Type*) [CommRing R] (r : ℕ) where

  J : (Fin r → ℤ) → Ideal R
  J_eq_top : ∀ l, 0 ≤ l → J l = ⊤
  J_mul : ∀ l m, J l * J m ≤ J (l + m)

  lam : Fin r → ℤ
  lam_ne : lam ≠ 0

namespace AffineStage

variable (st : AffineStage R r)

def algebra : Subalgebra R (Laurent R r) where
  carrier := {x | ∀ l, x.coeff l ∈ st.J l}
  zero_mem' := fun l => by simp
  add_mem' := fun {x y} hx hy l => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Ideal.add_mem _ (hx l) (hy l)
  mul_mem' := fun {x y} hx hy l => by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine Ideal.sum_mem _ fun m₁ _ => Ideal.sum_mem _ fun m₂ _ => ?_
    dsimp only
    split_ifs with h
    · subst h
      exact st.J_mul _ _ (Ideal.mul_mem_mul (hx m₁) (hy m₂))
    · exact Ideal.zero_mem _
  algebraMap_mem' := fun a l => by
    classical
    by_cases h : l = 0
    · subst h
      rw [st.J_eq_top 0 le_rfl]
      trivial
    · rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single]
      simp [Ne.symm h]

theorem mem_algebra {x : Laurent R r} : x ∈ st.algebra ↔ ∀ l, x.coeff l ∈ st.J l :=
  Iff.rfl

theorem algebra_isGraded : IsGradedSubalgebra st.algebra := by
  classical
  intro x hx l m
  simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  split_ifs with h
  · subst h
    exact hx l
  · exact Ideal.zero_mem _

theorem tau_mem (j : Fin r) : (Laurent.tau j : Laurent R r) ∈ st.algebra := by
  classical
  intro l
  simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [← h, st.J_eq_top _ (Pi.single_nonneg.2 zero_le_one)]
    trivial
  · exact Ideal.zero_mem _

def tauElem (j : Fin r) : st.algebra :=
  ⟨Laurent.tau j, st.tau_mem j⟩

def IsPoint (q : Ideal st.algebra) : Prop :=
  IsStagePoint st.lam q

def S1 : Prop :=
  st.algebra.FG

def S2 : Prop :=
  ∀ Q : Ideal st.algebra, Q.IsPrime →
    (IsGoodPrime st.lam Q → ∀ δ : Fin r → ℤ, ∃ c M : ℕ, 1 ≤ c ∧
      (M : ℤ) • st.lam + (c : ℤ) • δ ∈ degreeSet Q) ∧
    (¬ IsGoodPrime st.lam Q → ∃ φ : (Fin r → ℤ) →+ ℤ, (∀ n ∈ degreeSet Q, 0 ≤ φ n) ∧ φ st.lam < 0)

def S3 : Prop :=
  ∀ Q : Ideal st.algebra, Q.IsPrime → IsGoodPrime st.lam Q →
    ∃ (l : Fin r → ℤ) (g : st.algebra), (g : Laurent R r).IsHomogeneousOfDegree l ∧ g ∉ Q ∧
      ∃ P ∈ minimalPrimes R, ∀ y ∈ P, (g : Laurent R r).coeff l * y = 0

def S4 (Z : Set (Ideal R)) : Prop :=
  ∀ x ∈ Z, ∀ l, ¬ st.J l ≤ x

def S5 : Prop :=
  ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → ∀ j, st.tauElem j ∈ q →
    ∀ (l : Fin r → ℤ) (g : st.algebra), (g : Laurent R r).IsHomogeneousOfDegree l → Odd (l j) →
      algebraMap st.algebra (Localization.AtPrime q) g ∈
        Ideal.span {algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)}

open Classical in

def S6 : Prop :=
  ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
    IsRegularLocalRing (Localization.AtPrime q) ∧
      ∀ a : Fin r → Localization.AtPrime q,
        (∑ j ∈ Finset.univ.filter (fun j => st.tauElem j ∈ q),
            a j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2 →
        ∀ j, st.tauElem j ∈ q → a j ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q)

def S7 (II : Ideal R) : Prop :=
  ∀ q : Ideal st.algebra, st.IsPoint q → (∀ j, st.tauElem j ∉ q) →
    ¬ II ≤ q.comap (algebraMap R st.algebra)

def S8 (II : Ideal R) : Prop :=
  ∀ q : Ideal st.algebra, st.IsPoint q → ∃ g₀ ∈ II, ∀ a ∈ II,
    ∃ (l : Fin r → ℤ) (s h : st.algebra), (s : Laurent R r).IsHomogeneousOfDegree l ∧
      (h : Laurent R r).IsHomogeneousOfDegree l ∧ s ∉ q ∧
      s * algebraMap R st.algebra a = h * algebraMap R st.algebra g₀

def IsFree : Prop :=
  ∀ q : Ideal st.algebra, st.IsPoint q → degreeGroup q = ⊤

end AffineStage

def primesIn {X : Scheme.{u}} (U₀ : Set X) (U : X.affineOpens) : Set (Ideal Γ(X, U)) :=
  {P | ∃ x : U.1, (x : X) ∈ U₀ ∧ (U.2.primeIdealOf x).asIdeal = P}

structure Stage (X : Scheme.{u}) where

  r : ℕ

  J : (Fin r → ℤ) → X.IdealSheafData
  J_eq_top : ∀ l, 0 ≤ l → J l = ⊤
  J_mul : ∀ l m (U : X.affineOpens), (J l).ideal U * (J m).ideal U ≤ (J (l + m)).ideal U

  lam : Fin r → ℤ
  lam_ne : lam ≠ 0

namespace Stage

variable {X : Scheme.{u}} (st : Stage X)

def affine (U : X.affineOpens) : AffineStage Γ(X, U) st.r where
  J l := (st.J l).ideal U
  J_eq_top l hl := by
    rw [st.J_eq_top l hl, Scheme.IdealSheafData.ideal_top]
    rfl
  J_mul l m := st.J_mul l m U
  lam := st.lam
  lam_ne := st.lam_ne

def IsPhaseOne (U₀ : Set X) (II : X.IdealSheafData) : Prop :=
  ∀ U : X.affineOpens, (st.affine U).S1 ∧ (st.affine U).S2 ∧ (st.affine U).S3 ∧
    (st.affine U).S4 (primesIn U₀ U) ∧ (st.affine U).S5 ∧ (st.affine U).S7 (II.ideal U) ∧
    (st.affine U).S8 (II.ideal U)

def IsPhaseTwo (U₀ : Set X) (II : X.IdealSheafData) : Prop :=
  ∀ U : X.affineOpens, (st.affine U).S1 ∧ (st.affine U).S2 ∧ (st.affine U).S3 ∧
    (st.affine U).S4 (primesIn U₀ U) ∧ (st.affine U).S6 ∧ (st.affine U).S7 (II.ideal U) ∧
    (st.affine U).S8 (II.ideal U)

def IsLast (U₀ : Set X) (II : X.IdealSheafData) : Prop :=
  st.IsPhaseTwo U₀ II ∧ ∀ U : X.affineOpens, (st.affine U).IsFree

end Stage

end LargeCharacteristic

end
