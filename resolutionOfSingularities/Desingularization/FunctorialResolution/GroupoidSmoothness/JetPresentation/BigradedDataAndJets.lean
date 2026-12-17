import Mathlib
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable def bigradedMonomial {K : Type u} [CommRing K] (ν : ℕ × ℕ) (x : K) : AddMonoidAlgebra K (ℕ × ℕ) :=
  AddMonoidAlgebra.single ν x

structure BigradedData (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] where
  piece : ℕ × ℕ → Submodule A K
  one_mem_piece : (1 : K) ∈ piece 0
  mul_mem_piece : ∀ (ν ν' : ℕ × ℕ) (x y : K), x ∈ piece ν → y ∈ piece ν' → x * y ∈ piece (ν + ν')
  piece_step : ∀ n n' : ℕ, piece (n, n' + 1) ≤ piece (n + 1, n')
  baseIdeal : Ideal A

namespace BigradedData

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)

noncomputable def bigradedAlgebra : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ)) :=
  Algebra.adjoin A {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ f = bigradedMonomial ν x}

lemma bigradedMonomial_mem {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) : bigradedMonomial ν x ∈ Q.bigradedAlgebra := by
  exact Algebra.subset_adjoin ⟨ν, x, hx, rfl⟩

noncomputable def generator {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) : Q.bigradedAlgebra := ⟨bigradedMonomial ν x, Q.bigradedMonomial_mem hx⟩

structure FibrePoint (Λ : Type u) [CommRing Λ] where
  eval : Q.bigradedAlgebra →+* Λ
  eval_spec : ∃ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
    IsUnit (eval (Q.generator h₁) * eval (Q.generator h₂))

variable {Q}

def FibrePoint.HasParameter {Λ : Type u} [CommRing Λ] (P : Q.FibrePoint Λ) (t : Λ) : Prop :=
  ∀ (n n' : ℕ) (m : K) (h : m ∈ Q.piece (n, n' + 1)), P.eval (Q.generator (Q.piece_step n n' h)) = t * P.eval (Q.generator h)

def FibrePoint.LiesOnLevel {Λ : Type u} [CommRing Λ] (P : Q.FibrePoint Λ) (m : ℕ) : Prop :=
  ∀ a ∈ Q.baseIdeal ^ m, P.eval (algebraMap A Q.bigradedAlgebra a) = 0

end BigradedData

def powerSubalgebra (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A] (IS : Ideal A) (q : ℕ) :
    Subalgebra k (A ⧸ IS) :=
  Algebra.adjoin k (Set.range fun x : A ⧸ IS => x ^ q)

structure JetPresentation (R : Type u) [CommRing R] where
  rank : ℕ
  degree : Fin rank → ℕ × ℕ
  degreeBound : ℕ
  degree_le : ∀ i, (degree i).1 + (degree i).2 ≤ degreeBound
  mulCoeff : Fin rank → Fin rank → Fin rank → R
  mulCoeff_degree : ∀ i j l, mulCoeff i j l ≠ 0 → degree l = degree i + degree j
  unitCoeff : Fin rank → R
  unitCoeff_degree : ∀ l, unitCoeff l ≠ 0 → degree l = 0
  levelMap : Fin rank → Fin rank → R
  levelMap_degree : ∀ i l, levelMap i l ≠ 0 → ∃ n n', degree i = (n, n' + 1) ∧ degree l = (n + 1, n')
  levelMap_mulCoeff : ∀ i j, (∃ n n', degree i = (n, n' + 1)) → (degree i + degree j).1 + (degree i + degree j).2 ≤ degreeBound → ∀ s,
    ∑ l, levelMap i l * mulCoeff l j s = ∑ l, mulCoeff i j l * levelMap l s

namespace JetPresentation

variable {R : Type u} [CommRing R] (J : JetPresentation R)

def DegreesInRange (i j : Fin J.rank) : Prop := (J.degree i + J.degree j).1 + (J.degree i + J.degree j).2 ≤ J.degreeBound

structure AlgebraPoint (Λ : Type u) [CommRing Λ] (σ : R →+* Λ) where
  coords : Fin J.rank → Λ
  unit_relation : ∑ l, σ (J.unitCoeff l) * coords l = 1
  mul_relation : ∀ i j, J.DegreesInRange i j → coords i * coords j = ∑ l, σ (J.mulCoeff i j l) * coords l
  coords_spec : ∃ i j, (∃ n, J.degree i = (n + 1, 0)) ∧ (∃ n', J.degree j = (0, n' + 1)) ∧ IsUnit (coords i * coords j)

structure BasisChange (Λ : Type u) [CommRing Λ] where
  source : R →+* Λ
  target : R →+* Λ
  matrix : Matrix (Fin J.rank) (Fin J.rank) Λ
  matrix_unitCoeff : IsUnit matrix
  matrix_degree : ∀ s l, matrix s l ≠ 0 → J.degree s = J.degree l
  matrix_one : ∀ s, ∑ l, matrix s l * source (J.unitCoeff l) = target (J.unitCoeff s)
  matrix_mul : ∀ i j, J.DegreesInRange i j → ∀ s,
    ∑ l, matrix s l * source (J.mulCoeff i j l) = ∑ a, ∑ b, matrix a i * matrix b j * target (J.mulCoeff a b s)
  matrix_levelMap : ∀ i s, ∑ l, matrix s l * source (J.levelMap i l) = ∑ a, matrix a i * target (J.levelMap a s)

end JetPresentation

end Desingularization.FunctorialResolution.GroupoidSmoothness
