import LargeCharacteristic.Descent.Defs
import LargeCharacteristic.Foundations.FiniteAlgebraRoots
import LargeCharacteristic.PBasis

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

universe u

structure GenericData (B : Type u) [CommRing B] where

  μ : ℕ

  m : ℕ

  e : ℕ

  x : Fin m → B

  Y : Fin e → B

  N : ℕ

  n : Fin e → ℕ
  N_pos : 0 < N
  n_pos : ∀ j, 0 < n j
  n_le : ∀ j, n j ≤ N

  c : Fin m → ℕ → B
  c_mem : ∀ i l, 1 ≤ l → l ≤ μ → c i l ∈ weightedMonomialIdeal Y (fun j => (n j : ℝ) / N) l
  relation : ∀ i, x i ^ μ + ∑ l ∈ Finset.Icc 1 μ, c i l * x i ^ (μ - l) = 0

namespace GenericData

variable {B : Type u} [CommRing B] (D : GenericData B)

def P : Ideal B := Ideal.span (Set.range D.x ∪ Set.range D.Y)

abbrev A : Type u := B ⧸ D.P

abbrev rees : Subalgebra B (Laurent B 1) := vertexAlgebra D.x D.Y D.N D.n

abbrev gr : Type u := D.rees ⧸ Ideal.span {vertexT D.x D.Y D.N D.n}

abbrev polyRing : Type u := MvPolynomial (Fin D.e) D.A

private theorem genericData_tau_pow_mul_monomial (a : B) (N : ℕ) :
    (Laurent.tau (0 : Fin 1) : Laurent B 1) ^ N * Laurent.monomial (fun _ => -(N : ℤ)) a =
      algebraMap B (Laurent B 1) a := by
  rw [Laurent.tau, Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
  have h0 : (N • Pi.single (0 : Fin 1) (1 : ℤ) + fun _ => -(N : ℤ)) = 0 := by
    ext i
    fin_cases i
    simp
  rw [h0]
  rfl

theorem P_le_comap : D.P ≤ (Ideal.span {vertexT D.x D.Y D.N D.n}).comap (algebraMap B D.rees) := by
  rw [GenericData.P, Ideal.span_le]
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · have h : algebraMap B D.rees (D.x i) =
        vertexT D.x D.Y D.N D.n ^ D.N * vertexX D.x D.Y D.N D.n i := by
      apply Subtype.ext
      rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
      exact (genericData_tau_pow_mul_monomial (D.x i) D.N).symm
    rw [SetLike.mem_coe, Ideal.mem_comap]
    rw [h]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ D.N_pos)
  · have h : algebraMap B D.rees (D.Y j) =
        vertexT D.x D.Y D.N D.n ^ D.n j * vertexY D.x D.Y D.N D.n j := by
      apply Subtype.ext
      rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
      exact (genericData_tau_pow_mul_monomial (D.Y j) (D.n j)).symm
    rw [SetLike.mem_coe, Ideal.mem_comap]
    rw [h]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ (D.n_pos j))

def grMapA : D.A →+* D.gr :=
  Ideal.Quotient.lift D.P ((Ideal.Quotient.mk _).comp (algebraMap B D.rees)) fun _ ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (D.P_le_comap ha)

def grMap : D.polyRing →+* D.gr :=
  MvPolynomial.eval₂Hom D.grMapA fun j => Ideal.Quotient.mk _ (vertexY D.x D.Y D.N D.n j)

@[instance_reducible]
def grAlgebra : Algebra D.polyRing D.gr := D.grMap.toAlgebra

def grX (i : Fin D.m) : D.gr := Ideal.Quotient.mk _ (vertexX D.x D.Y D.N D.n i)

def rank [D.P.IsPrime] : ℕ :=
  letI : Module D.polyRing D.gr := D.grAlgebra.toModule
  genericRank D.polyRing D.gr

def IsGrCharSystem [D.P.IsPrime]
    (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) : Prop :=
  letI := D.grAlgebra
  F.deg = D.rank ∧ ∀ i, (F.f i).map (algebraMap D.polyRing (FractionRing D.polyRing)) =
    (haveI := hfin; genericCharpoly D.polyRing D.gr (D.grX i))

def polyBasis {ι : Type*} (b : ι → D.A) : ι ⊕ Fin D.e → D.polyRing :=
  Sum.elim (fun i => MvPolynomial.C (b i)) MvPolynomial.X

def primeR (z : Ideal B) : Ideal D.polyRing :=
  Ideal.span ((MvPolynomial.C '' (z.map (Ideal.Quotient.mk D.P) : Set D.A)) ∪
    Set.range MvPolynomial.X)

end GenericData

end Descent

end LargeCharacteristic

end
