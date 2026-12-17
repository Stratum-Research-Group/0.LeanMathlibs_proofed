import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AffineTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {jj M : ℕ}

def monomialWeight (d : Fin M → Fin jj → ℤ) (n : Fin M →₀ ℕ) : Fin jj → ℤ := ∑ i, (n i : ℤ) • d i

theorem monomialWeight_add (d : Fin M → Fin jj → ℤ) (n n' : Fin M →₀ ℕ) : monomialWeight d (n + n') = monomialWeight d n + monomialWeight d n' := by
  simp only [monomialWeight, Finsupp.add_apply, Nat.cast_add, add_smul, Finset.sum_add_distrib]

theorem monomialWeight_zero (d : Fin M → Fin jj → ℤ) : monomialWeight d 0 = 0 := by simp [monomialWeight]

theorem monomialWeight_single (d : Fin M → Fin jj → ℤ) (i : Fin M) : monomialWeight d (Finsupp.single i 1) = d i := by
  classical
  simp only [monomialWeight]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

def weightPolynomials (G : TorusGrading Λ K jj) (d : Fin M → Fin jj → ℤ) (l : Fin jj → ℤ) : Submodule Λ (MvPolynomial (Fin M) K) where
  carrier := {p | ∀ n, p.coeff n ∈ G.pc (l - monomialWeight d n)}
  add_mem' := by
    intro p q hp hq n
    rw [MvPolynomial.coeff_add_apply]
    exact Submodule.add_mem _ (hp n) (hq n)
  zero_mem' := by
    intro n
    rw [MvPolynomial.coeff_zero_apply]
    exact Submodule.zero_mem _
  smul_mem' := by
    intro c p hp n
    rw [AddMonoidAlgebra.coeff_smul_apply]
    exact Submodule.smul_mem _ c (hp n)

variable (G : TorusGrading Λ K jj) (d : Fin M → Fin jj → ℤ)

theorem mem_weightPolynomials_of_eq {l l' : Fin jj → ℤ} (h : l = l') {p : MvPolynomial (Fin M) K} (hp : p ∈ weightPolynomials G d l) : p ∈ weightPolynomials G d l' :=
  h ▸ hp

theorem monomial_mem_weightPolynomials {l : Fin jj → ℤ} {c : K} (hc : c ∈ G.pc l) (n : Fin M →₀ ℕ) :
    MvPolynomial.monomial n c ∈ weightPolynomials G d (l + monomialWeight d n) := by
  classical
  intro m
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    simpa using hc
  · exact Submodule.zero_mem _

theorem one_mem_weightPolynomials : (1 : MvPolynomial (Fin M) K) ∈ weightPolynomials G d 0 := by
  have h := monomial_mem_weightPolynomials G d G.one 0
  rw [monomialWeight_zero, add_zero] at h
  simpa using h

theorem C_mem_weightPolynomials {l : Fin jj → ℤ} {c : K} (hc : c ∈ G.pc l) : C c ∈ weightPolynomials G d l := by
  have h := monomial_mem_weightPolynomials G d hc 0
  rw [monomialWeight_zero, add_zero] at h
  simpa using h

theorem X_mem_weightPolynomials (i : Fin M) : (X i : MvPolynomial (Fin M) K) ∈ weightPolynomials G d (d i) := by
  have h := monomial_mem_weightPolynomials G d G.one (Finsupp.single i 1)
  rw [monomialWeight_single, zero_add] at h
  simpa [X] using h

theorem mul_mem_weightPolynomials {a b : Fin jj → ℤ} {p q : MvPolynomial (Fin M) K} (hp : p ∈ weightPolynomials G d a) (hq : q ∈ weightPolynomials G d b) :
    p * q ∈ weightPolynomials G d (a + b) := by
  classical
  intro n
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hx' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have h := G.mul _ _ _ _ (hp x.1) (hq x.2)
  have hw : a - monomialWeight d x.1 + (b - monomialWeight d x.2) = a + b - monomialWeight d n := by
    rw [← hx', monomialWeight_add]
    abel
  rwa [hw] at h

theorem iSupIndep_weightPolynomials : iSupIndep (weightPolynomials G d) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hv0 e he
  ext n
  rw [MvPolynomial.coeff_zero_apply]
  have hG : iSupIndep (fun e => G.pc (e - monomialWeight d n)) :=
    G.indep.comp (f := fun e => e - monomialWeight d n) sub_left_injective
  have hsum : ∑ i ∈ s, (v i).coeff n = 0 := by
    rw [← coeff_sum, hv0, MvPolynomial.coeff_zero_apply]
  exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 hG s (fun i => (v i).coeff n)
    (fun i hi => hv i hi n) hsum e he
end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick
