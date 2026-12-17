import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.AdjoinVariables
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras MvPolynomial

universe u

variable {k Kb : Type u} [Field k] [Field Kb] [Algebra k Kb] {N j : ℕ}

def monomialWeight (w : Fin N → Fin j → ℤ) (d : Fin N →₀ ℕ) : Fin j → ℤ := ∑ b, d b • w b

theorem monomialWeight_add (w : Fin N → Fin j → ℤ) (d e : Fin N →₀ ℕ) : monomialWeight w (d + e) = monomialWeight w d + monomialWeight w e := by
  simp [monomialWeight, add_smul, Finset.sum_add_distrib]

@[simp] theorem monomialWeight_zero (w : Fin N → Fin j → ℤ) : monomialWeight w 0 = 0 := by simp [monomialWeight]

theorem monomialWeight_single (w : Fin N → Fin j → ℤ) (b : Fin N) : monomialWeight w (Finsupp.single b 1) = w b := by
  simp [monomialWeight, Finsupp.single_apply]

def weightedHomogeneousSubmodule (G : TorusGrading k Kb j) (w : Fin N → Fin j → ℤ) (l : Fin j → ℤ) : Submodule k (MvPolynomial (Fin N) Kb) where
  carrier := {P | ∀ d, P.coeff d ∈ G.pc (l - monomialWeight w d)}
  zero_mem' := fun d => by simp
  add_mem' := fun hP hQ d => by rw [MvPolynomial.coeff_add_apply]; exact add_mem (hP d) (hQ d)
  smul_mem' := fun c P hP d => by rw [AddMonoidAlgebra.coeff_smul_apply]; exact Submodule.smul_mem _ c (hP d)

theorem mul_mem_weightedHomogeneousSubmodule {G : TorusGrading k Kb j} {w : Fin N → Fin j → ℤ} {l l' : Fin j → ℤ} {P Q : MvPolynomial (Fin N) Kb}
    (hP : P ∈ weightedHomogeneousSubmodule G w l) (hQ : Q ∈ weightedHomogeneousSubmodule G w l') : P * Q ∈ weightedHomogeneousSubmodule G w (l + l') := by
  intro d
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h := G.mul _ _ _ _ (hP x.1) (hQ x.2)
  have he : l - monomialWeight w x.1 + (l' - monomialWeight w x.2) = l + l' - monomialWeight w d := by
    rw [← hx, monomialWeight_add]; abel
  rwa [he] at h

theorem C_mem_weightedHomogeneousSubmodule {G : TorusGrading k Kb j} (w : Fin N → Fin j → ℤ) {l : Fin j → ℤ} {a : Kb} (ha : a ∈ G.pc l) :
    (C a : MvPolynomial (Fin N) Kb) ∈ weightedHomogeneousSubmodule G w l := by
  intro d
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using ha
  · exact zero_mem _

theorem one_mem_weightedHomogeneousSubmodule (G : TorusGrading k Kb j) (w : Fin N → Fin j → ℤ) : (1 : MvPolynomial (Fin N) Kb) ∈ weightedHomogeneousSubmodule G w 0 := by
  rw [← C_1]; exact C_mem_weightedHomogeneousSubmodule w G.one

theorem X_mem_weightedHomogeneousSubmodule (G : TorusGrading k Kb j) (w : Fin N → Fin j → ℤ) (b : Fin N) :
    (X b : MvPolynomial (Fin N) Kb) ∈ weightedHomogeneousSubmodule G w (w b) := by
  intro d
  rw [coeff_X']
  split_ifs with h
  · subst h; simpa [monomialWeight_single] using G.one
  · exact zero_mem _

theorem prod_mem_weightedHomogeneousSubmodule {G : TorusGrading k Kb j} {w : Fin N → Fin j → ℤ} {ι' : Type*} (s : Finset ι')
    (l : ι' → Fin j → ℤ) (P : ι' → MvPolynomial (Fin N) Kb) (hP : ∀ i ∈ s, P i ∈ weightedHomogeneousSubmodule G w (l i)) :
    (∏ i ∈ s, P i) ∈ weightedHomogeneousSubmodule G w (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weightedHomogeneousSubmodule G w
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weightedHomogeneousSubmodule (hP a (Finset.mem_insert_self a s)) (ih fun i hi => hP i (Finset.mem_insert_of_mem hi))

theorem weightedHomogeneousSubmodule_congr {G : TorusGrading k Kb j} {w : Fin N → Fin j → ℤ} {l l' : Fin j → ℤ} (h : l = l')
    {P : MvPolynomial (Fin N) Kb} (hP : P ∈ weightedHomogeneousSubmodule G w l) : P ∈ weightedHomogeneousSubmodule G w l' := h ▸ hP

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
