import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
open Finset

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def exponentCarry (p : ℕ) (I J : ι → Fin p) (i : ι) : ℕ := ((I i : ℕ) + J i) / p

theorem pMonomial_mul {S : Type*} [CommRing S] (u : ι → S) (I J : ι → Fin p) :
    pMonomial p u I * pMonomial p u J = pMonomial p u (I + J) * (∏ i, u i ^ exponentCarry p I J i) ^ p := by
  unfold pMonomial
  rw [← prod_mul_distrib, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  simp only [Pi.add_apply, Fin.val_add, exponentCarry]
  exact (Nat.mod_add_div' _ _).symm

theorem sum_pMonomial_mul_sum_pMonomial {S : Type*} [CommRing S] (u : ι → S) (x y : (ι → Fin p) → S) :
    (∑ I, pMonomial p u I * x I) * (∑ J, pMonomial p u J * y J) =
      ∑ K, pMonomial p u K * ∑ IJ ∈ univ.filter (fun IJ : (ι → Fin p) × (ι → Fin p) => IJ.1 + IJ.2 = K),
        (∏ i, u i ^ exponentCarry p IJ.1 IJ.2 i) ^ p * (x IJ.1 * y IJ.2) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
    ← Finset.sum_fiberwise Finset.univ (fun IJ : (ι → Fin p) × (ι → Fin p) => IJ.1 + IJ.2)]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun IJ hMemFilter => ?_
  rw [Finset.mem_filter] at hMemFilter
  have := pMonomial_mul (p := p) u IJ.1 IJ.2
  rw [← hMemFilter.2]
  linear_combination (x IJ.1 * y IJ.2) * this

theorem map_pMonomial {S S' : Type*} [CommRing S] [CommRing S'] (g : S →+* S') (u : ι → S) (I : ι → Fin p) :
    g (pMonomial p u I) = pMonomial p (g ∘ u) I := by simp [pMonomial, map_prod, map_pow]

end

section
variable {R : Type u} [CommRing R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → R}

noncomputable def components (ht : IsPBasis p t) (f : R) : (ι → Fin p) → R := (ht f).choose

theorem eq_sum_pMonomial_mul_components_pow (ht : IsPBasis p t) (f : R) : f = ∑ I, pMonomial p t I * components ht f I ^ p :=
  (ht f).choose_spec.1

theorem components_eq_of_eq_sum (ht : IsPBasis p t) {f : R} {a : (ι → Fin p) → R} (h : f = ∑ I, pMonomial p t I * a I ^ p) :
    components ht f = a := ((ht f).choose_spec.2 a h).symm

theorem components_add (ht : IsPBasis p t) (f g : R) : components ht (f + g) = components ht f + components ht g := by
  apply components_eq_of_eq_sum
  conv_lhs => rw [eq_sum_pMonomial_mul_components_pow ht f, eq_sum_pMonomial_mul_components_pow ht g]
  simp [add_pow_char, mul_add, sum_add_distrib]

theorem components_mul (ht : IsPBasis p t) (f g : R) (K : ι → Fin p) :
    components ht (f * g) K = ∑ IJ ∈ univ.filter (fun IJ : (ι → Fin p) × (ι → Fin p) => IJ.1 + IJ.2 = K),
        (∏ i, t i ^ exponentCarry p IJ.1 IJ.2 i) * (components ht f IJ.1 * components ht g IJ.2) := by
  suffices h : components ht (f * g) = fun K => ∑ IJ ∈ univ.filter (fun IJ : (ι → Fin p) × (ι → Fin p) => IJ.1 + IJ.2 = K),
        (∏ i, t i ^ exponentCarry p IJ.1 IJ.2 i) * (components ht f IJ.1 * components ht g IJ.2) from congrFun h K
  apply components_eq_of_eq_sum
  conv_lhs => rw [eq_sum_pMonomial_mul_components_pow ht f, eq_sum_pMonomial_mul_components_pow ht g]
  rw [sum_pMonomial_mul_sum_pMonomial]
  refine sum_congr rfl fun K _ => ?_
  congr 1
  rw [sum_pow_char]
  refine sum_congr rfl fun IJ _ => ?_
  simp only [mul_pow]

theorem components_one (ht : IsPBasis p t) : components ht (1 : R) = fun I => if I = 0 then 1 else 0 := by
  apply components_eq_of_eq_sum
  rw [Finset.sum_eq_single (0 : ι → Fin p)]
  · simp [pMonomial]
  · intro I _ hI; simp [hI, zero_pow hp.out.ne_zero]
  · simp

def singleExponent (p : ℕ) [Fact p.Prime] (i : ι) : ι → Fin p := fun j => if j = i then ⟨1, (Fact.out : p.Prime).one_lt⟩ else ⟨0, (Fact.out : p.Prime).pos⟩

theorem pMonomial_singleExponent {S : Type*} [CommRing S] (u : ι → S) (i : ι) : pMonomial p u (singleExponent p i) = u i := by
  unfold pMonomial singleExponent
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem components_self (ht : IsPBasis p t) (i : ι) : components ht (t i) = fun I => if I = singleExponent p i then 1 else 0 := by
  apply components_eq_of_eq_sum
  rw [Finset.sum_eq_single (singleExponent p i)]
  · simp [pMonomial_singleExponent]
  · intro I _ hI; simp [hI, zero_pow hp.out.ne_zero]
  · simp

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
