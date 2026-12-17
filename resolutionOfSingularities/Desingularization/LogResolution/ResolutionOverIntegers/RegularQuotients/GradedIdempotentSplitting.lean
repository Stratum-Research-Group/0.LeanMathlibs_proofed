import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SymmetricAlgebraCharts
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.Module.Projective
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.GradedIdempotentLifting
open MvPolynomial

section
open DirectSum
variable {σ k M : Type*} [CommRing k] [AddCommGroup M] [DecidableEq M] (w : σ → M)
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem coe_decompose_eq_weightedHomogeneousComponent (x : MvPolynomial σ k) (m : M) :
    (decompose (weightedHomogeneousSubmodule k w) x m : MvPolynomial σ k) = weightedHomogeneousComponent w m x :=
  weightedDecomposition.decompose'_apply k w x m

theorem weightedHomogeneousComponent_mul_right {g : MvPolynomial σ k} {e : M} (hg : IsWeightedHomogeneous w g e) (h : MvPolynomial σ k)
    (a b : M) (hab : a = b + e) :
    weightedHomogeneousComponent w a (h * g) = weightedHomogeneousComponent w b h * g := by
  subst hab
  rw [← coe_decompose_eq_weightedHomogeneousComponent, ← coe_decompose_eq_weightedHomogeneousComponent]
  exact coe_decompose_mul_add_of_right_mem (𝒜 := weightedHomogeneousSubmodule k w)
    (by rw [mem_weightedHomogeneousSubmodule]; exact hg)

theorem weightedHomogeneousComponent_mul_left {g : MvPolynomial σ k} {e : M} (hg : IsWeightedHomogeneous w g e) (h : MvPolynomial σ k)
    (a b : M) (hab : a = e + b) :
    weightedHomogeneousComponent w a (g * h) = g * weightedHomogeneousComponent w b h := by
  subst hab
  rw [← coe_decompose_eq_weightedHomogeneousComponent, ← coe_decompose_eq_weightedHomogeneousComponent]
  exact coe_decompose_mul_add_of_left_mem (𝒜 := weightedHomogeneousSubmodule k w)
    (by rw [mem_weightedHomogeneousSubmodule]; exact hg)

theorem isHomogeneous_span {G : Set (MvPolynomial σ k)} (hG : ∀ g ∈ G, ∃ e, IsWeightedHomogeneous w g e) :
    (Ideal.span G).IsHomogeneous (weightedHomogeneousSubmodule k w) := by
  apply Ideal.homogeneous_span
  intro x hx
  obtain ⟨e, he⟩ := hG x hx
  exact ⟨e, by rw [mem_weightedHomogeneousSubmodule]; exact he⟩

theorem weightedHomogeneousComponent_mem {I : Ideal (MvPolynomial σ k)} (hI : I.IsHomogeneous (weightedHomogeneousSubmodule k w))
    {p : MvPolynomial σ k} (hp : p ∈ I) (m : M) : weightedHomogeneousComponent w m p ∈ I :=
  (mem_iff_weightedHomogeneousComponent_mem (w := w) (h := hI) (p := p)).mp hp m

variable {I J : Ideal (MvPolynomial σ k)} {m : ℕ} (n : Fin m → MvPolynomial σ k) (d : Fin m → M)
  (E : Matrix (Fin m) (Fin m) (MvPolynomial σ k))

theorem homogenized_sum_mul_sub_mem (hJ : J.IsHomogeneous (weightedHomogeneousSubmodule k w))
    (hn : ∀ j, IsWeightedHomogeneous w (n j) (d j)) (h1 : ∀ j, ∑ i, E i j * n i - n j ∈ J) (j : Fin m) :
    ∑ i, weightedHomogeneousComponent w (d j - d i) (E i j) * n i - n j ∈ J := by
  have := weightedHomogeneousComponent_mem w hJ (h1 j) (d j)
  have e1 : ∀ i, weightedHomogeneousComponent w (d j) (E i j * n i) =
      weightedHomogeneousComponent w (d j - d i) (E i j) * n i :=
    fun i => weightedHomogeneousComponent_mul_right w (hn i) _ _ _ (by abel)
  have e2 : weightedHomogeneousComponent w (d j) (n j) = n j := by
    rw [weightedHomogeneousComponent_of_mem (w := w) (n := d j) (by rw [mem_weightedHomogeneousSubmodule]; exact hn j),
      if_pos rfl]
  simpa only [map_sub, map_sum, e1, e2] using this

theorem homogenized_sum_mul_mem (hI : I.IsHomogeneous (weightedHomogeneousSubmodule k w)) (hJ : J.IsHomogeneous (weightedHomogeneousSubmodule k w))
    (hn : ∀ j, IsWeightedHomogeneous w (n j) (d j))
    (h2 : ∀ c : Fin m → MvPolynomial σ k, ∑ j, c j * n j ∈ J → ∀ i, ∑ j, E i j * c j ∈ I)
    (c : Fin m → MvPolynomial σ k) (hc : ∑ j, c j * n j ∈ J) (i : Fin m) :
    ∑ j, weightedHomogeneousComponent w (d j - d i) (E i j) * c j ∈ I := by
  rw [mem_iff_weightedHomogeneousComponent_mem (w := w) (h := hI)]
  intro e
  let cD : Fin m → MvPolynomial σ k := fun j => weightedHomogeneousComponent w (e + d i - d j) (c j)
  have hcD : ∑ j, cD j * n j ∈ J := by
    have := weightedHomogeneousComponent_mem w hJ hc (e + d i)
    have e1 : ∀ j, weightedHomogeneousComponent w (e + d i) (c j * n j) = cD j * n j :=
      fun j => weightedHomogeneousComponent_mul_right w (hn j) _ _ _ (by abel)
    simpa only [map_sum, e1] using this
  have := weightedHomogeneousComponent_mem w hI (h2 cD hcD i) e
  have key : ∀ j, weightedHomogeneousComponent w e (weightedHomogeneousComponent w (d j - d i) (E i j) * c j) =
      weightedHomogeneousComponent w e (E i j * cD j) := by
    intro j
    rw [weightedHomogeneousComponent_mul_left w (weightedHomogeneousComponent_isWeightedHomogeneous _ _) (c j) e (e + d i - d j) (by abel),
      weightedHomogeneousComponent_mul_right w (weightedHomogeneousComponent_isWeightedHomogeneous _ _) (E i j) e (d j - d i) (by abel)]
  simpa only [map_sum, key] using this

end

section
variable {R : Type*} [CommRing R] {m : ℕ}

theorem mul_apply_mem_of_mem_left (I : Ideal R) (A B : Matrix (Fin m) (Fin m) R) (hA : ∀ i j, A i j ∈ I) (i j : Fin m) :
    (A * B) i j ∈ I := by
  rw [Matrix.mul_apply]; exact I.sum_mem fun l _ => I.mul_mem_right _ (hA i l)

theorem mul_apply_mem_sq (I : Ideal R) (A B : Matrix (Fin m) (Fin m) R) (hA : ∀ i j, A i j ∈ I) (hB : ∀ i j, B i j ∈ I)
    (i j : Fin m) : (A * B) i j ∈ I ^ 2 := by
  rw [Matrix.mul_apply, pow_two]; exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (hA i l) (hB l j)

theorem mul_self_sub_self_mem (I J : Ideal R) (n : Fin m → R) (E : Matrix (Fin m) (Fin m) R)
    (h1 : ∀ j, ∑ i, E i j * n i - n j ∈ J) (h2 : ∀ c : Fin m → R, ∑ j, c j * n j ∈ J → ∀ i, ∑ j, E i j * c j ∈ I)
    (i k : Fin m) : (E * E - E) i k ∈ I := by
  classical
  have := h2 (fun j => E j k - if j = k then 1 else 0) (by simpa [sub_mul, Finset.sum_sub_distrib] using h1 k) i
  simpa [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib] using this

theorem newton_iteration_mul_self_sub_eq (E : Matrix (Fin m) (Fin m) R) :
    (E * E + E * E + E * E - E * E * E - E * E * E) * (E * E + E * E + E * E - E * E * E - E * E * E) -
        (E * E + E * E + E * E - E * E * E - E * E * E) =
      ((E * E - E) * (E * E - E)) * ((E * E - E) + (E * E - E) + (E * E - E) + (E * E - E) - 1 - 1 - 1) := by
  noncomm_ring

theorem newton_iteration_sub_self_eq (E : Matrix (Fin m) (Fin m) R) :
    (E * E + E * E + E * E - E * E * E - E * E * E) - E = (E * E - E) * (1 - E - E) := by
  noncomm_ring

theorem newton_iteration_spec (I J : Ideal R) (hSqLe : I ^ 2 ≤ J) (n : Fin m → R) (hn : ∀ j, n j ∈ I) (E : Matrix (Fin m) (Fin m) R)
    (h1 : ∀ j, ∑ i, E i j * n i - n j ∈ J) (h2 : ∀ c : Fin m → R, ∑ j, c j * n j ∈ J → ∀ i, ∑ j, E i j * c j ∈ I) :
    let E2 := E * E + E * E + E * E - E * E * E - E * E * E
    (∀ i j, (E2 * E2 - E2) i j ∈ I ^ 2) ∧ (∀ j, ∑ i, E2 i j * n i - n j ∈ J) ∧
      (∀ c : Fin m → R, ∑ j, c j * n j ∈ J → ∀ i, ∑ j, E2 i j * c j ∈ I) := by
  intro E2
  have hN := mul_self_sub_self_mem I J n E h1 h2
  have hD : ∀ i j, (E2 - E) i j ∈ I := by
    intro i j; rw [newton_iteration_sub_self_eq]; exact mul_apply_mem_of_mem_left I _ _ hN i j
  refine ⟨fun i j => ?_, fun j => ?_, fun c hc i => ?_⟩
  · rw [newton_iteration_mul_self_sub_eq, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun l _ => (I ^ 2).mul_mem_right _ (mul_apply_mem_sq I _ _ hN hN i l)
  · have e : ∑ i, E2 i j * n i - n j = ∑ i, (E2 - E) i j * n i + (∑ i, E i j * n i - n j) := by
      simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
    rw [e]
    refine J.add_mem (hSqLe ?_) (h1 j)
    rw [pow_two]; exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hD i j) (hn i)
  · have e : ∑ j, E2 i j * c j = ∑ j, (E2 - E) i j * c j + ∑ j, E i j * c j := by
      simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
    rw [e]
    exact I.add_mem (I.sum_mem fun j _ => I.mul_mem_right _ (hD i j)) (h2 c hc i)

end

section
variable {σ k M : Type*} [CommRing k] [AddCommGroup M] (w : σ → M) {m : ℕ} (d : Fin m → M)

def IsGradedMatrix (A : Matrix (Fin m) (Fin m) (MvPolynomial σ k)) : Prop :=
  ∀ i j, IsWeightedHomogeneous w (A i j) (d j - d i)

variable {w d}

theorem isGradedMatrix_mul {A B : Matrix (Fin m) (Fin m) (MvPolynomial σ k)} (hA : IsGradedMatrix w d A) (hB : IsGradedMatrix w d B) :
    IsGradedMatrix w d (A * B) := by
  intro i j
  rw [Matrix.mul_apply, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [mem_weightedHomogeneousSubmodule]
  have := (hA i l).mul (hB l j)
  rwa [show d l - d i + (d j - d l) = d j - d i by abel] at this

theorem isGradedMatrix_add {A B : Matrix (Fin m) (Fin m) (MvPolynomial σ k)} (hA : IsGradedMatrix w d A) (hB : IsGradedMatrix w d B) :
    IsGradedMatrix w d (A + B) := by
  intro i j
  rw [Matrix.add_apply, ← mem_weightedHomogeneousSubmodule]
  exact Submodule.add_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hA i j))
    ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hB i j))

theorem isGradedMatrix_sub {A B : Matrix (Fin m) (Fin m) (MvPolynomial σ k)} (hA : IsGradedMatrix w d A) (hB : IsGradedMatrix w d B) :
    IsGradedMatrix w d (A - B) := by
  intro i j
  rw [Matrix.sub_apply, ← mem_weightedHomogeneousSubmodule]
  exact Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hA i j))
    ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hB i j))

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.GradedIdempotentLifting
