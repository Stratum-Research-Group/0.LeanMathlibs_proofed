import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjClosedImmersionIntoProjectiveSpace
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjectiveSpaceBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveSpace.ProjectiveSpaceGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CohenFiniteForm
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DegreeImageSubmodule

open MvPolynomial

variable (B : Type u) {S : Type u} [CommRing B] [CommRing S] [Algebra B S] {N : ℕ} {ι : Type*}
  (g : ι → MvPolynomial (Fin (N + 1)) S)

noncomputable def degreeImageSubmodule (n : ℕ) : Submodule B (MvPolynomial (Fin (N + 1)) S) :=
  (homogeneousSubmodule ι B n).map (aeval g).toLinearMap

variable {B}

theorem mem_degreeImageSubmodule {n : ℕ} {x : MvPolynomial (Fin (N + 1)) S} :
    x ∈ degreeImageSubmodule B g n ↔ ∃ y : MvPolynomial ι B, y.IsHomogeneous n ∧ aeval g y = x := by
  simp [degreeImageSubmodule]

theorem mul_mem_degreeImageSubmodule {a b : ℕ} {x y : MvPolynomial (Fin (N + 1)) S} (hx : x ∈ degreeImageSubmodule B g a) (hy : y ∈ degreeImageSubmodule B g b) :
    x * y ∈ degreeImageSubmodule B g (a + b) := by
  obtain ⟨x', hx', rfl⟩ := (mem_degreeImageSubmodule g).1 hx
  obtain ⟨y', hy', rfl⟩ := (mem_degreeImageSubmodule g).1 hy
  exact (mem_degreeImageSubmodule g).2 ⟨x' * y', hx'.mul hy', map_mul _ _ _⟩

theorem one_mem_degreeImageSubmodule_zero : (1 : MvPolynomial (Fin (N + 1)) S) ∈ degreeImageSubmodule B g 0 :=
  (mem_degreeImageSubmodule g).2 ⟨1, isHomogeneous_one _ _, map_one _⟩

theorem pow_mem_degreeImageSubmodule {x : MvPolynomial (Fin (N + 1)) S} (hx : x ∈ degreeImageSubmodule B g 1) (b : ℕ) : x ^ b ∈ degreeImageSubmodule B g b := by
  induction b with
  | zero => simpa using one_mem_degreeImageSubmodule_zero (B := B) g
  | succ b ih => rw [pow_succ]; exact mul_mem_degreeImageSubmodule g ih hx

theorem smul_C_mul_X (b : B) (a : S) (i : Fin (N + 1)) :
    b • (C a * X i : MvPolynomial (Fin (N + 1)) S) = C (b • a) * X i := by
  rw [Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_apply, C_mul, mul_assoc]

theorem C_mul_X_mem_degreeImageSubmodule_of_span {s : Set S} (hs : Submodule.span B s = ⊤)
    (h : ∀ a ∈ s, ∀ i, (C a * X i : MvPolynomial (Fin (N + 1)) S) ∈ degreeImageSubmodule B g 1) (a : S) (i : Fin (N + 1)) :
    (C a * X i : MvPolynomial (Fin (N + 1)) S) ∈ degreeImageSubmodule B g 1 := by
  have ha : a ∈ Submodule.span B s := hs ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx => exact h x hx i
  | zero => simp
  | add x y _ _ hx hy => rw [C_add, add_mul]; exact add_mem hx hy
  | smul b x _ hx => rw [← smul_C_mul_X]; exact Submodule.smul_mem _ b hx

theorem monomial_one_mem_degreeImageSubmodule (hX : ∀ i, (X i : MvPolynomial (Fin (N + 1)) S) ∈ degreeImageSubmodule B g 1) (d : Fin (N + 1) →₀ ℕ) :
    (monomial d (1 : S)) ∈ degreeImageSubmodule B g d.degree := by
  induction d using Finsupp.induction with
  | zero => simpa using one_mem_degreeImageSubmodule_zero (B := B) g
  | single_add a b f _ _ ih =>
    rw [show monomial (Finsupp.single a b + f) (1 : S) = X a ^ b * monomial f 1 by
        rw [X_pow_eq_monomial, monomial_mul, one_mul], map_add, Finsupp.degree_single]
    exact mul_mem_degreeImageSubmodule g (pow_mem_degreeImageSubmodule g (hX a) b) ih

theorem mem_degreeImageSubmodule_of_isHomogeneous (hCX : ∀ (a : S) i, (C a * X i : MvPolynomial (Fin (N + 1)) S) ∈ degreeImageSubmodule B g 1) {n : ℕ}
    (hn : 1 ≤ n) {p : MvPolynomial (Fin (N + 1)) S} (hp : p.IsHomogeneous n) : p ∈ degreeImageSubmodule B g n := by
  classical
  have hX : ∀ i, (X i : MvPolynomial (Fin (N + 1)) S) ∈ degreeImageSubmodule B g 1 := fun i => by
    simpa using hCX 1 i
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun v hv => ?_
  have hdeg : v.degree = n := by
    have := hp (mem_support_iff.mp hv)
    rw [Finsupp.degree_eq_weight_one]; exact this
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have : v = 0 := Finsupp.ext h
    subst this
    simp at hdeg
    omega
  have hle : Finsupp.single i 1 ≤ v := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
  obtain ⟨w, hv⟩ : ∃ w, v = Finsupp.single i 1 + w :=
    ⟨v - Finsupp.single i 1, (add_tsub_cancel_of_le hle).symm⟩
  have hw : w.degree = n - 1 := by
    have := congrArg Finsupp.degree hv
    rw [map_add, Finsupp.degree_single] at this
    omega
  have e : monomial v (coeff v p) = C (coeff v p) * X i * monomial w 1 := by
    rw [← pow_one (X i), C_mul_X_pow_eq_monomial, monomial_mul, mul_one, ← hv]
  rw [e]
  have := mul_mem_degreeImageSubmodule g (hCX (coeff v p) i) (hw ▸ monomial_one_mem_degreeImageSubmodule g hX w)
  rwa [show 1 + (n - 1) = n by omega] at this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DegreeImageSubmodule
