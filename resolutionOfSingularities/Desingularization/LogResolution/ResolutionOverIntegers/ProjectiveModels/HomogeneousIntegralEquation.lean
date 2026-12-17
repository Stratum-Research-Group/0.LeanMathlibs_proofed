import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.HomogeneousIntegralClosure

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure

open DirectSum

variable {R P B : Type u} [CommRing R] [CommRing P] [Algebra R P] [CommRing B] [Algebra R B]
  {𝒮 : ℕ → Submodule R P} [GradedAlgebra 𝒮] {𝒜 : ℕ → Submodule R B} [GradedAlgebra 𝒜]
  (φ : P →ₐ[R] B) (hφ : ∀ (n : ℕ) (x : P), x ∈ 𝒮 n → φ x ∈ 𝒜 n)

def toGradedRingHom : 𝒮 →+*ᵍ 𝒜 := ⟨φ.toRingHom, fun {n} {x} hx => hφ n x hx⟩

include hφ in
theorem decompose_map_apply (x : P) (n : ℕ) : (decompose 𝒜 (φ x) n : B) = φ (decompose 𝒮 x n) :=
  ((toGradedRingHom φ hφ).map_directSumDecompose (x := x) (i := n)).symm

include hφ in
theorem exists_homogeneous_integral_equation {n : ℕ} {b : B} (hb : b ∈ 𝒜 n) (hi : IsIntegral φ.range b) :
    ∃ (k : ℕ) (q : ℕ → P), (∀ j, q j ∈ 𝒮 ((k - j) * n)) ∧
      b ^ k + ∑ j ∈ Finset.range k, φ (q j) * b ^ j = 0 := by
  classical
  obtain ⟨p, hm, hp⟩ := hi
  have hp' : Polynomial.aeval b p = 0 := by rwa [Polynomial.aeval_def]
  rw [Polynomial.aeval_eq_sum_range] at hp'
  set k := p.natDegree
  have hr : ∀ j, ∃ r : P, φ r = (p.coeff j : B) := fun j => (p.coeff j).2
  choose r hr using hr
  refine ⟨k, fun j => decompose 𝒮 (r j) ((k - j) * n), fun j => SetLike.coe_mem _, ?_⟩
  have h2 := congrArg (GradedRing.proj 𝒜 (k * n)) hp'
  rw [map_sum, map_zero, Finset.sum_range_succ] at h2
  have hterm : ∀ j ∈ Finset.range (k + 1), GradedRing.proj 𝒜 (k * n) (p.coeff j • b ^ j) =
      φ (decompose 𝒮 (r j) ((k - j) * n)) * b ^ j := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hbj : b ^ j ∈ 𝒜 (j * n) := by
      have := SetLike.pow_mem_graded j hb
      rwa [smul_eq_mul] at this
    rw [GradedRing.proj_apply, show p.coeff j • b ^ j = (p.coeff j : B) * b ^ j from rfl,
      coe_decompose_mul_of_right_mem_of_le 𝒜 hbj (Nat.mul_le_mul_right n hjk), ← Nat.sub_mul,
      ← hr, decompose_map_apply φ hφ]
  rw [hterm k (Finset.self_mem_range_succ k), Finset.sum_congr rfl fun j hj =>
    hterm j (Finset.mem_range_succ_iff.2 (Finset.mem_range.1 hj).le)] at h2
  have hk1 : φ (decompose 𝒮 (r k) ((k - k) * n)) = 1 := by
    rw [← decompose_map_apply φ hφ, hr, Nat.sub_self, zero_mul]
    have : ((p.coeff k : φ.range) : B) = 1 := by
      rw [show p.coeff k = 1 from hm]; rfl
    rw [this, decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem]
  rw [hk1, one_mul, add_comm] at h2
  exact h2

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure
