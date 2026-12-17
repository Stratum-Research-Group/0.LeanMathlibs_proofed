import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives

open MvPolynomial IsLocalRing

theorem derivation_apply_eq_sum_pderiv_smul {R σ M : Type*} [CommRing R] [Fintype σ] [DecidableEq σ] [AddCommGroup M]
    [Module (MvPolynomial σ R) M] [Module R M] [IsScalarTower R (MvPolynomial σ R) M]
    (D : Derivation R (MvPolynomial σ R) M) (f : MvPolynomial σ R) :
    D f = ∑ i, pderiv i f • D (X i) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [pderiv_C, zero_smul, Finset.sum_const_zero]
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
  | add f g hf hg =>
    simp only [map_add, add_smul, Finset.sum_add_distrib, hf, hg]
  | mul_X f n hf =>
    rw [Derivation.leibniz, hf]
    have h1 : ∀ i, pderiv i (f * X n) = X n * pderiv i f + f * pderiv i (X n) := by
      intro i; rw [pderiv_mul, mul_comm]
    simp only [h1, add_smul, Finset.sum_add_distrib, mul_smul, Finset.smul_sum]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb; simp [pderiv_X_of_ne (Ne.symm hb)]
    · simp

theorem exists_mul_mem_sq_of_pderiv_mem {k : Type*} [Field k] [PerfectField k] {N : ℕ} (Q : Ideal (MvPolynomial (Fin N) k))
    [Q.IsPrime] (f : MvPolynomial (Fin N) k) (hf : f ∈ Q) (hd : ∀ i, pderiv i f ∈ Q) :
    ∃ s ∉ Q, s * f ∈ Q ^ 2 := by
  classical
  let B := Localization.AtPrime Q
  let L := ResidueField B
  have : Algebra.EssFiniteType k B := inferInstanceAs (Algebra.EssFiniteType k (Localization _))
  have : Algebra.EssFiniteType k L := inferInstanceAs (Algebra.EssFiniteType k (B ⧸ maximalIdeal B))
  have : Algebra.FormallySmooth k B := inferInstanceAs (Algebra.FormallySmooth k (Localization _))
  have : Algebra.FormallySmooth k L := Algebra.FormallySmooth.of_perfectField
  have hsurj : Function.Surjective (algebraMap B L) := IsLocalRing.residue_surjective
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k) (P := B) (A := L) hsurj).mp
    inferInstance
  have hinj : Function.Injective (KaehlerDifferential.kerCotangentToTensor k B L) := by
    intro x y hxy
    have := congrArg l hxy
    simpa [← LinearMap.comp_apply, hl] using this
  have hker : RingHom.ker (algebraMap B L) = maximalIdeal B := IsLocalRing.ker_residue
  have hfm : algebraMap _ B f ∈ RingHom.ker (algebraMap B L) := by
    rw [hker]; exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B Q _).mpr hf
  have hzero : KaehlerDifferential.kerCotangentToTensor k B L
      ((RingHom.ker (algebraMap B L)).toCotangent ⟨_, hfm⟩) = 0 := by
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent]
    let D' : Derivation k (MvPolynomial (Fin N) k) Ω[B⁄k] :=
      (KaehlerDifferential.D k B).compAlgebraMap (MvPolynomial (Fin N) k)
    have hD : KaehlerDifferential.D k B (algebraMap _ B f) = D' f := rfl
    rw [hD, derivation_apply_eq_sum_pderiv_smul D' f, TensorProduct.tmul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← TensorProduct.smul_tmul]
    have : (pderiv i f • (1 : L)) = 0 := by
      rw [Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply _ B L]
      rw [← RingHom.mem_ker, hker]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B Q _).mpr (hd i)
    rw [this, TensorProduct.zero_tmul]
  rw [← map_zero (KaehlerDifferential.kerCotangentToTensor k B L)] at hzero
  have h2 := hinj hzero
  rw [← map_zero ((RingHom.ker (algebraMap B L)).toCotangent), Ideal.toCotangent_eq] at h2
  simp only [ZeroMemClass.coe_zero, sub_zero, hker] at h2
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl] at h2
  obtain ⟨s, hs, h⟩ := h2
  exact ⟨s, hs, h⟩

theorem exists_mul_eq_prime_mul_add_mem_sq_of_pderiv_mem (p : ℕ) [hp : Fact p.Prime] {N : ℕ} (z : Ideal (IntMvPolynomial N)) [z.IsPrime] (hpz : (p : IntMvPolynomial N) ∈ z)
    (F : IntMvPolynomial N) (hF : F ∈ z) (hd : ∀ i, pderiv i F ∈ z) :
    ∃ s ∉ z, ∃ a : IntMvPolynomial N, ∃ q ∈ z ^ 2, s * F = p * a + q := by
  classical
  let φ : IntMvPolynomial N →+* MvPolynomial (Fin N) (ZMod p) := MvPolynomial.map (Int.castRingHom (ZMod p))
  have hφ : Function.Surjective φ := MvPolynomial.map_surjective _ (ZMod.intCast_surjective)
  have hker : RingHom.ker φ = Ideal.span {(p : IntMvPolynomial N)} := by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton]
    simp
  have hkz : RingHom.ker φ ≤ z := by
    rw [hker, Ideal.span_le, Set.singleton_subset_iff]; exact hpz
  let Q := z.map φ
  have hQ : Q.IsPrime := Ideal.map_isPrime_of_surjective hφ hkz
  have hFQ : φ F ∈ Q := Ideal.mem_map_of_mem _ hF
  have hdQ : ∀ i, pderiv i (φ F) ∈ Q := by
    intro i
    have : pderiv i (φ F) = φ (pderiv i F) := by simp [φ, pderiv_map]
    rw [this]; exact Ideal.mem_map_of_mem _ (hd i)
  obtain ⟨s', hs', hsq⟩ := exists_mul_mem_sq_of_pderiv_mem Q (φ F) hFQ hdQ
  obtain ⟨s, rfl⟩ := hφ s'
  have hs : s ∉ z := fun h => hs' (Ideal.mem_map_of_mem _ h)
  rw [← map_mul, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ hφ] at hsq
  obtain ⟨q, hq, hqe⟩ := hsq
  have hmem : s * F - q ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, hqe, sub_self]
  rw [hker, Ideal.mem_span_singleton'] at hmem
  obtain ⟨a, ha⟩ := hmem
  exact ⟨s, hs, a, q, hq, by linear_combination -ha⟩

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives
