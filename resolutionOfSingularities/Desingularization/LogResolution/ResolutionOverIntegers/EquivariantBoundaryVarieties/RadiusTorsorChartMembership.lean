import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorTranscendence
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem eval₂_map_val_eq_eval₂_toExtensionHom (A : Subalgebra k K) (P : Polynomial A) (u : K') :
    (P.map A.val.toRingHom).eval₂ (algebraMap K K') u = P.eval₂ (toExtensionHom A) u := by
  rw [eval₂_map]; rfl

theorem isIntegral_of_isIntegral_laurentAdjoin {A : Subalgebra k K} {u : K'} (hu0 : u ≠ 0) (hu : Transcendental K u) {f : K}
    (hf : IsIntegral (Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ {u, u⁻¹}))
      (algebraMap K K' f)) : IsIntegral A f := by
  set C := Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ {u, u⁻¹})
  obtain ⟨p, hm, hp⟩ := hf
  set n := p.natDegree
  rw [hm.as_sum] at hp
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C] at hp
  have hrep : ∀ i, ∃ N : ℕ, ∃ P : Polynomial A, ((p.coeff i : C) : K') * u ^ N = P.eval₂ (toExtensionHom A) u :=
    fun i => exists_mul_pow_eq_eval₂_of_mem_adjoin hu0 (p.coeff i).2
  choose Nf Pf hNP using hrep
  set M := ∑ i ∈ Finset.range n, Nf i
  have hle : ∀ i ∈ Finset.range n, Nf i ≤ M := fun i hi =>
    Finset.single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _) hi
  set Q : ℕ → Polynomial A := fun i => Pf i * X ^ (M - Nf i)
  have hQ : ∀ i ∈ Finset.range n, ((p.coeff i : C) : K') * u ^ M = (Q i).eval₂ (toExtensionHom A) u := by
    intro i hi
    have : u ^ M = u ^ Nf i * u ^ (M - Nf i) := by rw [← pow_add, Nat.add_sub_cancel' (hle i hi)]
    simp only [Q, eval₂_mul, eval₂_X_pow, ← hNP i, this, mul_assoc]
  set Qt : Polynomial K := Polynomial.C (f ^ n) * X ^ M +
    ∑ i ∈ Finset.range n, Polynomial.C (f ^ i) * (Q i).map A.val.toRingHom
  have hQt : Qt.eval₂ (algebraMap K K') u = 0 := by
    simp only [Qt, eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_finsetSum, eval₂_map_val_eq_eval₂_toExtensionHom]
    have h2 : ∑ i ∈ Finset.range n, algebraMap K K' (f ^ i) * (Q i).eval₂ (toExtensionHom A) u =
        (∑ i ∈ Finset.range n, ((p.coeff i : C) : K') * algebraMap K K' f ^ i) * u ^ M := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [← hQ i hi, map_pow]; ring
    rw [h2, map_pow, ← add_mul]
    have h3 : algebraMap K K' f ^ n + ∑ i ∈ Finset.range n, ((p.coeff i : C) : K') * algebraMap K K' f ^ i = 0 := by
      simpa using hp
    rw [h3, zero_mul]
  have hQt0 : Qt = 0 := by
    by_contra hne
    exact hu ⟨Qt, hne, by rw [aeval_def]; exact hQt⟩
  have hcoeff := congrArg (fun P => Polynomial.coeff P M) hQt0
  simp only [Qt, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_map, coeff_X_pow_self, mul_one, coeff_zero] at hcoeff
  let a : ℕ → A := fun i => (Q i).coeff M
  refine ⟨X ^ n + ∑ i : Fin n, Polynomial.C (a i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
  rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
  have hsum : ∑ i : Fin n, (algebraMap A K (a i)) * f ^ (i : ℕ) =
      ∑ i ∈ Finset.range n, (algebraMap A K (a i)) * f ^ i :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (algebraMap A K (a i)) * f ^ i) n
  rw [hsum, ← hcoeff]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem algebraMap_mem_radiusTorsorChart_iff {A : Subalgebra k K} (hA : IsNormalAffineChart A) {m₁ m₂ : K} {r : ℕ} {T : K'} (h₁ : m₁ ≠ 0)
    (h₂ : m₂ ≠ 0) (hr : 0 < r) (hT : Transcendental K T) (f : K) :
    algebraMap K K' f ∈ radiusTorsorChart A m₁ m₂ r T ↔ f ∈ A := by
  constructor
  · intro hf
    exact hA.2.2 f (isIntegral_of_isIntegral_laurentAdjoin (radiusTorsorUnit_ne_zero h₁ h₂ (ne_zero_of_transcendental hT)) (transcendental_radiusTorsorUnit h₁ h₂ hr hT)
      (isIntegral_of_mem_normalization hf))
  · intro hf
    exact mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T ⟨f, hf, rfl⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
