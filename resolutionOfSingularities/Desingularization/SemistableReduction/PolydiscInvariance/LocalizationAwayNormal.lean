import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.ChartExtensionProperties
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace ExistsCenterOfBoundedSubalgebra
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_away (z : Subalgebra k K) (f : K) : z ≤ away z f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (z : Subalgebra k K) (f : K) : f⁻¹ ∈ away z f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem isNoetherianRing_away {z : Subalgebra k K} {f : K} [IsNoetherianRing z] (hf0 : f ≠ 0)
    (hm : ∀ x ∈ away z f, ∃ n : ℕ, f ^ n * x ∈ z) : IsNoetherianRing (away z f) := by
  let φ : Polynomial z →+* away z f :=
    Polynomial.eval₂RingHom (Subalgebra.inclusion (le_away z f)).toRingHom
      ⟨f⁻¹, inv_mem_away z f⟩
  refine isNoetherianRing_of_surjective _ _ φ ?_
  intro y
  obtain ⟨n, hn⟩ := hm y y.2
  refine ⟨Polynomial.C ⟨_, hn⟩ * Polynomial.X ^ n, ?_⟩
  apply Subtype.ext
  simp only [φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
  show f ^ n * (y : K) * f⁻¹ ^ n = y
  rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hf0, one_pow, one_mul]

theorem exists_isIntegral_pow_mul_of_isIntegral {A B : Subalgebra k K} (hAB : A ≤ B) {f : K} (hfA : f ∈ A)
    (hm : ∀ b ∈ B, ∃ n : ℕ, f ^ n * b ∈ A) {x : K} (hx : IsIntegral B x) :
    ∃ N : ℕ, IsIntegral A (f ^ N * x) := by
  obtain ⟨p, hpm, hp⟩ := hx
  choose n hn using fun i => hm (p.coeff i) (p.coeff i).2
  let N := (Finset.range (p.natDegree + 1)).sup n
  have hN : ∀ i ≤ p.natDegree, f ^ N * (p.coeff i : K) ∈ A := by
    intro i hi
    have : n i ≤ N := Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rw [← Nat.sub_add_cancel this, pow_add, mul_assoc]
    exact A.mul_mem (A.pow_mem hfA _) (hn i)
  have hfB : f ^ N ∈ B := hAB (A.pow_mem hfA _)
  let s : B := ⟨f ^ N, hfB⟩
  refine ⟨N, ?_⟩
  have hq : p.scaleRoots s ∈ Polynomial.lifts (Subalgebra.inclusion hAB).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots]
    suffices h : ((p.coeff i * s ^ (p.natDegree - i) : B) : K) ∈ A from
      ⟨⟨_, h⟩, Subtype.ext rfl⟩
    rcases lt_trichotomy i p.natDegree with h | h | h
    · obtain ⟨m, hm'⟩ : ∃ m, p.natDegree - i = m + 1 := ⟨p.natDegree - i - 1, by omega⟩
      rw [hm']
      have e : ((p.coeff i * s ^ (m + 1) : B) : K) = (f ^ N * p.coeff i) * (f ^ N) ^ m := by
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, s]; ring
      rw [e]; exact A.mul_mem (hN i h.le) (A.pow_mem (A.pow_mem hfA _) _)
    · subst h
      have e1 : p.coeff p.natDegree = 1 := hpm
      rw [e1, Nat.sub_self, pow_zero, mul_one]; exact A.one_mem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_mul]; exact A.zero_mem
  obtain ⟨q, hqmap, -, hqm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hq ((Polynomial.monic_scaleRoots_iff s).2 hpm)
  refine ⟨q, hqm, ?_⟩
  have h0 := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap B K) (s := s) hp
  rw [← hqmap, Polynomial.eval₂_map] at h0
  exact h0

end ExistsCenterOfBoundedSubalgebra

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem awayIsNoetherianNormal_of_chartSpectrum (hB : SubalgebraSpectrumProperties k) : AwayIsNoetherianNormal k := by
  intro K _ _ z f hz hf hf0
  obtain ⟨-, hzN, -, hzNoeth, -⟩ := hB.pt hz
  have hm : ∀ x ∈ away z f, ∃ n : ℕ, f ^ n * x ∈ z := fun x hx => (hB.mem_away hf hf0).1 hx
  refine ⟨ExistsCenterOfBoundedSubalgebra.isNoetherianRing_away hf0 hm, ?_⟩
  intro x hx
  obtain ⟨N, hN⟩ := ExistsCenterOfBoundedSubalgebra.exists_isIntegral_pow_mul_of_isIntegral (ExistsCenterOfBoundedSubalgebra.le_away z f) hf hm hx
  exact (hB.mem_away hf hf0).2 ⟨N, hzN _ hN⟩

end Desingularization.SemistableReduction.CubeTranslations
