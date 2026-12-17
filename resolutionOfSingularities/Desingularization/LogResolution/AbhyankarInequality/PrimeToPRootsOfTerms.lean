import Desingularization.LogResolution.AbhyankarInequality.LocalMonomializationReductions
import Desingularization.LogResolution.AbhyankarInequality.IsometricConjugatesSeparable
import Desingularization.LogResolution.AbhyankarInequality.IntegralSeparableSup
import Desingularization.LogResolution.AbhyankarInequality.RootCoefficientBounds
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.PrimeToPRoots
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def separableClosureRestrictScalars (κ₀ : IntermediateField k Ω) : IntermediateField k Ω :=
  (separableClosure κ₀ Ω).restrictScalars k

theorem mem_separableClosureRestrictScalars_iff {κ₀ : IntermediateField k Ω} {a : Ω} : a ∈ separableClosureRestrictScalars κ₀ ↔ IsSeparable κ₀ a := by
  unfold separableClosureRestrictScalars
  rw [mem_restrictScalars, mem_separableClosure_iff]

theorem le_separableClosureRestrictScalars (κ₀ : IntermediateField k Ω) : κ₀ ≤ separableClosureRestrictScalars κ₀ := fun a ha =>
  mem_separableClosureRestrictScalars_iff.2 (HenselizationField.isSeparable_of_mem κ₀ ha)

theorem mem_separableClosureRestrictScalars_of_isSeparable {κ₀ : IntermediateField k Ω} {a : Ω} (h : IsSeparable (separableClosureRestrictScalars κ₀) a) : a ∈ separableClosureRestrictScalars κ₀ := by
  have h' : IsSeparable (separableClosure κ₀ Ω) a := h
  exact mem_separableClosureRestrictScalars_iff.2 (IsSeparable.of_algebra_isSeparable_of_isSeparable (F := κ₀) h')

variable {w : Valuation Ω ℝ≥0}

theorem valuation_eq_one_of_mem_separableClosureRestrictScalars {κ₀ : IntermediateField k Ω} (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) :
    ∀ c ∈ separableClosureRestrictScalars κ₀, c ≠ 0 → w c = 1 := fun c hc hc0 =>
  IsometricConjugates.eq_one_of_isIntegral hκ₀ (mem_separableClosureRestrictScalars_iff.1 hc).isIntegral hc0

theorem prod_zpow_ne_zero {r : ℕ} {x : Fin r → Ω} (hx : ∀ i, x i ≠ 0) (a : Fin r → ℤ) :
    ∏ i, x i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)

theorem valuation_prod_zpow {r : ℕ} (x : Fin r → Ω) (a : Fin r → ℤ) :
    w (∏ i, x i ^ a i) = ∏ i, w (x i) ^ a i := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => map_zpow₀ w _ _

theorem eq_zero_of_valuation_mul_prod_zpow_eq_one {r : ℕ} {x : Fin r → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x) {c : Ω} (hc : w c = 1)
    {a : Fin r → ℤ} (h : w (c * ∏ i, x i ^ a i) = 1) : a = 0 := by
  rw [map_mul, hc, one_mul, valuation_prod_zpow] at h
  exact hx.2 a h

def primeToPRootsOfTerms (κ₀ : IntermediateField k Ω) (p : ℕ) {r : ℕ} (x : Fin r → Ω) : Set Ω :=
  {t | ∃ N : ℕ, ¬ p ∣ N ∧ ∃ c ∈ separableClosureRestrictScalars κ₀, c ≠ 0 ∧ ∃ a : Fin r → ℤ, t ^ N = c * ∏ i, x i ^ a i}

variable {κ₀ : IntermediateField k Ω} {p : ℕ} {r : ℕ} {x : Fin r → Ω}

theorem mem_primeToPRootsOfTerms_of_mem_separableClosure {c : Ω} (hp : p ≠ 1) (hc : c ∈ separableClosureRestrictScalars κ₀) (hc0 : c ≠ 0) : c ∈ primeToPRootsOfTerms κ₀ p x :=
  ⟨1, fun h => hp (Nat.dvd_one.1 h), c, hc, hc0, 0, by simp⟩

theorem monomialTerms_subset_primeToPRootsOfTerms (hp : p ≠ 1) : monomialTerms κ₀ x ⊆ primeToPRootsOfTerms κ₀ p x := by
  rintro t ⟨c, hc, hc0, a, rfl⟩
  exact ⟨1, fun h => hp (Nat.dvd_one.1 h), c, le_separableClosureRestrictScalars κ₀ hc, hc0, a, by simp⟩

theorem apply_mem_primeToPRootsOfTerms (hp : p ≠ 1) (i : Fin r) : x i ∈ primeToPRootsOfTerms κ₀ p x := by
  refine ⟨1, fun h => hp (Nat.dvd_one.1 h), 1, one_mem _, one_ne_zero, Pi.single i 1, ?_⟩
  rw [pow_one, one_mul, Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem ne_zero_of_mem_primeToPRootsOfTerms (hx : ∀ i, x i ≠ 0) {t : Ω} (ht : t ∈ primeToPRootsOfTerms κ₀ p x) : t ≠ 0 := by
  rintro rfl
  obtain ⟨N, hN, c, _, hc0, a, h⟩ := ht
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hN (dvd_zero p)
  rw [zero_pow hN0] at h
  exact mul_ne_zero hc0 (prod_zpow_ne_zero hx a) h.symm

theorem mul_mem_primeToPRootsOfTerms (hpp : p.Prime) (hx : ∀ i, x i ≠ 0) {s t : Ω} (hs : s ∈ primeToPRootsOfTerms κ₀ p x)
    (ht : t ∈ primeToPRootsOfTerms κ₀ p x) : s * t ∈ primeToPRootsOfTerms κ₀ p x := by
  obtain ⟨N, hN, c, hc, hc0, a, hsa⟩ := hs
  obtain ⟨M, hM, d, hd, hd0, b, htb⟩ := ht
  refine ⟨N * M, fun h => (hpp.dvd_mul.1 h).elim hN hM, c ^ M * d ^ N,
    mul_mem (pow_mem hc _) (pow_mem hd _), mul_ne_zero (pow_ne_zero _ hc0) (pow_ne_zero _ hd0),
    fun i => a i * M + b i * N, ?_⟩
  have e1 : ∏ i, x i ^ (a i * (M : ℤ) + b i * (N : ℤ)) =
      (∏ i, x i ^ a i) ^ M * (∏ i, x i ^ b i) ^ N := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_add₀ (hx i), zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  rw [e1, mul_pow, pow_mul, pow_mul', hsa, htb]
  ring

theorem inv_mem_primeToPRootsOfTerms {t : Ω} (ht : t ∈ primeToPRootsOfTerms κ₀ p x) : t⁻¹ ∈ primeToPRootsOfTerms κ₀ p x := by
  obtain ⟨N, hN, c, hc, hc0, a, h⟩ := ht
  refine ⟨N, hN, c⁻¹, inv_mem hc, inv_ne_zero hc0, fun i => - a i, ?_⟩
  rw [inv_pow, h, mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [zpow_neg]

theorem mem_primeToPRootsOfTerms_of_pow_eq {n : ℕ} (hpp : p.Prime) (hn : ¬ p ∣ n) {t s : Ω} (ht : t ∈ primeToPRootsOfTerms κ₀ p x)
    (hs : s ^ n = t) : s ∈ primeToPRootsOfTerms κ₀ p x := by
  obtain ⟨N, hN, c, hc, hc0, a, h⟩ := ht
  exact ⟨n * N, fun h' => (hpp.dvd_mul.1 h').elim hn hN, c, hc, hc0, a, by rw [pow_mul, hs, h]⟩

end Desingularization.LogResolution.Henselization.PrimeToPRoots
