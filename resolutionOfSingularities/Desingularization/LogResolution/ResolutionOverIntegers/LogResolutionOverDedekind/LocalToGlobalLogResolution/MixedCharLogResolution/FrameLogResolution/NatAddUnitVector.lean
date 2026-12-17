import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MonomialNotNonUnitAtOtherFacets
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ProductOrthantFacets

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_one (O : Subalgebra k K) : IsUnitIn O 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem isUnitIn_prod {O : Subalgebra k K} {n : ℕ} (f : Fin n → K) (h : ∀ j, IsUnitIn O (f j)) :
    IsUnitIn O (∏ j, f j) :=
  Finset.prod_induction f (IsUnitIn O) (fun _ _ => isUnitIn_mul) (isUnitIn_one O) (fun j _ => h j)

theorem pow_mul_mem_nonUnitsIn {O : Subalgebra k K} {x y : K} (hx : x ∈ nonUnitsIn O) (hy : y ∈ O) {n : ℕ}
    (hn : 0 < n) : x ^ n * y ∈ nonUnitsIn O := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have e : x ^ (0 + m + 1) * y = (x ^ m * y) * x := by ring
  rw [e]
  exact mul_mem_nonUnitsIn (mul_mem (pow_mem hx.1 _) hy) hx

theorem le_of_isDVRSubalgebra_of_not_isUnitIn {O η : Subalgebra k K} (hO : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O) (hle : O ≤ η) {t : K}
    (ht : t ∈ O) (ht0 : t ≠ 0) (htη : ¬ IsUnitIn η t) : η ≤ O := by
  intro y hy
  by_contra hyO
  have hyi : y⁻¹ ∈ O := (hO.1 y).resolve_left hyO
  have hy0 : y ≠ 0 := fun h0 => hyO (by rw [h0]; exact zero_mem _)
  have hyn : y⁻¹ ∈ nonUnitsIn O := ⟨hyi, fun hu => hyO (by simpa using hu.2.2)⟩
  obtain ⟨m, hm⟩ := exists_pow_div_mem_of_isDVRSubalgebra hO hyn ht ht0
  apply htη
  refine ⟨hle ht, ht0, ?_⟩
  have e : t⁻¹ = (y⁻¹) ^ m / t * y ^ m := by
    rw [inv_pow, div_mul_eq_mul_div, mul_comm, mul_inv_cancel₀ (pow_ne_zero _ hy0), one_div]
  rw [e]
  exact mul_mem (hle hm) (pow_mem hy _)

end

theorem exists_sub_eq_of_mem_closure {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) {x : Fin r → ℤ}
    (hx : x ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ))) : ∃ a ∈ Q, ∃ c ∈ Q, x = a - c := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, c, hc, rfl⟩ := hx
    obtain ⟨a', ha', c', hc', rfl⟩ := hy
    exact ⟨a + a', Q.add_mem ha ha', c + c', Q.add_mem hc hc', by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, c, hc, rfl⟩ := hx
    exact ⟨c, hc, a, ha, by abel⟩

def natAddUnitVector {r₁ b : ℕ} (j : Fin b) : Fin (r₁ + b) → ℤ := Fin.append 0 (Pi.single j 1)

theorem natAddUnitVector_castAdd {r₁ b : ℕ} (j : Fin b) (i : Fin r₁) : (natAddUnitVector (r₁ := r₁) j) (Fin.castAdd b i) = 0 := by
  simp [natAddUnitVector]

theorem natAddUnitVector_natAdd {r₁ b : ℕ} (j j' : Fin b) :
    (natAddUnitVector (r₁ := r₁) j) (Fin.natAdd r₁ j') = if j' = j then 1 else 0 := by
  by_cases h : j' = j
  · subst h; simp [natAddUnitVector]
  · simp [natAddUnitVector, h]

theorem natAddUnitVector_mem {r₁ b : ℕ} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)}
    (hQ : IsProdNatOrthant Q Q₁) (j : Fin b) : natAddUnitVector j ∈ Q := by
  rw [hQ]
  refine ⟨?_, fun j' => ?_⟩
  · have e : (fun i => (natAddUnitVector (r₁ := r₁) j) (Fin.castAdd b i)) = 0 := funext fun i => natAddUnitVector_castAdd j i
    rw [e]; exact Q₁.zero_mem
  · rw [natAddUnitVector_natAdd]; split_ifs <;> omega

theorem sub_toNat_smul_natAddUnitVector_mem {r₁ b : ℕ} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)}
    (hQ : IsProdNatOrthant Q Q₁) (j : Fin b) {q : Fin (r₁ + b) → ℤ} (hq : q ∈ Q) :
    q - (q (Fin.natAdd r₁ j)).toNat • natAddUnitVector j ∈ Q := by
  have hq' := (hQ q).1 hq
  rw [hQ]
  refine ⟨?_, fun j' => ?_⟩
  · have e : (fun i => (q - (q (Fin.natAdd r₁ j)).toNat • natAddUnitVector j : Fin (r₁ + b) → ℤ) (Fin.castAdd b i)) =
        fun i => q (Fin.castAdd b i) :=
      funext fun i => by simp [natAddUnitVector_castAdd]
    rw [e]; exact hq'.1
  · have h0 := hq'.2 j
    have h1 := hq'.2 j'
    rw [Pi.sub_apply, Pi.smul_apply, natAddUnitVector_natAdd, nsmul_eq_mul, Int.toNat_of_nonneg h0]
    split_ifs with h
    · subst h; simp
    · simpa using h1

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ProductOrthantFacets
