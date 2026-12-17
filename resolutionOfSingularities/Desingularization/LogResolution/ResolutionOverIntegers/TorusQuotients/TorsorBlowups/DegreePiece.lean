import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.WeightIdealMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ExtendedGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def degreePiece (T : K') (n : ℤ) : Set K' := {x | ∃ c : K, x = algebraMap K K' c * T ^ n}

theorem snoc_add_snoc {j : ℕ} (d d' : Fin j → ℤ) (a a' : ℤ) :
    (Fin.snoc d a : Fin (j + 1) → ℤ) + Fin.snoc d' a' = Fin.snoc (d + d') (a + a') := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem neg_snoc {j : ℕ} (d : Fin j → ℤ) (a : ℤ) :
    -(Fin.snoc d a : Fin (j + 1) → ℤ) = Fin.snoc (-d) (-a) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem snoc_zero_zero {j : ℕ} : (Fin.snoc (0 : Fin j → ℤ) (0 : ℤ) : Fin (j + 1) → ℤ) = 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem mul_mem_degreePiece_add {T : K'} (hT0 : T ≠ 0) {x y : K'} {a b : ℤ} (hx : x ∈ degreePiece (K := K) T a) (hy : y ∈ degreePiece (K := K) T b) :
    x * y ∈ degreePiece (K := K) T (a + b) := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  refine ⟨c * c', ?_⟩
  rw [map_mul, zpow_add₀ hT0]; ring

theorem inv_mem_degreePiece_neg {T : K'} (hT0 : T ≠ 0) {x : K'} {a : ℤ} (hx : x ∈ degreePiece (K := K) T a) :
    x⁻¹ ∈ degreePiece (K := K) T (-a) := by
  obtain ⟨c, rfl⟩ := hx
  refine ⟨c⁻¹, ?_⟩
  rw [map_inv₀, mul_inv, zpow_neg]

theorem one_mem_degreePiece_zero (T : K') : (1 : K') ∈ degreePiece (K := K) T 0 := ⟨1, by simp⟩

theorem algebraMap_mem_degreePiece_zero (T : K') (c : K) : algebraMap K K' c ∈ degreePiece (K := K) T 0 := ⟨c, by simp⟩

theorem self_mem_degreePiece_one (T : K') : T ∈ degreePiece (K := K) T 1 := ⟨1, by simp⟩

theorem eq_zero_of_sum_mem_degreePiece_eq_zero {T : K'} (hT : Transcendental K T) (s : Finset ℤ) (x : ℤ → K')
    (hx : ∀ n ∈ s, x n ∈ degreePiece (K := K) T n) (hsum : ∑ n ∈ s, x n = 0) : ∀ n ∈ s, x n = 0 := by
  classical
  have hT0 : T ≠ 0 := fun h => hT (h ▸ isAlgebraic_zero)
  choose! c hc using hx
  set N : ℕ := ∑ n ∈ s, (-n).toNat with hN
  have hle : ∀ n ∈ s, 0 ≤ n + N := by
    intro n hn
    have h1 : (-n).toNat ≤ N := Finset.single_le_sum (f := fun n => (-n).toNat) (fun _ _ => Nat.zero_le _) hn
    have h2 : (-n : ℤ) ≤ ((-n).toNat : ℤ) := Int.self_le_toNat _
    omega
  set e : ℤ → ℕ := fun n => (n + N).toNat with he
  have hinj : ∀ n ∈ s, ∀ m ∈ s, e n = e m → n = m := by
    intro n hn m hm h
    have h1 := Int.toNat_of_nonneg (hle n hn)
    have h2 := Int.toNat_of_nonneg (hle m hm)
    simp only [he] at h
    omega
  set p : Polynomial K := ∑ n ∈ s, Polynomial.monomial (e n) (c n) with hp
  have hpow : ∀ n ∈ s, T ^ (e n) = T ^ n * T ^ (N : ℤ) := by
    intro n hn
    rw [← zpow_natCast, ← zpow_add₀ hT0, he]
    simp only
    rw [Int.toNat_of_nonneg (hle n hn)]
  have hev : Polynomial.aeval T p = 0 := by
    rw [hp, map_sum]
    have : ∑ n ∈ s, Polynomial.aeval T (Polynomial.monomial (e n) (c n)) = (∑ n ∈ s, x n) * T ^ (N : ℤ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Polynomial.aeval_monomial, hpow n hn, hc n hn]; ring
    rw [this, hsum, zero_mul]
  have hp0 : p = 0 := (transcendental_iff.1 hT) p hev
  intro m hm
  have hco : p.coeff (e m) = c m := by
    rw [hp, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single m]
    · rw [Polynomial.coeff_monomial_apply, if_pos rfl]
    · intro n hn hnm
      rw [Polynomial.coeff_monomial_apply, if_neg]
      exact fun h => hnm (hinj n hn m hm h)
    · intro h; exact absurd hm h
  rw [hp0, Polynomial.coeff_zero] at hco
  rw [hc m hm, ← hco, map_zero, zero_mul]

theorem eq_of_mem_degreePiece_of_mem_degreePiece {T : K'} (hT : Transcendental K T) {x : K'} (hx0 : x ≠ 0) {a b : ℤ}
    (ha : x ∈ degreePiece (K := K) T a) (hb : x ∈ degreePiece (K := K) T b) : a = b := by
  classical
  by_contra hab
  have := eq_zero_of_sum_mem_degreePiece_eq_zero hT {a, b} (fun n => if n = a then x else -x) (by
    intro n hn
    rcases Finset.mem_insert.1 hn with rfl | hn
    · simp only [if_pos rfl]; exact ha
    · rw [Finset.mem_singleton.1 hn, if_neg (Ne.symm hab)]
      obtain ⟨c, hc⟩ := hb
      exact ⟨-c, by rw [hc, map_neg, neg_mul]⟩) (by
    rw [Finset.sum_pair hab, if_pos rfl, if_neg (Ne.symm hab), add_neg_cancel]) a (by simp)
  simp only [if_pos rfl] at this
  exact hx0 this

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
