import Foliation.Curves.GlobalStep.ExtensionValuationRings

namespace Foliation.Curves.GlobalStep
open Compat.Torification Compat.Algebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def scaledIterate (D : Derivation k K K) (l G : K) (m : ℕ) (f : K) : ℕ → K
  | 0 => f
  | j + 1 => l * D (scaledIterate D l G m f j) - (j : K) * scaledIterate D l G m f j * (l * D G / ((m : K) * G))

def iteratePowerSet (D : Derivation k K K) (l G : K) (m n : ℕ) {r : ℕ} (f : Fin r → K) : Set K :=
  {x | ∃ j ≤ n, ∃ i, x = scaledIterate D l G m (f i) j ^ m / G ^ j}

def scaledIteratePowerSet (D : Derivation k K K) (l G T : K) (m : ℕ) {r : ℕ} (f : Fin r → K) : Set K :=
  {x | ∃ (j : ℕ) (i : Fin r), x = T ^ j * (scaledIterate D l G m (f i) j ^ m / G ^ j)}

theorem iteratePowerSet_finite (D : Derivation k K K) (l G : K) (m n : ℕ) {r : ℕ} (f : Fin r → K) :
    (iteratePowerSet D l G m n f).Finite := by
  have : iteratePowerSet D l G m n f ⊆ (fun p : Fin (n + 1) × Fin r => scaledIterate D l G m (f p.2) p.1 ^ m / G ^ (p.1 : ℕ)) '' Set.univ := by
    rintro x ⟨j, hj, i, rfl⟩
    exact ⟨(⟨j, Nat.lt_succ_of_le hj⟩, i), trivial, rfl⟩
  exact (Set.finite_univ.image _).subset this

theorem iteratePowerSet_mono (D : Derivation k K K) (l G : K) (m : ℕ) {n n' : ℕ} (h : n ≤ n') {r : ℕ} (f : Fin r → K) :
    iteratePowerSet D l G m n f ⊆ iteratePowerSet D l G m n' f := by
  rintro x ⟨j, hj, i, rfl⟩; exact ⟨j, le_trans hj h, i, rfl⟩

theorem charZero_of_algebra (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap k L).injective

variable {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [CharZero k]

theorem algebraMap_scaledIterate (D : Derivation k K K) (l G : K) (m : ℕ) (hm : 0 < m) (g : L) (hg : g ^ m = algebraMap K L G)
    (hG : G ≠ 0) (δ : Derivation k L L) (hδ : ∀ a : K, δ (algebraMap K L a) = g⁻¹ * algebraMap K L (l * D a))
    (f : K) : ∀ j : ℕ, algebraMap K L (scaledIterate D l G m f j) = g ^ j * (⇑δ)^[j] (algebraMap K L f) := by
  have := charZero_of_algebra k L
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hg
    exact hG ((map_eq_zero_iff _ (algebraMap K L).injective).1 hg.symm)
  have hGL : algebraMap K L G ≠ 0 := (map_ne_zero _).2 hG
  have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'

  have hdg : δ g = algebraMap K L (l * D G / ((m : K) * G)) := by
    have h1 := congrArg δ hg
    rw [Derivation.leibniz_pow, hδ] at h1
    simp only [nsmul_eq_mul, smul_eq_mul] at h1
    have hpm : g ^ m = g ^ (m - 1) * g := by rw [← pow_succ, Nat.sub_add_cancel hm]
    have h2 : (m : L) * (g ^ (m - 1) * δ g) * g = algebraMap K L (l * D G) := by
      rw [h1]; field_simp
    rw [map_div₀, map_mul (algebraMap K L) (m : K) G, map_natCast, ← hg,
      eq_div_iff (mul_ne_zero hm0 (pow_ne_zero _ hg0)), hpm]
    linear_combination h2
  intro j
  induction j with
  | zero => simp [scaledIterate]
  | succ j ih =>
    set y := (⇑δ)^[j] (algebraMap K L f)
    set H := scaledIterate D l G m f j
    set c := algebraMap K L (l * D G / ((m : K) * G))
    have hH : algebraMap K L H = g ^ j * y := ih
    have hdH := congrArg δ hH
    rw [hδ, Derivation.leibniz, Derivation.leibniz_pow, hdg] at hdH
    simp only [smul_eq_mul, nsmul_eq_mul] at hdH
    rw [Function.iterate_succ_apply']
    have e1 : algebraMap K L (scaledIterate D l G m f (j + 1)) =
        algebraMap K L (l * D H) - (j : L) * algebraMap K L H * c := by
      show algebraMap K L (l * D H - (j : K) * H * (l * D G / ((m : K) * G))) = _
      simp only [map_sub, map_mul, map_natCast]; rfl
    rw [e1, hH]
    have hjg : (j : L) * g ^ (j - 1) * g = (j : L) * g ^ j := by
      rcases j with _ | j
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    have hP : algebraMap K L (l * D H) = g * (g ^ j * δ y + y * ((j : L) * (g ^ (j - 1) * c))) := by
      rw [← hdH]; field_simp
    rw [hP]
    linear_combination (y * c) * hjg

theorem algebraMap_scaledIterate_pow (D : Derivation k K K) (l G : K) (m : ℕ) (hm : 0 < m) (g : L) (hg : g ^ m = algebraMap K L G)
    (hG : G ≠ 0) (δ : Derivation k L L) (hδ : ∀ a : K, δ (algebraMap K L a) = g⁻¹ * algebraMap K L (l * D a))
    (f : K) (j : ℕ) :
    algebraMap K L (scaledIterate D l G m f j ^ m / G ^ j) = ((⇑δ)^[j] (algebraMap K L f)) ^ m := by
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hg
    exact hG ((map_eq_zero_iff _ (algebraMap K L).injective).1 hg.symm)
  rw [map_div₀, map_pow, map_pow, algebraMap_scaledIterate D l G m hm g hg hG δ hδ f j, ← hg, mul_pow, ← pow_mul, ← pow_mul,
    mul_comm j m, mul_div_cancel_left₀ _ (pow_ne_zero _ hg0)]

end
end Foliation.Curves.GlobalStep
