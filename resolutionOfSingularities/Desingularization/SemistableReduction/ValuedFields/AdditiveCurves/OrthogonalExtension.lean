import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InitialForms
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InitialForms

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ImmediateOrthogonality

variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0}
  {a b : ℕ} {x : Fin a → K} {W : Fin b → K}

lemma valuation_le_one_of_mem (hW : ∀ i, v (W i) = 1) (hO : Orthogonal v (powerMap p (⊤ : Subfield K)) (fun I : Fin b → Fin p => monomial W I))
    {c : K} (hc : c ∈ valuationRing p W) (hc0 : c ≠ 0) : ∃ f : K, f ≠ 0 ∧ v c = v f ^ p := by
  obtain ⟨d, hd, rfl⟩ := (mem_valuationSubring_iff).1 hc
  obtain ⟨I0, -, hI0⟩ := Finset.exists_max_image Finset.univ (fun I => v (d I)) Finset.univ_nonempty
  have hm : ∀ I : Fin b → Fin p, v (d I * monomial W I) = v (d I) := fun I => by
    rw [map_mul, valuation_monomial v hW I, mul_one]
  have h1 := hO.2 d hd I0
  have h2 : v (∑ I, d I * monomial W I) ≤ v (d I0) :=
    Valuation.map_sum_le v fun I _ => by rw [hm]; exact hI0 I (Finset.mem_univ _)
  rw [hm] at h1
  obtain ⟨f, -, hf⟩ := mem_powers.1 (hd I0)
  refine ⟨f, fun h => hc0 ?_, ?_⟩
  · have : v (∑ I, d I * monomial W I) = 0 := by
      refine le_antisymm ?_ zero_le
      rw [← hf, h, zero_pow hp.out.ne_zero, map_zero] at h2; exact h2
    exact (Valuation.zero_iff v).1 this
  · rw [le_antisymm h2 h1, ← hf, map_pow]

theorem isOrthogonal_variable (hx : primeValuation p v x) (hW : ∀ i, v (W i) = 1)
    (hO : Orthogonal v (powerMap p (⊤ : Subfield K)) (fun I : Fin b → Fin p => monomial W I)) :
    Orthogonal v (valuationRing p W) (fun I : Fin a → Fin p => monomial x I) := by
  classical
  refine ⟨fun I => monomial_ne_zero hx.1 I, fun c hc J => ?_⟩
  obtain ⟨I0, -, hI0⟩ := Finset.exists_max_image Finset.univ (fun I => v (c I * monomial x I))
    Finset.univ_nonempty
  by_cases h0 : v (c I0 * monomial x I0) = 0
  · have := hI0 J (Finset.mem_univ _)
    rw [h0] at this
    exact this.trans zero_le
  have hne : ∀ I, v (c I * monomial x I) ≠ 0 → v (c I * monomial x I) = v (c I0 * monomial x I0) → I = I0 := by
    intro I hI heq
    have hcI : c I ≠ 0 := fun h => hI (by rw [h, zero_mul, map_zero])
    have hcI0 : c I0 ≠ 0 := fun h => h0 (by rw [h, zero_mul, map_zero])
    obtain ⟨f, hf0, hf⟩ := valuation_le_one_of_mem hW hO (hc I) hcI
    obtain ⟨f', hf0', hf'⟩ := valuation_le_one_of_mem hW hO (hc I0) hcI0
    rw [map_mul, map_mul, hf, hf', mul_comm, mul_comm (v f' ^ p)] at heq
    exact hx.2 I I0 f f' hf0 hf0' heq
  have hsum : v (∑ I, c I * monomial x I) = v (c I0 * monomial x I0) := by
    refine Valuation.map_sum_eq_of_lt v (Finset.mem_univ _) fun I hI => ?_
    have hII0 : I ≠ I0 := by simpa using hI
    refine lt_of_le_of_ne (hI0 I (Finset.mem_univ _)) fun heq => hII0 (hne I ?_ heq)
    rw [heq]; exact h0
  rw [hsum]
  exact hI0 J (Finset.mem_univ _)

def equiv (a b p : ℕ) : (Fin (a + b) → Fin p) ≃ (Fin a → Fin p) × (Fin b → Fin p) where
  toFun I := (fun i => I (Fin.castAdd b i), fun j => I (Fin.natAdd a j))
  invFun q := Fin.append q.1 q.2
  left_inv I := Fin.append_castAdd_natAdd
  right_inv q := by ext <;> simp

lemma monomial_append (I : Fin (a + b) → Fin p) :
    monomial (Fin.append x W) I = monomial x (equiv a b p I).1 * monomial W (equiv a b p I).2 := by
  simp [monomial, Fin.prod_univ_add, equiv]

theorem isOrthogonal_append (hx : primeValuation p v x) (hW : ∀ i, v (W i) = 1)
    (hO : Orthogonal v (powerMap p (⊤ : Subfield K)) (fun I : Fin b → Fin p => monomial W I)) :
    Orthogonal v (powerMap p (⊤ : Subfield K)) (fun I : Fin (a + b) → Fin p => monomial (Fin.append x W) I) := by
  have hT := Orthogonal.mul_of_tower (isOrthogonal_variable hx hW hO) hO (fun J => monomial_mem J) le_valuationSubring
  have := isOrthogonal_iff hT (equiv a b p)
  convert this using 2 with I
  simp [monomial_append]

theorem approximation_append (hx : primeValuation p v x) (hxa : ∀ g, g ≠ 0 → valuationSubring p v x (v g))
    (hWa : ∀ u, v u ≤ 1 → ∃ a : (Fin b → Fin p) → K, (∀ I, v (a I) ≤ 1) ∧
        v (u - ∑ I, monomial W I * a I ^ p) < 1)
    (g : K) (hg : g ≠ 0) :
    ∃ A : (Fin (a + b) → Fin p) → K, v (g - ∑ I, monomial (Fin.append x W) I * A I ^ p) < v g := by
  classical
  obtain ⟨I, c, hc, hgv⟩ := hxa g hg
  set m := monomial x I * c ^ p with hm
  have hm0 : m ≠ 0 := mul_ne_zero (monomial_ne_zero hx.1 I) (pow_ne_zero _ hc)
  have hvm : v m = v g := by rw [hm, map_mul, map_pow, hgv]
  have hu : v (g / m) = 1 := by
    rw [map_div₀, hvm]; exact div_self ((Valuation.ne_zero_iff v).2 hg)
  obtain ⟨e, -, he⟩ := hWa (g / m) hu.le
  refine ⟨fun J => if (equiv a b p J).1 = I then c * e (equiv a b p J).2 else 0, ?_⟩
  have hsum : ∑ J, monomial (Fin.append x W) J *
      (if (equiv a b p J).1 = I then c * e (equiv a b p J).2 else 0) ^ p =
      m * ∑ J, monomial W J * e J ^ p := by
    rw [← (equiv a b p).symm.sum_comp]
    simp only [Equiv.apply_symm_apply, monomial_append]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single I (fun I' _ hI' => by simp [hI', zero_pow hp.out.ne_zero])
      (by simp)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [if_true, mul_pow, hm]
    ring
  rw [hsum]
  have : g - m * ∑ J, monomial W J * e J ^ p = m * (g / m - ∑ J, monomial W J * e J ^ p) := by
    field_simp
  rw [this, map_mul, hvm]
  calc v g * v (g / m - ∑ J, monomial W J * e J ^ p) < v g * 1 :=
        mul_lt_mul_of_pos_left he (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hg))
    _ = v g := mul_one _

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InitialForms
